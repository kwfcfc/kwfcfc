{
  description = "Tiger compiler in Rust";
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { nixpkgs, flake-utils, ... }:
    with flake-utils.lib; eachSystem ["x86_64-linux" "aarch64-darwin"] (system:
      let
        pkgs = import nixpkgs { inherit system; };
      in {
        devShells.default = pkgs.mkShellNoCC {
          packages = with pkgs; [
            # Toolchain (edition 2024 needs rustc >= 1.85)
            rustc
            cargo
            rustfmt
            clippy
            rust-analyzer

            # cargo-nextest
          ];

          # `nix develop` sets $out to $PWD/outputs/out and the ld wrapper
          # adds `-rpath $out/lib`; the space in this checkout's path splits
          # that argument and breaks linking of build scripts.
          NIX_NO_SELF_RPATH = 1;
        };
      });
}
