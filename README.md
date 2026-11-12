# Pusen Yi

[![Blog](https://img.shields.io/badge/Blog-recursion--link-555?style=flat&logo=svelte&logoColor=white)](https://blog.recursion-link.eu.org/about)
[![LinkedIn](https://img.shields.io/badge/LinkedIn-pusen--yi-0A66C2?style=flat)](https://www.linkedin.com/in/pusen-yi)
[![Forgejo](https://img.shields.io/badge/Forgejo-gobro-FB923C?style=flat&logo=forgejo&logoColor=white)](https://forgejo.goba.ip-dynamic.org/gobro)
[![Matrix](https://img.shields.io/badge/Matrix-@pusen:recursion--link.eu.org-000?style=flat&logo=matrix&logoColor=white)](https://matrix.to/#/@pusen:recursion-link.eu.org)

I write systems software and developer tools in Rust, C/C++ and Go, mostly around performance tracing and program verification.

## Open source

- **[pt-fuser](https://github.com/ethan-vanderheijden/pt-fuser)**, a Rust tool that fuses perf and Intel PT recordings into Perfetto traces:
  - [#3](https://github.com/ethan-vanderheijden/pt-fuser/pull/3) Noise Contribution, a statistic that ranks functions by their share of latency variance (merged)
  - [#7](https://github.com/ethan-vanderheijden/pt-fuser/pull/7) an exclusive mode for Noise Contribution that leaves out time spent in child frames (merged)
  - [#5](https://github.com/ethan-vanderheijden/pt-fuser/pull/5) a version option for the CLI, stamped with git commit info in CI (merged)
  - [#1](https://github.com/ethan-vanderheijden/pt-fuser/issues/1), [#4](https://github.com/ethan-vanderheijden/pt-fuser/issues/4), [#6](https://github.com/ethan-vanderheijden/pt-fuser/issues/6) issues on a missing license, a glibc incompatibility and unreadable merged traces (all resolved)
- **[perfetto](https://github.com/kwfcfc/perfetto/tree/ptfuser-nc)** (fork): a UI plugin that colors trace slices by Noise Contribution.
- **[rafter-cli](https://github.com/Raftersecurity/rafter-cli)**: [#356](https://github.com/Raftersecurity/rafter-cli/pull/356) a GitHub Action that labels PRs by changed files and title (open).

## Projects

- **[rust-tiger-compiler](https://github.com/tiger-compiler-collection/rust-tiger-compiler/tree/opt)**: a Tiger compiler in Rust whose IR, optimizer and code generation are verified in Verus, built with Claude Code agents (in progress).
- **[idp-register](https://github.com/kwfcfc/idp-register)**: invite-based sign-up and admin review for a self-hosted OIDC identity provider, in Go and SvelteKit.
- **[sched-ext-agents](https://github.com/kwfcfc/sched-ext-agents)**: a Linux sched_ext scheduler taken from plain-English requirements through Dafny proofs to C/eBPF with Claude Code agents.
- **[mit-6.1810-xv6](https://github.com/kwfcfc/mit-6.1810-xv6)**: all 9 MIT 6.1810 labs on xv6/RISC-V (self-study), from page tables to a network driver.
- **[Minnow](https://blog.recursion-link.eu.org/en/stanford-cs144-summary)**: a TCP/IP stack in C++ from Stanford CS144's public labs (self-study).

## Tech

![Rust](https://img.shields.io/badge/Rust-000?style=flat&logo=rust&logoColor=white)
![C](https://img.shields.io/badge/C-A8B9CC?style=flat&logo=c&logoColor=black)
![C++](https://img.shields.io/badge/C%2B%2B-00599C?style=flat&logo=cplusplus&logoColor=white)
![Go](https://img.shields.io/badge/Go-00ADD8?style=flat&logo=go&logoColor=white)
![Python](https://img.shields.io/badge/Python-3776AB?style=flat&logo=python&logoColor=white)
![TypeScript](https://img.shields.io/badge/TypeScript-3178C6?style=flat&logo=typescript&logoColor=white)
![OCaml](https://img.shields.io/badge/OCaml-EC6813?style=flat&logo=ocaml&logoColor=white)

![Linux](https://img.shields.io/badge/Linux-FCC624?style=flat&logo=linux&logoColor=black)
![eBPF](https://img.shields.io/badge/eBPF-555?style=flat)
![Intel PT](https://img.shields.io/badge/Intel_PT-0071C5?style=flat&logo=intel&logoColor=white)
![Perfetto](https://img.shields.io/badge/Perfetto-555?style=flat)
![perf](https://img.shields.io/badge/perf-555?style=flat)
![gdb](https://img.shields.io/badge/gdb-555?style=flat)
![TCP/IP](https://img.shields.io/badge/TCP%2FIP-555?style=flat)

![Dafny](https://img.shields.io/badge/Dafny-555?style=flat)
![Verus](https://img.shields.io/badge/Verus-555?style=flat)
![TLA+](https://img.shields.io/badge/TLA%2B-555?style=flat)
![Z3](https://img.shields.io/badge/Z3-555?style=flat)
![Lean](https://img.shields.io/badge/Lean-555?style=flat)
![Rocq](https://img.shields.io/badge/Rocq-555?style=flat)

![Docker](https://img.shields.io/badge/Docker-2496ED?style=flat&logo=docker&logoColor=white)
![Nix](https://img.shields.io/badge/Nix-5277C3?style=flat&logo=nixos&logoColor=white)
![PostgreSQL](https://img.shields.io/badge/PostgreSQL-4169E1?style=flat&logo=postgresql&logoColor=white)
![MongoDB](https://img.shields.io/badge/MongoDB-47A248?style=flat&logo=mongodb&logoColor=white)
![SvelteKit](https://img.shields.io/badge/SvelteKit-FF3E00?style=flat&logo=svelte&logoColor=white)
![GitHub Actions](https://img.shields.io/badge/GitHub_Actions-2088FF?style=flat&logo=githubactions&logoColor=white)
![Claude Code](https://img.shields.io/badge/Claude_Code-D97757?style=flat&logo=claude&logoColor=white)
