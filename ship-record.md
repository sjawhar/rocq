# Ship record of BET-2687

The record that dispatch://BET-2687/spec R1 asks for. BET-2687 publishes what BET-2686 fixed,
tested and reviewed: a theorem-labs/rocq release on each fork line whose newest release refuses an
honest module alias of a module that holds a private inductive type, then the upstream bug report
and pull request on rocq-prover/rocq.

## Inputs

- BET-2686's record: `private-alias-record.md` on BET-2686, version 5, its final version
  (document token `sha256:9c1fd5f7f53e1bc3547bb4d4cf219365f89dd0358c72641fd5a787f9d0aff463`).
  BET-2686 closed `done` at 2026-12-12T12:22:23Z.
- knives version run by this issue: `knives 7.0.4`.
- The knives commands this issue runs, with their output, time and exit status:
  `knives-log.md` on BET-2687.

## R1: releases

BET-2686's record names no refusing fork line, so no release is cut.

Its R1 table measures the newest release of each fork line on theorem-labs/rocq with BET-2686's
59-byte reproducer, and each accepts it (`D3 accepts`: compile exit 0, private check exit 0,
public check exit 0, missing-module control exit 1):

| Row | Line | Newest release measured | Commit | Verdict |
| --- | --- | --- | --- | --- |
| L90 | 9.0 | `release/9.0/2026-10-27` | `5e1c27d99f35` | accepts |
| L92 | 9.2 | `release/9.2/2026-12-08-speed-8.1.4` | `a21277fb70e5` | accepts |
| L93 | default (9.3) | `release/2026-10-27` | `01ba770058fc` | accepts |

Its summary: "Selected release lines for R3: empty (`[]`)". It also names no member commit and no
integration candidate. So for every line there is no pre-push confirmation, no list of differing
paths, no pushed release and no `builds-bet` Job of R1.

The newest release of each line on theorem-labs/rocq is still the one BET-2686 measured. Read at
2026-12-12T12:29:31Z with
`git ls-remote https://github.com/theorem-labs/rocq.git 'refs/heads/release/*'` (96 release
branches: 3 on the 9.0 line, 86 on the 9.2 line, 7 on the default line), the release with the
newest date on each line is `release/9.0/2026-10-27` at `5e1c27d99f35`,
`release/9.2/2026-12-08-speed-8.1.4` at `a21277fb70e5` and `release/2026-10-27` at
`01ba770058fc`.

## R2: upstream

Nothing is posted on rocq-prover/rocq yet. The posts wait for the owner's answer on how this
tree's upstream pull requests meet Rocq's AI policy, and then for his approval of their exact texts.

The upstream branch commit that BET-2686's record names is
`f7ce73daa23c0ba1084101afc9240b22d25eb84f`, two commits on rocq-prover/rocq `master`
`4710daf58f36ecbdeb1f498d745eba0aa99f6fc1`. The drafts it names are the bug report v1 (SHA-256
`cef012b6a22bc38d4e17e7e74a546606b69cf28a1ce46fbdc105ae787d939d0a`) and the pull request
description v4 (SHA-256 `34433c5519c8d64868baaa971c5e039e7cc49c48be8533c9c0068b3cb53281cd`).

### The head branch

`sjawhar/rocq:rocqchk-private-inductive-alias` holds `f7ce73daa23c` unchanged, pushed at
2026-12-12T12:55:02Z after `knives start` claimed it and `knives audit` ran (`knives-log.md`,
entries 9 to 11).

### The master check

rocq-prover/rocq `master` moved after BET-2686's tests. Read at 2026-12-12T12:38:39Z, it was at
`5689d440f223117493f66ced04c774bfe597ac35` ("Merge PR #22992: Cleanups after removal of
mod_delta", committed 2026-12-12T11:56:25Z), 13 commits ahead of `4710daf58f36`.

`builds-bet` Job `bet2687-mastercheck-h9vn5` checked `f7ce73daa23c` against it and completed at
2026-12-12T12:53:04Z. Its outputs, with each exit status and its completion time, are at
`gs://theorem-build-io/out/BET-2687/master-check-5689d440f223/out.tgz` (generation
`1797079981903439`); `knives-log.md` entry 8 copies their summary.

| Check | Result |
| --- | --- |
| `git merge-tree --write-tree 5689d440f223 f7ce73daa23c` | exit 0, tree `319d98a34446aadd5a48312b3ce815af2ec57edc`; both sides changed `checker/mod_checking.ml` and `kernel/subtyping.ml`, and git merged both |
| `rocq` and `rocqchk` built from the merged tree | the 59-byte reproducer compiles and `rocqchk` accepts it (exit 0); BET-2686's `check.sh` rows give BET-2686's answers (honest aliases A0 to A3 and the unforged forge output C1 accepted, forged libraries N1 to N3 refused with exit 129, `#21113` P3 and P5 refused, P4 compile exit 1); `rocqchk -o` accepts the 68 Corelib modules; 17 test-suite targets, `misc/rocqchk_private_alias_field.sh` among them, report `NO FAILURES` |
| `rocq` and `rocqchk` built from `5689d440f223` alone | the reproducer compiles (exit 0) and `rocqchk` refuses it with exit 129, `Fatal Error: Module typing error`; with BET-2686's diagnostic printer, `SignatureMismatch(label=t, PrivateStatusExpected(Some false))`, the refusal BET-2686 recorded on `4710daf58f36` |

So the pull request opens from `f7ce73daa23c` unchanged.
