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

The bug report rocq-prover/rocq#23010 and the pull request rocq-prover/rocq#23011 are open, both
posted from the owner's GitHub account `sjawhar`. On how this tree's upstream pull requests meet
Rocq's AI policy, the owner answered "Post as now", so the disclosure stays as BET-2686 reviewed it.
He then approved the exact texts at 2026-12-12T18:00:16Z.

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

So the pull request opened from `f7ce73daa23c` unchanged.

### The posts

Both posts ran inside one grant of the owner's GitHub login on the secrets broker. The owner
approved request `60a7afbd-905b-4ef5-9693-187532fb8e1c` himself on the broker page. `knives-log.md`
entry 23 holds the command and its whole output.

| Item | Created | Title SHA-256 (with a final newline) | Body SHA-256 | Approved text |
| --- | --- | --- | --- | --- |
| Bug report rocq-prover/rocq#23010 | 2026-12-12T18:15:40Z | `0b413e103fbd4ab6cdf614571a6347124db01e5674f8caebcc287e5a9fa432d8` | `cef012b6a22bc38d4e17e7e74a546606b69cf28a1ce46fbdc105ae787d939d0a` | BET-2686's reviewed bug report v1, the same bytes |
| Pull request rocq-prover/rocq#23011 | 2026-12-12T18:15:41Z | `c4697687888e17485aa6531162bfe894642d0536057c7fc672366c86c91eecda` | `04bd768ac6525c5450db1219ca6ff52703167da1c5d2c0f2829e27290ca69724` | the cut variant v2 on BET-2687 (SHA-256 `4a2c02f6b080593bdb838a6c1f4e97913c44a2ba8b463df882e7596d91b3f77e`); the posted body differs from it only in `23010` in place of `<issue>` |

The pull request's head is `sjawhar/rocq:rocqchk-private-inductive-alias`, its base is `master`,
and it opened at `f7ce73daa23c`, unchanged. Neither body has been edited since its post.

### The changelog commit

Commit `7ce092bda6f5c2c8767380573ab78729a544f0f7` sits on top of `f7ce73daa23c` and is the pull
request's head. Its one change renames the fragment to
`doc/changelog/09-cli-tools/23011-rocqchk-private-inductive-alias-Fixed.rst`, removes the
description's last period, and adds the pull request link, the `fixes` link to #23010 and
`by Sami Jawhar).`. The fragment's SHA-256 is
`41b7faf5f4b3e2b57ede9b6d3432fd8fdac4176c253cb5b7f437513f0c798cec`, the approved fragment with the
two numbers filled in. Its author is `legion-implementer[bot]`, and its trailers are
`Omp-Session: 01a26a35-6784-755a-a7fb-cbb6cabad118` and `Legion-Role: implementer`, as the owner's
ask shows them.

Before its push, six fresh reviewers approved it, each naming the commit: a general review, a
correctness review and a maintainability review, `thermonuclear-deep-review`,
`thermonuclear-code-quality`, and the fresh-context reader of knives' `maintaining-fork-pr` packet.
All six ran on an OpenAI model; the author runs on an Anthropic model. Their verdicts are on
BET-2687 as `changelog-gate-verdicts.txt` v1, uploaded at 2026-12-12T18:26:57Z. The
`maintaining-fork-pr` steps ran for the open pull request (`knives-log.md` entries 21 to 35). A
`knives audit` ran to its end at 18:28:06Z with no finding on a ref of this work other than the
head branch's drift (entry 32). The push followed at 18:28:21Z (entry 33).
