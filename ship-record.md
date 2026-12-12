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

Not posted yet. The upstream branch commit that BET-2686's record names is
`f7ce73daa23c0ba1084101afc9240b22d25eb84f` on `sjawhar/rocq:bet-2686/upstream-3`, two commits on
rocq-prover/rocq `master` `4710daf58f36ecbdeb1f498d745eba0aa99f6fc1`. The drafts it names are the
bug report v1 (SHA-256 `cef012b6a22bc38d4e17e7e74a546606b69cf28a1ce46fbdc105ae787d939d0a`) and the
pull request description v4 (SHA-256
`34433c5519c8d64868baaa971c5e039e7cc49c48be8533c9c0068b3cb53281cd`).
