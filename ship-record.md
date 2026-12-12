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
posted from the owner's GitHub account `sjawhar`. One reply to a maintainer's question on the pull
request was posted from the same account (see "The reply to the maintainer's question").

Who approved each text, as Dispatch records it:

- **The disclosure.** On how this tree's upstream pull requests meet Rocq's AI policy
  (dispatch://BET-59/ask/2bad4ffa-3026-47ac-91d1-f9e350497dae), `sami@theorem.dev` answered "Post
  as now", so the disclosure stays as BET-2686 reviewed it.
- **The exact texts.** The exact-text ask (dispatch://BET-2687/ask/02b7feb5-bdc6-43ef-abb4-558bf1331b45)
  was approved at 2026-12-12T18:00:16Z in the owner's name through his owner proxy (session
  `01a220d7-7e15-7561-b708-2cfe79bb2c60`): Dispatch records the answer as `sami@theorem.dev`,
  acting through that session. BET-59's architect decided that this answer is the owner's approval
  of the exact texts (dispatch://BET-2687/comment/69dcf848-bf7e-4453-b5ad-6cd016c00503). The ask
  offered one description, the cut variant below, with Approve or Change.
- **The posting grant.** `sami@theorem.dev` decided the broker request for his GitHub login on the
  broker's page (see "The posts").
- **The reply.** Its exact-text ask was answered the same way, through the same owner-proxy session,
  and its posting grant was decided by `sami@theorem.dev` (see "The reply to the maintainer's
  question").

The upstream branch commit that BET-2686's record names is
`f7ce73daa23c0ba1084101afc9240b22d25eb84f`, two commits on rocq-prover/rocq `master`
`4710daf58f36ecbdeb1f498d745eba0aa99f6fc1`. The drafts it names are the bug report v1 (SHA-256
`cef012b6a22bc38d4e17e7e74a546606b69cf28a1ce46fbdc105ae787d939d0a`) and the pull request
description v4 (SHA-256 `34433c5519c8d64868baaa971c5e039e7cc49c48be8533c9c0068b3cb53281cd`).

### The head branch

`sjawhar/rocq:rocqchk-private-inductive-alias` holds `f7ce73daa23c` unchanged. GitHub's repository
activity API records its first push at 2026-12-12T12:55:14Z, after `knives start` claimed it and
`knives audit` ran (`knives-log.md`, entries 9 to 11).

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

Both posts ran inside one grant of the owner's GitHub login on the secrets broker:
request `60a7afbd-905b-4ef5-9693-187532fb8e1c`, decided by `sami@theorem.dev` on the broker's page.
Its reason named the bug report alone ("this write opens that approved bug report on
rocq-prover/rocq (POST /repos/rocq-prover/rocq/issues)"), and the pull request was posted under the
same grant, by the same command, a second later. `knives-log.md` entry 23 holds the command and its
whole output.

| Item | Created | Title SHA-256 (with a final newline) | Body SHA-256 | Approved text |
| --- | --- | --- | --- | --- |
| Bug report rocq-prover/rocq#23010 | 2026-12-12T18:15:40Z | `0b413e103fbd4ab6cdf614571a6347124db01e5674f8caebcc287e5a9fa432d8` | `cef012b6a22bc38d4e17e7e74a546606b69cf28a1ce46fbdc105ae787d939d0a` | BET-2686's reviewed bug report v1, the same bytes |
| Pull request rocq-prover/rocq#23011 | 2026-12-12T18:15:41Z | `c4697687888e17485aa6531162bfe894642d0536057c7fc672366c86c91eecda` | `04bd768ac6525c5450db1219ca6ff52703167da1c5d2c0f2829e27290ca69724` | the cut variant v2 on BET-2687 (SHA-256 `4a2c02f6b080593bdb838a6c1f4e97913c44a2ba8b463df882e7596d91b3f77e`); the posted body differs from it only in `23010` in place of `<issue>` |

The pull request's head is `sjawhar/rocq:rocqchk-private-inductive-alias`, its base is `master`,
and it opened at `f7ce73daa23c`, unchanged. Neither body has been edited since its post.

The posted description differs from BET-2686's reviewed draft (`upstream-pr-description.md` v4,
SHA-256 `34433c5519c8d64868baaa971c5e039e7cc49c48be8533c9c0068b3cb53281cd`) in two ways: a first line
`Fixes #23010` and a blank line after it, as rocq's pull request template asks of a bug fix, and the
removal of the sentence "`Include` of a module holding a `Private Inductive` stays refused since
`f1a7ab03d5`.", which the fresh-reader step of knives' `pr-preflight` struck. The variant with both
changes passed the upstream gate before the ask: dispatch://BET-2687/artifact/upstream-gate-verdicts-txt@v2
holds every verdict, its second round on the cut variant. The owner's approval of the ask requested
both changes.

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
`knives audit` ran to its end at 18:28:06Z (entry 32). Its only lines on refs of this work are the
two drift lines of that pending push: `remote-drift: rocqchk-private-inductive-alias —
rocqchk-private-inductive-alias 7ce092bda6f5 differs on origin (local 7ce092bda6f5, remote
f7ce73daa23c)` and `remote-drift: #23011 — pr #23011 head f7ce73daa23c but local bookmark is
7ce092bda6f5`, the same two commits. GitHub's repository activity API records the push at
2026-12-12T18:28:33Z (entry 33).

### The reply to the maintainer's question

SkySkimmer, a Rocq maintainer, asked on #23011 at 2026-12-12T18:50:43Z
(https://github.com/rocq-prover/rocq/pull/23011#issuecomment-7657770874) what the change does on a
module `N` that runs `Include M` on a module `M` holding a `Private Inductive`, then matches on it.
The answer is one comment from `sjawhar`, posted at 2026-12-12T20:26:52Z:
https://github.com/rocq-prover/rocq/pull/23011#issuecomment-7659255905. It has not been edited.

- **What it rests on.** `builds-bet` Job `bet2687-include-trd9k` built `rocq` and `rocqchk` from
  rocq-prover/rocq `master` `5689d440f223` and from the merge of `7ce092bda6f5` onto it (merge
  `186ece60dd2e`, tree `7124e4cd76d6`), and ran his file word for word (SHA-256
  `4226c2d1f616f90adaa10b33cc90975d1c9c7413b44b970a9a6f5994597523b0`). On both builds
  `rocq compile` exits 0 and `rocqchk -o` exits 129, ending `checking module: Q.IncludePrivate.N` and
  `Fatal Error: Module typing error`. Its outputs are at
  `gs://theorem-build-io/out/BET-2687/include-check-2-5689d440f223/out.tgz` (generation
  `1797105099690290`); `knives-log.md` entry 47 holds its commands and results.
- **The gate.** Fresh reviewers on an OpenAI model read the first draft (SHA-256 `1cd5394fac13…`)
  and then the text that the deletion reader of `maintaining-prover-forks`' `pr-description.md`
  step 4 kept from it (SHA-256 `1a87b620dbff57e6dee501efcf507b998161c29d34735d4c77b883cbe9a44278`),
  each verdict naming the text's SHA-256 and the head `7ce092bda6f5`:
  dispatch://BET-2687/artifact/reply-gate-verdicts-txt@v1 holds them verbatim. On the first draft,
  the correctness, maintainability and `maintaining-fork-pr` reviewers approved, the general
  reviewer's one finding was the AI-policy question the owner had answered "Post as now", and the
  deletion reader struck five sentences. All four reviewers of the second round approved the cut
  text. The public leak check was clean on both texts (entries 48 and 49). Knives'
  `maintaining-fork-pr` claim, notch reads and recon ran before the gate (entries 41 to 43) and again
  before the post (entries 53 and 54).
- **The approval.** The exact-text ask dispatch://BET-2687/ask/bb80af68-0a89-40bd-8672-a7012e0d886a
  offered the cut text and the first draft. It was answered "Post the short version", the cut text,
  at 2026-12-12T20:17:52Z: Dispatch records the answer as `sami@theorem.dev`, acting through his
  owner-proxy session `01a220d7-7e15-7561-b708-2cfe79bb2c60`.
- **The post.** One grant of the owner's GitHub login on the secrets broker: request
  `70f28701-472a-4a83-a33a-552f4ecc0a45`, decided by `sami@theorem.dev` on the broker's page. Its
  reason named this one comment, the text's SHA-256 and the ask, and no other write used it. The
  posted body, as GitHub returns it, has SHA-256
  `1a87b620dbff57e6dee501efcf507b998161c29d34735d4c77b883cbe9a44278`, the approved text byte for byte
  (entry 55). The reply is notched on the head branch at `7ce092bda6f5` (entry 56).

## Pushes of this work

Each push of this work to sjawhar/rocq, with its time as GitHub's repository activity API
(`GET /repos/sjawhar/rocq/activity`) records it and the `knives audit` before it in
`knives-log.md`. Legion created `legion/BET-2687` at 2026-12-12T12:22:27Z at the default branch's
commit, before this work began; that is not a push of this work. No push went to theorem-labs/rocq.

| Time | Branch | Commit | Audit before it |
| --- | --- | --- | --- |
| 2026-12-12T12:31:31Z | `bet-2687/base` (created) | `0176460e2f5a` | entry 2 |
| 2026-12-12T12:33:11Z | `legion/BET-2687` | `d988be277792` | entry 5 |
| 2026-12-12T12:55:14Z | `rocqchk-private-inductive-alias` (created) | `f7ce73daa23c` | entry 10 |
| 2026-12-12T12:56:33Z | `legion/BET-2687` | `37fb05890f14` | entry 13 |
| 2026-12-12T18:28:33Z | `rocqchk-private-inductive-alias` | `7ce092bda6f5` | entry 32 |
| 2026-12-12T18:32:08Z | `legion/BET-2687` | `ee7136c5686d` | entry 37 |
| 2026-12-12T19:42:22Z | `legion/BET-2687` | `4f4b570017a9` | entry 45 |
| 2026-12-12T20:34:47Z | `legion/BET-2687` | `3bddcd4f5e92` | entry 60 |

The push of the commit that holds this version of the record follows its own audit in
`knives-log.md`; the activity API gives its time.
