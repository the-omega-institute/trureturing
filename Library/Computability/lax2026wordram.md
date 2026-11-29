---
bibkey: lax2026wordram
authors: Jan Dreier and Claude Fable 5
year: 2026
title: "The Word RAM"
doi: null
url: https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram
claim: "Intrinsic word-RAM instruction semantics with bounded values, unbounded program addresses and exact successful-transition counts."
strata_touched:
  - D5/S0/Computability/WordRam/Machine
  - D5/S3/Arith/Miller/WordPower
license: Apache-2.0
triage: anchor
---

# Word-RAM semantics

## Verified locator

https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram

The source manifest attributes the package to Jan Dreier and Claude Fable 5.
Its Apache-2.0 license is at `word-ram/LICENSE`; the license text is supplied
by this repository's root `LICENSE`. The source files carry no additional
copyright or attribution notice. The upstream license's final copyright line
is the unfilled Apache template, not a separate copyright notice.

`concepts/Lax13/Ram.lean` supplies the original namespace `Lax13.Ram` and
its `Instr`, `Program`, `State`, `setCell`, `Instr.effect`, `step`, `run`,
`initState` and `RunsTo` definitions. The definitions are retained in `D5/S0/Computability/WordRam/Machine` without
semantic changes. Imports are adapted to the current Mathlib pin. The private
run-composition helper adapts `proofs/Lax13Proofs/Machine.lean:236-244`, replacing
its equation lemmas with unfolding of the same definition.

The modular-power code and its framed execution theorem are project source.
They count successful RAM transitions and make no claim about native Lean
runtime. Retirement of the port means using an adopted upstream declaration
with identical machine semantics, subject to the repository's frozen-content
rules.
