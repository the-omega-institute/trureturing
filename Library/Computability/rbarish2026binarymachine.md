---
bibkey: rbarish2026binarymachine
authors: RBarish-UTokyo
year: 2026
title: NPCompleteness-Lean4 finite binary machines and 3-SAT hardness
url: https://github.com/RBarish-UTokyo/NPCompleteness-Lean4/tree/3e603e795b44fedcf7d6dd65b7d1e30547ead925
doi: null
claim: Concrete finite binary tape machines, counted stack compilation, polynomial transducer composition, exact unary paired input decoding, and NP-hardness of encoded signed 3-SAT.
strata_touched:
  - D5/S0/Computability/BinaryMachine
license: Apache-2.0
triage: anchor
---

# Finite binary machine supply

## Verified locator

<https://github.com/RBarish-UTokyo/NPCompleteness-Lean4/tree/3e603e795b44fedcf7d6dd65b7d1e30547ead925>

The immutable source is revision `3e603e795b44fedcf7d6dd65b7d1e30547ead925`
of RBarish-UTokyo/NPCompleteness-Lean4. The retained module correspondence,
original source hashes, adaptations, full license, NOTICE status and finite
replacement contract are in `docs/reports/licenses/RBarishBinaryMachine.md`
and `RBarishBinaryMachine-LICENSE.txt` in the same directory.

The content port preserves the original mathematical namespace.
The supplied stack programs compile to the supplied finite single-tape binary
machine, including initialization, physical cell operations, output and both
halting decisions. Polynomial time counts local machine instructions. The
unary-prefix slice and StackPair concern only outer paired-word encoding.
The Cook–Levin and 3-SAT hardness slice retains the upstream signed unary-index
CNF encoding and the theorem `Complexity.threeSAT_np_hard` under the existing
machine-based `Complexity.NPHard` predicate.

The upstream toolchain is `leanprover/lean4:v4.35.0-rc2`. This repository uses
`leanprover/lean4:v4.35.0` with mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The toolchain pins differ. At a change to
this repository's own pin, the finite source/type/semantic comparison and
modulewise replacement contract in the license note determine retirement.
