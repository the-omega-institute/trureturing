---
bibkey: anthropic2026vp
authors: Claude (Anthropic)
year: 2026
title: VP ≠ VNP over every field
doi: null
url: https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf
claim: Over every field the exact nonuniform algebraic complexity class VP is a proper subset of VNP.
strata_touched:
  - D5/S3/Combinatorics/AlgebraicComplexity/Solution
license: Apache-2.0
triage: anchor
---

# VP and VNP over a field

The paper bounds the size of circuits that compute Hamiltonian cycle polynomials over every field, and permanent polynomials over fields of characteristic different from two. The proof gives the common exponent coefficient 1/1600². The threshold for the matrix order may depend on the characteristic. The proof gives strict inclusion of VP in VNP for each field. The exact classes bound variable count, formal polynomial degree and circuit size as functions of the family index. [Paper and authorship](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/README.md) · [Definitions](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean) · [Field theorem](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean)

The port retains the exact proofs from upstream revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`. The upstream formalization uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Its host uses Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Retire the corresponding port when the Mathlib revision pinned in this repository supplies the same declarations with equivalent circuit definitions and bounds. [Upstream proof interface](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Solution.lean) · [Apache license](../../docs/reports/licenses/anthropic-vp-vnp/LICENSE.txt) · [Upstream NOTICE](../../docs/reports/licenses/anthropic-vp-vnp/NOTICE.txt)

Over every field of characteristic different from two, including the rationals, the lower bound transfers to the sum of monomials that encode Boolean selectors on triples with exactly one selected triple in each coordinate fiber. The diagonal substitution keeps a variable when the third coordinate equals the first and sets the remaining variables to zero. On surviving monomials the second coordinates form a permutation. This gives the permanent over any commutative semiring. Applied to circuits over a field of characteristic different from two, the substitution preserves the gate budget, the coefficient 1/1600² and the characteristic-dependent threshold.

## Verified locator

- Pinned paper: https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf
- Proof of the field theorem: https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean
