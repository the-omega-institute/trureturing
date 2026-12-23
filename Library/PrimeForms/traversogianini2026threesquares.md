---
bibkey: traversogianini2026threesquares
authors: Juan Pablo Traverso Gianini
year: 2026
title: "The Gauss–Legendre three-square theorem in Lean"
doi: null
url: https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5
claim: "A natural number is a sum of three natural squares exactly when it avoids all integers of the form 4^a(8b+7)."
strata_touched:
  - D5/S3/QuadraticForms/LegendreThreeSquares
license: Apache-2.0
triage: anchor
---

The received proof constructs a unimodular ternary form and reduces it to a sum of squares. Its arithmetic step uses Dirichlet primes in progressions and quadratic reciprocity. Its geometric step applies Minkowski's convex body theorem to an ellipsoid. The natural-number criterion includes zero.

## Verified locator

[Supplier revision](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5). The integral criterion is theorem `ThreeSquares.sum_three_sq_iff` in `ThreeSquaresLib/Main.lean`.

The source is Juan Pablo Traverso Gianini's proof at commit `783ec66b0db2ff2acf75cc2cd22a9e69737411b5`. The imported argument comes from `ThreeSquaresLib/Minkowski.lean`, `Unimodular.lean`, `Construct.lean`, `Arith.lean` and `Main.lean`. This adaptation combines the proof in one module and makes the intermediate lemmas private. The added rational argument clears the three denominators and proves that multiplying a positive forbidden integer by a nonzero integer square preserves its forbidden form. This gives the rational-witness criterion needed to classify the minimum preparation rank at a fixed rational input. [Source proof](https://github.com/jtraverso/three-squares-gauss-legendre/blob/783ec66b0db2ff2acf75cc2cd22a9e69737411b5/ThreeSquaresLib/Main.lean#L94) · [Klein64 preparation-rank density request](https://github.com/the-omega-institute/trureturing-requests/issues/1522) · [Klein64 input-denominator request](https://github.com/the-omega-institute/trureturing-requests/issues/1526)

The supplier uses Lean 4.35.0-rc3 and mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`. The receiver uses Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The direct source carries copyright notices and a full Apache-2.0 license. The intact supplier license has SHA-256 `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`. [Supplier license](../../docs/reports/legendre-three-squares/LICENSE.txt)

When the receiver pins a library that provides an equivalent integral-witness theorem, switch the rational proof to a direct import, check its zero and forbidden cases, and retire the private integral proof through the frozen-state writer. The rational-witness equivalence can be replaced when the pinned library provides that full equivalence and the Klein64 consumer has migrated.
