/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/ShiftAlgorithm
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/ShiftAlgorithm
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2410.12083/Papers/arxiv_2410_12083/ShiftAlgorithm.lean.
License: docs/reports/licenses/OneBendFormalPapers2024-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/- Minimal extraction of the unchanged CanonicalOrdering structure from google-deepmind/formal-papers-2024, ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3. Apache-2.0; original attribution retained. -/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

namespace Papers.arxiv_2410_12083

/-! ### 1. Canonical Ordering Structure -/

/-- A canonical ordering of a simple graph `G` on `n ≥ 3` vertices (de Fraysseix–Pach–Pollack
1990): an enumeration `equiv : Fin n ≃ V` together with contour-slice indices `(p k, q k)` for
each step `3 ≤ k < n` specifying the contiguous outer-contour neighborhood of vertex `k` in the
induced subgraph on `{0, ..., k - 1}`. -/
structure CanonicalOrdering {V : Type*} (G : SimpleGraph V) where
  /-- Number of vertices `n ≥ 3`. -/
  n : ℕ
  /-- At least three vertices. -/
  hn : 3 ≤ n
  /-- Bijection indexing vertices as `0, 1, ..., n - 1`. -/
  equiv : Fin n ≃ V
  /-- Base triangle edges `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
  adj_01 : G.Adj (equiv ⟨0, by omega⟩) (equiv ⟨1, by omega⟩)
  adj_02 : G.Adj (equiv ⟨0, by omega⟩) (equiv ⟨2, by omega⟩)
  adj_12 : G.Adj (equiv ⟨1, by omega⟩) (equiv ⟨2, by omega⟩)
  /-- Left contour neighbor index `p k` at step `k` (used for `3 ≤ k < n`). -/
  p : ℕ → ℕ
  /-- Right contour neighbor index `q k` at step `k` (used for `3 ≤ k < n`). -/
  q : ℕ → ℕ
  /-- Contour list `contour k` after placing vertices `0, ..., k`. -/
  contour : ℕ → List (Fin n)
  /-- Base contour at `k = 2` is `[0, 2, 1]`. -/
  contour_two : contour 2 = [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]
  /-- Step contour update replacing the open interior `(p k, q k)` by `[k]`. -/
  contour_succ : ∀ k, 2 ≤ k → ∀ (hkn : k + 1 < n),
    contour (k + 1) =
      (contour k).take (p (k + 1) + 1) ++ [⟨k + 1, hkn⟩] ++ (contour k).drop (q (k + 1))
  /-- Strict slice bounds `p (k + 1) < q (k + 1) < (contour k).length`. -/
  pq_bounds : ∀ k, 2 ≤ k → k + 1 < n →
    p (k + 1) < q (k + 1) ∧ q (k + 1) < (contour k).length
  /-- For `3 ≤ k < n` and any earlier vertex `j < k`, `k` is adjacent to `j` iff `j` lies in the
  contour slice `[p k, q k]` of `contour (k - 1)`. -/
  adj_iff_mem_slice : ∀ k, 3 ≤ k → ∀ (hkn : k < n) (j : Fin n), j.1 < k →
    (G.Adj (equiv ⟨k, hkn⟩) (equiv j) ↔
      ∃ r : ℕ, p k ≤ r ∧ r ≤ q k ∧ (contour (k - 1))[r]? = some j)

end Papers.arxiv_2410_12083
