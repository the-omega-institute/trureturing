/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2410.12083/Papers/arxiv_2410_12083/CanonicalOrder.lean.
License: docs/reports/licenses/OneBendFormalPapers2024-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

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

import D5.S3.Combinatorics.Graph.OneBendUniversal.External.CanonicalOrderPeel
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

/-!
# Canonical Orderings of Planar Triangulations

Proves that every finite `2`-connected near-triangulation (`SimpleGraph.PlanarMap` with all
interior faces of length `3`) admits a canonical ordering (`CanonicalOrdering`), and consequently
every finite topologically planar simple graph on `n ≥ 3` vertices embeds as a spanning subgraph
of a planar triangulation admitting a `CanonicalOrdering`, under standard Lean axioms.
-/

open SimpleGraph Equiv Equiv.Perm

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


namespace Papers.arxiv_2410_12083

/-! ### 3. Canonical Ordering Existence for Near-Triangulations and All Planar Graphs -/

section CanonicalOrderExistence

/-- Every `2`-connected near-triangulation `(G, M, d_out)` on `n ≥ 3` vertices admits a
`CanonicalOrdering G` whose final contour `contour (n - 1)` equals the `upperContour` of
`(M, d_out)`. -/
theorem exists_canonicalOrdering_of_nearTriangulation.{u} :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → 3 ≤ n → G.IsVertexConnected 2 →
      ∀ (M : PlanarMap G) (d_out : G.Dart),
      (∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) →
      ∀ (m : ℕ), 3 ≤ m → (M.facePerm ^ m) d_out = d_out →
      Function.Injective (fun i : Fin m ↦ ((M.facePerm ^ i.1) d_out).fst) →
      (∀ d : G.Dart, M.SameFace d_out d ↔ ∃ i : Fin m, (M.facePerm ^ i.1) d_out = d) →
      ∃ C : CanonicalOrdering G, C.n = n ∧
        (C.contour (C.n - 1)).map C.equiv = upperContour M d_out m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hcard hn3 h2 M d_out htri m hm3 hper hc_inj hsame
    classical
    let _ := Fintype.ofFinite V
    by_cases hn4 : 4 ≤ n
    · -- Peel a chordless outer vertex w, recurse on G \ {w}, and append w at index n - 1
      obtain ⟨w, hw1, hw2, hw_nc⟩ := exists_chordless_outer_vertex n hcard hn4 h2 M d_out htri
      obtain ⟨h2', htri', m', pk, qk, hm'3, hper', hc_inj', hsame', hpq_lt, hq_lt, hsplice,
        hadj_w⟩ :=
        peel_chordless_outer h2 (hcard ▸ hn4) M d_out htri hm3 hper hc_inj hsame hw1 hw2 hw_nc
      have hcard' : Nat.card ({w}ᶜ : Set V) = n - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.erase w) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ← Nat.card_eq_fintype_card,
          hcard]
      obtain ⟨C', hC'n, hC'cont⟩ := ih (n - 1) (by omega) hcard' (by omega) h2'
        (M.deleteVertex h2 w) (dartLiftCompl w d_out hw1.symm hw2.symm) htri' m' hm'3 hper'
        hc_inj' hsame'
      -- Extend C'.equiv : Fin (n - 1) ≃ {w}ᶜ to e : Fin n ≃ V sending n - 1 ↦ w
      let e : Fin n ≃ V :=
        { toFun := fun i ↦ if h : i.1 < n - 1 then (C'.equiv ⟨i.1, by omega⟩).1 else w
          invFun := fun v ↦
            if hv : v = w then ⟨n - 1, by omega⟩
            else ⟨(C'.equiv.symm ⟨v, hv⟩).1, by have := (C'.equiv.symm ⟨v, hv⟩).2; omega⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            by_cases h : i < n - 1
            · simp only [h, ↓reduceDIte]
              have hne : (C'.equiv ⟨i, by omega⟩).1 ≠ w := (C'.equiv ⟨i, by omega⟩).2
              simp [hne]
            · have hi_eq : i = n - 1 := by omega
              simp [hi_eq]
          right_inv := fun v ↦ by
            by_cases hv : v = w
            · simp [hv]
            · have hlt : (C'.equiv.symm ⟨v, hv⟩).1 < n - 1 := by
                have := (C'.equiv.symm ⟨v, hv⟩).2; omega
              simp [hv, hlt] }
      let liftFin (x : Fin C'.n) : Fin n := ⟨x.1, by omega⟩
      have he_lift : ∀ x : Fin C'.n, e (liftFin x) = (C'.equiv x).1 := fun x ↦ by
        simp [e, liftFin, show x.1 < n - 1 by omega]
      have he_last : e ⟨n - 1, by omega⟩ = w := by simp [e]
      let p_ext (k : ℕ) : ℕ := if k = n - 1 then pk else C'.p k
      let q_ext (k : ℕ) : ℕ := if k = n - 1 then qk else C'.q k
      let cont_ext (k : ℕ) : List (Fin n) :=
        if k = n - 1 then
          ((C'.contour (C'.n - 1)).map liftFin).take (pk + 1) ++ [⟨n - 1, by omega⟩] ++
            ((C'.contour (C'.n - 1)).map liftFin).drop qk
        else (C'.contour k).map liftFin
      have hmap_cont' : ((C'.contour (C'.n - 1)).map liftFin).map e =
          (upperContour (M.deleteVertex h2 w) (dartLiftCompl w d_out hw1.symm hw2.symm) m').map
            Subtype.val := by
        rw [List.map_map, ← hC'cont, List.map_map]
        exact List.map_congr_left fun x _ ↦ he_lift x
      have hlen_cont' : (C'.contour (C'.n - 1)).length = m' := by
        have h := congrArg List.length hC'cont
        rw [List.length_map, upperContour_length _ _ (by omega)] at h
        exact h
      refine ⟨{
        n := n
        hn := by omega
        equiv := e
        adj_01 := by
          have := C'.adj_01
          simpa [e, show 0 < n - 1 by omega, show 1 < n - 1 by omega] using this
        adj_02 := by
          have := C'.adj_02
          simpa [e, show 0 < n - 1 by omega, show 2 < n - 1 by omega] using this
        adj_12 := by
          have := C'.adj_12
          simpa [e, show 1 < n - 1 by omega, show 2 < n - 1 by omega] using this
        p := p_ext
        q := q_ext
        contour := cont_ext
        contour_two := by
          dsimp only [cont_ext]
          simp only [show ¬ ((2 : ℕ) = n - 1) by omega, ↓reduceIte, C'.contour_two]
          simp [liftFin]
        contour_succ := fun k hk hkn ↦ by
          dsimp only [cont_ext, p_ext, q_ext]
          by_cases hk1 : k + 1 = n - 1
          · simp only [hk1, show ¬ (k = n - 1) by omega, ↓reduceIte]
            have hk_eq : k = C'.n - 1 := by omega
            simp only [hk_eq]
          · simp only [hk1, show ¬ (k = n - 1) by omega, ↓reduceIte]
            rw [C'.contour_succ k hk (by omega)]
            simp [List.map_append, List.map_take, List.map_drop, liftFin]
        pq_bounds := fun k hk hkn ↦ by
          dsimp only [p_ext, q_ext, cont_ext]
          by_cases hk1 : k + 1 = n - 1
          · simp only [hk1, show ¬ (k = n - 1) by omega, ↓reduceIte, List.length_map]
            rw [show k = C'.n - 1 by omega, hlen_cont']
            exact ⟨hpq_lt, hq_lt⟩
          · simp only [hk1, show ¬ (k = n - 1) by omega, ↓reduceIte, List.length_map]
            exact C'.pq_bounds k hk (by omega)
        adj_iff_mem_slice := fun k hk hkn j hjk ↦ by
          dsimp only [p_ext, q_ext, cont_ext]
          by_cases hklast : k = n - 1
          · subst hklast
            simp only [show ¬ (n - 1 - 1 = n - 1) by omega, ↓reduceIte]
            have hj' : j.1 < C'.n := by omega
            have hej : e j = (C'.equiv ⟨j.1, hj'⟩).1 := by simp [e, hjk]
            rw [he_last, hej, hadj_w (C'.equiv ⟨j.1, hj'⟩)]
            have hk_eq : n - 1 - 1 = C'.n - 1 := by omega
            rw [hk_eq]
            constructor
            · rintro ⟨r, hr1, hr2, hget⟩
              refine ⟨r, hr1, hr2, ?_⟩
              rw [← hC'cont, List.getElem?_map] at hget
              rw [List.getElem?_map]
              cases h0 : (C'.contour (C'.n - 1))[r]? with
              | none => simp [h0] at hget
              | some x =>
                simp only [h0, Option.map_some, Option.some.injEq] at hget ⊢
                have hx := C'.equiv.injective hget
                have hval : x.1 = j.1 := congrArg Fin.val hx
                exact Fin.ext hval
            · rintro ⟨r, hr1, hr2, hget⟩
              refine ⟨r, hr1, hr2, ?_⟩
              rw [List.getElem?_map] at hget
              rw [← hC'cont, List.getElem?_map]
              cases h0 : (C'.contour (C'.n - 1))[r]? with
              | none => simp [h0] at hget
              | some x =>
                simp only [h0, Option.map_some, Option.some.injEq] at hget ⊢
                congr 1; exact Fin.ext (show x.1 = j.1 from congrArg Fin.val hget)
          · simp only [hklast, show ¬ (k - 1 = n - 1) by omega, ↓reduceIte]
            have hkn' : k < C'.n := by omega
            have hjn' : j.1 < C'.n := by omega
            have hek : e ⟨k, hkn⟩ = (C'.equiv ⟨k, hkn'⟩).1 := by simp [e, show k < n - 1 by omega]
            have hej : e j = (C'.equiv ⟨j.1, hjn'⟩).1 := by simp [e, show j.1 < n - 1 by omega]
            rw [hek, hej]
            change (G.induce ({w}ᶜ : Set V)).Adj (C'.equiv ⟨k, hkn'⟩) (C'.equiv ⟨j.1, hjn'⟩) ↔ _
            rw [C'.adj_iff_mem_slice k hk hkn' ⟨j.1, hjn'⟩ hjk]
            constructor
            · rintro ⟨r, hr1, hr2, hget⟩
              refine ⟨r, hr1, hr2, ?_⟩
              rw [List.getElem?_map, hget]; rfl
            · rintro ⟨r, hr1, hr2, hget⟩
              refine ⟨r, hr1, hr2, ?_⟩
              rw [List.getElem?_map] at hget
              cases h0 : (C'.contour (k - 1))[r]? with
              | none => simp [h0] at hget
              | some x =>
                simp only [h0, Option.map_some, Option.some.injEq] at hget
                rw [show x = ⟨j.1, hjn'⟩ from Fin.ext (show x.1 = j.1 from congrArg Fin.val hget)]
      }, rfl, ?_⟩
      dsimp only [cont_ext]
      simp only [↓reduceIte, List.map_append, List.map_take, List.map_drop, List.map_singleton,
        he_last, hmap_cont']
      exact hsplice
    · -- Base case n = 3: V = {v0, v1, v2} forming a triangle
      have hn_eq3 : n = 3 := by omega
      have hm_eq3 : m = 3 := by
        have hle : m ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective _ hc_inj
        rw [← Nat.card_eq_fintype_card, hcard, hn_eq3] at hle; omega
      let v0 := d_out.fst
      let v1 := d_out.snd
      let v2 := ((M.facePerm ^ 2) d_out).fst
      have hv1 : ((M.facePerm ^ 1) d_out).fst = v1 := by simpa using M.facePerm_fst d_out
      have h01 : v0 ≠ v1 := d_out.adj.ne
      have h20 : v2 ≠ v0 := fun h ↦ by
        have := hc_inj (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa [v2, v0] using h)
        simp at this
      have h21 : v2 ≠ v1 := fun h ↦ by
        have h' : ((M.facePerm ^ 2) d_out).fst = ((M.facePerm ^ 1) d_out).fst := by
          rw [hv1]; exact h
        have := hc_inj (a₁ := ⟨2, by omega⟩) (a₂ := ⟨1, by omega⟩) h'
        simp at this
      have hall : ∀ x : V, x = v0 ∨ x = v1 ∨ x = v2 := by
        intro x; by_contra hnone; push Not at hnone
        have h4 : 4 ≤ Fintype.card V := by
          have hc4 : ({v0, v1, v2, x} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hnone.2.2]
            · simp [h21.symm, Ne.symm hnone.2.1]
            · simp [h01, h20.symm, Ne.symm hnone.1]
          exact hc4 ▸ (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ])
        rw [← Nat.card_eq_fintype_card, hcard, hn_eq3] at h4; omega
      let e : Fin 3 ≃ V :=
        { toFun := fun i ↦ if i.1 = 0 then v0 else if i.1 = 1 then v1 else v2
          invFun := fun x ↦ if x = v0 then ⟨0, by omega⟩ else if x = v1 then ⟨1, by omega⟩
            else ⟨2, by omega⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp [h01.symm, h20, h21]
          right_inv := fun x ↦ by
            rcases hall x with rfl | rfl | rfl <;> simp [h01.symm, h20, h21] }
      have hadj02 : G.Adj v0 v2 := by
        have h1 : ((M.facePerm ^ 2) d_out).snd = v0 := by
          rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', show (2 + 1 : ℕ) = m by omega, hper]
        exact (h1 ▸ ((M.facePerm ^ 2) d_out).adj).symm
      have hadj12 : G.Adj v1 v2 := by
        have h1 : ((M.facePerm ^ 1) d_out).snd = v2 := by
          rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ']
        exact hv1 ▸ h1 ▸ ((M.facePerm ^ 1) d_out).adj
      refine ⟨{
        n := 3
        hn := le_rfl
        equiv := e
        adj_01 := by simp [e, v0, v1, d_out.adj]
        adj_02 := by simpa [e] using hadj02
        adj_12 := by simpa [e] using hadj12
        p := fun _ ↦ 0
        q := fun _ ↦ 1
        contour := fun _ ↦ [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]
        contour_two := rfl
        contour_succ := fun k hk hkn ↦ by omega
        pq_bounds := fun k hk hkn ↦ by omega
        adj_iff_mem_slice := fun k hk hkn ↦ by omega
      }, hn_eq3.symm, ?_⟩
      have hfp1 : (M.rot d_out.symm).fst = d_out.snd := M.facePerm_fst d_out
      simp [hm_eq3, upperContour_eq_cons, List.range_succ, e, v0, v1, v2, hfp1]

end CanonicalOrderExistence
end Papers.arxiv_2410_12083
