/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/TransportationMargins
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Transportation Margins for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Poset.EhrhartZeta.MatrixDuality

/-! The transportation margins in Thawinrak, arXiv:2612.13314v1, Lemma 2.7 (14).
Each coordinate has a distinct singleton filler and the right root is universal. -/

set_option autoImplicit false

open Finset MatrixEhrhartZeta MatrixTransportation

namespace ThawinrakSquarefree

variable {C R : Type*} [Fintype C] [Fintype R]

/-- Add one filler per column and a universal right root. -/
def augmented (q : C → R → Prop) : C ⊕ R → Option R → Prop
  | _, none => True
  | .inl c, some j => q c j
  | .inr k, some j => k = j

/-- The scale exceeds the number of original columns. -/
def scale (R : Type*) [Fintype R] : ℤ := Fintype.card R + 1

/-- The column margins determined by a lattice point. -/
def columns (x : R → ℕ) : Option R → ℤ
  | none => scale R * ((Fintype.card C : ℤ) - ∑ j, (x j : ℤ)) + Fintype.card R
  | some j => scale R * (x j + 1 : ℤ) - 1

/-- The scaled margins force all right Hall bounds on the original graph. -/
theorem hall_of_feasible (q : C → R → Prop) (x : R → ℕ) (f : Flow (augmented q))
    (hf : Feasible (fun _ => scale R) (columns (C := C) x) f) :
    ∀ S : Finset R, ∑ j ∈ S, x j ≤ (neighbors q S).card := by
  classical
  intro S
  let U : Finset (C ⊕ R) := (neighbors q S).disjSum S
  let V : Finset (Option R) := S.map Function.Embedding.some
  have hadj (e : Edge (augmented q)) (he : e.val.2 ∈ V) : e.val.1 ∈ U := by
    obtain ⟨j, hj, heq⟩ := mem_map.mp he
    have hrel := e.property
    change some j = e.val.2 at heq
    rw [← heq] at hrel
    cases h : e.val.1 with
    | inl c =>
      rw [h] at hrel
      exact inl_mem_disjSum.mpr ((mem_neighbors ..).mpr ⟨j, hj, hrel⟩)
    | inr k =>
      rw [h] at hrel
      exact inr_mem_disjSum.mpr ((show k = j from hrel).symm ▸ hj)
  have hcut : (∑ v ∈ V, col f v) ≤ ∑ u ∈ U, row f u := by
    apply sub_nonneg.mp
    rw [cut_balance]
    apply sum_nonneg
    intro e _
    by_cases he : e.val.2 ∈ V
    · simp [he, hadj e he]
    · by_cases hu : e.val.1 ∈ U <;> simp [hu, he, hf.1 e]
  have hu : (∑ u ∈ U, row f u) =
      scale R * ((neighbors q S).card + (S.card : ℤ)) := by
    simp [hf.2.1, U, mul_comm, add_mul]
  have hv : (∑ v ∈ V, col f v) =
      scale R * ((∑ j ∈ S, (x j : ℤ)) + S.card) - S.card := by
    simp [V, hf.2.2, columns, mul_add, sum_add_distrib, sum_sub_distrib, Finset.mul_sum, mul_comm (S.card : ℤ)]
  rw [hu, hv] at hcut
  have hs : (S.card : ℤ) < scale R := by
    have := card_le_univ S
    unfold scale
    omega
  by_contra! h
  have hnat : ((neighbors q S).card : ℤ) + 1 ≤ ∑ j ∈ S, (x j : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Nat.succ_le_of_lt h)
  have hmul := mul_le_mul_of_nonneg_left hnat (show 0 ≤ scale R by unfold scale; omega)
  rw [mul_add, mul_one] at hmul
  simp only [mul_add] at hcut
  omega

/-- The negative residues at the nonroot columns force connected support. -/
theorem connected_of_feasible (q : C → R → Prop) (x : R → ℕ)
    (f : Flow (augmented q)) (hf : Feasible (fun _ => scale R) (columns (C := C) x) f) :
    (support f).Connected := by
  classical
  let G := support f
  let root : (C ⊕ R) ⊕ Option R := .inr none
  let U := univ.filter fun u : C ⊕ R => ¬G.Reachable root (.inl u)
  let V := univ.filter fun j : R => ¬G.Reachable root (.inr (some j))
  let W : Finset (Option R) := V.map Function.Embedding.some
  have hU (u : C ⊕ R) : u ∈ U ↔ ¬G.Reachable root (.inl u) := by simp [U]
  have hW (v : Option R) : v ∈ W ↔ ¬G.Reachable root (.inr v) := by
    cases v <;> simp [W, V, root, SimpleGraph.Reachable.rfl]
  have hcut : (∑ u ∈ U, row f u) = ∑ v ∈ W, col f v := by
    apply sub_eq_zero.mp
    rw [cut_balance]
    apply sum_eq_zero
    intro e _
    rcases (hf.1 e).eq_or_lt with hz | hp
    · simp [← hz]
    have he := (support_adj_edge f e).mpr hp
    have hreach : G.Reachable root e.left ↔ G.Reachable root e.right :=
      ⟨fun h => h.trans he.reachable, fun h => h.trans he.symm.reachable⟩
    have hmem : e.val.1 ∈ U ↔ e.val.2 ∈ W :=
      (hU _).trans (hreach.not.trans (hW _).symm)
    by_cases h : e.val.1 ∈ U
    · simp [h, hmem.mp h]
    · simp [h, hmem.not.mp h]
  have hdvd : scale R ∣ (V.card : ℤ) := by
    have hdiv : scale R ∣ ∑ u ∈ U, row f u :=
      Finset.dvd_sum fun u _ => by rw [hf.2.1]
    rw [hcut] at hdiv
    have heq : (∑ v ∈ W, col f v) =
        scale R * (∑ j ∈ V, (x j + 1 : ℤ)) - V.card := by
      simp [W, hf.2.2, columns, sum_sub_distrib, Finset.mul_sum]
    rw [heq] at hdiv
    simpa using dvd_sub (dvd_mul_right (scale R) (∑ j ∈ V, (x j + 1 : ℤ))) hdiv
  have hVz : V.card = 0 := by
    by_contra hz
    have hpos : (0 : ℤ) < V.card := by omega
    have hle := Int.le_of_dvd hpos hdvd
    have hcard := card_le_univ V
    unfold scale at hle
    omega
  have hr (v : Option R) : G.Reachable root (.inr v) := by
    by_contra hv
    have hm := (hW v).mpr hv
    simp [W, card_eq_zero.mp hVz] at hm
  have hl (u : C ⊕ R) : G.Reachable root (.inl u) := by
    have hpos : 0 < row f u := by
      rw [hf.2.1]
      change 0 < (Fintype.card R : ℤ) + 1
      omega
    rw [row_eq_sum] at hpos
    obtain ⟨e, _, he⟩ : ∃ e ∈ (univ : Finset (Edge (augmented q))),
        0 < (if u = e.val.1 then f e else 0) := by
      by_contra! hn
      apply (not_le_of_gt hpos)
      apply sum_nonpos
      intro e he
      have hne := hn e he
      by_cases h : u = e.val.1 <;> simp only [h, ite_true, ite_false] at hne ⊢ <;> exact hne
    have hu : u = e.val.1 := by
      by_contra h
      simp [h] at he
    have hp : 0 < f e := by simpa [hu] using he
    rw [hu]
    exact (hr _).trans ((support_adj_edge f e).mpr hp).symm.reachable
  let : Nonempty ((C ⊕ R) ⊕ Option R) := ⟨root⟩
  have hall (v : (C ⊕ R) ⊕ Option R) : G.Reachable root v := by
    rcases v with u | v
    · exact hl u
    · exact hr v
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

/-- A lexicographic minimum for these margins is an admissible spanning tree. -/
theorem minimum_admissible (q : C → R → Prop) [LinearOrder (Edge (augmented q))]
    (x : R → ℕ) (f : Flow (augmented q))
    (hf : IsMinimum (fun _ => scale R) (columns (C := C) x) f) :
    ∃ hT : (support f).IsTree, PassesCycleTest hT := by
  have hT : (support f).IsTree := ⟨connected_of_feasible q x f hf.1, minimum_acyclic hf⟩
  refine ⟨hT, ?_⟩
  exact (minimum_iff_cycleTest hT hf.1 rfl).mp hf

end ThawinrakSquarefree
