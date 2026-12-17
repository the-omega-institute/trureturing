/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/TransportationFeasibility
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Transportation Feasibility for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.TransportationMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Hall matching gives a feasible integer flow for the scaled margins. -/

set_option autoImplicit false

open Finset MatrixEhrhartZeta MatrixTransportation

namespace ThawinrakSquarefree

variable {C R : Type*} [Fintype C] [Fintype R]

/-- Hall feasibility is sufficient for the scaled margins, with one unit sent
from each filler to the root and the remaining filler mass sent to its column. -/
theorem feasible_of_hall (q : C → R → Prop) (x : HallDemands q) :
    ∃ f : Flow (augmented q), Feasible (fun _ => scale R) (columns (C := C) x.1) f := by
  classical
  obtain ⟨m, hm, hq⟩ := (hallDemands_iff_match q x.1).mp x.2
  let target (c : C) : Option R :=
    if hc : ∃ a, m a = c then some hc.choose.1 else none
  have ht (c : C) (j : R) : target c = some j ↔ ∃ k : Fin (x.1 j), m ⟨j, k⟩ = c := by
    unfold target
    split
    · rename_i hc
      constructor
      · intro h
        have he := Option.some.inj h
        cases ha : hc.choose with
        | mk i k =>
          simp only [ha] at he
          subst i
          exact ⟨k, by simpa only [ha] using hc.choose_spec⟩
      · rintro ⟨k, hk⟩
        exact congrArg (fun a : DemandCopy x.1 => some a.1)
          (hm (hc.choose_spec.trans hk.symm))
    · rename_i hc
      exact ⟨by simp, fun ⟨k, hk⟩ => (hc ⟨⟨j, k⟩, hk⟩).elim⟩
  have hc (j : R) : (univ.filter (fun c : C => target c = some j)).card = x.1 j := by
    let m' (k : Fin (x.1 j)) := m ⟨j, k⟩
    have hset : univ.filter (fun c : C => target c = some j) = univ.image m' := by
      ext c
      simp [ht, m']
    rw [hset, card_image_of_injective, card_univ, Fintype.card_fin]
    intro a b hab
    simpa using hm hab
  let F : C ⊕ R → Option R → ℤ
    | .inl c, v => if target c = v then scale R else 0
    | .inr j, none => 1
    | .inr j, some k => if j = k then scale R - 1 else 0
  have hM : 1 ≤ scale R := by unfold scale; omega
  have hr (u : C ⊕ R) : ∑ v, F u v = scale R := by
    cases u with
    | inl c => simp [F, sum_ite_eq]
    | inr j => rw [Fintype.sum_option]; simp [F, sum_ite_eq]
  have hcol (j : R) : ∑ u, F u (some j) = columns (C := C) x.1 (some j) := by
    rw [Fintype.sum_sum_type]
    simp only [F, columns]
    rw [← sum_filter, sum_const, hc, nsmul_eq_mul, sum_ite_eq']
    simp only [mem_univ, ite_true]
    ring
  have hall : ∑ u, ∑ v, F u v = (Fintype.card (C ⊕ R) : ℤ) * scale R := by
    simp [hr]
  have hroot : ∑ u, F u none = columns (C := C) x.1 none := by
    rw [sum_comm, Fintype.sum_option] at hall
    simp only [hcol, columns, Fintype.card_sum, Nat.cast_add] at hall ⊢
    have hsum : (∑ j : R, (scale R * ((x.1 j : ℤ) + 1) - 1)) =
        scale R * ((∑ j, (x.1 j : ℤ)) + Fintype.card R) - Fintype.card R := by
      simp [sum_sub_distrib, mul_add, sum_add_distrib, ← mul_sum,
        mul_comm (Fintype.card R : ℤ)]
    rw [hsum] at hall
    linarith [hall]
  refine ⟨_, feasible_of_matrix F ?_ hr ?_ ?_⟩
  · rintro (c | j) (_ | k) <;> simp only [F] <;> (try split) <;> omega
  · rintro (_ | j)
    · exact hroot
    · exact hcol j
  · rintro (c | k) (_ | j) h
    · trivial
    · have htj : target c = some j := by by_contra htj; simp [F, htj] at h
      obtain ⟨k, hk⟩ := (ht c j).mp htj
      exact hk ▸ hq ⟨j, k⟩
    · trivial
    · change k = j
      by_contra hn
      simp [F, hn] at h

/-- Every original Hall demand has a unique lexicographically least feasible flow,
whose support is an admissible spanning tree. -/
theorem exists_minimum_admissible (q : C → R → Prop) [LinearOrder (Edge (augmented q))]
    (x : HallDemands q) :
    ∃ f : Flow (augmented q),
      IsMinimum (fun _ => scale R) (columns (C := C) x.1) f ∧
        ∃ hT : (support f).IsTree, PassesCycleTest hT := by
  obtain ⟨f, hf⟩ := exists_minimum (feasible_of_hall q x)
  exact ⟨f, hf, minimum_admissible q x.1 f hf⟩

end ThawinrakSquarefree
