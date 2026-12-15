/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenSetSurplus
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TenSetSurplus
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Three units of intersection surplus force a total cost of seven. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.PairSurplus

/-! The local contradiction in the involution argument of Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem ten_set_surplus (hv : Fintype.card V = 112)
    (C : Finset I) (W : I → Finset V) (hk : ∀ i ∈ C, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1)
    (T : Finset V) (ht : T.card = 10) (z : V) (hz : z ∉ T)
    (miss : ∀ x ∈ T, ¬ (packedGraph C W).Adj x z)
    (a : V → ℕ) (rep : ∀ x ∈ T, (C.filter fun i => x ∈ W i).card + a x = 10)
    (hs : 3 ≤ ∑ i ∈ C, ((W i ∩ T).card - 1)) :
    7 ≤ (∑ i ∈ C, ((W i ∩ T).card - 1)) + ∑ x ∈ T, a x := by
  classical
  by_contra! small
  have pair (x y : V) (xt : x ∈ T) (yt : y ∈ T) (adj : (packedGraph C W).Adj x y) :
      0 < a x ∧ 0 < a y ∧ 3 ≤ a x + a y := by
    have cost := covered_pair_surplus hv C W hk hl T x y z xt yt hz adj
      (miss x xt) (miss y yt) (a x) (a y) (rep x xt) (rep y yt)
    have e := sum_erase_add _ a (mem_erase.mpr ⟨adj.ne.symm, yt⟩ : y ∈ T.erase x)
    have f := sum_erase_add T a xt
    have prod : 2 ≤ a x * a y := by omega
    have ax : 0 < a x := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at prod; omega)
    have ay : 0 < a y := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at prod; omega)
    refine ⟨ax, ay, ?_⟩
    by_contra! low
    rw [show a x = 1 by omega, show a y = 1 by omega] at prod
    omega
  obtain ⟨i, hi, big⟩ : ∃ i ∈ C, 1 < (W i ∩ T).card := by
    by_contra! h
    have zero := sum_eq_zero (s := C) (f := fun j => (W j ∩ T).card - 1)
      (fun j hj => Nat.sub_eq_zero_of_le (h j hj))
    omega
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp big
  obtain ⟨xi, xt⟩ := mem_inter.mp hx
  obtain ⟨yi, yt⟩ := mem_inter.mp hy
  have xy := pair x y xt yt ((packedGraph_adj_iff C W x y).mpr
    ⟨i, hi, xi, mem_erase.mpr ⟨ne.symm, yi⟩⟩)
  have support (w : V) (wt : w ∈ T) (pos : 0 < a w) : w ∈ ({x, y} : Finset V) := by
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    have e := sum_erase_add T a xt
    have f := sum_erase_add (T.erase x) a (mem_erase.mpr ⟨ne.symm, yt⟩)
    have g := single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨h.2, mem_erase.mpr ⟨h.1, wt⟩⟩ : w ∈ (T.erase x).erase y)
    omega
  have sub (j : I) (hj : j ∈ C) (large : 1 < (W j ∩ T).card) :
      W j ∩ T ⊆ ({x, y} : Finset V) := by
    intro w hw
    obtain ⟨v, hv', vw⟩ := exists_mem_ne large w
    obtain ⟨wj, wt⟩ := mem_inter.mp hw
    obtain ⟨vj, vt⟩ := mem_inter.mp hv'
    exact support w wt (pair w v wt vt ((packedGraph_adj_iff C W w v).mpr
      ⟨j, hj, wj, mem_erase.mpr ⟨vw, vj⟩⟩)).1
  have size := card_le_card (sub i hi big)
  simp [ne] at size
  have other (j : I) (hj : j ∈ C) (ji : j ≠ i) : (W j ∩ T).card - 1 = 0 := by
    apply Nat.sub_eq_zero_of_le
    by_contra! large
    have incl : W j ∩ T ⊆ W j ∩ W i := by
      intro w hw
      refine mem_inter.mpr ⟨(mem_inter.mp hw).1, ?_⟩
      have h := sub j hj large hw
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact xi
      · exact yi
    exact (not_lt_of_ge ((card_le_card incl).trans (hl hj hi ji))) large
  rw [sum_eq_single_of_mem i hi other] at hs
  omega

end CPECCBridge
