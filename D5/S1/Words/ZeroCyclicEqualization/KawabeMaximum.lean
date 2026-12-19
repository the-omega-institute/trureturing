/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeMaximum
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The sharp worst-case common zero insertion cost for every positive length. -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeCommonExtremaUpper
import D5.S1.Words.ZeroCyclicEqualization.KawabeBalancedLowerInsertion

/-! # The sharp all-length bound for common zero insertion

The maximum is over equal-weight binary words at the same original length. The
cost minimizes the sum of one common insertion vector over all expanded rotations.
-/

set_option autoImplicit false

namespace Kawabe.CyclicGapOrder

private theorem product_le_quarter_square (a b : ℕ) :
    a * b ≤ (a + b) ^ 2 / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
  have h : (a : ℤ) * (b : ℤ) * 4 ≤ ((a : ℤ) + (b : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact_mod_cast h

private theorem zeroCyclicCost_le_quarter_square {n : ℕ} {u v : Fin n → Bool}
    (hn : 0 < n) (he : weight u = weight v) :
    zeroCyclicCost u v ≤ (((n - 2) ^ 2 / 4 : ℕ) : WithTop ℕ) := by
  classical
  let w := weight u
  have hu : weight u = w := rfl
  have hv : weight v = w := he.symm
  have hwn : w ≤ n := by
    simpa [w, weight] using Finset.card_le_univ (Finset.univ.filter fun t => u t = true)
  by_cases hw0 : w = 0
  · rw [zeroCyclicCost_of_weight_zero (hu.trans hw0) (hv.trans hw0)]
    exact zero_le
  by_cases hw1 : w = 1
  · rw [zeroCyclicCost_of_weight_one (hu.trans hw1) (hv.trans hw1)]
    exact zero_le
  by_cases hwfull : w = n
  · rw [zeroCyclicCost_of_weight_full (hu.trans hwfull) (hv.trans hwfull)]
    exact zero_le
  have : NeZero w := ⟨hw0⟩
  by_cases hp1 : n - w = 1
  · rw [zeroCyclicCost_of_coweight_one hu hv hp1]
    exact zero_le
  by_cases huv : u = v
  · rw [huv, zeroCyclicCost_self]
    exact zero_le
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  by_cases hextrema :
      (∃ a, HeightMinimum u v a ∧ u a = true ∧ v a = true) ∧
      (∃ z, (∀ t, height u v t ≤ height u v z) ∧ u z = true ∧ v z = true)
  · obtain ⟨⟨a, ha, hau, hav⟩, ⟨z, hz, hzu, hzv⟩⟩ := hextrema
    have hbound := zeroCyclicCost_le_of_common_extrema (by omega : 2 ≤ w)
      hu hv huv ha hz hau hav hzu hzv
    have hprod := product_le_quarter_square (n - w) (w - 2)
    rw [show n - w + (w - 2) = n - 2 by omega] at hprod
    exact hbound.trans (WithTop.coe_le_coe.mpr hprod)
  · have hno :
        (∀ t, HeightMinimum u v t → u t = true → v t = true → False) ∨
        (∀ t, (∀ a, height u v a ≤ height u v t) → u t = true → v t = true → False) := by
      rcases not_and_or.mp hextrema with hmin | hmax
      · exact Or.inl (fun a ha hau hav => hmin ⟨a, ha, hau, hav⟩)
      · exact Or.inr (fun z hz hzu hzv => hmax ⟨z, hz, hzu, hzv⟩)
    have hbound := zeroCyclicCost_le_no_common_at_extremum hu hv hno
    have hprod := product_le_quarter_square (n - w - 1) (w - 1)
    rw [show n - w - 1 + (w - 1) = n - 2 by omega] at hprod
    exact hbound.trans (WithTop.coe_le_coe.mpr hprod)

private abbrev EqualWeightPairs (n : ℕ) :=
  {p : (Fin n → Bool) × (Fin n → Bool) // weight p.1 = weight p.2}

/-- The maximum literal common-insertion cost over equal-weight words of length `n`. -/
noncomputable def worstCaseCost (n : ℕ) : WithTop ℕ := by
  classical
  exact Finset.univ.sup (fun p : EqualWeightPairs n => zeroCyclicCost p.val.1 p.val.2)

private theorem quarter_square_cast (n : ℕ) (hn : 0 < n) :
    ((((n : ℤ) - 2) ^ 2 / 4).toNat) = (n - 2) ^ 2 / 4 := by
  by_cases h : 2 ≤ n
  · change ((((n : ℤ) - ((2 : ℕ) : ℤ)) ^ 2 / ((4 : ℕ) : ℤ)).toNat) = _
    rw [← Int.natCast_sub h, ← Int.natCast_pow, Int.ofNat_ediv_ofNat, Int.toNat_natCast]
  · obtain rfl : n = 1 := by omega
    decide

private theorem exists_worst_pair {n : ℕ} (hn : 0 < n) :
    ∃ u v : Fin n → Bool, weight u = weight v ∧
      zeroCyclicCost u v = (((n - 2) ^ 2 / 4 : ℕ) : WithTop ℕ) := by
  by_cases hlarge : 4 ≤ n
  · obtain ⟨u, v, hu, hv, hc, _⟩ := LowerFamily.balanced_lower hlarge
    exact ⟨u, v, hu.trans hv.symm, hc⟩
  · have hzero : (n - 2) ^ 2 / 4 = 0 := by
      have hsmall : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hsmall with rfl | rfl | rfl <;> decide
    rw [hzero]
    exact ⟨fun _ => false, fun _ => false, rfl, zeroCyclicCost_self _⟩

/-- Kawabe's worst-case zero-cyclic equalization cost at every positive length.
Integer division by four is the floor, with subtraction and squaring in `ℤ`. -/
theorem worstCase_zeroCyclicCost {n : ℕ} (hn : 0 < n) :
    worstCaseCost n = (((((n : ℤ) - 2) ^ 2 / 4).toNat : ℕ) : WithTop ℕ) := by
  classical
  rw [quarter_square_cast n hn]
  unfold worstCaseCost
  apply le_antisymm
  · exact Finset.sup_le (fun p _ => zeroCyclicCost_le_quarter_square hn p.property)
  · obtain ⟨u, v, he, hc⟩ := exists_worst_pair hn
    let p : EqualWeightPairs n := ⟨(u, v), he⟩
    rw [← hc]
    exact Finset.le_sup (f := fun q : EqualWeightPairs n => zeroCyclicCost q.val.1 q.val.2)
      (Finset.mem_univ p)

end Kawabe.CyclicGapOrder
