/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPAdjacentLowCaps
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPAdjacentLowCaps
   mirror-E: none(waiver:exact-adjacent-low-angle-corner-and-deficit-bounds)
   anchors: []
   utility: none
   digest: Exact adjacent-low selected-edge cosine thresholds and shared-slot deficit bounds. -/
import D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPAdjacentLowCaps
theorem rawCos_le_sqrt (r a b o c d q : ℝ)
    (hq : 0 ≤ q) (hD : 0 < D1 r a d * D2 r b c)
    (h : N r a b o c d ^ 2 ≤ q*(D1 r a d * D2 r b c)) :
    rawCos r a b o c d ≤ Real.sqrt q := by
  unfold rawCos
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hD)).2
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hD.le]
  exact h

theorem low_zero (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 4/3) (hB : b ≤ 4/3)
    (hC : c ≤ 4/3) (hD : d ≤ 4/3) :
    rawCos (3) a b o c d ≤ Real.sqrt (49/625) := by
  apply (upper_bound_iff_corners (3) (4/3) (4/3) (4/3) (4/3) (Real.sqrt (49/625))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem low_one (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 3) (hB : b ≤ 4/3)
    (hC : c ≤ 4/3) (hD : d ≤ 4/3) :
    rawCos (3) a b o c d ≤ Real.sqrt (2312/9625) := by
  apply (upper_bound_iff_corners (3) (3) (4/3) (4/3) (4/3) (Real.sqrt (2312/9625))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_zero (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 4/3) (hB : b ≤ 4/3)
    (hC : c ≤ 4/3) (hD : d ≤ 4/3) :
    rawCos (4/3) a b o c d ≤ Real.sqrt (841/1225) := by
  apply (upper_bound_iff_corners (4/3) (4/3) (4/3) (4/3) (4/3) (Real.sqrt (841/1225))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_one (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 3) (hB : b ≤ 4/3)
    (hC : c ≤ 4/3) (hD : d ≤ 4/3) :
    rawCos (4/3) a b o c d ≤ Real.sqrt (2401/3000) := by
  apply (upper_bound_iff_corners (4/3) (3) (4/3) (4/3) (4/3) (Real.sqrt (2401/3000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_two_selected (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 3) (hB : b ≤ 3)
    (hC : c ≤ 4/3) (hD : d ≤ 4/3) :
    rawCos (4/3) a b o c d ≤ Real.sqrt (8649/10000) := by
  apply (upper_bound_iff_corners (4/3) (3) (3) (4/3) (4/3) (Real.sqrt (8649/10000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_two_opposite (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 3) (hB : b ≤ 4/3)
    (hC : c ≤ 3) (hD : d ≤ 4/3) :
    rawCos (4/3) a b o c d ≤ Real.sqrt (27889/28561) := by
  apply (upper_bound_iff_corners (4/3) (3) (4/3) (3) (4/3) (Real.sqrt (27889/28561))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_two_outside (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 3) (hB : b ≤ 4/3)
    (hC : c ≤ 4/3) (hD : d ≤ 3) :
    rawCos (4/3) a b o c d ≤ Real.sqrt (1587/1925) := by
  apply (upper_bound_iff_corners (4/3) (3) (4/3) (4/3) (3) (Real.sqrt (1587/1925))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem low_zero_wrong (a b c d : ℝ)
    (ha : a=1 ∨ a=4/3) (hb : b=1 ∨ b=4/3) (hc : c=1 ∨ c=4/3) (hd : d=1 ∨ d=4/3)
    (h : ¬ (a=4/3 ∧ b=4/3 ∧ c=4/3 ∧ d=4/3)) :
    rawCos (3) a b 1 c d ≤ Real.sqrt (8/169) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num at h
  all_goals apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem low_zero_attains_sq :
    N (3) (4/3) (4/3) 1 (4/3) (4/3) ^ 2 =
      (49/625) * (D1 (3) (4/3) (4/3) * D2 (3) (4/3) (4/3)) := by
  norm_num [D1,D2,N]

theorem low_one_wrong (a b c d : ℝ)
    (ha : a=1 ∨ a=3) (hb : b=1 ∨ b=4/3) (hc : c=1 ∨ c=4/3) (hd : d=1 ∨ d=4/3)
    (h : ¬ (a=3 ∧ b=4/3 ∧ c=4/3 ∧ d=4/3)) :
    rawCos (3) a b 1 c d ≤ Real.sqrt (2/9) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num at h
  all_goals apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem low_one_attains_sq :
    N (3) (3) (4/3) 1 (4/3) (4/3) ^ 2 =
      (2312/9625) * (D1 (3) (3) (4/3) * D2 (3) (4/3) (4/3)) := by
  norm_num [D1,D2,N]

theorem high_zero_wrong (a b c d : ℝ)
    (ha : a=1 ∨ a=4/3) (hb : b=1 ∨ b=4/3) (hc : c=1 ∨ c=4/3) (hd : d=1 ∨ d=4/3)
    (h : ¬ (a=4/3 ∧ b=4/3 ∧ c=4/3 ∧ d=4/3)) :
    rawCos (4/3) a b 1 c d ≤ Real.sqrt (125/192) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num at h
  all_goals apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_zero_attains_sq :
    N (4/3) (4/3) (4/3) 1 (4/3) (4/3) ^ 2 =
      (841/1225) * (D1 (4/3) (4/3) (4/3) * D2 (4/3) (4/3) (4/3)) := by
  norm_num [D1,D2,N]

theorem high_one_wrong (a b c d : ℝ)
    (ha : a=1 ∨ a=3) (hb : b=1 ∨ b=4/3) (hc : c=1 ∨ c=4/3) (hd : d=1 ∨ d=4/3)
    (h : ¬ (a=3 ∧ b=4/3 ∧ c=4/3 ∧ d=4/3)) :
    rawCos (4/3) a b 1 c d ≤ Real.sqrt (135/169) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num at h
  all_goals apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_one_attains_sq :
    N (4/3) (3) (4/3) 1 (4/3) (4/3) ^ 2 =
      (2401/3000) * (D1 (4/3) (3) (4/3) * D2 (4/3) (4/3) (4/3)) := by
  norm_num [D1,D2,N]

theorem high_two_selected_wrong (a b c d : ℝ)
    (ha : a=1 ∨ a=3) (hb : b=1 ∨ b=3) (hc : c=1 ∨ c=4/3) (hd : d=1 ∨ d=4/3)
    (h : ¬ (a=3 ∧ b=3 ∧ c=4/3 ∧ d=4/3)) :
    rawCos (4/3) a b 1 c d ≤ Real.sqrt (289/338) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num at h
  all_goals apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_two_selected_attains_sq :
    N (4/3) (3) (3) 1 (4/3) (4/3) ^ 2 =
      (8649/10000) * (D1 (4/3) (3) (4/3) * D2 (4/3) (3) (4/3)) := by
  norm_num [D1,D2,N]

theorem high_two_opposite_wrong (a b c d : ℝ)
    (ha : a=1 ∨ a=3) (hb : b=1 ∨ b=4/3) (hc : c=1 ∨ c=3) (hd : d=1 ∨ d=4/3)
    (h : ¬ (a=3 ∧ b=1 ∧ c=3 ∧ d=1)) :
    rawCos (4/3) a b 1 c d ≤ Real.sqrt (162/169) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num at h
  all_goals apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_two_opposite_attains_sq :
    N (4/3) (3) (1) 1 (3) (1) ^ 2 =
      (27889/28561) * (D1 (4/3) (3) (1) * D2 (4/3) (1) (3)) := by
  norm_num [D1,D2,N]

theorem high_two_outside_wrong (a b c d : ℝ)
    (ha : a=1 ∨ a=3) (hb : b=1 ∨ b=4/3) (hc : c=1 ∨ c=4/3) (hd : d=1 ∨ d=3)
    (h : ¬ (a=3 ∧ b=4/3 ∧ c=4/3 ∧ d=3)) :
    rawCos (4/3) a b 1 c d ≤ Real.sqrt (135/169) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num at h
  all_goals apply rawCos_le_sqrt <;> norm_num [D1,D2,N]

theorem high_two_outside_attains_sq :
    N (4/3) (3) (4/3) 1 (4/3) (3) ^ 2 =
      (1587/1925) * (D1 (4/3) (3) (3) * D2 (4/3) (4/3) (4/3)) := by
  norm_num [D1,D2,N]

theorem conflict_within (t z : ℝ) (h1 : t ≤ z) (h2 : 1-t ≤ z) : 1/2 ≤ z := by linarith

theorem conflict_across (t z w : ℝ) (h1 : t ≤ z) (h2 : 1-t ≤ w) : 1 ≤ z+w := by linarith

theorem two_disjoint_conflicts (t u z1 z2 z3 z4 : ℝ)
    (h1 : t ≤ z1) (h2 : 1-t ≤ z2) (h3 : u ≤ z3) (h4 : 1-u ≤ z4) :
    2 ≤ z1+z2+z3+z4 := by linarith

theorem interpolation_deficit (M Dw Dg D N t : ℝ)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (_ht1 : t ≤ 1)
    (hDw : 4 ≤ Dw) (hD0 : 0 < D) (hD : D ≤ 80)
    (hconc : t*Dw+(1-t)*Dg ≤ D)
    (hN : N ≤ t*(M-1/2000)*Dw+(1-t)*M*Dg) :
    N/D ≤ M-t/40000 := by
  apply (div_le_iff₀ hD0).2
  have hm := mul_le_mul_of_nonneg_left hconc hM
  have hleft : 0 ≤ t*(Dw-4) := mul_nonneg ht (by linarith)
  have hright : 0 ≤ t*(80-D) := mul_nonneg ht (by linarith)
  nlinarith

theorem gap_all_patterns :
    (1/1000 : ℝ) < 49/625-8/169 ∧
    (1/1000 : ℝ) < 2312/9625-2/9 ∧
    (1/1000 : ℝ) < 841/1225-125/192 ∧
    (1/1000 : ℝ) < 2401/3000-135/169 ∧
    (1/1000 : ℝ) < 8649/10000-289/338 ∧
    (1/1000 : ℝ) < 27889/28561-162/169 ∧
    (1/1000 : ℝ) < 1587/1925-135/169 := by norm_num

theorem all_reference_margins :
    (1/300 : ℝ) < 3*(1/4-2312/9625) ∧
    (1/300 : ℝ) < (11/2)*((1-(44/(7*11))^2/2)^2-841/1225) ∧
    (1/300 : ℝ) < (14/2)*((1-(44/(7*14))^2/2)^2-2401/3000) ∧
    (1/300 : ℝ) < (17/2)*((1-(44/(7*17))^2/2)^2-8649/10000) ∧
    (1/300 : ℝ) < (41/2)*((1-(44/(7*41))^2/2)^2-27889/28561) ∧
    (1/300 : ℝ) < (15/2)*((1-(44/(7*15))^2/2)^2-1587/1925) := by norm_num

#print axioms low_one
#print axioms high_two_opposite
#print axioms interpolation_deficit
#print axioms all_reference_margins
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPAdjacentLowCaps
