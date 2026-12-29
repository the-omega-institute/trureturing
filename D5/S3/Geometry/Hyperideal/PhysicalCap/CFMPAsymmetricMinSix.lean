/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPAsymmetricMinSix
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPAsymmetricMinSix
   mirror-E: none(waiver:exact-asymmetric-angle-corner-bounds)
   anchors: []
   utility: none
   digest: Exact asymmetric minimum-six angle margins and comparison inequalities. -/
import D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPAsymmetricMinSix

theorem rawCos_le_of_sq (r a b o c d q : ℝ)
    (hq : 0 ≤ q) (hD : 0 < D1 r a d * D2 r b c)
    (h : N r a b o c d ^ 2 ≤ q^2*(D1 r a d * D2 r b c)) :
    rawCos r a b o c d ≤ q := by
  unfold rawCos
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hD)).2
  apply le_of_sq_le_sq _ (mul_nonneg hq (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hD.le]
  exact h

theorem low_cap (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 19/11) (hB : b ≤ 19/11)
    (hC : c ≤ 19/11) (hD : d ≤ 19/11) :
    rawCos 3 a b o c d ≤ 120/241 := by
  apply (upper_bound_iff_corners 3 (19/11) (19/11) (19/11) (19/11) (120/241)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_of_sq <;> norm_num [D1,D2,N]

theorem high_cap_zero (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 19/11) (hB : b ≤ 19/11)
    (hC : c ≤ 19/11) (hD : d ≤ 19/11) :
    rawCos (19/11) a b o c d ≤ 317/405 := by
  apply (upper_bound_iff_corners (19/11) (19/11) (19/11) (19/11) (19/11) (317/405)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_of_sq <;> norm_num [D1,D2,N]

theorem high_cap_one (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 3) (hB : b ≤ 19/11)
    (hC : c ≤ 19/11) (hD : d ≤ 19/11) :
    rawCos (19/11) a b o c d ≤ 841/1000 := by
  apply (upper_bound_iff_corners (19/11) 3 (19/11) (19/11) (19/11) (841/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_of_sq <;> norm_num [D1,D2,N]

theorem high_cap_two (a b o c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hA : a ≤ 3) (hB : b ≤ 19/11)
    (hC : c ≤ 3) (hD : d ≤ 19/11) :
    rawCos (19/11) a b o c d ≤ 161/169 := by
  apply (upper_bound_iff_corners (19/11) 3 (19/11) 3 (19/11) (161/169)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    _ a b o c d ha hA hb hB ho hc hC hd hD
  intro aa bb cc dd h1 h2 h3 h4
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    apply rawCos_le_of_sq <;> norm_num [D1,D2,N]

theorem low_cap_margin : (1/1000 : ℝ) < 6*(1/2-120/241) := by norm_num
theorem high_zero_margin : (1/1000 : ℝ) < 10*(1-(22/35)^2/2-317/405) := by norm_num
theorem high_one_margin : (1/1000 : ℝ) <
    11*(1-(44/77)^2/2+(44/77)^4/24-(44/77)^6/720-841/1000) := by norm_num
theorem high_two_margin : (1/1000 : ℝ) < 21*(1-(44/147)^2/2-161/169) := by norm_num

theorem uemura_corner_failure (C q δ : ℝ) (hC : 3/2 ≤ C)
    (hq : 1+C^2/7 ≤ q) (hδ : δ ≤ 9/8) :
    (C-1)*(2*δ+1) < 2*q^2 := by
  have h₁ : (C-1)*(2*δ+1) ≤ (13/4)*(C-1) := by
    nlinarith [mul_nonneg (show 0 ≤ C-1 by linarith) (show 0 ≤ 9/8-δ by linarith)]
  have h₂ : (13/4)*(C-1) < 2+4*C^2/7 := by
    nlinarith [sq_nonneg (C-91/32)]
  have h₃ : 2+4*C^2/7 ≤ 2*q^2 := by nlinarith [sq_nonneg (q-1)]
  exact h₁.trans_lt (h₂.trans_le h₃)

theorem uemura_twelve_q (C : ℝ) :
    1+C^2/7 ≤ 1+2*(7-4*Real.sqrt 3)*C^2 := by
  have hs : Real.sqrt 3 ≤ 97/56 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 97/56)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  nlinarith [mul_nonneg (show 0 ≤ 97/56-Real.sqrt 3 by linarith) (sq_nonneg C)]

theorem uemura_opposite_lower (C z : ℝ) (hC : 3/2 ≤ C)
    (hz : Real.sqrt 3/2 ≤ z) :
    (C+2-z)/(C+z) ≤ 9/8 := by
  have hs : 29/17 ≤ Real.sqrt 3 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  apply (div_le_iff₀ (by linarith : 0 < C+z)).2
  linarith
#print axioms uemura_corner_failure
#print axioms low_cap
#print axioms high_cap_zero
#print axioms high_cap_one
#print axioms high_cap_two
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPAsymmetricMinSix
