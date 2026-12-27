/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeGramCoercivity
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeGramCoercivity
   mirror-E: none(waiver:universal-real-quadratic-inequality)
   anchors: []
   utility: none
   digest: Exact sum-zero quadratic coercivity in the original six-edge cosine cube. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPClosedCubeGramCoercivity

private theorem pair_pp (a b t k : ℝ) (ht : t ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*t*a*b ≤ 2*k*a*b := by
  have h := mul_le_mul_of_nonneg_right ht (mul_nonneg ha hb)
  nlinarith only [h]

private theorem pair_nn (a b t k : ℝ) (ht : t ≤ k) (ha : a ≤ 0) (hb : b ≤ 0) :
    2*t*a*b ≤ 2*k*a*b := by
  have h := mul_le_mul_of_nonneg_right ht (mul_nonneg_of_nonpos_of_nonpos ha hb)
  nlinarith only [h]

private theorem pair_pn (a b t : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : b ≤ 0) :
    2*t*a*b ≤ 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos ht (mul_nonpos_of_nonneg_of_nonpos ha hb)
  nlinarith only [h]

private theorem pair_np (a b t : ℝ) (ht : 0 ≤ t) (ha : a ≤ 0) (hb : 0 ≤ b) :
    2*t*a*b ≤ 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos ht (mul_nonpos_of_nonpos_of_nonneg ha hb)
  nlinarith only [h]

/-- On the sum-zero hyperplane, arbitrary nonnegative pair offsets bounded by
k have the closed-cube coercivity 2-k. Edge order p,q,r,s,t,u is
(12,13,14,23,24,34). No tetrahedral or spectral hypothesis is assumed. -/
theorem sum_zero_gram_coercivity
    (a b c d k p q r s t u : ℝ) (hzero : a+b+c+d=0) (hk : 0 ≤ k)
    (hp0 : 0 ≤ p) (hpk : p ≤ k) (hq0 : 0 ≤ q) (hqk : q ≤ k)
    (hr0 : 0 ≤ r) (hrk : r ≤ k) (hs0 : 0 ≤ s) (hsk : s ≤ k)
    (ht0 : 0 ≤ t) (htk : t ≤ k) (hu0 : 0 ≤ u) (huk : u ≤ k) :
    (2-k)*(a^2+b^2+c^2+d^2) ≤
      2*(a^2+b^2+c^2+d^2)-2*(p*a*b+q*a*c+r*a*d+s*b*c+t*b*d+u*c*d) := by
  rcases le_total 0 a with ha|ha <;>
    rcases le_total 0 b with hb|hb <;>
    rcases le_total 0 c with hc|hc <;>
    rcases le_total 0 d with hd|hd
  · have ha0 : a = 0 := by linarith only [ha,hb,hc,hd,hzero]
    have hb0 : b = 0 := by linarith only [ha,hb,hc,hd,hzero]
    have hc0 : c = 0 := by linarith only [ha,hb,hc,hd,hzero]
    have hd0 : d = 0 := by linarith only [ha,hb,hc,hd,hzero]
    norm_num [ha0,hb0,hc0,hd0]
  · have hp1 := pair_pp a b p k hpk ha hb
    have hp2 := pair_pp a c q k hqk ha hc
    have hp3 := pair_pn a d r hr0 ha hd
    have hp4 := pair_pp b c s k hsk hb hc
    have hp5 := pair_pn b d t ht0 hb hd
    have hp6 := pair_pn c d u hu0 hc hd
    have heq : d = -(a + b + c) := by linarith only [hzero]
    have hsqeq : k * d ^ 2 = k * (a + b + c) ^ 2 := by rw [heq]; ring
    have hs0 := mul_nonneg hk (sq_nonneg a)
    have hs1 := mul_nonneg hk (sq_nonneg b)
    have hs2 := mul_nonneg hk (sq_nonneg c)
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsqeq,hs0,hs1,hs2]
  · have hp1 := pair_pp a b p k hpk ha hb
    have hp2 := pair_pn a c q hq0 ha hc
    have hp3 := pair_pp a d r k hrk ha hd
    have hp4 := pair_pn b c s hs0 hb hc
    have hp5 := pair_pp b d t k htk hb hd
    have hp6 := pair_np c d u hu0 hc hd
    have heq : c = -(a + b + d) := by linarith only [hzero]
    have hsqeq : k * c ^ 2 = k * (a + b + d) ^ 2 := by rw [heq]; ring
    have hs0 := mul_nonneg hk (sq_nonneg a)
    have hs1 := mul_nonneg hk (sq_nonneg b)
    have hs2 := mul_nonneg hk (sq_nonneg d)
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsqeq,hs0,hs1,hs2]
  · have hp1 := pair_pp a b p k hpk ha hb
    have hp2 := pair_pn a c q hq0 ha hc
    have hp3 := pair_pn a d r hr0 ha hd
    have hp4 := pair_pn b c s hs0 hb hc
    have hp5 := pair_pn b d t ht0 hb hd
    have hp6 := pair_nn c d u k huk hc hd
    have hsp := mul_nonneg hk (sq_nonneg (a - b))
    have hsn := mul_nonneg hk (sq_nonneg (c - d))
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsp,hsn]
  · have hp1 := pair_pn a b p hp0 ha hb
    have hp2 := pair_pp a c q k hqk ha hc
    have hp3 := pair_pp a d r k hrk ha hd
    have hp4 := pair_np b c s hs0 hb hc
    have hp5 := pair_np b d t ht0 hb hd
    have hp6 := pair_pp c d u k huk hc hd
    have heq : b = -(a + c + d) := by linarith only [hzero]
    have hsqeq : k * b ^ 2 = k * (a + c + d) ^ 2 := by rw [heq]; ring
    have hs0 := mul_nonneg hk (sq_nonneg a)
    have hs1 := mul_nonneg hk (sq_nonneg c)
    have hs2 := mul_nonneg hk (sq_nonneg d)
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsqeq,hs0,hs1,hs2]
  · have hp1 := pair_pn a b p hp0 ha hb
    have hp2 := pair_pp a c q k hqk ha hc
    have hp3 := pair_pn a d r hr0 ha hd
    have hp4 := pair_np b c s hs0 hb hc
    have hp5 := pair_nn b d t k htk hb hd
    have hp6 := pair_pn c d u hu0 hc hd
    have hsp := mul_nonneg hk (sq_nonneg (a - c))
    have hsn := mul_nonneg hk (sq_nonneg (b - d))
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsp,hsn]
  · have hp1 := pair_pn a b p hp0 ha hb
    have hp2 := pair_pn a c q hq0 ha hc
    have hp3 := pair_pp a d r k hrk ha hd
    have hp4 := pair_nn b c s k hsk hb hc
    have hp5 := pair_np b d t ht0 hb hd
    have hp6 := pair_np c d u hu0 hc hd
    have hsp := mul_nonneg hk (sq_nonneg (a - d))
    have hsn := mul_nonneg hk (sq_nonneg (b - c))
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsp,hsn]
  · have hp1 := pair_pn a b p hp0 ha hb
    have hp2 := pair_pn a c q hq0 ha hc
    have hp3 := pair_pn a d r hr0 ha hd
    have hp4 := pair_nn b c s k hsk hb hc
    have hp5 := pair_nn b d t k htk hb hd
    have hp6 := pair_nn c d u k huk hc hd
    have heq : a = -(b + c + d) := by linarith only [hzero]
    have hsqeq : k * a ^ 2 = k * (b + c + d) ^ 2 := by rw [heq]; ring
    have hs0 := mul_nonneg hk (sq_nonneg b)
    have hs1 := mul_nonneg hk (sq_nonneg c)
    have hs2 := mul_nonneg hk (sq_nonneg d)
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsqeq,hs0,hs1,hs2]
  · have hp1 := pair_np a b p hp0 ha hb
    have hp2 := pair_np a c q hq0 ha hc
    have hp3 := pair_np a d r hr0 ha hd
    have hp4 := pair_pp b c s k hsk hb hc
    have hp5 := pair_pp b d t k htk hb hd
    have hp6 := pair_pp c d u k huk hc hd
    have heq : a = -(b + c + d) := by linarith only [hzero]
    have hsqeq : k * a ^ 2 = k * (b + c + d) ^ 2 := by rw [heq]; ring
    have hs0 := mul_nonneg hk (sq_nonneg b)
    have hs1 := mul_nonneg hk (sq_nonneg c)
    have hs2 := mul_nonneg hk (sq_nonneg d)
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsqeq,hs0,hs1,hs2]
  · have hp1 := pair_np a b p hp0 ha hb
    have hp2 := pair_np a c q hq0 ha hc
    have hp3 := pair_nn a d r k hrk ha hd
    have hp4 := pair_pp b c s k hsk hb hc
    have hp5 := pair_pn b d t ht0 hb hd
    have hp6 := pair_pn c d u hu0 hc hd
    have hsp := mul_nonneg hk (sq_nonneg (b - c))
    have hsn := mul_nonneg hk (sq_nonneg (a - d))
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsp,hsn]
  · have hp1 := pair_np a b p hp0 ha hb
    have hp2 := pair_nn a c q k hqk ha hc
    have hp3 := pair_np a d r hr0 ha hd
    have hp4 := pair_pn b c s hs0 hb hc
    have hp5 := pair_pp b d t k htk hb hd
    have hp6 := pair_np c d u hu0 hc hd
    have hsp := mul_nonneg hk (sq_nonneg (b - d))
    have hsn := mul_nonneg hk (sq_nonneg (a - c))
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsp,hsn]
  · have hp1 := pair_np a b p hp0 ha hb
    have hp2 := pair_nn a c q k hqk ha hc
    have hp3 := pair_nn a d r k hrk ha hd
    have hp4 := pair_pn b c s hs0 hb hc
    have hp5 := pair_pn b d t ht0 hb hd
    have hp6 := pair_nn c d u k huk hc hd
    have heq : b = -(a + c + d) := by linarith only [hzero]
    have hsqeq : k * b ^ 2 = k * (a + c + d) ^ 2 := by rw [heq]; ring
    have hs0 := mul_nonneg hk (sq_nonneg a)
    have hs1 := mul_nonneg hk (sq_nonneg c)
    have hs2 := mul_nonneg hk (sq_nonneg d)
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsqeq,hs0,hs1,hs2]
  · have hp1 := pair_nn a b p k hpk ha hb
    have hp2 := pair_np a c q hq0 ha hc
    have hp3 := pair_np a d r hr0 ha hd
    have hp4 := pair_np b c s hs0 hb hc
    have hp5 := pair_np b d t ht0 hb hd
    have hp6 := pair_pp c d u k huk hc hd
    have hsp := mul_nonneg hk (sq_nonneg (c - d))
    have hsn := mul_nonneg hk (sq_nonneg (a - b))
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsp,hsn]
  · have hp1 := pair_nn a b p k hpk ha hb
    have hp2 := pair_np a c q hq0 ha hc
    have hp3 := pair_nn a d r k hrk ha hd
    have hp4 := pair_np b c s hs0 hb hc
    have hp5 := pair_nn b d t k htk hb hd
    have hp6 := pair_pn c d u hu0 hc hd
    have heq : c = -(a + b + d) := by linarith only [hzero]
    have hsqeq : k * c ^ 2 = k * (a + b + d) ^ 2 := by rw [heq]; ring
    have hs0 := mul_nonneg hk (sq_nonneg a)
    have hs1 := mul_nonneg hk (sq_nonneg b)
    have hs2 := mul_nonneg hk (sq_nonneg d)
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsqeq,hs0,hs1,hs2]
  · have hp1 := pair_nn a b p k hpk ha hb
    have hp2 := pair_nn a c q k hqk ha hc
    have hp3 := pair_np a d r hr0 ha hd
    have hp4 := pair_nn b c s k hsk hb hc
    have hp5 := pair_np b d t ht0 hb hd
    have hp6 := pair_np c d u hu0 hc hd
    have heq : d = -(a + b + c) := by linarith only [hzero]
    have hsqeq : k * d ^ 2 = k * (a + b + c) ^ 2 := by rw [heq]; ring
    have hs0 := mul_nonneg hk (sq_nonneg a)
    have hs1 := mul_nonneg hk (sq_nonneg b)
    have hs2 := mul_nonneg hk (sq_nonneg c)
    nlinarith only [hp1,hp2,hp3,hp4,hp5,hp6,hsqeq,hs0,hs1,hs2]
  · have ha0 : a = 0 := by linarith only [ha,hb,hc,hd,hzero]
    have hb0 : b = 0 := by linarith only [ha,hb,hc,hd,hzero]
    have hc0 : c = 0 := by linarith only [ha,hb,hc,hd,hzero]
    have hd0 : d = 0 := by linarith only [ha,hb,hc,hd,hzero]
    norm_num [ha0,hb0,hc0,hd0]

/-- Original Gram quadratic form on the sum-zero hyperplane in the literal
edge order (12,13,14,23,24,34). The cap B is shared, with no other premise. -/
theorem closed_cube_gram_quadratic
    (a b c d B x12 x13 x14 x23 x24 x34 : ℝ)
    (hzero : a+b+c+d=0) (hB : 1 ≤ B)
    (h12 : 1 ≤ x12 ∧ x12 ≤ B) (h13 : 1 ≤ x13 ∧ x13 ≤ B)
    (h14 : 1 ≤ x14 ∧ x14 ≤ B) (h23 : 1 ≤ x23 ∧ x23 ≤ B)
    (h24 : 1 ≤ x24 ∧ x24 ≤ B) (h34 : 1 ≤ x34 ∧ x34 ≤ B) :
    (3-B)*(a^2+b^2+c^2+d^2) ≤
      (a^2+b^2+c^2+d^2)-2*(x12*a*b+x13*a*c+x14*a*d+x23*b*c+x24*b*d+x34*c*d) := by
  have h := sum_zero_gram_coercivity a b c d (B-1)
      (x12-1) (x13-1) (x14-1) (x23-1) (x24-1) (x34-1)
      hzero (sub_nonneg.mpr hB)
      (sub_nonneg.mpr h12.1) (sub_le_sub_right h12.2 1)
      (sub_nonneg.mpr h13.1) (sub_le_sub_right h13.2 1)
      (sub_nonneg.mpr h14.1) (sub_le_sub_right h14.2 1)
      (sub_nonneg.mpr h23.1) (sub_le_sub_right h23.2 1)
      (sub_nonneg.mpr h24.1) (sub_le_sub_right h24.2 1)
      (sub_nonneg.mpr h34.1) (sub_le_sub_right h34.2 1)
  have hsq : (a+b+c+d)^2 = 0 := by rw [hzero]; norm_num
  nlinarith only [h,hsq]

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPClosedCubeGramCoercivity
