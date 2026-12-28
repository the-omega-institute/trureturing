/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSpectralProducts
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSpectralProducts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp six-eigenvalue product bounds for determinant degeneration with one hard and five soft factors. -/
import Mathlib.Tactic
set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSpectralProducts
/-- Exact six-mode product inequalities: one upper bound has inverse
Gram square-root scale, the other five have square-root scale. A
determinant lower bound enforces the complementary orders, with explicit
constants from the actual hyperideal determinant theorem. -/
theorem spectral_product_lower (B z x0 x1 x2 x3 x4 x5 : ℝ)
    (hB : 1≤B) (hz : 0<z)
    (h0 : 0<x0) (_h1 : 0<x1) (h2 : 0<x2) (h3 : 0<x3) (h4 : 0<x4) (h5 : 0<x5)
    (hdet : z^4≤625*B^12*x0*x1*x2*x3*x4*x5)
    (hu0 : x0*z≤63*B^8)
    (hu1 : x1≤2*B^4*z) (hu2 : x2≤2*B^4*z) (hu3 : x3≤2*B^4*z)
    (hu4 : x4≤2*B^4*z) (hu5 : x5≤2*B^4*z) :
    1≤20000*B^32*z*x0 ∧ z≤630000*B^36*x5 := by
  let C := 2*B^4*z
  have hC : 0<C := by dsimp [C]; positivity
  have h12 : x1*x2≤C*C := mul_le_mul hu1 hu2 h2.le hC.le
  have h34 : x3*x4≤C*C := mul_le_mul hu3 hu4 h4.le hC.le
  have h14 : (x1*x2)*(x3*x4)≤(C*C)*(C*C) :=
    mul_le_mul h12 h34 (mul_pos h3 h4).le (mul_pos hC hC).le
  have h15 : (x1*x2)*(x3*x4)*x5≤(C*C)*(C*C)*C :=
    mul_le_mul h14 hu5 h5.le (by positivity)
  have hleft := mul_le_mul_of_nonneg_left h15 (show 0≤625*B^12*x0 by positivity)
  have h0b : z^4≤20000*B^32*z^5*x0 := by
    dsimp [C] at hleft
    nlinarith only [hdet,hleft]
  have h0c : z^4*1≤z^4*(20000*B^32*z*x0) := by
    nlinarith only [h0b]
  have hright1 := mul_le_mul_of_nonneg_left h14 (show 0≤625*B^12*x0*x5 by positivity)
  have hright2 : z^4≤625*B^12*x0*x5*C^4 := by
    nlinarith only [hdet,hright1]
  have hright3 := mul_le_mul_of_nonneg_right hright2 hz.le
  have hright4 := mul_le_mul_of_nonneg_left hu0 (show 0≤625*B^12*x5*C^4 by positivity)
  have h5b : z^5≤630000*B^36*z^4*x5 := by
    dsimp [C] at hright3 hright4
    nlinarith only [hright3,hright4]
  have h5c : z^4*z≤z^4*(630000*B^36*x5) := by nlinarith only [h5b]
  exact ⟨le_of_mul_le_mul_left h0c (pow_pos hz 4),le_of_mul_le_mul_left h5c (pow_pos hz 4)⟩

#print axioms spectral_product_lower
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSpectralProducts
