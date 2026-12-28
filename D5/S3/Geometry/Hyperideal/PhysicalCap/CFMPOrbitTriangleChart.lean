/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPOrbitTriangleChart
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPOrbitTriangleChart
   mirror-E: none(waiver:exact-triangle-star-original-cosine-chart)
   anchors: []
   utility: none
   digest: Exact actual triangle-star cosine factors and inverse target chart beyond the cap-three cube. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPOrbitTriangleChart
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
noncomputable section

def delta (p c : ℝ) : ℝ := 2*p+c-1
def xOf (p c : ℝ) : ℝ := (p+c)/delta p c
def ySqOf (p c : ℝ) : ℝ := p*(c+1)/(delta p c*(2*c-1))

theorem xOf_gt_one (p c : ℝ) (hp : p < 1) (hD : 0 < delta p c) :
    1 < xOf p c := by
  unfold xOf
  apply (lt_div_iff₀ hD).2
  unfold delta
  linarith

theorem ySqOf_gt_one (p c : ℝ) (hp : 0 < p) (hc : 1/2 < c) (hc1 : c < 1)
    (hD : 0 < delta p c) : 1 < ySqOf p c := by
  unfold ySqOf
  apply (lt_div_iff₀ (mul_pos hD (by linarith))).2
  have h : 0 < (1-c)*(3*p+2*c-1) := mul_pos (by linarith) (by linarith)
  unfold delta
  nlinarith

theorem low_factors (x y : ℝ) :
    D1 x y y = (x+1)*(x-1+2*y^2) ∧
    D2 x x x = (x+1)^2*(2*x-1) ∧
    N x y x y x y = (x+1)^2*y := by
  constructor
  · unfold D1
    ring
  constructor
  · unfold D2
    ring
  · unfold N
    ring

theorem high_factors (x y : ℝ) :
    D1 y y x = (x+1)*(x-1+2*y^2) ∧
    D2 y y x = (x+1)*(x-1+2*y^2) ∧
    N y y y x x x = (x+1)*(x+y^2) := by
  constructor
  · unfold D1
    ring
  constructor
  · unfold D2
    ring
  · unfold N
    ring

theorem low_squared_identity (x y : ℝ) :
    N x y x y x y ^ 2 * ((x-1+2*y^2)*(2*x-1)) =
      (x+1)*y^2*(D1 x y y * D2 x x x) := by
  rw [(low_factors x y).1,(low_factors x y).2.1,(low_factors x y).2.2]
  ring

theorem high_ratio_identity (x y : ℝ) :
    N y y y x x x * (x-1+2*y^2) =
      (x+y^2)*D1 y y x := by
  rw [(high_factors x y).1,(high_factors x y).2.2]
  ring

theorem triangle_delta (x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
    -(gram x y x y x y).det = (x+1)^2*(2*x+3*y^2-1) := by
  have hi := (original_cosine_interface x y x y x y hx hy hx hy hx hy).2.1
  have hp : D1 x y y * D2 x x x - N x y x y x y ^ 2 =
      (x^2-1)*((x+1)^2*(2*x+3*y^2-1)) := by
    rw [(low_factors x y).1,(low_factors x y).2.1,(low_factors x y).2.2]
    ring
  have hcoef : 0 < x^2-1 := by nlinarith
  apply mul_left_cancel₀ (ne_of_gt hcoef)
  linarith [hi,hp]

theorem triangle_genuine_det (x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
    (gram x y x y x y).det < 0 := by
  have h := triangle_delta x y hx hy
  have hpos : 0 < (x+1)^2*(2*x+3*y^2-1) := by
    apply mul_pos
    · positivity
    · nlinarith
  linarith

theorem chart_z (p c : ℝ) (hD : delta p c ≠ 0) (hc : 2*c-1 ≠ 0) :
    xOf p c-1+2*ySqOf p c = (xOf p c+1)/(2*c-1) := by
  unfold xOf ySqOf
  generalize hd : delta p c = d at hD ⊢
  generalize hk : 2*c-1 = k at hc ⊢
  field_simp [hD,hc]
  simp only [←hd,←hk]
  unfold delta
  ring

theorem chart_y (p c : ℝ) (hD : delta p c ≠ 0) (hc : 2*c-1 ≠ 0) :
    ySqOf p c = p*(2*xOf p c-1)/(2*c-1) := by
  unfold xOf ySqOf
  generalize hd : delta p c = d at hD ⊢
  generalize hk : 2*c-1 = k at hc ⊢
  field_simp [hD,hc]
  simp only [←hd]
  unfold delta
  ring

theorem chart_high (p c : ℝ) (hD : delta p c ≠ 0) (hc : 2*c-1 ≠ 0) :
    xOf p c+ySqOf p c = c*(xOf p c-1+2*ySqOf p c) := by
  unfold xOf ySqOf
  generalize hd : delta p c = d at hD ⊢
  generalize hk : 2*c-1 = k at hc ⊢
  field_simp [hD,hc]
  simp only [←hd,←hk]
  unfold delta
  ring

theorem chart_low (p c : ℝ) (hD : delta p c ≠ 0) (hc : 2*c-1 ≠ 0) :
    (xOf p c+1)*ySqOf p c =
      p*(xOf p c-1+2*ySqOf p c)*(2*xOf p c-1) := by
  rw [chart_z p c hD hc, chart_y p c hD hc]
  ring

theorem chart_cap_x (p c : ℝ) (hD : 0 < delta p c) :
    xOf p c ≤ 3 ↔ 3 ≤ 5*p+2*c := by
  unfold xOf
  rw [div_le_iff₀ hD]
  unfold delta
  constructor <;> intro h <;> linarith

theorem chart_cap_y (p c : ℝ) (hD : 0 < delta p c) (hc : 1/2 < c) :
    ySqOf p c ≤ 9 ↔ p*(c+1) ≤ 9*delta p c*(2*c-1) := by
  unfold ySqOf
  rw [div_le_iff₀ (mul_pos hD (by linarith))]
  ring_nf

theorem full_turn_low (c : ℝ) (hc : 1/2 < c) :
    xOf (1/4) c = (4*c+1)/(4*c-2) := by
  have hD : delta (1/4) c ≠ 0 := by unfold delta; linarith
  have h : 4*c-2 ≠ 0 := by linarith
  unfold xOf
  generalize hd : delta (1/4) c = d at hD ⊢
  generalize hk : 4*c-2 = k at h ⊢
  field_simp [hD,h]
  simp only [←hd,←hk]
  unfold delta
  ring

theorem full_turn_y (c : ℝ) (hc : 1/2 < c) :
    ySqOf (1/4) c = (xOf (1/4) c-1)*(2*xOf (1/4) c-1)/6 := by
  have hD : delta (1/4) c ≠ 0 := by unfold delta; linarith
  have h : 2*c-1 ≠ 0 := by linarith
  unfold xOf ySqOf
  generalize hd : delta (1/4) c = d at hD ⊢
  generalize hk : 2*c-1 = k at h ⊢
  field_simp [hD,h]
  simp only [←hd,←hk]
  unfold delta
  ring

theorem full_turn_beyond_cap (c : ℝ) (hc : 1/2 < c) :
    3 < xOf (1/4) c ↔ c < 7/8 := by
  rw [full_turn_low c hc, lt_div_iff₀ (by linarith : 0 < 4*c-2)]
  constructor <;> intro h <;> linarith

#print axioms chart_low
#print axioms chart_high
#print axioms full_turn_beyond_cap
end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPOrbitTriangleChart
