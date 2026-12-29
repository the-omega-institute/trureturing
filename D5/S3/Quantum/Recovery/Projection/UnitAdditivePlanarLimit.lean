/- GID: D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit
   mirror-E: none(waiver:unit-additive-planar-limit)
   anchors: []
   utility: none
   digest: Exact classification of normalized four-feature unit planar gain limits. -/
import D5.S3.Quantum.Recovery.Projection.NormalizedGaugeBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.Projection.UnitAdditivePlanarLimit
open Filter Topology
open D5.S3.Quantum.Recovery.Projection.NormalizedGaugeBoundary

/-- Four actual limiting unit vectors in scalar planar coordinates,
with normalized offdiagonal gain coefficients. No distinctness or
rank-exactly-two assumption is required. -/
structure UnitFourGram (p q r d e f : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d0 : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ
  n1 : a^2+b^2=1
  n2 : c^2+d0^2=1
  n3 : x^2+y^2=1
  n4 : z^2+w^2=1
  g12 : a*c+b*d0=p-1
  g23 : c*x+d0*y=q-1
  g34 : x*z+y*w=r-1
  g13 : a*x+b*y=d-1
  g24 : c*z+d0*w=e-1
  g14 : a*z+b*w=f-1

private def D (p q : ℝ) : ℝ :=
  2*(p^2*q-2*p^2+p*q^2-4*p*q+4*p-2*q^2+4*q-2)

private theorem unit_three_D (a b c d x y p q : ℝ)
    (ha : a^2+b^2=1) (hc : c^2+d^2=1) (hx : x^2+y^2=1)
    (h1 : a*c+b*d=p-1) (h2 : c*x+d*y=q-1)
    (h3 : a*x+b*y=p+q-1) :
    D p q=0 := by
  have hdet : (a^2+b^2)*(c^2+d^2)*(x^2+y^2)+
      2*(a*c+b*d)*(c*x+d*y)*(a*x+b*y)-
      (a^2+b^2)*(c*x+d*y)^2-(c^2+d^2)*(a*x+b*y)^2-
      (x^2+y^2)*(a*c+b*d)^2=0 := by ring
  rw [h1,h2,h3,ha,hc,hx] at hdet
  unfold D
  nlinarith only [hdet]

private theorem antipodal_coordinates (a b c d : ℝ)
    (ha : a^2+b^2=1) (hc : c^2+d^2=1) (hd : a*c+b*d= -1) :
    c= -a ∧ d= -b := by
  have hsum : (a+c)^2+(b+d)^2=0 := by nlinarith only [ha,hc,hd]
  have h1 : (a+c)^2=0 := le_antisymm (by nlinarith only [hsum,sq_nonneg (b+d)]) (sq_nonneg _)
  have h2 : (b+d)^2=0 := le_antisymm (by nlinarith only [hsum,sq_nonneg (a+c)]) (sq_nonneg _)
  have h3 : a+c=0 := by simpa using h1
  have h4 : b+d=0 := by simpa using h2
  exact ⟨by linarith only [h3],by linarith only [h4]⟩

/-- An ordered additive unit planar Gram with consecutive gains in
[0,1] has exactly the two increment patterns, including all degenerate
zero and coincident limits. -/
theorem unit_additive_four_patterns (p q r : ℝ)
    (hp1 : p≤1) (hq1 : q≤1) (hr1 : r≤1)
    (g : UnitFourGram p q r (p+q) (q+r) (p+q+r)) :
    (p=1 ∧ q=0 ∧ r=1) ∨ (p=0 ∧ q=1 ∧ r=0) := by
  by_cases hp0 : p=0
  · have h12 : g.a*g.c+g.b*g.d0= -1 := by rw [g.g12,hp0]; ring
    obtain ⟨hc,hd⟩ := antipodal_coordinates g.a g.b g.c g.d0 g.n1 g.n2 h12
    have h3 : q=1 := by
      have h23 := g.g23
      rw [hc,hd] at h23
      have h13 := g.g13
      nlinarith only [h23,h13,hp0]
    have h4 : r=0 := by
      have h24 := g.g24
      rw [hc,hd] at h24
      have h14 := g.g14
      nlinarith only [h24,h14,hp0,h3]
    exact Or.inr ⟨hp0,h3,h4⟩
  by_cases hr0 : r=0
  · have h34 : g.x*g.z+g.y*g.w= -1 := by rw [g.g34,hr0]; ring
    obtain ⟨hz,hw⟩ := antipodal_coordinates g.x g.y g.z g.w g.n3 g.n4 h34
    have h3 : q=1 := by
      have h24 := g.g24
      rw [hz,hw] at h24
      nlinarith only [h24,g.g23,hr0]
    have h4 : p=0 := by
      have h14 := g.g14
      rw [hz,hw] at h14
      nlinarith only [h14,g.g13,h3,hr0]
    exact Or.inr ⟨h4,h3,hr0⟩
  have hD1 := unit_three_D g.a g.b g.c g.d0 g.x g.y p q g.n1 g.n2 g.n3 g.g12 g.g23 g.g13
  have hD2 := unit_three_D g.c g.d0 g.x g.y g.z g.w q r g.n2 g.n3 g.n4 g.g23 g.g34 g.g24
  have hD3 := unit_three_D g.a g.b g.x g.y g.z g.w (p+q) r g.n1 g.n3 g.n4 g.g13 g.g34 g.g14
  have he1 : 2*p*(r-2)*(p+2*q+r-2)=0 := by
    calc
      _ = D (p+q) r-D q r := by unfold D; ring
      _ = 0 := by rw [hD3,hD2]; ring
  have he2 : p+2*q+r-2=0 := (mul_eq_zero.mp he1).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hp0) (by linarith only [hr1]))
  by_cases hq0 : q=0
  · have hpr : p=1 ∧ r=1 := by constructor <;> linarith only [he2,hq0,hp1,hr1]
    exact Or.inl ⟨hpr.1,hq0,hpr.2⟩
  have he3 : 2*(p-r)*(q-2)*(p+q+r-2)=0 := by
    calc
      _ = D p q-D q r := by unfold D; ring
      _ = 0 := by rw [hD1,hD2]; ring
  have he4 : p=r := by
    have hne : p+q+r-2≠0 := by
      intro hh
      exact hq0 (by linarith only [hh,he2])
    have hzero := (mul_eq_zero.mp he3).resolve_right hne
    have hh := (mul_eq_zero.mp hzero).resolve_right (show q-2≠0 by linarith only [hq1])
    have hh' := (mul_eq_zero.mp hh).resolve_left (by norm_num : (2:ℝ)≠0)
    linarith only [hh']
  have hpq : p=1-q := by linarith only [he2,he4]
  have hf : -2*q*(q-1)=0 := by
    calc
      _ = D (1-q) q := by unfold D; ring
      _ = D p q := by rw [← hpq]
      _ = 0 := hD1
  have hqE : q=1 := by
    have hzero := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (by norm_num) hq0)
    linarith only [hzero]
  exact (hp0 (by linarith only [hpq,hqE])).elim

/-- Literal normalized triangle sequences tending to threshold one
supply all three additive offdiagonal relations of a unit four-feature
limit. The exact planar classification then rules out every other
consecutive gain pattern. Angular atom selection is separately written. -/
theorem literal_unit_four_limit_patterns
    (t A B C F G H : ℕ → ℝ) (p q r d e f : ℝ)
    (ht : ∀ n, 0<t n) (ht1 : ∀ n, t n<1)
    (q123 : ∀ n, NormalizedLiteralTriangle (t n) (A n) (B n) (F n))
    (q234 : ∀ n, NormalizedLiteralTriangle (t n) (B n) (C n) (G n))
    (q134 : ∀ n, NormalizedLiteralTriangle (t n) (F n) (C n) (H n))
    (hT : Tendsto t atTop (𝓝 1))
    (hA : Tendsto A atTop (𝓝 p)) (hB : Tendsto B atTop (𝓝 q))
    (hC : Tendsto C atTop (𝓝 r))
    (hF : Tendsto F atTop (𝓝 d)) (hG : Tendsto G atTop (𝓝 e))
    (hH : Tendsto H atTop (𝓝 f))
    (hp1 : p≤1) (hq1 : q≤1) (hr1 : r≤1)
    (g : UnitFourGram p q r d e f) :
    (p=1 ∧ q=0 ∧ r=1) ∨ (p=0 ∧ q=1 ∧ r=0) := by
  have hd := normalized_literal_triangle_limit t A B F p q d ht ht1 q123 hT hA hB hF
  have he := normalized_literal_triangle_limit t B C G q r e ht ht1 q234 hT hB hC hG
  have hf := normalized_literal_triangle_limit t F C H d r f ht ht1 q134 hT hF hC hH
  rw [hd] at hf
  rw [hd,he,hf] at g
  exact unit_additive_four_patterns p q r hp1 hq1 hr1 g

/-- An acute positive endpoint pair in a three-ray opposite-cone chart
cannot be the limit of actual normalized literal ordered triangles at
threshold one. The geometric positive-balance cone supplies the middle
offset within the endpoint arc. -/
theorem literal_acute_three_limit_impossible
    (t A B C : ℕ → ℝ) (gamma s : ℝ)
    (ht : ∀ n, 0<t n) (ht1 : ∀ n, t n<1)
    (q : ∀ n, NormalizedLiteralTriangle (t n) (A n) (B n) (C n))
    (hT : Tendsto t atTop (𝓝 1))
    (hA : Tendsto A atTop (𝓝 (1-Real.cos s)))
    (hB : Tendsto B atTop (𝓝 (1-Real.cos (gamma-s))))
    (hC : Tendsto C atTop (𝓝 (1+Real.cos gamma)))
    (hg : 0≤gamma) (hg1 : gamma<Real.pi/2) (hs : 0≤s) (hs1 : s≤gamma) :
    False := by
  have hlimit := normalized_literal_triangle_limit t A B C
    (1-Real.cos s) (1-Real.cos (gamma-s)) (1+Real.cos gamma) ht ht1 q hT hA hB hC
  have hpi := Real.pi_pos
  have habs : |s-gamma/2|≤gamma/2 := abs_le.mpr ⟨by linarith only [hs],by linarith only [hs1]⟩
  have hhalf : gamma/2∈Set.Icc 0 Real.pi := ⟨by linarith only [hg],by linarith only [hg1,hpi]⟩
  have hm : |s-gamma/2|∈Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _,by linarith only [habs,hg1,hpi]⟩
  have hcos := Real.strictAntiOn_cos.antitoneOn hm hhalf habs
  rw [Real.cos_abs] at hcos
  have hpi2 : Real.pi/2∈Set.Icc 0 Real.pi := ⟨by linarith only [hpi],by linarith only [hpi]⟩
  have hhpos := Real.strictAntiOn_cos hhalf hpi2 (by linarith only [hg1,hpi] : gamma/2<Real.pi/2)
  rw [Real.cos_pi_div_two] at hhpos
  have hsum : Real.cos s+Real.cos (gamma-s)≥1+Real.cos gamma := by
    rw [Real.cos_add_cos]
    have h1 : (s+(gamma-s))/2=gamma/2 := by ring
    have h2 : (s-(gamma-s))/2=s-gamma/2 := by ring
    rw [h1,h2]
    have hdouble : Real.cos gamma=2*Real.cos (gamma/2)^2-1 := by
      rw [← Real.cos_two_mul,show 2*(gamma/2)=gamma by ring]
    rw [hdouble]
    nlinarith only [mul_le_mul_of_nonneg_left hcos hhpos.le]
  have hgamma : gamma∈Set.Icc 0 Real.pi := ⟨hg,by linarith only [hg1,hpi]⟩
  have hcosG := Real.strictAntiOn_cos hgamma hpi2 hg1
  rw [Real.cos_pi_div_two] at hcosG
  linarith only [hlimit,hsum,hcosG]

end D5.S3.Quantum.Recovery.Projection.UnitAdditivePlanarLimit
