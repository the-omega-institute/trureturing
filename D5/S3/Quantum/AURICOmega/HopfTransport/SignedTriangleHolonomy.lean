/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy
   mirror-E: none(waiver:kernel-checked-oriented-transport)
   anchors: []
   utility: none
   digest: The ordered shortest-edge triangle transport has an explicit oriented quaternion rotor. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open scoped Quaternion

set_option autoImplicit false
noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.SignedTriangleHolonomy

/-- Hamilton's axial cross product on the imaginary coordinates. -/
def imagCross (b c : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨0, b.imJ*c.imK - b.imK*c.imJ,
      b.imK*c.imI - b.imI*c.imK,
      b.imI*c.imJ - b.imJ*c.imI⟩

/-- Real Euclidean inner product in quaternion coordinates. -/
def gramDot (b c : ℍ[ℝ]) : ℝ :=
  b.re*c.re + b.imI*c.imI + b.imJ*c.imJ + b.imK*c.imK

private def denominator (b c : ℍ[ℝ]) : ℝ :=
  1 + b.re + gramDot b c + c.re

private theorem collapsed_left_numerator (b c : ℍ[ℝ])
    (hb : star b * b = 1) (hc : star c * c = 1) :
    (1 + star c) * (1 + c * star b) * (1 + b) =
      (2 : ℝ) • ((denominator b c : ℍ[ℝ]) + imagCross b c) := by
  have h : (1 + c * star b) * (1 + b) = 1 + b + c * star b + c := by
    calc
      _ = 1 + b + c * star b + c * (star b * b) := by noncomm_ring
      _ = _ := by simp [hb]
  rw [mul_assoc, h]
  calc
    _ = 1 + b + c * star b + c + star c + star c * b +
          (star c * c) * star b + star c * c := by noncomm_ring
    _ = _ := by
      rw [hc, one_mul]
      ext <;>
        simp [denominator, gramDot, imagCross] <;> ring

private def gramDet (b c : ℍ[ℝ]) : ℝ :=
  1 + 2 * b.re * gramDot b c * c.re - b.re^2 - gramDot b c^2 - c.re^2

private theorem cross_normSq (b c : ℍ[ℝ])
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1) :
    Quaternion.normSq (imagCross b c) = gramDet b c := by
  have h : Quaternion.normSq (imagCross b c) =
      (Quaternion.normSq b - b.re^2) * (Quaternion.normSq c - c.re^2) -
        (gramDot b c - b.re*c.re)^2 := by
    simp [Quaternion.normSq_def', gramDot, imagCross]
    ring
  rw [h, hb, hc, gramDet]
  ring

private theorem gram_sum (b c : ℍ[ℝ]) :
    denominator b c ^ 2 + gramDet b c =
      2 * (1+b.re) * (1+gramDot b c) * (1+c.re) := by
  unfold denominator gramDet
  ring

private theorem collapsed_right_eq_star (b c : ℍ[ℝ])
    (hb : b * star b = 1) (hc : c * star c = 1) :
    (1 + b) * (1 + star b * c) * (1 + star c) =
      star ((1 + star c) * (1 + c * star b) * (1 + b)) := by
  simp only [star_mul, star_add, star_star, star_one]
  have hb' : star b * b = 1 := by rwa [Quaternion.star_mul_self, ← Quaternion.self_mul_star]
  have hc' : star c * c = 1 := by rwa [Quaternion.star_mul_self, ← Quaternion.self_mul_star]
  have h1 : (1 + b) * (1 + star b * c) = 1 + b + star b*c + c := by
    calc
      _ = 1 + b + star b*c + (b * star b)*c := by noncomm_ring
      _ = _ := by simp [hb]
  have h2 : (1 + b * star c) * (1 + c) = 1 + c + b * star c + b := by
    calc
      _ = 1 + c + b * star c + b * (star c*c) := by noncomm_ring
      _ = _ := by simp [hc']
  rw [h1, h2]
  calc
    _ = 1 + b + star b*c + c + star c + b*star c + star b*(c*star c) + c*star c :=
      by noncomm_ring
    _ = 1 + b + star b*c + c + star c + b*star c + star b + 1 := by simp [hc]
    _ = 1 + c + b*star c + b + star b + star b*c + (star b*b)*star c + star b*b :=
      by rw [hb', one_mul]; abel
    _ = _ := by noncomm_ring

/-- Ambient extension of the two-reflection transport for a non-antipodal edge. -/
def edge (a b q : ℍ[ℝ]) : ℍ[ℝ] :=
  (Quaternion.normSq (a + b))⁻¹ • ((a+b)*star a*q*star a*(a+b))

private lemma normSq_add_gram (a b : ℍ[ℝ]) :
    Quaternion.normSq (a+b) = Quaternion.normSq a + Quaternion.normSq b + 2*gramDot a b := by
  simp [Quaternion.normSq_def', gramDot]
  ring

private lemma edge_factor (a b q : ℍ[ℝ]) (ha : Quaternion.normSq a = 1) :
    edge a b q = (Quaternion.normSq (a+b))⁻¹ • ((1+b*star a)*q*(1+star a*b)) := by
  have hl : (a+b)*star a = 1+b*star a := by
    rw [add_mul, Quaternion.self_mul_star, ha, Quaternion.coe_one]
  have hr : star a*(a+b) = 1+star a*b := by
    rw [mul_add, Quaternion.star_mul_self, ha, Quaternion.coe_one]
  unfold edge
  rw [mul_assoc ((a+b)*star a*q) (star a) (a+b), hl, hr]

private lemma transport_from_one (b c q : ℍ[ℝ])
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1)
    (hD : denominator b c ^ 2 + gramDet b c ≠ 0) :
    let rotor := (denominator b c : ℍ[ℝ]) + imagCross b c
    edge c 1 (edge b c (edge 1 b q)) =
      (denominator b c ^ 2 + gramDet b c)⁻¹ • (rotor * q * star rotor) := by
  dsimp
  have hbL : b * star b = 1 := by rw [Quaternion.self_mul_star, hb, Quaternion.coe_one]
  have hbR : star b * b = 1 := by rw [Quaternion.star_mul_self, hb, Quaternion.coe_one]
  have hcL : c * star c = 1 := by rw [Quaternion.self_mul_star, hc, Quaternion.coe_one]
  have hcR : star c * c = 1 := by rw [Quaternion.star_mul_self, hc, Quaternion.coe_one]
  have A : Quaternion.normSq (1+b) = 2*(1+b.re) := by
    rw [normSq_add_gram, hb, map_one]
    simp [gramDot]
    ring
  have B : Quaternion.normSq (b+c) = 2*(1+gramDot b c) := by
    rw [normSq_add_gram, hb, hc]
    ring
  have C : Quaternion.normSq (c+1) = 2*(1+c.re) := by
    rw [normSq_add_gram, hc, map_one]
    simp [gramDot]
    ring
  rw [edge_factor c 1 _ hc, edge_factor b c _ hb, edge_factor 1 b q (map_one _)]
  simp only [star_one, one_mul, mul_one, A, B, C, mul_smul_comm,
    smul_mul_assoc, smul_smul]
  have rock (l a x b r c : ℍ[ℝ]) :
      l * (a * (x * q * b) * r) * c = (l*a*x)*q*(b*r*c) := by
    simp only [mul_assoc]
  rw [rock, collapsed_right_eq_star b c hbL hcL, collapsed_left_numerator b c hbR hcR]
  have star_two (s : ℍ[ℝ]) : star ((2 : ℝ) • s) = (2 : ℝ) • star s := by
    ext <;> simp
  rw [star_two]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  rw [← mul_inv_rev, ← mul_inv_rev]
  have hproduct : (2 * (1+b.re)) * (2 * (1+gramDot b c)) * (2 * (1+c.re)) =
      4 * (denominator b c ^ 2 + gramDet b c) := by
    rw [gram_sum]
    ring
  rw [hproduct]
  field_simp
  ring

private lemma edge_left_covariant (w a b q : ℍ[ℝ]) (hw : Quaternion.normSq w = 1) :
    edge (w*a) (w*b) (w*q) = w * edge a b q := by
  have hwu : star w*w = 1 := by rw [Quaternion.star_mul_self, hw, Quaternion.coe_one]
  unfold edge
  rw [← mul_add, map_mul, hw, one_mul, mul_smul_comm]
  simp only [star_mul, mul_assoc, ← mul_assoc (star w) w, hwu, one_mul]

private theorem transport_based_at (a b c q : ℍ[ℝ])
    (ha : Quaternion.normSq a = 1) (hb : Quaternion.normSq b = 1)
    (hc : Quaternion.normSq c = 1)
    (hx : -1 < (star a*b).re) (hy : -1 < gramDot (star a*b) (star a*c))
    (hz : -1 < (star a*c).re) :
    let b' := star a*b
    let c' := star a*c
    let d := denominator b' c'
    let v := imagCross b' c'
    let rotor := (d : ℍ[ℝ]) + v
    edge c a (edge b c (edge a b q)) =
      a * ((d^2 + gramDet b' c')⁻¹ • (rotor * (star a*q) * star rotor)) := by
  dsimp
  have hai : a*star a = 1 := by rw [Quaternion.self_mul_star, ha, Quaternion.coe_one]
  have hQa (p : ℍ[ℝ]) : a*(star a*p) = p := by rw [← mul_assoc, hai, one_mul]
  have hNorm (p : ℍ[ℝ]) (hp : Quaternion.normSq p = 1) :
      Quaternion.normSq (star a*p) = 1 := by
    rw [map_mul, Quaternion.normSq_star, ha, hp, one_mul]
  have hD : denominator (star a*b) (star a*c) ^ 2 +
      gramDet (star a*b) (star a*c) ≠ 0 := by
    rw [gram_sum]
    have hxp : 0 < 1+(star a*b).re := by linarith
    have hyp : 0 < 1+gramDot (star a*b) (star a*c) := by linarith
    have hzp : 0 < 1+(star a*c).re := by linarith
    positivity
  rw [← transport_from_one (star a*b) (star a*c) (star a*q) (hNorm b hb) (hNorm c hc) hD]
  simp only [← edge_left_covariant a _ _ _ ha, mul_one, hQa]

private lemma rotor_imag_action (d : ℝ) (v q : ℍ[ℝ]) (hv : v.re = 0) (hq : q.re = 0) :
    ((d : ℍ[ℝ]) + v)*q*star ((d : ℍ[ℝ]) + v) =
      (d^2-Quaternion.normSq v) • q + (2*gramDot v q) • v + (2*d) • imagCross v q := by
  ext <;> simp [hv, hq, Quaternion.normSq_def', gramDot, imagCross] <;> ring

private theorem transport_imag_plane (b c q : ℍ[ℝ])
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1)
    (hD : denominator b c ^ 2 + gramDet b c ≠ 0)
    (hq : q.re = 0) (hperp : gramDot (imagCross b c) q = 0) :
    let d := denominator b c
    let s := gramDet b c
    let v := imagCross b c
    edge c 1 (edge b c (edge 1 b q)) =
      ((d*d-s)/(d*d+s)) • q + ((2*d)/(d*d+s)) • imagCross v q := by
  dsimp
  rw [transport_from_one b c q hb hc hD, rotor_imag_action _ _ _ rfl hq,
    cross_normSq b c hb hc, hperp]
  simp only [mul_zero, zero_smul, add_zero, smul_add, smul_smul]
  rw [pow_two]
  simp only [div_eq_mul_inv, mul_comm]

private theorem gram_left_unit (w a b : ℍ[ℝ]) (hw : Quaternion.normSq w = 1) :
    gramDot (w*a) (w*b) = gramDot a b := by
  have h := normSq_add_gram (w*a) (w*b)
  rw [← mul_add, map_mul, map_mul, map_mul, hw, one_mul, one_mul, one_mul,
    normSq_add_gram] at h
  linarith

private theorem half_turn_on_imag_plane (b c q : ℍ[ℝ])
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1)
    (hd : denominator b c = 0) (hs : gramDet b c ≠ 0)
    (hq : q.re = 0) (hperp : gramDot (imagCross b c) q = 0) :
    edge c 1 (edge b c (edge 1 b q)) = -q := by
  have hD : denominator b c ^ 2 + gramDet b c ≠ 0 := by simpa [hd] using hs
  rw [transport_imag_plane b c q hb hc hD hq hperp]
  simp [hd, hs]

private theorem coplanar_on_ambient (b c q : ℍ[ℝ])
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1)
    (hd : denominator b c ≠ 0) (hs : gramDet b c = 0) :
    edge c 1 (edge b c (edge 1 b q)) = q := by
  have hD : denominator b c ^ 2 + gramDet b c ≠ 0 := by
    simpa [hs] using pow_ne_zero 2 hd
  have hv : imagCross b c = 0 := by
    have h := cross_normSq b c hb hc
    rw [hs] at h
    exact Quaternion.normSq_eq_zero.mp h
  rw [transport_from_one b c q hb hc hD]
  simp only [hv, add_zero, hs, Quaternion.star_coe, Quaternion.coe_mul_eq_smul,
    Quaternion.mul_coe_eq_smul, smul_smul]
  rw [← pow_two, inv_mul_cancel₀ (pow_ne_zero 2 hd), one_smul]

private lemma gramDot_comm (b c : ℍ[ℝ]) : gramDot b c = gramDot c b := by
  unfold gramDot
  ring

private lemma den_comm (b c : ℍ[ℝ]) : denominator c b = denominator b c := by
  unfold denominator
  rw [gramDot_comm c b]
  ring

private lemma det_comm (b c : ℍ[ℝ]) : gramDet c b = gramDet b c := by
  unfold gramDet
  rw [gramDot_comm c b]
  ring

private lemma reverse_numerator (b c : ℍ[ℝ]) :
    ((denominator c b : ℝ) : ℍ[ℝ]) + imagCross c b =
      star (((denominator b c : ℝ) : ℍ[ℝ]) + imagCross b c) := by
  rw [den_comm]
  ext <;> simp [imagCross] <;> ring

private lemma rotor_normSq (b c : ℍ[ℝ])
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1) :
    Quaternion.normSq ((denominator b c : ℍ[ℝ]) + imagCross b c) =
      denominator b c ^ 2 + gramDet b c := by
  rw [← cross_normSq b c hb hc]
  simp [Quaternion.normSq_def', imagCross, add_assoc]

private lemma scaled_rotor_inverse (w q : ℍ[ℝ]) (k : ℝ)
    (hn : Quaternion.normSq w = k) (hk : k ≠ 0) :
    k⁻¹ • (star w * (k⁻¹ • (w*q*star w)) * w) = q := by
  have h : star w * w = (k : ℍ[ℝ]) := by rw [Quaternion.star_mul_self, hn]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  have regroup : star w * (w*q*star w) * w = (star w*w)*q*(star w*w) := by
    simp only [mul_assoc]
  rw [regroup, h, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
  simp only [smul_smul]
  have hcancel : (k⁻¹*k⁻¹)*(k*k) = 1 := by field_simp
  rw [hcancel, one_smul]

private theorem reverse_loop (b c q : ℍ[ℝ])
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1)
    (hD : denominator b c ^ 2 + gramDet b c ≠ 0) :
    edge b 1 (edge c b (edge 1 c (edge c 1 (edge b c (edge 1 b q))))) = q := by
  have hD' : denominator c b ^ 2 + gramDet c b ≠ 0 := by simpa [den_comm b c, det_comm b c]
  rw [transport_from_one c b _ hc hb hD', transport_from_one b c _ hb hc hD,
    den_comm b c, det_comm b c]
  -- Recover the exact reversed rotor after rewriting its scalar component.
  rw [← den_comm b c, reverse_numerator, star_star, den_comm b c]
  exact scaled_rotor_inverse _ _ _ (rotor_normSq b c hb hc) hD

private lemma half_angle_tan_sq (d delta E : ℝ) (hN : d^2+delta ≠ 0) (hd : d ≠ 0)
    (hE : Real.cos E = (d^2-delta)/(d^2+delta)) :
    Real.tan (E/2)^2 = delta/d^2 := by
  have hdouble : Real.cos E = 2*Real.cos (E/2)^2-1 := by
    convert Real.cos_two_mul (E/2) using 2
    ring
  have hsum : d^2/(d^2+delta) + delta/(d^2+delta) = 1 := by
    rw [← add_div, div_self hN]
  have hdiff : (d^2-delta)/(d^2+delta) = d^2/(d^2+delta)-delta/(d^2+delta) := sub_div _ _ _
  have hcos : Real.cos (E/2)^2 = d^2/(d^2+delta) := by
    rw [hdiff] at hE
    linarith
  have hsin : Real.sin (E/2)^2 = delta/(d^2+delta) := by
    linarith [Real.sin_sq_add_cos_sq (E/2)]
  rw [Real.tan_eq_sin_div_cos, div_pow, hsin, hcos]
  field_simp

/-- The oriented holonomy follows the ordered traversal a → b → c → a. -/
def holonomy (a b c q : ℍ[ℝ]) : ℍ[ℝ] := edge c a (edge b c (edge a b q))

private lemma holonomy_left_covariant (w a b c q : ℍ[ℝ]) (hw : Quaternion.normSq w = 1) :
    holonomy (w*a) (w*b) (w*c) (w*q) = w * holonomy a b c q := by
  simp only [holonomy, edge_left_covariant w _ _ _ hw]

/-- The ordered two-reflection loop has a single rotor in coordinates based at the
first vertex. Its transverse plane coefficients, reversed loop, and half-angle law
include both the half-turn and the coplanar endpoints. -/
theorem signed_transport_spec (a b c : ℍ[ℝ])
    (ha : Quaternion.normSq a = 1) (hb : Quaternion.normSq b = 1)
    (hc : Quaternion.normSq c = 1)
    (hx : -1 < gramDot a b) (hy : -1 < gramDot b c) (hz : -1 < gramDot a c) :
    let b' := star a*b
    let c' := star a*c
    let x := gramDot a b
    let y := gramDot b c
    let z := gramDot a c
    let d := 1+x+y+z
    let Δ := 1+2*x*y*z-x^2-y^2-z^2
    let v := imagCross b' c'
    let w := (d : ℍ[ℝ]) + v
    let N := d^2+Δ
    N = 2*(1+x)*(1+y)*(1+z) ∧ 0 < N ∧ Quaternion.normSq v = Δ ∧
    (∀ q : ℍ[ℝ], holonomy a b c q = a * (N⁻¹ • (w * (star a*q) * star w))) ∧
    (∀ q : ℍ[ℝ], q.re = 0 → gramDot v q = 0 →
      holonomy a b c (a*q) = a * (((d^2-Δ)/N) • q + ((2*d)/N) • imagCross v q)) ∧
    (∀ q : ℍ[ℝ], holonomy a c b (holonomy a b c q) = q) ∧
    (d = 0 → ∀ q : ℍ[ℝ], q.re = 0 → gramDot v q = 0 → holonomy a b c (a*q) = a*(-q)) ∧
    (Δ = 0 → ∀ q : ℍ[ℝ], holonomy a b c q = q) ∧
    (d ≠ 0 → ∀ E : ℝ, Real.cos E = (d^2-Δ)/N → Real.tan (E/2)^2 = Δ/d^2) := by
  dsimp
  have haStar : Quaternion.normSq (star a) = 1 := by simpa [Quaternion.normSq_star] using ha
  have haL : a*star a = 1 := by rw [Quaternion.self_mul_star, ha, Quaternion.coe_one]
  have ha_q (q : ℍ[ℝ]) : a*(star a*q) = q := by rw [← mul_assoc, haL, one_mul]
  have hshift (b c q : ℍ[ℝ]) :
      holonomy a b c (a*q) = a*holonomy 1 (star a*b) (star a*c) q := by
    simpa only [mul_one, ha_q] using
      holonomy_left_covariant a 1 (star a*b) (star a*c) q ha
  have hbc := gram_left_unit (star a) b c haStar
  have hReal (q : ℍ[ℝ]) : (star a*q).re = gramDot a q := by
    simp [gramDot]
  have hab := hReal b
  have hac := hReal c
  have h₁ : Quaternion.normSq (star a*b) = 1 := by rw [map_mul, haStar, hb, one_mul]
  have h₂ : Quaternion.normSq (star a*c) = 1 := by rw [map_mul, haStar, hc, one_mul]
  have hd : denominator (star a*b) (star a*c) = 1+gramDot a b+gramDot b c+gramDot a c := by
    rw [denominator, hab, hbc, hac]
  have hs : gramDet (star a*b) (star a*c) =
      1+2*gramDot a b*gramDot b c*gramDot a c-(gramDot a b)^2-(gramDot b c)^2-(gramDot a c)^2 := by
    rw [gramDet, hab, hbc, hac]
  have H := gram_sum (star a*b) (star a*c)
  rw [hab, hbc, hac] at H
  have hpos : 0 < denominator (star a*b) (star a*c)^2+gramDet (star a*b) (star a*c) := by
    rw [H]
    have hp₁ : 0 < 1+gramDot a b := by linarith
    have hp₂ : 0 < 1+gramDot b c := by linarith
    have hp₃ : 0 < 1+gramDot a c := by linarith
    positivity
  rw [← hd, ← hs]
  refine ⟨H, hpos, cross_normSq _ _ h₁ h₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    exact transport_based_at a b c q ha hb hc (by rwa [hab]) (by rwa [hbc]) (by rwa [hac])
  · intro q hq hp
    rw [hshift b c q]
    simp only [holonomy]
    rw [transport_imag_plane _ _ q h₁ h₂ hpos.ne' hq hp, pow_two]
  · intro q
    rw [← ha_q q, hshift b c, hshift c b]
    simp only [holonomy]
    rw [reverse_loop _ _ _ h₁ h₂ hpos.ne']
  · intro he q hq hp
    rw [hshift b c q]
    have hn : gramDet (star a*b) (star a*c) ≠ 0 := by simpa [he] using hpos.ne'
    simp only [holonomy]
    rw [half_turn_on_imag_plane _ _ _ h₁ h₂ he hn hq hp]
  · intro he q
    rw [← ha_q q, hshift b c]
    have hn : denominator (star a*b) (star a*c) ≠ 0 := by
      intro h
      simp [he, h] at hpos
    simp only [holonomy]
    rw [coplanar_on_ambient _ _ _ h₁ h₂ hn he]
  · intro hn E hE
    exact half_angle_tan_sq _ _ E hpos.ne' hn hE

end D5.S3.Quantum.AURICOmega.HopfTransport.SignedTriangleHolonomy
