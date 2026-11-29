/- GID: D5/S3/AnalyticClosure/OeisA023433ExactConstant
   generality: I
   mirror-B: D5/B/S3/AnalyticClosure/OeisA023433ExactConstant
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact positive square-root leading constant for OEIS A023433. -/

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-! # The leading constant of OEIS A023433 -/

compile_only_with_mathlib

open Filter Finset Set PowerSeries
open scoped NNReal ENNReal Topology

namespace D5.S3.AnalyticClosure.OeisA023433ExactConstant

/-- The coefficient of the linear term in the generating-function equation,
with its sign reversed. -/
def linearFactor {R : Type*} [Ring R] (z : R) : R := 1 - z + z^3 + z^4

/-- The reciprocal polynomial of the real factor determining the radius. -/
def growthPolynomial (d : ℝ) : ℝ := d^5 - 2*d^4 + d^3 - d^2 - 2*d - 1

/-- The exact constant proposed in OEIS revision 31. -/
noncomputable def quotedConstant (d : ℝ) : ℝ :=
  Real.sqrt ((d^4 - 2*d^3 + 5*d^2 + d) / Real.pi) / 2

private noncomputable def catalans (R : Type*) [Semiring R] : PowerSeries R :=
  catalanSeries.map (Nat.castRingHom R)

private theorem catalans_eq {R : Type*} [CommSemiring R] :
    catalans R ^ 2 * X + 1 = catalans R := by
  simpa [catalans] using congrArg (PowerSeries.map (Nat.castRingHom R))
    catalanSeries_sq_mul_X_add_one

private noncomputable def inverseFactor : PowerSeries ℝ :=
  invOfUnit (linearFactor X) 1

private theorem factor_mul_inverse :
    linearFactor X * inverseFactor = 1 := by
  apply mul_invOfUnit
  simp [linearFactor]

private noncomputable def argument : PowerSeries ℝ := X ^ 3 * inverseFactor ^ 2

private noncomputable def substitutedCatalans : PowerSeries ℝ := (catalans ℝ).subst argument

/-- The branch regular at the origin of the generating function in OEIS A023433. -/
noncomputable def generatingFunction : PowerSeries ℝ := inverseFactor * substitutedCatalans

/-- Coefficients with natural index starting at zero. -/
noncomputable def a (n : ℕ) : ℝ := coeff n generatingFunction

private theorem literal_equation :
    X^3 * generatingFunction^2 - linearFactor X * generatingFunction + 1 = 0 := by
  have hsub : HasSubst argument := by
    change IsNilpotent (constantCoeff argument)
    simp [argument]
  have hc : substitutedCatalans^2 * argument + 1 = substitutedCatalans := by
    have h := congrArg (substAlgHom hsub) (catalans_eq (R := ℝ))
    simp only [map_add, map_mul, map_pow, map_one, substAlgHom_X] at h
    simpa only [coe_substAlgHom, substitutedCatalans] using h
  calc
    _ = substitutedCatalans^2 * argument - (linearFactor X * inverseFactor) *
        substitutedCatalans + 1 := by unfold generatingFunction argument; ring
    _ = 0 := by rw [factor_mul_inverse]; linear_combination hc

private theorem unique_generating_function (A : PowerSeries ℝ)
    (hA : X^3 * A^2 - linearFactor X * A + 1 = 0) : A = generatingFunction := by
  have huv : IsUnit (X^3 * (A + generatingFunction) - linearFactor X) := by
    rw [isUnit_iff_constantCoeff]
    simp [linearFactor]
  have hf : (A - generatingFunction) * (X^3 * (A + generatingFunction) - linearFactor X) = 0 := by
    linear_combination hA - literal_equation
  exact sub_eq_zero.mp (huv.mul_right_cancel (show _ = 0 * _ by simpa using hf))

private def innerFactor {R : Type*} [Ring R] (z : R) : R :=
  (1-z)^2 - z^3*(1+z)^2

private def discriminant {R : Type*} [Ring R] (z : R) : R := linearFactor z ^ 2 - 4*z^3

private theorem discriminant_factor {R : Type*} [CommRing R] (z : R) :
    discriminant z = (1-z^3) * innerFactor z := by
  unfold discriminant linearFactor innerFactor
  ring

private theorem inner_strict : StrictAntiOn (innerFactor : ℝ → ℝ) (Icc 0 (1/2)) := by
  intro x hx y hy hxy
  have hleft : (1-y)^2 < (1-x)^2 := by
    exact pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr (hy.2.trans (by norm_num))) (by decide)
  have hright : x^3*(1+x)^2 ≤ y^3*(1+y)^2 := by
    have hx0 := hx.1
    have hy0 := hy.1
    gcongr <;> positivity
  unfold innerFactor
  linarith

private theorem exists_radius :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ innerFactor r = 0 := by
  have hc : Continuous (innerFactor : ℝ → ℝ) := by unfold innerFactor; fun_prop
  have h0 : 0 < innerFactor (0 : ℝ) := by norm_num [innerFactor]
  have h1 : innerFactor (1/2 : ℝ) < 0 := by norm_num [innerFactor]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1/2)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (innerFactor (1/2 : ℝ)) (innerFactor (0 : ℝ)) from
      ⟨h1.le, h0.le⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, he⟩
  · rintro rfl
    exact h0.ne' he
  · rintro rfl
    exact h1.ne he

private theorem inner_reciprocal {d : ℝ} (hd : d ≠ 0) :
    innerFactor d⁻¹ = growthPolynomial d / d^5 := by
  unfold innerFactor growthPolynomial
  field_simp
  <;> ring

private theorem unique_growth_root {r : ℝ} (hr : 0 < r) (hr₁ : r < 1/2)
    (hroot : innerFactor r = 0) :
    ∃! d : ℝ, 2 < d ∧ growthPolynomial d = 0 := by
  have heq : innerFactor (r⁻¹)⁻¹ = growthPolynomial r⁻¹ / (r⁻¹)^5 :=
    inner_reciprocal (inv_ne_zero hr.ne')
  rw [inv_inv, hroot, eq_comm, div_eq_zero_iff] at heq
  have hd : 2 < r⁻¹ := by
    rw [← one_div, lt_div_iff₀ hr]
    linarith
  refine ⟨r⁻¹, ⟨hd, heq.resolve_right (pow_ne_zero _ (inv_ne_zero hr.ne'))⟩, ?_⟩
  intro d hd'
  have hd0 : 0 < d := by linarith [hd'.1]
  have hinv : d⁻¹ < 1/2 := by
    rw [← one_div, div_lt_iff₀ hd0]
    linarith [hd'.1]
  have hzero : innerFactor d⁻¹ = 0 := by rw [inner_reciprocal hd0.ne', hd'.2, zero_div]
  have he : d⁻¹ = r := inner_strict.injOn ⟨(inv_pos.mpr hd0).le, hinv.le⟩
    ⟨hr.le, hr₁.le⟩ (hzero.trans hroot.symm)
  exact inv_injective (by simpa using he)

private theorem only_discriminant_zero {r : ℝ} (hr : 0 < r) (hr₁ : r < 1/2)
    (hroot : innerFactor r = 0) {z : ℂ} (hz : ‖z‖ ≤ r)
    (hzero : discriminant z = 0) : z = (r : ℂ) := by
  have hs : ‖z‖ < 1 := by linarith
  have hin : innerFactor z = 0 := by
    rw [discriminant_factor, mul_eq_zero, sub_eq_zero] at hzero
    refine hzero.resolve_left ?_
    intro he
    have hpow : ‖z‖ ^ 3 < (1 : ℝ) := by
      simpa using pow_lt_pow_left₀ hs (norm_nonneg z) (by decide : 3 ≠ 0)
    rw [← norm_pow, ← he, norm_one] at hpow
    exact (lt_irrefl _ hpow)
  have he : ‖1-z‖^2 = ‖z‖^3 * ‖1+z‖^2 := by
    simpa only [norm_mul, norm_pow] using congrArg norm (sub_eq_zero.mp hin)
  have hlow : 1-‖z‖ ≤ ‖(1 : ℂ)-z‖ := by simpa using (norm_sub_norm_le (1 : ℂ) z)
  have hhigh : ‖(1 : ℂ)+z‖ ≤ 1+‖z‖ := by simpa using norm_add_le (1 : ℂ) z
  have hlow₂ : (1-‖z‖)^2 ≤ ‖(1 : ℂ)-z‖^2 := by gcongr
  have hhigh₂ : ‖z‖^3 * ‖(1 : ℂ)+z‖^2 ≤ ‖z‖^3 * (1+‖z‖)^2 := by
    gcongr
  have hsroot : ‖z‖ = r := by
    by_contra hne
    have hh := inner_strict ⟨norm_nonneg z, by linarith⟩ ⟨hr.le, hr₁.le⟩
      (lt_of_le_of_ne hz hne)
    rw [hroot] at hh
    unfold innerFactor at hh
    linarith
  have heq : ‖(1 : ℂ)-z‖^2 = (1-‖z‖)^2 := by
    have hh : (1-‖z‖)^2 = ‖z‖^3 * (1+‖z‖)^2 := by
      rw [hsroot]
      exact sub_eq_zero.mp hroot
    linarith
  have hre : z.re = ‖z‖ := by
    rw [Complex.sq_norm, Complex.normSq_apply] at heq
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at heq
    have hsq := Complex.sq_norm z
    rw [Complex.normSq_apply] at hsq
    nlinarith
  have him : z.im = 0 := by
    have hsq := Complex.sq_norm z
    rw [Complex.normSq_apply, hre] at hsq
    nlinarith
  apply Complex.ext
  · simpa using hre.trans hsroot
  · simpa using him

private def reducedDiscriminant {R : Type*} [Ring R] (r u : R) : R :=
  (1-(r*u)^3) *
    (2*r - r^2*(1+u) + r^3*(1+u+u^2) + 2*r^4*(1+u+u^2+u^3) +
      r^5*(1+u+u^2+u^3+u^4))

private theorem reduced_factor {R : Type*} [CommRing R] (r u : R)
    (hr : innerFactor r = 0) :
    (1-u) * reducedDiscriminant r u = discriminant (r*u) := by
  rw [discriminant_factor]
  unfold reducedDiscriminant innerFactor at *
  have h : (1-u) *
      (2*r - r^2*(1+u) + r^3*(1+u+u^2) + 2*r^4*(1+u+u^2+u^3) +
        r^5*(1+u+u^2+u^3+u^4)) = (1-r*u)^2 - (r*u)^3*(1+r*u)^2 := by
    linear_combination -hr
  rw [mul_left_comm, h]

private theorem reduced_positive {r x : ℝ} (hr : 0 < r) (hr₁ : r < 1/2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < reducedDiscriminant r x := by
  have hprod : r*x ≤ r := by simpa using mul_le_mul_of_nonneg_left hx.2 hr.le
  have hp : (r*x)^3 < (1 : ℝ) := by
    simpa using pow_lt_pow_left₀ (show r*x < 1 by linarith) (mul_nonneg hr.le hx.1) (by decide : 3 ≠ 0)
  have hbase : 0 < 2*r-r^2*(1+x) := by
    have hm := mul_le_mul_of_nonneg_left (show 1+x ≤ 2 by linarith [hx.2])
      (sq_nonneg r)
    nlinarith [mul_pos hr (show 0 < 1-r by linarith)]
  have hx0 := hx.1
  exact mul_pos (sub_pos.mpr hp) (by positivity)

private theorem reduced_zero_free {r : ℝ} (hr : 0 < r) (hr₁ : r < 1/2)
    (hroot : innerFactor r = 0) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    reducedDiscriminant (r : ℂ) u ≠ 0 := by
  intro hz
  have hh : innerFactor (r : ℂ) = 0 := by
    unfold innerFactor at hroot ⊢
    exact_mod_cast hroot
  have hdis := reduced_factor (r : ℂ) u hh
  rw [hz, mul_zero] at hdis
  have hnorm : ‖(r : ℂ)*u‖ ≤ r := by
    rw [norm_mul, Complex.norm_of_nonneg hr.le]
    simpa using mul_le_mul_of_nonneg_left hu hr.le
  have he := only_discriminant_zero hr hr₁ hroot hnorm hdis.symm
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hu₁ : u = 1 := mul_left_cancel₀ hrc (by simpa using he)
  subst u
  have hhpos : reducedDiscriminant r 1 ≠ 0 := (reduced_positive hr hr₁ (by simp)).ne'
  apply hhpos
  unfold reducedDiscriminant at hz ⊢
  exact_mod_cast hz

private theorem amplitude_squared {r d : ℝ} (hr : 0 < r) (hd : 2 < d)
    (hrd : r = d⁻¹) (hp : growthPolynomial d = 0) :
    reducedDiscriminant r 1 = 4*r^6*(d^4 - 2*d^3 + 5*d^2 + d) := by
  subst r
  unfold reducedDiscriminant
  have hd0 : d ≠ 0 := by linarith
  rw [show (1 - (d⁻¹ * 1)^3) * (2*d⁻¹ - (d⁻¹)^2*(1+1) +
      (d⁻¹)^3*(1+1+1^2) + 2*(d⁻¹)^4*(1+1+1^2+1^3) +
      (d⁻¹)^5*(1+1+1^2+1^3+1^4)) =
      ((d^3-1)*(2*d^4-2*d^3+3*d^2+8*d+5)) / d^8 by
        field_simp
        <;> ring]
  have h : (d^3-1)*(2*d^4-2*d^3+3*d^2+8*d+5) =
      4*d^2*(d^4-2*d^3+5*d^2+d) := by
    unfold growthPolynomial at hp
    linear_combination (2*d^2-2*d+5)*hp
  rw [h]
  field_simp
  <;> ring

private theorem analytic_root {r : ℝ} (hr : 0 < r) (hr₁ : r < 1/2)
    (hroot : innerFactor r = 0) :
    ∃ (R : ℝ≥0) (H : ℂ → ℂ), 1 < R ∧
      DifferentiableOn ℂ H (Metric.closedBall 0 R) ∧ H 0 = 1 ∧
      (∀ z, H z ^ 2 = reducedDiscriminant (r : ℂ) z) ∧
      H 1 = (Real.sqrt (reducedDiscriminant r 1) : ℂ) := by
  let G := reducedDiscriminant (r : ℂ)
  have hG : Continuous G := by
    unfold G reducedDiscriminant
    fun_prop
  let U := {z : ℂ | G z ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hG continuous_const
  have hclosed : Metric.closedBall (0 : ℂ) 1 ⊆ U := by
    intro z hz
    exact reduced_zero_free hr hr₁ hroot (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU hclosed
  rw [thickening_closedBall hδ zero_le_one] at hsub
  let V := Metric.ball (0 : ℂ) (δ+1)
  have hV : IsOpen V := Metric.isOpen_ball
  have hV0 : (0 : ℂ) ∈ V := Metric.mem_ball_self (by linarith)
  letI : ContractibleSpace V := (convex_ball (0 : ℂ) _).contractibleSpace ⟨0, hV0⟩
  have hVs : IsSimplyConnected V := show SimplyConnectedSpace V from inferInstance
  obtain ⟨F, hFc, hF⟩ := Complex.exists_continuousOn_pow_eq hVs hV hG.continuousOn
    (show 0 ∉ G '' V from by
      rintro ⟨z, hz, hzero⟩
      exact (hsub hz) hzero)
    two_ne_zero
  have hrC : innerFactor (r : ℂ) = 0 := by
    unfold innerFactor at hroot ⊢
    exact_mod_cast hroot
  have hG0 : G 0 = 1 := by
    simpa [G, discriminant, linearFactor] using reduced_factor (r : ℂ) 0 hrC
  let H : ℂ → ℂ := fun z => F 0 * F z
  have hc : ContinuousOn H V := hFc.const_mul _
  have hh0 : H 0 = 1 := by simpa [H, pow_two, hG0] using hF 0
  have hsq : ∀ z, H z ^ 2 = G z := by
    intro z
    rw [show H z = F 0 * F z from rfl, mul_pow, hF, hG0, one_mul, hF]
  have hd : DifferentiableOn ℂ H V := by
    intro w hw
    have hGw : DifferentiableAt ℂ G w := by
      unfold G reducedDiscriminant
      fun_prop
    have hwne : H w ≠ 0 := by
      intro he
      apply hsub hw
      rw [← hsq, he]
      norm_num
    have hsum : H w + H w ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero hwne
    have hcont : ContinuousAt (fun z => H z + H w) w :=
      ((hc w hw).continuousAt (hV.mem_nhds hw)).add continuousAt_const
    have hpunct : 𝓝[≠] w ≤ 𝓝 w := nhdsWithin_le_nhds
    have hslope := hGw.hasDerivAt.tendsto_slope.div (hcont.tendsto.mono_left hpunct) hsum
    apply DifferentiableAt.differentiableWithinAt
    apply HasDerivAt.differentiableAt (f' := deriv G w / (H w + H w))
    apply hasDerivAt_iff_tendsto_slope.mpr
    have hnear : ∀ᶠ z in 𝓝[≠] w, H z + H w ≠ 0 :=
      hpunct (hcont.tendsto (isOpen_ne.mem_nhds hsum))
    apply hslope.congr'
    filter_upwards [hnear] with z hz
    have he : G z - G w = (H z-H w)*(H z+H w) := by
      rw [← hsq, ← hsq]
      ring
    change slope G w z / (H z + H w) = slope H w z
    rw [slope_def_field, slope_def_field, he]
    field_simp
  have hreal (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      (H (x : ℂ)).re ≠ 0 ∧ (H (x : ℂ)).im = 0 := by
    have hpos := reduced_positive hr hr₁ hx
    have he : H (x : ℂ) ^ 2 = ((reducedDiscriminant r x : ℝ) : ℂ) := by
      calc
        _ = G (x : ℂ) := hsq _
        _ = _ := by unfold G reducedDiscriminant; push_cast; rfl
    have hre : (H (x : ℂ) ^ 2).re = reducedDiscriminant r x := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re he
    have him : (H (x : ℂ) ^ 2).im = 0 := by
      simpa only [Complex.ofReal_im] using congrArg Complex.im he
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    have hrne : (H (x : ℂ)).re ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul, zero_sub] at hre
      nlinarith [sq_nonneg (H (x : ℂ)).im]
    have hh : 2*(H (x : ℂ)).re*(H (x : ℂ)).im = 0 := by linarith
    exact ⟨hrne, (mul_eq_zero.mp hh).resolve_left (mul_ne_zero two_ne_zero hrne)⟩
  have hreal_pos : 0 < (H 1).re := by
    by_contra! hn
    have hcont : ContinuousOn (fun x : ℝ => (H (x : ℂ)).re) (Icc 0 1) := by
      apply Complex.continuous_re.comp_continuousOn
      refine hc.comp Complex.continuous_ofReal.continuousOn ?_
      intro x hx
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hx.1]
      linarith [hx.2]
    obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc' zero_le_one hcont
      (show (0 : ℝ) ∈ Icc (H (1 : ℂ)).re (H (0 : ℂ)).re from ⟨hn, by simp [hh0]⟩)
    exact (hreal x hx).1 hzero
  have hsqrt : H 1 = (Real.sqrt (reducedDiscriminant r 1) : ℂ) := by
    obtain ⟨_, him⟩ := hreal 1 (by simp)
    have him' : (H 1).im = 0 := by simpa using him
    have hval : (H 1).re ^ 2 = reducedDiscriminant r 1 := by
      have he : H 1 ^ 2 = ((reducedDiscriminant r 1 : ℝ) : ℂ) := calc
        _ = G 1 := hsq _
        _ = _ := by unfold G reducedDiscriminant; push_cast; rfl
      simpa only [pow_two, Complex.mul_re, him', mul_zero, sub_zero, Complex.ofReal_re]
        using congrArg Complex.re he
    apply Complex.ext
    · simpa [← hval] using (Real.sqrt_sq hreal_pos.le).symm
    · simpa using him'
  let R : ℝ≥0 := ⟨1+δ/2, by linarith⟩
  refine ⟨R, H, ?_, hd.mono ?_, hh0, hsq, hsqrt⟩
  · change 1 < 1+δ/2
    linarith
  · intro z hz
    change dist z 0 < δ+1
    have hz' := Metric.mem_closedBall.mp hz
    change dist z 0 ≤ 1+δ/2 at hz'
    linarith

private noncomputable def weight (n : ℕ) : ℝ := ((n : ℝ)+1) ^ (3/2 : ℝ)

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem central_binomial_limit :
    Tendsto (fun n : ℕ => Real.sqrt n * (n.centralBinom : ℝ) / 4^n)
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hn₂ : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    exact tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hl := (hs.comp hn₂).div (hs.pow 2) (pow_ne_zero _ hsqrt.ne')
  rw [show Real.sqrt Real.pi / Real.sqrt Real.pi^2 = 1 / Real.sqrt Real.pi by
    field_simp] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := n
  let e : ℝ := Real.exp 1
  have hx : 0 < x := hn'
  have he : 0 < e := Real.exp_pos _
  have hxn : 0 < x / e := div_pos hx he
  have hff : (n.centralBinom : ℝ) * (n.factorial : ℝ)^2 = ((2*n).factorial : ℝ) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact_mod_cast (show n.centralBinom * n.factorial ^ 2 = (2*n).factorial by
      simpa [Nat.centralBinom, pow_two, two_mul, mul_assoc] using
        Nat.add_choose_mul_factorial_mul_factorial n n)
  unfold Stirling.stirlingSeq
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  change ((2*n).factorial : ℝ) /
    (Real.sqrt (2*(2*x)) * ((2*x)/e)^(2*n)) /
      ((n.factorial : ℝ) / (Real.sqrt (2*x) * (x/e)^n))^2 = _
  rw [← hff, show 2*(2*x) = 4*x by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  rw [show 2*x/e = 2*(x/e) by ring, mul_pow,
    show (2 : ℝ) ^ (2*n) = 4^n by rw [pow_mul]; norm_num,
    show (x/e) ^ (2*n) = ((x/e)^n)^2 by rw [Nat.mul_comm, pow_mul]]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsx₂ : 0 < Real.sqrt (2*x) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hfac, hx.ne', hsx.ne', hsx₂.ne', hxn.ne']
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  dsimp only [x]
  ring

private noncomputable def binomialRoot (R : Type*) [CommRing R] [Algebra ℝ R] :
    PowerSeries R :=
  1 - C (algebraMap ℝ R (1/2)) * X * rescale (algebraMap ℝ R (1/4)) (catalans R)

private theorem binomial_root_sq {R : Type*} [CommRing R] [Algebra ℝ R] :
    binomialRoot R ^ 2 = 1 - X := by
  let k := rescale (algebraMap ℝ R (1/4)) (catalans R)
  have hk : k ^ 2 * (C (algebraMap ℝ R (1/4)) * X) + 1 = k := by
    simpa [k, rescale_X] using
      congrArg (rescale (algebraMap ℝ R (1/4))) (catalans_eq (R := R))
  have hc : C (algebraMap ℝ R (1/2)) ^ 2 = C (algebraMap ℝ R (1/4)) := by
    rw [← map_pow, ← map_pow]
    norm_num
  have hh : 2 * C (algebraMap ℝ R (1/2)) = 1 := by
    rw [← map_ofNat (C (R := R)) 2, ← map_mul, ← map_ofNat (algebraMap ℝ R) 2, ← map_mul]
    norm_num
  change (1 - C (algebraMap ℝ R (1/2)) * X * k)^2 = 1-X
  calc
    _ = 1 - (2 * C (algebraMap ℝ R (1/2))) * X * k +
        C (algebraMap ℝ R (1/2))^2 * X^2 * k^2 := by ring
    _ = 1 - X := by
      rw [hc, hh]
      linear_combination X * hk

private theorem binomial_coeff_succ (n : ℕ) :
    coeff (n+1) (binomialRoot ℝ) = -(n.centralBinom : ℝ) / (2*(n+1)*4^n) := by
  have hc : ((n+1 : ℕ) : ℝ) * (catalan n : ℝ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  unfold binomialRoot
  rw [map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_sub, mul_assoc,
    coeff_C_mul, coeff_succ_X_mul, coeff_rescale]
  simp only [catalans, coeff_map, catalanSeries_coeff, Algebra.algebraMap_self_apply]
  change -(1/2 * ((1/4)^n * (catalan n : ℝ))) = _
  push_cast at hc
  rw [← hc, div_pow]
  field_simp
  <;> ring

private theorem binomial_coeff {m : ℕ} (hm : 0 < m) :
    coeff m (binomialRoot ℝ) = -(m.centralBinom : ℝ) / (4^m*(2*m-1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [binomial_coeff_succ]
  have hc : ((n+1 : ℕ) : ℝ) * ((n+1).centralBinom : ℝ) =
      2*(2*n+1)*(n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  push_cast at hc ⊢
  change -((n.centralBinom : ℝ)) / (2*((n : ℝ)+1)*4^n) =
    -(((n+1).centralBinom : ℝ)) / (4^(n+1)*(2*((n : ℝ)+1)-1))
  have hp : 0 < 2*(n : ℝ)+1 := by positivity
  have hn : 0 < (n : ℝ)+1 := by positivity
  rw [pow_succ, show 2*((n : ℝ)+1)-1 = 2*n+1 by ring]
  field_simp [hp.ne', hn.ne']
  nlinarith only [hc]

private theorem binomial_limit :
    Tendsto (fun n : ℕ => weight n * coeff n (binomialRoot ℝ))
      atTop (𝓝 (-1 / (2 * Real.sqrt Real.pi))) := by
  have hzero := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hplus : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ (3/2 : ℝ)) atTop (𝓝 1) := by
    simpa using (hzero.const_add 1).rpow_const (p := (3/2 : ℝ)) (by norm_num)
  have hminus : Tendsto (fun n : ℕ => 2 - 1/(n : ℝ)) atTop (𝓝 2) := by
    simpa using hzero.const_sub 2
  have h := central_binomial_limit.neg.mul (hplus.div hminus (by norm_num))
  rw [show -(1 / Real.sqrt Real.pi) * (1 / 2) = -1 / (2 * Real.sqrt Real.pi) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₂ : 0 < 2*(n : ℝ)-1 := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsplit : (n : ℝ)+1 = (n : ℝ)*(1 + 1/(n : ℝ)) := by field_simp
  have hpow : (n : ℝ) ^ (3/2 : ℝ) = n * Real.sqrt n := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hn', Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [weight, binomial_coeff hn, hsplit, Real.mul_rpow hn'.le (by positivity), hpow]
  have hden : 0 < (2 : ℝ)-1/n := by
    rw [show (2 : ℝ)-1/n = (2*n-1)/n by field_simp]
    positivity
  change -(Real.sqrt n * (n.centralBinom : ℝ) / 4^n) *
      ((1+1/(n : ℝ))^(3/2 : ℝ) / (2-1/(n : ℝ))) = _
  generalize (1+1/(n : ℝ))^(3/2 : ℝ) = k
  rw [show 2 - 1/(n : ℝ) = (2*n-1)/n by field_simp]
  field_simp [hn'.ne', hn₂.ne']
  <;> ring

private theorem weight_forward_ratio (j : ℕ) :
    Tendsto (fun n : ℕ => weight (n+j) / weight n) atTop (𝓝 1) := by
  have hz := (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hh : Tendsto (fun n : ℕ => (1 + j/((n+1 : ℕ) : ℝ)) ^ (3/2 : ℝ))
      atTop (𝓝 1) := by
    simpa [Function.comp_apply] using (hz.const_add 1).rpow_const (p := (3/2 : ℝ)) (by norm_num)
  apply hh.congr
  intro n
  have hn : 0 < (n : ℝ)+1 := by positivity
  simp only [weight, Nat.cast_add, Nat.cast_one]
  rw [← Real.div_rpow (by positivity) hn.le]
  congr 1
  field_simp
  ring

private theorem weight_ratio_bound {n j : ℕ} (hj : j ≤ n) :
    weight n / weight (n-j) ≤ ((j : ℝ)+1)^2 := by
  have hden : 0 < ((n-j : ℕ) : ℝ)+1 := by positivity
  have he : (n : ℝ)+1 ≤ ((n-j : ℕ) : ℝ)+1 + ((n-j : ℕ) : ℝ)*j+j := by
    rw [Nat.cast_sub hj]
    have hh : 0 ≤ ((n : ℝ)-j)*j := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) (by positivity)
    linarith
  have hle : ((n : ℝ)+1) / (((n-j : ℕ) : ℝ)+1) ≤ (j : ℝ)+1 := by
    apply (div_le_iff₀ hden).2
    linarith
  unfold weight
  rw [← Real.div_rpow (by positivity) hden.le]
  calc
    _ ≤ ((j : ℝ)+1) ^ (3/2 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
    _ ≤ ((j : ℝ)+1)^2 := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le <;> norm_num

private theorem convolution_limit {h b : ℕ → ℂ} {K : ℂ} {q M : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hM : 0 ≤ M)
    (hh : ∀ j, ‖h j‖ ≤ M*q^j)
    (hb : Tendsto (fun m : ℕ => (weight m : ℂ)*b m) atTop (𝓝 K)) :
    Tendsto (fun m : ℕ => (weight m : ℂ) *
      ∑ j ∈ range (m+1), h j * b (m-j)) atTop (𝓝 ((∑' j, h j)*K)) := by
  obtain ⟨C, hC, hCbound⟩ :=
    (Metric.isBounded_range_of_tendsto _ hb).exists_pos_norm_le
  let f (m j : ℕ) : ℂ := if j ≤ m then (weight m : ℂ)*(h j*b (m-j)) else 0
  have hs : Summable (fun j : ℕ => M*C*(((j : ℝ)+1)^2*q^j)) := by
    have hg := summable_norm_pow_mul_geometric_of_norm_lt_one 2
      (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq.le])
    have hg' := ((summable_nat_add_iff 1).2 hg).div_const q
    convert hg'.mul_left (M*C) using 1
    ext j
    rw [Nat.cast_add, Nat.cast_one, Real.norm_of_nonneg (by positivity),
      show q^(j+1) = q^j*q from pow_succ _ _]
    field_simp
    <;> ring
  have hf : ∀ j : ℕ, Tendsto (fun m : ℕ => f m j) atTop (𝓝 (h j*K)) := by
    intro j
    have ht := (weight_forward_ratio j).comp (tendsto_sub_atTop_nat j)
    have ht' := (Complex.continuous_ofReal.tendsto 1).comp ht
    have hp := (hb.comp (tendsto_sub_atTop_nat j)).mul ht'
    simp only [Complex.ofReal_one, mul_one] at hp
    apply (hp.const_mul (h j)).congr'
    filter_upwards [eventually_ge_atTop j] with m hm
    simp only [f, ite_eq_left hm, Function.comp_apply, Nat.sub_add_cancel hm, Complex.ofReal_div]
    have hne : (weight (m-j) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos (m-j)).ne'
    field_simp
    <;> ring
  have hdom : ∀ᶠ m in (atTop : Filter ℕ), ∀ j, ‖f m j‖ ≤ M*C*(((j : ℝ)+1)^2*q^j) := by
    filter_upwards with m j
    by_cases hj : j ≤ m
    · have he : f m j = h j * (((weight m / weight (m-j) : ℝ) : ℂ) *
          ((weight (m-j) : ℂ)*b (m-j))) := by
        simp only [f, ite_eq_left hj, Complex.ofReal_div]
        have hne : (weight (m-j) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos (m-j)).ne'
        field_simp
        <;> ring
      rw [he, norm_mul, norm_mul, Complex.norm_of_nonneg (by
        exact div_nonneg (weight_pos m).le (weight_pos (m-j)).le)]
      calc
        _ ≤ (M*q^j) * (((j : ℝ)+1)^2 * C) := by
          exact mul_le_mul (hh j)
            (mul_le_mul (weight_ratio_bound hj) (hCbound _ (Set.mem_range_self (m-j)))
              (norm_nonneg _) (sq_nonneg _))
            (mul_nonneg (div_nonneg (weight_pos m).le (weight_pos (m-j)).le) (norm_nonneg _))
            (mul_nonneg hM (pow_nonneg hq.le _))
        _ = _ := by ring
    · simp only [f, ite_eq_right hj, norm_zero]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence hs hf hdom
  rw [tsum_mul_right] at ht
  apply ht.congr
  intro m
  rw [tsum_eq_sum (s := range (m+1)) (fun j hj => by
    simp [f, show ¬ j ≤ m by simpa [Nat.lt_succ_iff] using hj]), Finset.mul_sum]
  exact sum_congr rfl (fun j hj => ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj)))

private def Expands (A : PowerSeries ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
    Summable (fun n => ‖coeff n A * z^n‖) ∧ HasSum (fun n => coeff n A * z^n) (f z)

private theorem Expands.mul {A B : PowerSeries ℂ} {f g : ℂ → ℂ}
    (hf : Expands A f) (hg : Expands B g) :
    Expands (A*B) (fun z => f z * g z) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  refine ⟨min r s, lt_min hr hs, fun z hz => ?_⟩
  obtain ⟨hf₁, hf₂⟩ := hf z (lt_min_iff.mp hz).1
  obtain ⟨hg₁, hg₂⟩ := hg z (lt_min_iff.mp hz).2
  have he (n : ℕ) : coeff n (A*B) * z^n =
      ∑ ij ∈ Finset.antidiagonal n, (coeff ij.1 A*z^ij.1)*(coeff ij.2 B*z^ij.2) := by
    rw [coeff_mul, sum_mul]
    refine sum_congr rfl fun ij h => ?_
    rw [← Finset.mem_antidiagonal.mp h, pow_add]
    ring
  simp only [he]
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hf₁ hg₁
  refine ⟨h, ?_⟩
  rw [← hf₂.tsum_eq, ← hg₂.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf₁ hg₁]
  exact h.of_norm.hasSum

private theorem Expands.add {A B : PowerSeries ℂ} {f g : ℂ → ℂ}
    (hf : Expands A f) (hg : Expands B g) :
    Expands (A+B) (fun z => f z + g z) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  refine ⟨min r s, lt_min hr hs, fun z hz => ?_⟩
  obtain ⟨hf₁, hf₂⟩ := hf z (lt_min_iff.mp hz).1
  obtain ⟨hg₁, hg₂⟩ := hg z (lt_min_iff.mp hz).2
  simp only [map_add, add_mul]
  exact ⟨(hf₁.add hg₁).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _),
    hf₂.add hg₂⟩

private theorem Expands.sub {A B : PowerSeries ℂ} {f g : ℂ → ℂ}
    (hf : Expands A f) (hg : Expands B g) :
    Expands (A-B) (fun z => f z - g z) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  refine ⟨min r s, lt_min hr hs, fun z hz => ?_⟩
  obtain ⟨hf₁, hf₂⟩ := hf z (lt_min_iff.mp hz).1
  obtain ⟨hg₁, hg₂⟩ := hg z (lt_min_iff.mp hz).2
  simp only [map_sub, sub_mul]
  exact ⟨(hf₁.add hg₁).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _),
    hf₂.sub hg₂⟩

private theorem expands_X_pow (k : ℕ) (c : ℂ) :
    Expands (C c * X^k) (fun z => c*z^k) := by
  refine ⟨1, zero_lt_one, fun z hz => ?_⟩
  have he : ∀ n : ℕ, n ≠ k → coeff n (C c * X^k) * z^n = 0 := by
    intro n hn
    simp [coeff_C_mul, coeff_X_pow, hn]
  refine ⟨summable_of_ne_finset_zero (s := {k}) (by simpa using he), ?_⟩
  simpa [coeff_C_mul, coeff_X_pow] using hasSum_single k he

private theorem Expands.unique {A B : PowerSeries ℂ} {f : ℂ → ℂ}
    (hf : Expands A f) (hg : Expands B f) : A = B := by
  have hasExpansion (D : PowerSeries ℂ) (hd : Expands D f) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n D)) 0 := by
    obtain ⟨r, hr, hd⟩ := hd
    let s : ℝ≥0 := ⟨r/2, by positivity⟩
    have hs : (0 : ℝ≥0) < s := by change 0 < r/2; positivity
    have hsr : (s : ℝ) < r := by change r/2 < r; linarith
    let p := FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n D)
    have hsum := (hd (Complex.ofReal (s : ℝ)) (by
      rwa [Complex.norm_of_nonneg (show (0 : ℝ) ≤ (s : ℝ) from s.2)])).1
    have hp : (s : ℝ≥0∞) ≤ p.radius := by
      apply p.le_radius_of_summable_norm
      simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_of_nonneg s.2] using hsum
    refine ⟨s, hp, by exact_mod_cast hs, ?_⟩
    intro z hz
    have hz' : ‖z‖ < (s : ℝ) := by simpa [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hz
    simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      (hd z (hz'.trans hsr)).2
  have h := (hasExpansion A hf).eq_formalMultilinearSeries (hasExpansion B hg)
  exact PowerSeries.ext fun n => congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).1 h) n

private theorem Expands.pow {A : PowerSeries ℂ} {f : ℂ → ℂ}
    (hf : Expands A f) (n : ℕ) : Expands (A^n) (fun z => f z^n) := by
  induction n with
  | zero => simpa using expands_X_pow 0 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem reduced_series_expands (r : ℂ) :
    Expands (reducedDiscriminant (C r : PowerSeries ℂ) X) (reducedDiscriminant r) := by
  have hc (z : ℂ) : Expands (C z) (fun _ => z) := by simpa using expands_X_pow 0 z
  have hx : Expands (X : PowerSeries ℂ) (fun z => z) := by simpa using expands_X_pow 1 1
  have h1 : Expands (1 : PowerSeries ℂ) (fun _ => 1) := by simpa using hc 1
  have h2 : Expands (2 : PowerSeries ℂ) (fun _ => 2) := by
    rw [← map_ofNat (C (R := ℂ))]
    exact hc 2
  have hr := hc r
  have hprefix := h1.sub ((hr.mul hx).pow 3)
  have hsum₁ := h1.add hx
  have hsum₂ := hsum₁.add (hx.pow 2)
  have hsum₃ := hsum₂.add (hx.pow 3)
  have hsum₄ := hsum₃.add (hx.pow 4)
  have hbase := (h2.mul hr).sub ((hr.pow 2).mul hsum₁)
  have hterm₃ := (hr.pow 3).mul hsum₂
  have hterm₄ := (h2.mul (hr.pow 4)).mul hsum₃
  have hterm₅ := (hr.pow 5).mul hsum₄
  exact hprefix.mul (((hbase.add hterm₃).add hterm₄).add hterm₅)

private theorem analytic_coefficients {r : ℝ} (hr : 0 < r) (hr₁ : r < 1/2)
    (hroot : innerFactor r = 0) :
    ∃ (h : ℕ → ℂ) (q M : ℝ), 0 < q ∧ q < 1 ∧ 0 ≤ M ∧
      (∀ n, ‖h n‖ ≤ M*q^n) ∧ h 0 = 1 ∧
      (∑' n, h n) = (Real.sqrt (reducedDiscriminant r 1) : ℂ) ∧
      (PowerSeries.mk h)^2 = reducedDiscriminant (C (r : ℂ)) X := by
  obtain ⟨R, H, hR, hdiff, hH0, hHsq, hH1⟩ := analytic_root hr hr₁ hroot
  have hp := hdiff.hasFPowerSeriesOnBall (zero_lt_one.trans hR)
  let p := cauchyPowerSeries H 0 R
  let h := p.coeff
  have hexp : Expands (PowerSeries.mk h) H := by
    refine ⟨R, by exact_mod_cast zero_lt_one.trans hR, fun z hz => ?_⟩
    have hz' : z ∈ Metric.eball (0 : ℂ) R := by
      simpa [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    have hs := hp.hasSum (by simpa only [zero_add] using hz')
    have hnorm := p.summable_norm_apply (Metric.eball_subset_eball hp.r_le hz')
    simpa only [coeff_mk, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
      zero_add, mul_comm] using And.intro hnorm hs
  obtain ⟨s, hs, hsR⟩ := exists_between hR
  have hsr : (s : ℝ≥0∞) < p.radius := (ENNReal.coe_lt_coe.mpr hsR).trans_le hp.r_le
  obtain ⟨M, hM, hb⟩ := p.norm_mul_pow_le_of_lt_radius hsr
  have hsreal : (1 : ℝ) < s := by exact_mod_cast hs
  have hspos := zero_lt_one.trans hsreal
  refine ⟨h, (s : ℝ)⁻¹, M, inv_pos.mpr hspos, ?_, hM.le, ?_, ?_, ?_, ?_⟩
  · simpa [← one_div] using (div_lt_iff₀ hspos).2 (by simpa using hsreal : (1 : ℝ) < 1*s)
  · intro n
    have he : ‖h n‖ ≤ ‖p n‖ := by
      change ‖p n (fun _ => 1)‖ ≤ ‖p n‖
      have hm := (p n).le_opNorm (fun _ => (1 : ℂ))
      simpa only [norm_one, prod_const_one, mul_one] using hm
    rw [inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hspos _)).2
      ((mul_le_mul_of_nonneg_right he (by positivity)).trans (hb n))
  · change p 0 (fun _ => 1) = 1
    exact (hp.coeff_zero (fun _ => (1 : ℂ))).trans hH0
  · have hz : (1 : ℂ) ∈ Metric.eball (0 : ℂ) R := by
      simpa [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hR
    have hh := hp.hasSum (by simpa only [zero_add] using hz)
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul, zero_add, hH1] using
      hh.tsum_eq
  · apply Expands.unique (f := reducedDiscriminant (r : ℂ)) _ (reduced_series_expands _)
    obtain ⟨t, ht, hh⟩ := hexp.mul hexp
    refine ⟨t, ht, fun z hz => ?_⟩
    simpa [pow_two, ← hHsq z] using hh z hz

private noncomputable def sqrtDiscriminant : PowerSeries ℝ :=
  linearFactor X - C 2 * X^3 * generatingFunction

private theorem sqrt_discriminant_sq : sqrtDiscriminant^2 = discriminant (X : PowerSeries ℝ) := by
  unfold sqrtDiscriminant discriminant
  rw [map_ofNat]
  linear_combination 4*X^3*literal_equation

private theorem map_binomialRoot : (binomialRoot ℝ).map Complex.ofRealHom = binomialRoot ℂ := by
  have hmap : (catalans ℝ).map Complex.ofRealHom = catalans ℂ := by
    unfold catalans
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp]
    congr 1
  simp only [binomialRoot, map_sub, map_one, map_mul, map_C, map_X]
  rw [← rescale_map, hmap]
  rfl

private theorem scaled_sqrt {r : ℝ} (hroot : innerFactor r = 0) {h : ℕ → ℂ}
    (h0 : h 0 = 1) (hsq : (PowerSeries.mk h)^2 = reducedDiscriminant (C (r : ℂ)) X) :
    (rescale r sqrtDiscriminant).map Complex.ofRealHom = PowerSeries.mk h * binomialRoot ℂ := by
  let T := (rescale r sqrtDiscriminant).map Complex.ofRealHom
  let U := PowerSeries.mk h * binomialRoot ℂ
  have ht : T^2 = discriminant ((C (r : ℂ) : PowerSeries ℂ)*X) := by
    have hh := congrArg (PowerSeries.map Complex.ofRealHom)
      (congrArg (rescale r) sqrt_discriminant_sq)
    simpa [T, discriminant, linearFactor, rescale_X, map_ofNat] using hh
  have hrF : innerFactor (C (r : ℂ) : PowerSeries ℂ) = 0 := by
    have hrC : innerFactor (r : ℂ) = 0 := by
      unfold innerFactor at hroot ⊢
      exact_mod_cast hroot
    simpa [innerFactor] using congrArg (C (R := ℂ)) hrC
  have hu : U^2 = discriminant ((C (r : ℂ) : PowerSeries ℂ)*X) := by
    unfold U
    rw [mul_pow, hsq, binomial_root_sq, mul_comm, reduced_factor _ _ hrF]
  have hunit : IsUnit (T+U) := by
    rw [isUnit_iff_constantCoeff]
    have ht0 : constantCoeff T = 1 := by
      rw [show T = (rescale r sqrtDiscriminant).map Complex.ofRealHom from rfl,
        ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply]
      simp [sqrtDiscriminant, linearFactor]
    have hu0 : constantCoeff U = 1 := by simp [U, binomialRoot, h0]
    rw [map_add, ht0, hu0]
    exact IsUnit.mk0 _ (by norm_num)
  have hzero : (T-U)*(T+U) = 0 := by linear_combination ht-hu
  exact sub_eq_zero.mp (hunit.mul_right_cancel (show _ = 0 * _ by simpa using hzero))

private theorem sqrt_coefficient {r : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    coeff (n+3) (rescale r sqrtDiscriminant) = - (2*r^(n+3)*a n) := by
  have hm0 : n+3 ≠ 0 := by omega
  have hm1 : n+3 ≠ 1 := by omega
  have hm3 : n+3 ≠ 3 := by omega
  have hm4 : n+3 ≠ 4 := by omega
  rw [sqrtDiscriminant, mul_assoc (C 2)]
  simp only [coeff_rescale, map_sub, map_add, linearFactor, coeff_one, coeff_X,
    coeff_X_pow, hm0, hm1, hm3, hm4, ite_false, sub_zero, zero_add,
    mul_assoc (C 2), coeff_C_mul, coeff_X_pow_mul, zero_sub, a]
  ring

private theorem amplitude {r d : ℝ} (hr : 0 < r) (hr₁ : r < 1/2)
    (hd : 2 < d) (hrd : r = d⁻¹) (hp : growthPolynomial d = 0) :
    0 < quotedConstant d ∧
    Real.sqrt (reducedDiscriminant r 1) / (4*r^3*Real.sqrt Real.pi) = quotedConstant d := by
  have hpos := reduced_positive hr hr₁ (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
  have hsq := amplitude_squared hr hd hrd hp
  let q := d^4 - 2*d^3 + 5*d^2 + d
  have hq : 0 < q := by
    change reducedDiscriminant r 1 = (4*r^6)*q at hsq
    rw [hsq] at hpos
    exact pos_of_mul_pos_right hpos (by positivity : 0 ≤ (4 : ℝ)*r^6)
  have hsq' : reducedDiscriminant r 1 = (2*r^3)^2*q := by
    rw [hsq]
    unfold q
    ring
  unfold quotedConstant
  change 0 < Real.sqrt (q / Real.pi) / 2 ∧ _ = Real.sqrt (q / Real.pi) / 2
  refine ⟨by positivity, ?_⟩
  rw [hsq', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div hq.le Real.pi]
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  <;> ring

private theorem shift_normalization :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (3/2 : ℝ) / weight (n+3)) atTop (𝓝 1) := by
  have hz := (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp (tendsto_add_atTop_nat 4)
  have ho : Tendsto (fun n : ℕ => (1 - 4/(n+4 : ℝ)) ^ (3/2 : ℝ))
      atTop (𝓝 1) := by
    simpa [Function.comp_apply] using (hz.const_sub 1).rpow_const (p := (3/2 : ℝ)) (by norm_num)
  apply ho.congr
  intro n
  unfold weight
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp
  <;> ring

private theorem limit_at_root {d : ℝ} (hd : 2 < d) (hp : growthPolynomial d = 0) :
    0 < quotedConstant d ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (3/2 : ℝ) * a n / d^n) atTop (𝓝 (quotedConstant d)) := by
  let r := d⁻¹
  have hd0 : 0 < d := by linarith
  have hr : 0 < r := inv_pos.mpr hd0
  have hr₁ : r < 1/2 := by
    unfold r
    rw [← one_div, div_lt_iff₀ hd0]
    linarith
  have hrF : innerFactor r = 0 := by
    change innerFactor d⁻¹ = 0
    rw [inner_reciprocal hd0.ne', hp, zero_div]
  obtain ⟨h, q, M, hq, hq₁, hM, hbound, h0, hsum, hsq⟩ := analytic_coefficients hr hr₁ hrF
  have hscale := scaled_sqrt hrF h0 hsq
  have hb : Tendsto (fun n : ℕ => (weight n : ℂ) * coeff n (binomialRoot ℂ))
      atTop (𝓝 ((-1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ)) := by
    simpa only [← map_binomialRoot, coeff_map, show (Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal from rfl, Complex.ofReal_mul,
      Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp binomial_limit
  have hconv := convolution_limit hq hq₁ hM hbound hb
  rw [hsum] at hconv
  have hseries : Tendsto
      (fun n : ℕ => (weight n : ℂ) * coeff n ((rescale r sqrtDiscriminant).map Complex.ofRealHom))
      atTop (𝓝 ((Real.sqrt (reducedDiscriminant r 1) : ℂ) *
        ((-1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ))) := by
    simpa only [hscale, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => h k * coeff l (binomialRoot ℂ)),
      coeff_mk] using hconv
  have hreal : Tendsto (fun n : ℕ => weight n * coeff n (rescale r sqrtDiscriminant)) atTop
      (𝓝 (Real.sqrt (reducedDiscriminant r 1) * (-1 / (2 * Real.sqrt Real.pi)))) := by
    simpa only [coeff_map, show (Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal from rfl, ← Complex.ofReal_mul,
      Complex.ofReal_re, Function.comp_def] using
      (Complex.continuous_re.tendsto _).comp hseries
  obtain ⟨hcpos, hc⟩ := amplitude hr hr₁ hd rfl hp
  refine ⟨hcpos, ?_⟩
  have h := (shift_normalization.mul (hreal.comp (tendsto_add_atTop_nat 3))).div_const (-2*r^3)
  rw [show 1*(Real.sqrt (reducedDiscriminant r 1)*(-1/(2*Real.sqrt Real.pi)))/(-2*r^3) =
      Real.sqrt (reducedDiscriminant r 1)/(4*r^3*Real.sqrt Real.pi) by ring, hc] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp only [Function.comp_apply, sqrt_coefficient hn, pow_add]
  have hw := (weight_pos (n+3)).ne'
  rw [show d^n = (r^n)⁻¹ by simp [r]]
  field_simp [hw, hr.ne']
  <;> ring

/-- The literal generating-function equation and its unique solution, together with the
full natural-index limit at the exact growth root of OEIS A023433. -/
theorem result :
    (X^3 * generatingFunction^2 - linearFactor X * generatingFunction + 1 = 0) ∧
    (∀ A : PowerSeries ℝ, X^3 * A^2 - linearFactor X * A + 1 = 0 → A = generatingFunction) ∧
    (∃! d : ℝ, 2 < d ∧ growthPolynomial d = 0) ∧
    ∀ d : ℝ, 2 < d → growthPolynomial d = 0 →
      0 < quotedConstant d ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (3/2 : ℝ) * a n / d^n) atTop (𝓝 (quotedConstant d)) := by
  obtain ⟨r, hr, hhalf, hroot⟩ := exists_radius
  exact ⟨literal_equation, unique_generating_function, unique_growth_root hr hhalf hroot,
    fun _ => limit_at_root⟩

end D5.S3.AnalyticClosure.OeisA023433ExactConstant
