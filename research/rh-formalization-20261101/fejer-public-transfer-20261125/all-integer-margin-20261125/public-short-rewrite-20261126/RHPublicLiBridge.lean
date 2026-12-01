import New.Main
import D5.S3.Weil.Probability.CanonicalLiDiskEquivalence
import Lean.Util.FoldConsts

/-! The compact public prime-error theorem transfers to the actual canonical Li
series, using the native coefficient and Taylor identities. The first lemma
adapts the proof of `New.grh` by Levent Alpöge and Claude, pin 72fead1, and calls
the intermediate prime-error estimate. -/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module
open D5.S3.Zeros.CompletedZeta
open D5.S3.Zeros.Endpoints.CanonicalLiLocalExpansion
open D5.S3.Analytic.ShiftedXiPoisson.ShiftedPoissonSemigroup
open D5.S3.Weil.Probability.CanonicalLiGrowthZeroFree
open D5.S3.Weil.Probability.CanonicalLiDiskEquivalence
open scoped Topology NNReal

namespace PublicCoreLiBridge

variable {q : ℕ} [NeZero q]

/-- The compact prime-error theorem supplies the half-plane estimate. -/
private theorem supplier_nonvanishing : DirichletLNonvanishingRightOfHalf :=
  fun q _ χ ρ hρ pole zero ↦ by
    set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
    have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by
      rw [entireL]
      grind [LFunction_changeLevel, changeLevel_eq_one_iff]
    refine entireL_ne_zero_of_primeError_le (β := 8 * ε + 2⁻¹) (by grind)
      (.of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)]) :
      IsUnit (9240 * q - 1 : ZMod (_ * q))) (fun d h ↦ ?_) ρ (by grind) _ induced
    let P := mk _ d ⟨q, rfl⟩ d.2 (by
      simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
        mul_dvd_mul_iff_right])
    exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
      eventually_primeError_le_rpow P (by grind)⟩

private theorem xi_half_free (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) : xiReading s ≠ 0 := by
  intro hz
  have hzero := (xiReading_eq_zero_iff_nontrivial s).mp hz
  have hne : s ≠ 1 := by
    intro heq
    have hlt := hzero.2.2
    simp only [heq, Complex.one_re, lt_self_iff_false] at hlt
  have hL := supplier_nonvanishing 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne)
  exact hL (by simpa using hzero.1)

private theorem li_analytic : AnalyticOnNhd ℂ liGenerator (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hne : 1 - z ≠ 0 := by
    intro h
    have heq : z = 1 := (sub_eq_zero.mp h).symm
    simp [heq, Metric.mem_ball] at hz
  have hp : AnalyticAt ℂ (fun w : ℂ => (1 - w)⁻¹) z :=
    (analyticAt_const.sub analyticAt_id).inv hne
  have hxi := xi_reading_differentiable.analyticAt ((1 - z)⁻¹)
  have hlog : AnalyticAt ℂ (logDeriv xiReading) ((1 - z)⁻¹) :=
    hxi.deriv.div hxi (xi_half_free _ (disk_mobius_re_half z hz))
  unfold liGenerator
  exact (hp.pow 2).mul (hlog.comp (f := fun w : ℂ => (1 - w)⁻¹) hp)

/-- The actual canonical Li generator has the full Taylor expansion. -/
theorem canonical_li_global_expansion (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ => (canonicalLiCoefficient (n + 1) : ℂ) * z ^ n)
      (liGenerator z) := by
  have hs := Complex.hasSum_taylorSeries_on_ball li_analytic.differentiableOn hz
  apply hs.congr_fun
  intro n
  rw [← generator_taylor_coefficient]
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Absolute convergence at each smaller radius follows from the actual expansion. -/
theorem canonical_li_disk_summable (r : ℝ≥0) (hr : r < 1) :
    Summable (fun n : ℕ => |canonicalLiCoefficient (n + 1)| * (r : ℝ) ^ n) := by
  have hin : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, NNReal.abs_eq] using (show (r : ℝ) < 1 from hr)
  have hs := (canonical_li_global_expansion ((r : ℝ) : ℂ) hin).summable.norm
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq] using hs

/-- The ordinary RH conclusion follows through the native analytic Li criterion. -/
theorem riemannHypothesis_via_canonical_li : RiemannHypothesis :=
  canonical_li_disk_summability_implies_rh canonical_li_disk_summable

#print axioms canonical_li_global_expansion
#print axioms riemannHypothesis_via_canonical_li

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let checks := [(``supplier_nonvanishing, ``eventually_primeError_le_rpow),
    (``xi_half_free, ``supplier_nonvanishing), (``li_analytic, ``xi_half_free),
    (``canonical_li_global_expansion, ``generator_taylor_coefficient),
    (``canonical_li_disk_summable, ``canonical_li_global_expansion),
    (``riemannHypothesis_via_canonical_li, ``canonical_li_disk_summability_implies_rh)]
  for (decl, expected) in checks do
    let some info := env.find? decl | throwError "Missing declaration {decl}"
    let deps := info.getUsedConstantsAsSet
    unless deps.contains expected do
      throwError "Expected dependency {expected} absent from {decl}"
    for forbidden in [`New.grh, `New.zeta_zeros_on_line, `riemannHypothesis] do
      if deps.contains forbidden then
        throwError "Unexpected public endpoint {forbidden} in {decl}"
    logInfo m!"Dependency verified: {decl} uses {expected}"

end PublicCoreLiBridge
