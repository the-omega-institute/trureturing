/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/TaylorExpressionSubstitution
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Taylor Expression Substitution for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetBoundsExpression

open MvPowerSeries
namespace NymanTaylor
namespace TaylorExpressionSubstitution

def replace {ι κ : Type*} (Q : ι → TaylorExpression κ) :
    TaylorExpression ι → TaylorExpression κ
  | .const c => .const c
  | .coord i => Q i
  | .add p q => .add (replace Q p) (replace Q q)
  | .sub p q => .sub (replace Q p) (replace Q q)
  | .mul p q => .mul (replace Q p) (replace Q q)
  | .inv p => .inv (replace Q p)
  | .sqrt p => .sqrt (replace Q p)

theorem evalZero_replace {ι κ : Type*} (Q : ι → TaylorExpression κ)
    (hQ : ∀ i, (Q i).eval 0 = 0) (p : TaylorExpression ι) :
    (replace Q p).eval 0 = p.eval 0 := by
  induction p <;> simp [replace, TaylorExpression.eval, *]

private theorem normalizedBinomial_subst {ι κ : Type*}
    {q : ι → MvPowerSeries κ ℝ} (hq : HasSubst q)
    (p : MvPowerSeries ι ℝ) (c a : ℝ) (hc : p.constantCoeff = c) :
    (normalizedBinomial c a p).subst q = normalizedBinomial c a (p.subst q) := by
  let χ (_ : Unit) := (p-C c)*C c⁻¹
  have hχ : HasSubst χ := hasSubst_of_constantCoeff_zero (fun i => by simp [χ,hc])
  unfold normalizedBinomial
  change (subst χ (binomialFormalSeries a)).subst q = _
  rw [subst_comp_subst_apply hχ hq]
  congr 1
  funext i
  simp only [χ, ← substAlgHom_apply hq, map_mul, map_sub]
  simp [substAlgHom_apply]

theorem series_replace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : ι → TaylorExpression κ) (hQ : ∀ i, (Q i).eval 0 = 0)
    (p : TaylorExpression ι) :
    (replace Q p).series = p.series.subst (fun i => (Q i).series) := by
  let q (i : ι) := (Q i).series
  have hq : HasSubst q := hasSubst_of_constantCoeff_zero
    (fun i => (expression_series_constantCoeff _).trans (hQ i))
  change (replace Q p).series = p.series.subst q
  induction p with
  | const c =>
    simp [replace, TaylorExpression.series]
  | coord i =>
    simp [replace, TaylorExpression.series, subst_X hq, q]
  | add p r hp hr =>
    simp only [replace, TaylorExpression.series, hp, hr, ← substAlgHom_apply hq, map_add]
  | sub p r hp hr =>
    simp only [replace, TaylorExpression.series, hp, hr, ← substAlgHom_apply hq, map_sub]
  | mul p r hp hr =>
    simp only [replace, TaylorExpression.series, hp, hr, ← substAlgHom_apply hq, map_mul]
  | inv p hp =>
    simp only [replace, TaylorExpression.series, evalZero_replace Q hQ, hp]
    simp only [← substAlgHom_apply hq, map_mul]
    simp only [substAlgHom_apply, subst_C, Algebra.algebraMap_self, RingHom.id_apply,
      normalizedBinomial_subst hq _ _ _ (expression_series_constantCoeff p)]
  | sqrt p hp =>
    simp only [replace, TaylorExpression.series, evalZero_replace Q hQ, hp]
    simp only [← substAlgHom_apply hq, map_mul]
    simp only [substAlgHom_apply, subst_C, Algebra.algebraMap_self, RingHom.id_apply,
      normalizedBinomial_subst hq _ _ _ (expression_series_constantCoeff p)]


end TaylorExpressionSubstitution
end NymanTaylor
