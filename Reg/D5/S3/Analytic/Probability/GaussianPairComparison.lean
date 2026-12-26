import D5.S3.Analytic.Probability.GaussianPairComparison
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped Real BigOperators
open _root_.D5.S3.Analytic.Probability.GaussianPairComparison
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

namespace Reg.D5.S3.Analytic.Probability.GaussianPairComparison

noncomputable section

private theorem unit_mean (k : ℝ) : mean 1 1 1 (fun _ => k) = k := by
  unfold mean density
  simp only [Real.toNNReal_one]
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
    (fun z : Fin 1 → ℝ => ∏ i, gaussianPDFReal 0 1 (z i))
    (fun z : Fin 1 → ℝ => ∏ i, gaussianPDFReal 0 1 (z i)),
    integral_fintype_prod_volume_eq_pow, integral_gaussianPDFReal_eq_one _ one_ne_zero]
  simp

private theorem one_integrable : Integrable (fun x : Space 1 => (1 : ℝ) * density 1 1 1 x) := by
  simp only [one_mul, density, Real.toNNReal_one]
  rw [Measure.volume_eq_prod]
  have h : Integrable (fun z : Fin 1 → ℝ => ∏ i, gaussianPDFReal 0 1 (z i)) :=
    Integrable.fintype_prod fun _ => integrable_gaussianPDFReal _ _
  exact h.mul_prod h

private theorem zero_mean : mean 1 0 1 (fun _ => 1) = 0 := by
  simp [mean, density]

namespace Scaling

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b)
    {f : Space d → ℝ} (_hf : Measurable f) (_hlo : ∀ x, 0 ≤ f x)
    (_hI : Integrable (fun x => f x * density d 1 1 x))
    (_hs : ∀ x, f x.swap = f x) (_ht : ∀ (t : ℝ), 0 < t → ∀ x, f (t • x) = f x),
    let m := 2*a*b/(a+b)
    (m/√(a*b))^d * mean d 1 1 f ≤ mean d (R.readout () () a) b f ∧
      mean d a b f ≤ (((a/√(a*b))^d + (b/√(a*b))^d)/2) * mean d 1 1 f

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have h := (H (d := 1) (a := 1) (b := 1) (by norm_num) (by norm_num)
    (f := fun _ => 1) measurable_const (by simp) one_integrable (fun _ => rfl)
    (fun _ _ _ => rfl)).1
  change (2*1*1/(1+1)/√(1*1))^1 * mean 1 1 1 (fun _ => 1) ≤
    mean 1 0 1 (fun _ => 1) at h
  rw [unit_mean, zero_mean] at h
  norm_num at h

def source : Registration arena (type_of% @scale_swap_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scale_swap_bounds, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scale_swap_bounds) (Realization sig) Unit Unit where
  unitName := .str ``scale_swap_bounds "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.GaussianPairComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Scaling
namespace Mixed

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (d : ℕ) {r s : ℝ} (_hr : |r| < 1) (_hs : |s| < 1),
    (∫ x : Space d, density d (1+r) (1-r) x * density d (1+s) (1-s) x /
      density d 1 1 x) = (1-r*(R.readout () () s))⁻¹ ^ d

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have hr : |(1/2 : ℝ)| < 1 := by norm_num
  have h := H 1 hr hr
  change (∫ x : Space 1, density 1 (1+1/2) (1-1/2) x *
    density 1 (1+1/2) (1-1/2) x / density 1 1 1 x) = (1-(1/2)*0)⁻¹ ^ 1 at h
  rw [mixed_integral 1 hr hr] at h
  norm_num at h

def source : Registration arena (type_of% @mixed_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixed_integral, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mixed_integral) (Realization sig) Unit Unit where
  unitName := .str ``mixed_integral "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.GaussianPairComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Mixed
namespace Symmetric

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} {r : ℝ} (_hr : |r| < 1)
    {f : Space d → ℝ} (_hf : Measurable f) (_hlo : ∀ x, 0 ≤ f x) (_hhi : ∀ x, f x ≤ 1)
    (_hs : ∀ x, f x.swap = f x),
    (mean d (1+r) (1-r) f - mean d 1 1 f)^2 ≤
      mean d 1 1 f * (1-mean d 1 1 f) *
        (((1-r^2)⁻¹ ^ d + (1+(R.readout () () r)^2)⁻¹ ^ d)/2 - 1)

private theorem bad : ¬ arena.Law rejected := by
  intro H
  let f : Space 1 → ℝ := fun _ => 1/2
  have h := H (d := 1) (r := 1/2) (by norm_num) (f := f) measurable_const
    (by intro; norm_num [f]) (by intro; norm_num [f]) (fun _ => rfl)
  change (mean 1 (1+1/2) (1-1/2) f - mean 1 1 1 f)^2 ≤
    mean 1 1 1 f * (1-mean 1 1 1 f) * (((1-(1/2)^2)⁻¹ ^ 1 + (1+(2 : ℝ)^2)⁻¹ ^ 1)/2 - 1) at h
  rw [show mean 1 1 1 f = 1/2 from unit_mean _] at h
  norm_num at h
  exact (not_lt_of_ge (sq_nonneg _)) (h.trans_lt (by norm_num))

def source : Registration arena (type_of% @swap_covariance_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@swap_covariance_bound, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@swap_covariance_bound) (Realization sig) Unit Unit where
  unitName := .str ``swap_covariance_bound "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.GaussianPairComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg", "arg", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Symmetric

end

end Reg.D5.S3.Analytic.Probability.GaussianPairComparison
