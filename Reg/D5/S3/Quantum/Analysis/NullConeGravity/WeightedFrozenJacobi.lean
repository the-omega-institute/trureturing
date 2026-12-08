import D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the dependence of the doubled frequency on the normalized mean. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Laurent →ₗ[ℂ] ℂ)
    (fun _ => ℤ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => doubledCoefficient A) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

open LaurentPolynomial

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : (Laurent →ₗ[ℂ] ℂ) → ℤ → ℂ := R.readout () ()
    ∀ (A : Laurent →ₗ[ℂ] ℂ) (n : ℤ), A 1 = 1 → n ≠ 0 →
      readout A n = 4 * (n : ℂ)^2 * (1 - A (T n) * A (T (-n))) ∧
      (A (T (-n)) = star (A (T n)) → ‖A (T n)‖ < 1 →
        jacobiator A (T n) (T (-n)) (T (2*n)) ≠ 0)

private def constantCoefficient : Laurent →ₗ[ℂ] ℂ where
  toFun f := f.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def evaluationAtOne : Laurent →ₗ[ℂ] ℂ :=
  LaurentPolynomial.leval ℂ (1 : ℂˣ)

private theorem mean_one : constantCoefficient 1 = 1 := by
  change (1 : Laurent).coeff 0 = 1
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
  rfl

private theorem mean_nonzero_frequency (n : ℤ) (hn : n ≠ 0) :
    constantCoefficient (T n) = 0 := by
  change (T n : Laurent).coeff 0 = 0
  simp [LaurentPolynomial.T_apply, hn]

private theorem eval_frequency (n : ℤ) : evaluationAtOne (T n) = 1 := by
  change (T n : Laurent).smeval (1 : ℂˣ) = 1
  rw [LaurentPolynomial.smeval_T_pow]
  simp

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbad := (h constantCoefficient 1 mean_one (by norm_num)).1
  change (0 : ℂ) = 4 * ((1 : ℤ) : ℂ)^2 *
    (1 - constantCoefficient (T 1) * constantCoefficient (T (-1))) at hbad
  rw [mean_nonzero_frequency 1 (by norm_num), zero_mul, sub_zero] at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), constantCoefficient, evaluationAtOne, ?_⟩
  intro heq
  have eval_one : evaluationAtOne 1 = 1 := by
    rw [← LaurentPolynomial.T_zero, eval_frequency]
  have hscalar : doubledCoefficient constantCoefficient 1 = doubledCoefficient evaluationAtOne 1 :=
    congrFun heq 1
  rw [(weighted_frozen_jacobi constantCoefficient 1 mean_one (by norm_num)).1,
    (weighted_frozen_jacobi evaluationAtOne 1 eval_one (by norm_num)).1,
    mean_nonzero_frequency 1 (by norm_num), eval_frequency, eval_frequency] at hscalar
  norm_num at hscalar

def source : Registration arena (type_of% @weighted_frozen_jacobi) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_frozen_jacobi, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_frozen_jacobi) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``weighted_frozen_jacobi "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ A => doubledCoefficient A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi
