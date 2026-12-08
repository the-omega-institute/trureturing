import D5.S3.Quantum.Analysis.NullConeGravity.FrozenJacobiMeanClassification
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for dependence of the isolated third-frequency coefficient on the normalized mean. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.FrozenJacobiMeanClassification
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.FrozenJacobiMeanClassification

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Laurent →ₗ[ℂ] ℂ)
    (fun _ => ℤ → ℤ → ℤ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => thirdFrequencyDefect A) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ _ => 0) (fun e => nomatch e)

open LaurentPolynomial

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : (Laurent →ₗ[ℂ] ℂ) → ℤ → ℤ → ℤ → ℂ := R.readout () ()
    ∀ (A : Laurent →ₗ[ℂ] ℂ), A 1 = 1 →
      (∀ (i j k : ℤ), i ≠ k → j ≠ k →
        readout A i j k =
          -(((j : ℂ) - (i : ℂ)) * (A (T (i + j)) - A (T i) * A (T j)) * (k : ℂ))) ∧
      ((∀ f g h : Laurent, jacobiator A f g h = 0) ↔
        ∀ f g : Laurent, A (f * g) = A f * A g) ∧
      ((∀ f g h : Laurent, jacobiator A f g h = 0) ↔
        ∃ u : ℂˣ, A = LaurentPolynomial.leval ℂ u)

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
  have hbad := (h constantCoefficient mean_one).1 1 (-1) 2 (by norm_num) (by norm_num)
  change (0 : ℂ) = -((((-1 : ℤ) : ℂ) - ((1 : ℤ) : ℂ)) *
    (constantCoefficient (T (1 + -1)) - constantCoefficient (T 1) * constantCoefficient (T (-1))) *
      ((2 : ℤ) : ℂ)) at hbad
  rw [show (1 : ℤ) + -1 = 0 by norm_num, LaurentPolynomial.T_zero,
    mean_one, mean_nonzero_frequency 1 (by norm_num)] at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), constantCoefficient, evaluationAtOne, ?_⟩
  intro heq
  have eval_one : evaluationAtOne 1 = 1 := by
    rw [← LaurentPolynomial.T_zero, eval_frequency]
  have hscalar : doubledCoefficient constantCoefficient 1 = doubledCoefficient evaluationAtOne 1 :=
    congrFun (congrFun (congrFun heq 1) (-1)) 2
  rw [(weighted_frozen_jacobi constantCoefficient 1 mean_one (by norm_num)).1,
    (weighted_frozen_jacobi evaluationAtOne 1 eval_one (by norm_num)).1,
    mean_nonzero_frequency 1 (by norm_num), eval_frequency, eval_frequency] at hscalar
  norm_num at hscalar

def source : Registration arena (type_of% @frozen_jacobi_mean_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frozen_jacobi_mean_classification, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frozen_jacobi_mean_classification) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``frozen_jacobi_mean_classification "__information_unit"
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
    (fun _ _ A => thirdFrequencyDefect A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.FrozenJacobiMeanClassification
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

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.FrozenJacobiMeanClassification
