import D5.S3.HilbertOperators.DissipativeObservable
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! Registration of the bounded observable derivative. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.HilbertOperators.DissipativeObservable

open _root_.D5.S3.HilbertOperators.DissipativeObservable
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev signature : Signature.{u+1,0,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u}
    (fun _ => ℝ) (fun _ => ℂ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p t => readout p t) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,0,0,0,0} where
  signature := signature
  Law R :=
    let observe := R.readout ()
    ∀ (p : Problem.{u}) (t : ℝ),
      letI := p.normed
      letI := p.innerSpace
      p.H.toLinearMap.IsSymmetric →
      p.D.toLinearMap.IsSymmetric →
      HasDerivAt p.state ((-Complex.I) • p.H (p.state t) + p.D (p.state t)) t →
      HasDerivAt (fun r => (p.M r).restrictScalars ℝ)
        ((p.Mdot t).restrictScalars ℝ) t →
      HasDerivAt (fun r => inner ℂ (p.state r) (p.M r (p.state r))) (observe p t) t

private abbrev E := EuclideanSpace ℂ (ULift.{u} Unit)

private def unitVector : E.{u} := EuclideanSpace.single (ULift.up ()) 1

private abbrev sample : Problem.{u} where
  E := E.{u}
  H := 0
  D := ContinuousLinearMap.id ℂ E.{u}
  M := fun _ => ContinuousLinearMap.id ℂ E.{u}
  Mdot := fun _ => 0
  state t := (1 + t) • unitVector.{u}

private theorem sample_H : sample.{u}.H.toLinearMap.IsSymmetric := by
  intro x y
  simp [sample]

private theorem sample_D : sample.{u}.D.toLinearMap.IsSymmetric := by
  intro x y
  rfl

private theorem sample_state :
    HasDerivAt sample.{u}.state
      ((-Complex.I) • sample.{u}.H (sample.{u}.state 0) + sample.{u}.D (sample.{u}.state 0)) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const unitVector.{u}
  simpa [sample] using h

private theorem sample_M :
    HasDerivAt (fun r => (sample.{u}.M r).restrictScalars ℝ)
      ((sample.{u}.Mdot 0).restrictScalars ℝ) 0 := by
  simpa [sample] using
    (hasDerivAt_const (0 : ℝ)
      ((ContinuousLinearMap.id ℂ E.{u}).restrictScalars ℝ))

private theorem unitVector_norm : ‖unitVector.{u}‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one (ULift.up ())

private theorem current_zero : readout sample.{u} 0 = 2 := by
  norm_num [readout, sample]
  change (↑‖unitVector.{u}‖ : ℂ) ^ 2 + (↑‖unitVector.{u}‖ : ℂ) ^ 2 = 2
  rw [unitVector_norm]
  norm_num

private theorem current_one : readout sample.{u} 1 = 8 := by
  norm_num [readout, sample, norm_smul]
  change (2 * (↑‖unitVector.{u}‖ : ℂ)) ^ 2 + (2 * (↑‖unitVector.{u}‖ : ℂ)) ^ 2 = 8
  rw [unitVector_norm]
  norm_num

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hzero := h sample.{u} 0 sample_H sample_D sample_state sample_M
  change HasDerivAt _ 0 0 at hzero
  have hreal := observable_derivative sample.{u} 0 sample_H sample_D sample_state sample_M
  rw [current_zero] at hreal
  have he := hzero.unique hreal
  norm_num at he

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨sample.{u}, 0, 1, ?_⟩
  change readout sample.{u} 0 ≠ readout sample.{u} 1
  rw [current_zero, current_one]
  norm_num

def source : Registration arena.{u} (type_of% @observable_derivative.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@observable_derivative.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@observable_derivative.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.DissipativeObservable.observable_derivative.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.DissipativeObservable.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => readout p t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.DissipativeObservable
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.HilbertOperators.DissipativeObservable
