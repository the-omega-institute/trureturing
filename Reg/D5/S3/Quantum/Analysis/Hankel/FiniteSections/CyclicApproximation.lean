import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.FiniteSections.CyclicApproximation
import Reg.Support.SingleDependentReadout

/-! Source-bound readout for the upper bound on the finite-section phase error. -/

namespace Reg.D5.S3.Quantum.Analysis.Hankel.FiniteSections.CyclicApproximation

open _root_.D5.S3.Quantum.Analysis.Hankel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ error limit => error ≤ limit) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) [NeZero N] (ell : ℝ) (he : 1 ≤ ell),
    R.readout () () |‖finiteOffDiagonal N ell he‖ - (N : ℝ) * phaseMean ell he|
      ((1 + Real.pi) * phaseFirstMoment ell he)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 1 le_rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have e := congrFun h (0 : ℝ)
  change ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) at e
  exact (not_le_of_gt zero_lt_one) (e.mp le_rfl)

def family : Registration arena (type_of% @finiteOffDiagonal_phaseMean_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finiteOffDiagonal_phaseMean_error, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finiteOffDiagonal_phaseMean_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.finiteOffDiagonal_phaseMean_error.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.FiniteSections.CyclicApproximation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ error limit => error ≤ limit) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.FiniteSections.CyclicApproximation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.Hankel.FiniteSections.CyclicApproximation
