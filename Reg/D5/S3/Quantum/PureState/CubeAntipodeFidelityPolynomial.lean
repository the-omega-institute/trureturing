import D5.S3.Quantum.PureState.CubeAntipodeFidelityPolynomial
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The exact extremal condition observes the loss as the three squared coordinates vary. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.PureState.CubeAntipodeFidelityPolynomial

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.CubeAntipodeFidelity

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ xy z => infidelity xy.1 xy.2 z) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 →
    (r.readout () ⟨x,y⟩ z = 0 ↔ x = 1/3 ∧ y = 1/3 ∧ z = 1/3)

private theorem rejected : ¬ arena.Law erased := by
  intro h
  have hface := (h (x := 0) (y := 0) (z := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mp rfl
  norm_num at hface

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨1/2,0⟩, 0, 1/2, ?_⟩
  change infidelity (1/2) 0 0 ≠ infidelity (1/2) 0 (1/2)
  norm_num [infidelity]

noncomputable def source : Registration arena (type_of% @infidelity_eq_zero_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@infidelity_eq_zero_iff, erased, rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected
  dependence := dependence

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@infidelity_eq_zero_iff) (Realization signature) Unit Unit where
  unitName :=
    (`D5.S3.Quantum.PureState.CubeAntipodeFidelity.infidelity_eq_zero_iff).str "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.PureState.CubeAntipodeFidelityPolynomial.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ xy z => infidelity xy.1 xy.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.CubeAntipodeFidelityPolynomial
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.CubeAntipodeFidelityPolynomial
