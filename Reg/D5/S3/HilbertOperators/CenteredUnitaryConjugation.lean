import D5.S3.HilbertOperators.CenteredUnitaryConjugation
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Order.ULift
import Reg.Support.UniverseSingleReadout

/-! Source-bound registration for the centered conjugation operator. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.HilbertOperators.CenteredUnitaryConjugation

open _root_.D5.S3.HilbertOperators.CenteredUnitaryConjugation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev signature : Signature.{u+1,u,0,u,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature System.{u}
    (fun s => ℝ × s.carrier) (fun s => s.carrier)

private def actual : Realization signature.{u} :=
  realize signature (fun _ s input => conjugation s input) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,u,0,u,0} where
  signature := signature
  Law R :=
    ∀ s : System.{u},
      let observe := R.readout () s
      ∀ (y : s.carrier) (t : ℝ),
        ‖(1 / 2 : ℝ) • (observe (t, y) + observe (-t, y)) - y‖ ≤
          t ^ 2 / 2 * ‖⁅(s.generator : s.carrier), ⁅(s.generator : s.carrier), y⁆⁆‖

private abbrev A := BoundedContinuousFunction (ULift.{u} Unit) ℂ

private abbrev sample : System.{u} where
  carrier := A.{u}
  generator := 0

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hbad := h sample.{u} 1 0
  change ‖(1 / 2 : ℝ) • ((0 : A.{u}) + 0) - 1‖ ≤
    (0 : ℝ) ^ 2 / 2 * ‖⁅(0 : A.{u}), ⁅(0 : A.{u}), 1⁆⁆‖ at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨sample.{u}, (0, 0), (0, 1), ?_⟩
  change conjugation sample.{u} (0, 0) ≠ conjugation sample.{u} (0, 1)
  have hSample (z : A.{u}) : conjugation sample.{u} (0, z) = z := by
    change NormedSpace.exp ((0 : ℝ) • (Complex.I • (0 : A.{u}))) * z *
      NormedSpace.exp ((-(0 : ℝ)) • (Complex.I • (0 : A.{u}))) = z
    simp
  rw [hSample, hSample]
  intro heq
  have hValue := congrArg (fun z : A.{u} => z (ULift.up ())) heq
  simpa using hValue

def source : Registration arena.{u} (type_of% @centered_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centered_bound.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centered_bound.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.HilbertOperators.CenteredUnitaryConjugation.centered_bound.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.CenteredUnitaryConjugation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s input => conjugation s input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.CenteredUnitaryConjugation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.HilbertOperators.CenteredUnitaryConjugation
