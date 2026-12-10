import D5.S3.Algebra.EllipticCurves.Klein64SplitCubic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Algebra.EllipticCurves.Klein64SplitCubic

open _root_.D5.S3.Algebra.EllipticCurves.Klein64SplitCubic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℚ (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => x * (x-369) * (x-625)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ x y : ℚ, y^2 = r.readout () y x →
    x = 0 ∨ x = 225 ∨ x = 369 ∨ x = 625 ∨ x = 1025

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have impossible := h 1 0 (by norm_num [erased, realize])
  norm_num at impossible

def source : Registration arena (type_of% @rational_abscissas) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rational_abscissas, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    rintro ⟨⟩
    refine ⟨0, 0, 1, ?_⟩
    norm_num [actual, realize]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_abscissas) (Realization signature) Unit Unit where
  unitName := `D5.S3.Algebra.EllipticCurves.Klein64SplitCubic.rational_abscissas.audit
  realizationName := `Reg.D5.S3.Algebra.EllipticCurves.Klein64SplitCubic.source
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
    (fun _ _ x => x * (x-369) * (x-625)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.EllipticCurves.Klein64SplitCubic
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Algebra.EllipticCurves.Klein64SplitCubic
