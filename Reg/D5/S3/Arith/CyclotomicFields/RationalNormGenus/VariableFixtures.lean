import D5.S3.Arith.CyclotomicFields.RationalNormGenus
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.AnchorReductionProbe
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ZMod 3) (fun _ => ZMod 3)
private def actual : Realization sig :=
  realize sig (fun _ _ x => x^3 - (2*4051)*x - 4051) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ x : ZMod 3,
    V.readout () () x = (x+1)*(x^2-x-1) ∧
    x^3 - (2*811)*x - (811*31) = (x+1)*(x^2-x-1)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := (h 0).1
  change (0 : ZMod 3)=(0+1)*(0^2-0-1) at he
  exact (by decide : (0:ZMod 3) ≠ (0+1)*(0^2-0-1)) he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change ((0 : ZMod 3)^3 - (2*4051)*0 - 4051) ≠ (1^3 - (2*4051)*1 - 4051)
  decide +revert

def family : Registration arena (type_of% @same_anchor_reduction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨same_anchor_reduction, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@same_anchor_reduction) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.same_anchor_reduction.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.AnchorReductionProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x^3 - (2*4051)*x - 4051) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.AnchorReductionProbe

namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.MateRootProbe
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ZMod 3) (fun _ => ZMod 3)
private def actual : Realization sig :=
  realize sig (fun _ _ x => x^2-x-1) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ x : ZMod 3, V.readout () () x ≠ 0
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 0 rfl
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(),0,2,?_⟩
  change ((0 : ZMod 3)^2-0-1) ≠ (2^2-2-1)
  decide +revert

def family : Registration arena (type_of% @mate_factor_has_no_root) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨mate_factor_has_no_root, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mate_factor_has_no_root) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.mate_factor_has_no_root.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.MateRootProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x^2-x-1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.MateRootProbe
