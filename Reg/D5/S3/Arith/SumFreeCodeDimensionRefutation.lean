import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.SumFreeCodeDimensionRefutation
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.SumFreeCodeDimensionRefutation

open _root_.D5.S3.Arith.SumFreeCodeDimensionRefutation (V f g SumFree codeDim witnesses_sumFree witness_dimensions)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Dimension

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => V 2 → V 2) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ h => codeDim 2 1 h) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r := r.readout () () f = 5 ∧ codeDim 2 1 g = 4

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 5) h.1

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), f, g, ?_⟩
  change codeDim 2 1 f ≠ codeDim 2 1 g
  rw [witness_dimensions.1, witness_dimensions.2]
  decide

def evidence : Registration arena (type_of% @witness_dimensions) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨witness_dimensions, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@witness_dimensions) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.SumFreeCodeDimensionRefutation.witness_dimensions.__information_unit
  realizationName := `Reg.D5.S3.Arith.SumFreeCodeDimensionRefutation.Dimension.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => codeDim 2 1 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.SumFreeCodeDimensionRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dimension

namespace SumFreeness

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => V 2) (fun _ => V 2)

def actual : Realization signature :=
  realize signature (fun _ _ x => f x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r := SumFree 1 (r.readout () ()) ∧ SumFree 1 g

private theorem zero_not_sumFree : ¬ SumFree 1 (0 : V 2 → V 2) := by
  intro hz
  let u : Fin 1 → V 2 := fun _ => ![1, 0]
  have hu0 : u 0 ≠ 0 := by decide
  exact hz 0 u (linearIndependent_unique_iff.mpr hu0) (by simp)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact zero_not_sumFree h.1

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), ![0, 0], ![1, 0], ?_⟩
  change f ![0, 0] ≠ f ![1, 0]
  decide

def evidence : Registration arena (type_of% @witnesses_sumFree) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨witnesses_sumFree, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@witnesses_sumFree) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.SumFreeCodeDimensionRefutation.witnesses_sumFree.__information_unit
  realizationName := `Reg.D5.S3.Arith.SumFreeCodeDimensionRefutation.SumFreeness.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => f x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.SumFreeCodeDimensionRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SumFreeness

end Reg.D5.S3.Arith.SumFreeCodeDimensionRefutation
