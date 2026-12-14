import Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Exact

open _root_.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev arena : Arena where
  signature := orderSignature
  Law r := IsLeast {n | 0 < n ∧ r.readout () () n = true} 17

private def rejected : Realization orderSignature :=
  realize orderSignature (fun _ _ _ => false) (fun a => nomatch a)

private theorem rejected_law : ¬ arena.Law rejected := fun h => Bool.noConfusion h.1.2

def evidence : Registration arena (type_of% @ramsey_seventeen) where
  actual := orderReadout
  bridge := by simp only [arena, orderReadout, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, orderReadout, realize, decide_eq_true_eq] using ramsey_seventeen,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law _ _ rejected_law
  dependence := order_dependence

def audit : Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@ramsey_seventeen) (Realization orderSignature) Unit True where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.ramsey_seventeen.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Exact.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orderSignature
    (fun _ _ n => @decide (OrdinaryForces target n) (Classical.propDecidable _))
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Exact
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Exact
