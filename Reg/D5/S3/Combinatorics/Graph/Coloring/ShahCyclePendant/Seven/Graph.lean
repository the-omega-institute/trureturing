import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Graph
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the off-cycle cardinality readout. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Graph.OffCycle

open Set LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set (Fin 21)) (fun _ => ℕ)

abbrev actual : Realization signature :=
  realize signature (fun _ _ s => s.ncard) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {v : Fin 21} {cycle : Fin 8 ↪ Fin 21}, v ∉ range cycle →
    r.readout () () (insert v (range cycle))ᶜ = 12

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let cycle : Fin 8 ↪ Fin 21 := Fin.castLEEmb (by decide)
  have hv : (20 : Fin 21) ∉ range cycle := by
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change i.val = 20 at he
    omega
  have hzero := h hv
  change (0 : ℕ) = 12 at hzero
  omega

def evidence : Registration arena (type_of% @off_cycle_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@off_cycle_card, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law _ _ rejected_law
  dependence := by
    intro role
    refine ⟨(), ∅, univ, ?_⟩
    change (∅ : Set (Fin 21)).ncard ≠ (univ : Set (Fin 21)).ncard
    simp

def audit : Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@off_cycle_card) (Realization signature) Unit True where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.off_cycle_card.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Graph.OffCycle.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.ncard) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Graph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Graph.OffCycle
