import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Upper
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Register the catalog root check in the order-ten replay. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Upper

open _root_.D5.S3.Combinatorics.Graph.Coloring
open YoshidaTen YoshidaTen.Census.SixVertices.Target07
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ i => checkRoot grouped i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (i : Nat), i < 6178 → R.readout () () i = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible : false = true := h 0 (by decide)
  cases impossible

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 4096 in
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 6178, ?_⟩
  change checkRoot grouped 0 ≠ checkRoot grouped 6178
  rw [roots_checked 0 (by decide), show checkRoot grouped 6178 = false from rfl]
  decide

noncomputable def sourceRegistration : Registration arena (type_of% (@roots_checked)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨roots_checked, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@roots_checked) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.roots_checked.informationUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Upper.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => checkRoot grouped i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Upper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Upper
