import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns13From00000
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The readout checks the actual order-thirteen pattern at the supplied index. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns13From00000

open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ i => checkPatternAt edges 13 (table.read 13 i)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (i : Nat), 0 ≤ i → i < 32 → R.readout () () i = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible : false = true := h 0 (by decide) (by decide)
  cases impossible

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 4096 in
-- Reduce the packed table at the first unchecked index.
set_option maxHeartbeats 2000000 in
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 32, ?_⟩
  change checkPatternAt edges 13 (table.read 13 0) ≠ checkPatternAt edges 13 (table.read 13 32)
  rw [Patterns13From00000.checked 0 (by decide) (by decide),
    show checkPatternAt edges 13 (table.read 13 32) = false from rfl]
  decide

noncomputable def sourceRegistration : Registration arena (type_of% (@Patterns13From00000.checked)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨Patterns13From00000.checked, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Patterns13From00000.checked) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns13From00000.checked.informationUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns13From00000.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ i => checkPatternAt edges 13 (table.read 13 i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns13From00000
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns13From00000
