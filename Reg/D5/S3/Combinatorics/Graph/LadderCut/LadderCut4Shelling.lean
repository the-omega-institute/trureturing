import D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Shelling
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Powerset
import Reg.Support.SingleDependentReadout

/-! Source registration for shellability at both ladder seams. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Shelling

open LeanInformationAudit
open _root_.BipartiteLadder (Vertex rowGraph rowGraph_hasCutShelling_four)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.HexFour (DisconnectedSet HasCutShelling hasCutShelling_iff_exists_exchange_order)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

private def left : Finset (Vertex 5) := {(0, false), (0, true), (2, false), (2, true)}
private def right : Finset (Vertex 5) := {(1, false), (1, true), (2, false), (2, true)}

private def towardLeaf (u v : Vertex 5) : Prop :=
  (u = (2, false) ∧ v.1.val = 0) ∨ (u = (2, true) ∧ v.1.val = 1)

/-- Four vertices are universal. The other six form a clique of size four
with two further vertices attached to complementary pairs in the clique. -/
private def obstruction : SimpleGraph (Vertex 5) where
  Adj u v := u ≠ v ∧
    ((3 ≤ u.1.val ∨ 3 ≤ v.1.val) ∨ (u.1.val < 2 ∧ v.1.val < 2) ∨
      towardLeaf u v ∨ towardLeaf v u)
  symm := ⟨by
    rintro u v ⟨hne, h | h | h | h⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h.symm)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (u v : Vertex 5) : Decidable (towardLeaf u v) :=
  inferInstanceAs (Decidable
    ((u = (2, false) ∧ v.1.val = 0) ∨ (u = (2, true) ∧ v.1.val = 1)))

private instance : DecidableRel obstruction.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧
    ((3 ≤ u.1.val ∨ 3 ≤ v.1.val) ∨ (u.1.val < 2 ∧ v.1.val < 2) ∨
      towardLeaf u v ∨ towardLeaf v u)))

private instance (T : Finset (Vertex 5)) :
    DecidableRel (obstruction.induce (↑T : Set (Vertex 5))).Adj := fun u v =>
  inferInstanceAs (Decidable (obstruction.Adj u.val v.val))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem disconnected_iff (T : Finset (Vertex 5)) :
    (T.card = 4 ∧ ¬ (obstruction.induce (↑T : Set (Vertex 5))).Connected) ↔
      T = left ∨ T = right := by
  revert T
  decide +kernel

private def leftCut : DisconnectedSet obstruction 4 :=
  ⟨left, (disconnected_iff left).mpr (Or.inl rfl)⟩

private def rightCut : DisconnectedSet obstruction 4 :=
  ⟨right, (disconnected_iff right).mpr (Or.inr rfl)⟩

private theorem obstruction_not_shellable : ¬ HasCutShelling obstruction 4 := by
  intro shelling
  obtain ⟨order, exchange⟩ := (hasCutShelling_iff_exists_exchange_order obstruction 4).mp shelling
  have distinct : leftCut ≠ rightCut := fun h =>
    (by decide : left ≠ right) (congrArg Subtype.val h)
  have casesCut (T : DisconnectedSet obstruction 4) : T = leftCut ∨ T = rightCut :=
    ((disconnected_iff T.val).mp T.property).imp Subtype.ext Subtype.ext
  have noExchange {S T : DisconnectedSet obstruction 4} (hlt : order.lt S T) : False := by
    obtain ⟨U, hUT, w, _, hDiff⟩ := exchange hlt
    have hUTne : U ≠ T := ((order.lt_iff_le_not_ge U T).mp hUT).2 ∘
      fun h => h ▸ order.le_refl U
    have hCard : (U.val \ T.val).card = 2 := by
      rcases casesCut U with rfl | rfl <;> rcases casesCut T with rfl | rfl
      · exact (hUTne rfl).elim
      · decide
      · decide
      · exact (hUTne rfl).elim
    rw [hDiff, Finset.card_singleton] at hCard
    omega
  let : LinearOrder (DisconnectedSet obstruction 4) := order
  exact (lt_or_gt_of_ne distinct).elim noExchange noExchange

private abbrev RowAt (n : ℕ) :=
  [NeZero n] → Bool → 2 ≤ n → SimpleGraph (Vertex n)

private abbrev RowBuilder := (n : ℕ) → RowAt n

private abbrev shellingSignature : Signature :=
  signature ℕ (fun _ => RowBuilder) RowAt

private def actual : Realization shellingSignature :=
  realize shellingSignature (fun _ n build => @build n) (fun e => nomatch e)

private def intervene (n : ℕ) (G : SimpleGraph (Vertex n)) : SimpleGraph (Vertex n) :=
  if size : n = 5 then size.symm ▸ obstruction else G

private def rejected : Realization shellingSignature :=
  realize shellingSignature
    (fun _ n build _ twisted hn => intervene n (build n twisted hn)) (fun e => nomatch e)

private abbrev law (R : Realization shellingSignature) : Prop :=
  ∀ (n : ℕ) (hn : 5 ≤ n) (twisted : Bool),
    letI : NeZero n := ⟨by omega⟩
    HasCutShelling (R.readout () n (@rowGraph) twisted (by omega)) 4

private abbrev arena : Arena := ⟨shellingSignature, law⟩

private theorem sourceEquivalence :
    (type_of% (@rowGraph_hasCutShelling_four)) ↔ law actual :=
  Iff.rfl

private theorem rejected_law : ¬ law rejected := by
  intro h
  exact obstruction_not_shellable (h 5 le_rfl false)

private theorem dependence : ObservationalDependence shellingSignature actual := by
  intro role
  refine ⟨5, @rowGraph, (fun n _ twisted hn => intervene n (rowGraph n twisted hn)), ?_⟩
  intro same
  let nz : NeZero 5 := ⟨by decide⟩
  have sameGraph := congrArg (fun build : RowAt 5 => @build nz false (by decide)) same
  change @rowGraph 5 nz false (by decide) = obstruction at sameGraph
  apply obstruction_not_shellable
  rw [← sameGraph]
  exact rowGraph_hasCutShelling_four 5 le_rfl false

def family : Registration arena (type_of% (@rowGraph_hasCutShelling_four)) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp rowGraph_hasCutShelling_four, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rowGraph_hasCutShelling_four) (Realization shellingSignature) Unit Unit where
  unitName := `BipartiteLadder.rowGraph_hasCutShelling_four.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Shelling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shellingSignature (fun _ n build => @build n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Shelling
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Select `@rowGraph n` and use its constructor as the state operand.
      path := #["body", "body", "body", "fn", "fn", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Shelling
