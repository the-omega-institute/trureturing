import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe feasible common lengths over the full labeled base domain. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private structure Base where
  V : Type
  finite : Fintype V
  graph : Digraph V
  labels : V → ℤ

private abbrev Base.order (b : Base) : ℕ := @Fintype.card b.V b.finite

private abbrev Base.ddm (b : Base) : Prop :=
  @IsDDMLabeling b.V b.finite b.graph b.labels

private def lengths (b : Base) : Set ℕ :=
  letI := b.finite
  { L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ h, WeightedSum.UnshiftedAttachment 5 b.graph b.labels (WeightedSum.cycles 5 L) h }

private def edgeless (n : ℕ) : Base :=
  ⟨Fin n, inferInstance, ⊥, fun i => i.val + 1⟩

private theorem edgeless_oriented (n : ℕ) : Std.Asymm (edgeless n).graph.Adj :=
  asymm_def.mpr (by simp [edgeless])

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Base) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ b => lengths b) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ b : Base, Std.Asymm b.graph.Adj → b.ddm →
      (5 ≤ b.order → 4 ∈ R.readout () () b) ∧
      (∀ L : ℕ, L ∈ R.readout () () b → 5 ≤ b.order ∧ 4 ≤ L)) ∧
    (Std.Asymm (edgeless 5).graph.Adj ∧ (edgeless 5).ddm ∧
      4 ∈ R.readout () () (edgeless 5))

set_option pp.universes false in
private theorem bridge : (type_of% @fiveCycles_fiveNode_minimum) ↔ arena.Law actual := by
  constructor
  · intro h
    constructor
    · rintro ⟨V, finite, G, g⟩ hG hg
      let _ : Fintype V := finite
      obtain ⟨upper, lower⟩ := h.1 G g hG hg
      exact ⟨fun hn => ⟨by decide, upper hn⟩, lower⟩
    · obtain ⟨hG, hg, h⟩ := h.2
      exact ⟨hG, hg, by decide, h⟩
  · intro h
    constructor
    · intro V finite G g hG hg
      obtain ⟨upper, lower⟩ := h.1 ⟨V, finite, G, g⟩ hG hg
      exact ⟨fun hn => (upper hn).2, lower⟩
    · obtain ⟨hG, hg, _, h⟩ := h.2
      exact ⟨hG, hg, h⟩

private theorem empty_fails : ¬ arena.Law empty := by
  intro h
  exact h.2.2.2

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), edgeless 5, edgeless 4, ?_⟩
  change lengths (edgeless 5) ≠ lengths (edgeless 4)
  intro same
  have yes : 4 ∈ lengths (edgeless 5) := ⟨by decide, fiveCycles_fiveNode_minimum.2.2.2⟩
  have yes' : 4 ∈ lengths (edgeless 4) := same ▸ yes
  have no : 5 ≤ Fintype.card (Fin 4) :=
    ((fiveCycles_fiveNode_minimum.1 (V := Fin 4) (edgeless 4).graph (edgeless 4).labels
      (edgeless_oriented 4) (edgeless_ddm 4)).2 4 yes').1
  simp at no

def family : Registration arena (type_of% @fiveCycles_fiveNode_minimum) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp fiveCycles_fiveNode_minimum, empty, empty_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual empty empty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fiveCycles_fiveNode_minimum) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles.fiveCycles_fiveNode_minimum
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => lengths b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles
