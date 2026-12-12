import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits for the capped run scan and its anchored child ranges. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun

open LeanInformationAudit
open _root_.BipartiteLadder.SaturatedRun
open _root_.BipartiteLadder.SaturatedRun.Portable (Column excluded limit endOffset
  saturatedSuccessor saturatedSuccessor_eq_child saturated_successor_range)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

universe u v

private abbrev OppositeSignature :=
  signature (Σ _ : Nat, Nat) (fun _ => Nat) (fun _ => Nat)

private abbrev oppositeArena : Arena where
  signature := OppositeSignature
  Law R := ∀ cap offset : Nat, offset < cap →
          Set.range (R.readout () ⟨cap, offset⟩) = {n | cap - 1 - offset ≤ n ∧ n ≤ cap}

private def oppositeActual : Realization OppositeSignature :=
  realize OppositeSignature (fun _ p extra => opposite p.1 p.2 extra) (fun e => nomatch e)

private def oppositeBad : Realization OppositeSignature :=
  realize OppositeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem opposite_rejected : ¬ oppositeArena.Law oppositeBad := by
  intro h
  have hr := h 1 0 (by decide)
  have hm : 1 ∈ ({n : Nat | 1 - 1 - 0 ≤ n ∧ n ≤ 1} : Set Nat) := by decide
  rw [← hr] at hm
  rcases hm with ⟨_, heq⟩
  exact (by decide : (0 : Nat) ≠ 1) heq

def oppositeEvidence : Registration oppositeArena (type_of% (@opposite_range)) where
  actual := oppositeActual
  bridge := Iff.rfl
  variation := ⟨(@opposite_range), oppositeBad, opposite_rejected⟩
  sensitivity := sensitivity oppositeArena.Law oppositeActual oppositeBad opposite_rejected
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨1, 0⟩, 0, 1, by decide⟩

def oppositeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@opposite_range) (Realization OppositeSignature) Unit Unit where
  unitName := `BipartiteLadder.SaturatedRun.opposite_range.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun.oppositeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨oppositeArena⟩
  objectArena := .source ⟨oppositeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source oppositeArena ⟨oppositeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize OppositeSignature
    (fun _ p extra => opposite p.1 p.2 extra) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev PortableParams :=
  Σ _ : List Column, Σ _ : List Column, Σ _ : Column, Σ _ : Column, Σ _ : Fin 2, Nat

private abbrev LiteralParams :=
  Σ _ : List Column, Σ _ : List Column, Σ _ : Column, Σ _ : Column, Σ _ : Fin 2, Σ _ : Nat, Nat

private def freeColumn : Column := (.free, .free)
private def terminalColumn : Column := (.require, .require)

private abbrev LiteralSignature :=
  signature LiteralParams (fun _ => Bool) (fun _ => List Column)

private abbrev literalArena : Arena where
  signature := LiteralSignature
  Law R := ∀ (before after : List Column) (terminal symbol : Column)
            (row : Fin 2) (offset extra : Nat) (require : Bool),
          offset < limit → symbol ≠ excluded →
          R.readout () ⟨before, after, terminal, symbol, row, offset, extra⟩ require =
            child Portable.cap before after terminal symbol (Portable.mark symbol row require)
              (Portable.anchor offset) (endOffset offset) extra

private def literalActual : Realization LiteralSignature :=
  realize LiteralSignature (fun _ p require => saturatedSuccessor p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 require) (fun e => nomatch e)

private def literalBad : Realization LiteralSignature :=
  realize LiteralSignature (fun _ _ _ => []) (fun e => nomatch e)

private theorem literal_rejected : ¬ literalArena.Law literalBad := by
  intro h
  have heq := h [] [] terminalColumn freeColumn 0 0 0 false (by decide) (by decide)
  exact (by decide : ([] : List Column) ≠
    child Portable.cap [] [] terminalColumn freeColumn (Portable.mark freeColumn 0 false)
      (Portable.anchor 0) (endOffset 0) 0) heq

def literalEvidence : Registration literalArena (type_of% (@saturatedSuccessor_eq_child)) where
  actual := literalActual
  bridge := Iff.rfl
  variation := ⟨(@saturatedSuccessor_eq_child), literalBad, literal_rejected⟩
  sensitivity := sensitivity literalArena.Law literalActual literalBad literal_rejected
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨[], [], terminalColumn, freeColumn, 0, 0, 0⟩, false, true, by decide⟩

def literalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@saturatedSuccessor_eq_child) (Realization LiteralSignature) Unit Unit where
  unitName := `BipartiteLadder.SaturatedRun.Portable.saturatedSuccessor_eq_child.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun.literalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨literalArena⟩
  objectArena := .source ⟨literalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source literalArena ⟨literalEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LiteralSignature
    (fun _ p require => saturatedSuccessor p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 require) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev PortableRangeSignature :=
  signature PortableParams (fun _ => Nat × Bool) (fun _ => List Column)

private abbrev portableRangeArena : Arena where
  signature := PortableRangeSignature
  Law R := ∀ (before after : List Column) (terminal symbol : Column)
            (row : Fin 2) (offset bound : Nat), offset < limit → symbol ≠ excluded →
          endOffset offset + 1 ≤ bound →
          Set.range (fun p : Nat × Bool =>
            R.readout () ⟨before, after, terminal, symbol, row, offset⟩ p) =
          Set.range (fun p : Fin (bound + 1) × Bool =>
            saturatedSuccessor before after terminal symbol row offset p.1.val p.2)

private def portableRangeActual : Realization PortableRangeSignature :=
  realize PortableRangeSignature (fun _ p q => saturatedSuccessor p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 q.1 q.2) (fun e => nomatch e)

private def portableRangeBad : Realization PortableRangeSignature :=
  realize PortableRangeSignature (fun _ _ _ => []) (fun e => nomatch e)

private theorem portableRange_rejected : ¬ portableRangeArena.Law portableRangeBad := by
  intro h
  have heq := h [] [] terminalColumn freeColumn 0 0 1 (by decide) (by decide) (by decide)
  have hm : ([] : List Column) ∈ Set.range (portableRangeBad.readout ()
      ⟨[], [], terminalColumn, freeColumn, 0, 0⟩) := ⟨(0, false), rfl⟩
  change ([] : List Column) ∈ Set.range (fun p : Nat × Bool =>
    portableRangeBad.readout () ⟨[], [], terminalColumn, freeColumn, 0, 0⟩ p) at hm
  rw [heq] at hm
  rcases hm with ⟨⟨⟨value, hv⟩, require⟩, hh⟩
  have bound : value = 0 ∨ value = 1 := by omega
  rcases bound with rfl | rfl <;> cases require <;>
    first
    | exact (by decide : saturatedSuccessor [] [] terminalColumn freeColumn 0 0 0 false ≠ []) hh
    | exact (by decide : saturatedSuccessor [] [] terminalColumn freeColumn 0 0 0 true ≠ []) hh
    | exact (by decide : saturatedSuccessor [] [] terminalColumn freeColumn 0 0 1 false ≠ []) hh
    | exact (by decide : saturatedSuccessor [] [] terminalColumn freeColumn 0 0 1 true ≠ []) hh

def portableRangeEvidence : Registration portableRangeArena (type_of% (@saturated_successor_range)) where
  actual := portableRangeActual
  bridge := Iff.rfl
  variation := ⟨(@saturated_successor_range), portableRangeBad, portableRange_rejected⟩
  sensitivity := sensitivity portableRangeArena.Law portableRangeActual portableRangeBad portableRange_rejected
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨[], [], terminalColumn, freeColumn, 0, 0⟩, (0, false), (0, true), by decide⟩

def portableRangeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@saturated_successor_range) (Realization PortableRangeSignature) Unit Unit where
  unitName := `BipartiteLadder.SaturatedRun.Portable.saturated_successor_range.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun.portableRangeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨portableRangeArena⟩
  objectArena := .source ⟨portableRangeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source portableRangeArena ⟨portableRangeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PortableRangeSignature
    (fun _ p q => saturatedSuccessor p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 q.1 q.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev AlphabetParams (F : Type u → Type u) :=
  Σ α : Type u, Σ _ : DecidableEq α, F α

private abbrev Sample := ULift.{u} Bool
private def no : Sample.{u} := ⟨false⟩
private def yes : Sample.{u} := ⟨true⟩

private abbrev ScanSignature :=
  signature (AlphabetParams.{u} (fun α => Σ _ : α → Nat, List (Run α)))
    (fun p => p.1) (fun p => List p.1)

private abbrev scanArena : Arena where
  signature := ScanSignature.{u}
  Law R := ∀ {α : Type u} [inst : DecidableEq α] (cap : α → Nat)
            (chunks : List (Run α)) (terminal : α),
          (∀ run ∈ chunks, 0 < run.2) → (chunks.IsChain fun a b => a.1 ≠ b.1) →
          R.readout () ⟨α, inst, cap, chunks⟩ terminal = expand (clip cap chunks) ++ [terminal]

private def scanActual : Realization ScanSignature.{u} :=
  realize ScanSignature.{u} (fun _ ⟨α, inst, cap, chunks⟩ terminal => @canonical α inst cap (expand chunks) terminal) (fun e => nomatch e)

private def scanBad : Realization ScanSignature.{u} :=
  realize ScanSignature.{u} (fun _ _ _ => []) (fun e => nomatch e)

private theorem scan_rejected : ¬ scanArena.{u}.Law scanBad := by
  intro h
  have hh := h (α := Sample.{u}) (fun _ => 1) [] no (by simp) (by simp)
  exact (by decide : ([] : List Sample.{u}) ≠ [no]) hh

def scanEvidence : Registration scanArena.{u} (type_of% (@canonical_of_decomposition.{u})) where
  actual := scanActual
  bridge := Iff.rfl
  variation := ⟨(@canonical_of_decomposition.{u}), scanBad, scan_rejected⟩
  sensitivity := sensitivity scanArena.Law scanActual scanBad scan_rejected
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨Sample.{u}, inferInstance, fun _ => 1, []⟩, no, yes, by decide⟩

def scanRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_of_decomposition.{u}) (Realization ScanSignature.{u}) Unit Unit where
  unitName := `BipartiteLadder.SaturatedRun.canonical_of_decomposition.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun.scanEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨scanArena⟩
  objectArena := .source ⟨scanArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scanArena ⟨scanEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ScanSignature.{u}
    (fun _ ⟨α, inst, cap, chunks⟩ terminal => @canonical α inst cap (expand chunks) terminal) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev ZeroMergeSignature :=
  signature (AlphabetParams.{u} (fun α => Σ _ : α → Nat, Σ _ : List (Run α), Σ _ : List (Run α), Σ _ : α, Nat))
    (fun _ => Nat) (fun p => List (Run p.1))

private abbrev zeroMergeArena : Arena where
  signature := ZeroMergeSignature.{u}
  Law R := ∀ {α : Type u} [inst : DecidableEq α] (cap : α → Nat) (before after : List (Run α))
            (s gap : α) (n m : Nat),
          normalize cap (before ++ [(s, n), (gap, 0), (s, m)] ++ after) =
            R.readout () ⟨α, inst, cap, before, after, s, n⟩ m

private def zeroMergeActual : Realization ZeroMergeSignature.{u} :=
  realize ZeroMergeSignature.{u} (fun _ ⟨α, inst, cap, before, after, s, n⟩ m =>
      @normalize α inst cap (before ++ [(s, n + m)] ++ after)) (fun e => nomatch e)

private def zeroMergeBad : Realization ZeroMergeSignature.{u} :=
  realize ZeroMergeSignature.{u} (fun _ _ _ => []) (fun e => nomatch e)

private theorem zeroMerge_rejected : ¬ zeroMergeArena.{u}.Law zeroMergeBad := by
  intro h
  have hh := h (α := Sample.{u}) (fun _ => 1) [] [] no yes 1 0
  exact (by decide : ([(no, 1)] : List (Run Sample.{u})) ≠ []) hh

def zeroMergeEvidence : Registration zeroMergeArena.{u} (type_of% (@normalize_merge_across_zero.{u})) where
  actual := zeroMergeActual
  bridge := Iff.rfl
  variation := ⟨(@normalize_merge_across_zero.{u}), zeroMergeBad, zeroMerge_rejected⟩
  sensitivity := sensitivity zeroMergeArena.Law zeroMergeActual zeroMergeBad zeroMerge_rejected
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨Sample.{u}, inferInstance, fun _ => 1, [], [], no, 0⟩, 0, 1, by decide⟩

def zeroMergeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalize_merge_across_zero.{u}) (Realization ZeroMergeSignature.{u}) Unit Unit where
  unitName := `BipartiteLadder.SaturatedRun.normalize_merge_across_zero.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun.zeroMergeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨zeroMergeArena⟩
  objectArena := .source ⟨zeroMergeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source zeroMergeArena ⟨zeroMergeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ZeroMergeSignature.{u}
    (fun _ ⟨α, inst, cap, before, after, s, n⟩ m =>
      @normalize α inst cap (before ++ [(s, n + m)] ++ after)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun
    definition := none
    coordinates := #[0, 2, 3, 4, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev OverwriteSignature :=
  signature (AlphabetParams.{u} (fun α =>
      Σ _ : α → Nat, Σ _ : List (Run α), Σ _ : List (Run α),
        Σ _ : α, Σ _ : α, Σ _ : α, Σ _ : Anchor, Nat))
    (fun _ => Nat) (fun p => List p.1)

private abbrev overwriteArena : Arena where
  signature := OverwriteSignature.{u}
  Law R := ∀ {α : Type u} [inst : DecidableEq α] (cap : α → Nat)
            (before after : List (Run α)) (terminal symbol marked : α)
            (anchor : Anchor) (offset extra : Nat), offset < cap symbol →
          R.readout () ⟨α, inst, cap, before, after, terminal, symbol, marked, anchor, offset⟩ extra =
            expand (normalize cap (childChunks cap before after symbol marked anchor offset extra)) ++
              [terminal]

private def overwriteActual : Realization OverwriteSignature.{u} :=
  realize OverwriteSignature.{u} (fun _ ⟨α, inst, cap, before, after, terminal, symbol, marked, anchor, offset⟩ extra =>
      @child α inst cap (expand before) (expand after) terminal symbol marked anchor offset extra) (fun e => nomatch e)

private def overwriteBad : Realization OverwriteSignature.{u} :=
  realize OverwriteSignature.{u} (fun _ _ _ => []) (fun e => nomatch e)

private theorem overwrite_rejected : ¬ overwriteArena.{u}.Law overwriteBad := by
  intro h
  have hh := h (α := Sample.{u}) (fun _ => 1) [] [] no no yes .left 0 0 (by decide)
  exact (by decide : ([] : List Sample.{u}) ≠ [yes, no]) hh

def overwriteEvidence : Registration overwriteArena.{u} (type_of% (@child_eq_normalize.{u})) where
  actual := overwriteActual
  bridge := Iff.rfl
  variation := ⟨(@child_eq_normalize.{u}), overwriteBad, overwrite_rejected⟩
  sensitivity := sensitivity overwriteArena.Law overwriteActual overwriteBad overwrite_rejected
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨Sample.{u}, inferInstance, fun _ => 1, [], [], no, no, yes, .left, 0⟩,
    0, 1, by decide⟩

def overwriteRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@child_eq_normalize.{u}) (Realization OverwriteSignature.{u}) Unit Unit where
  unitName := `BipartiteLadder.SaturatedRun.child_eq_normalize.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun.overwriteEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨overwriteArena⟩
  objectArena := .source ⟨overwriteArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source overwriteArena ⟨overwriteEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize OverwriteSignature.{u}
    (fun _ ⟨α, inst, cap, before, after, terminal, symbol, marked, anchor, offset⟩ extra =>
      @child α inst cap (expand before) (expand after) terminal symbol marked anchor offset extra) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun
    definition := none
    coordinates := #[0, 2, 3, 4, 5, 6, 7, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev RangeParams :=
  Σ α : Type u, Σ _ : DecidableEq α, Σ β : Type v,
    Σ _ : α → Nat, Σ _ : List α, Σ _ : List α, Σ _ : α, Σ _ : α,
    Σ _ : β → α, Σ _ : Anchor, Nat

private abbrev ChildRangeSignature :=
  signature RangeParams.{u, v} (fun p => Nat × p.2.2.1) (fun p => List p.1)

private abbrev childRangeArena : Arena where
  signature := ChildRangeSignature.{u, v}
  Law R := ∀ {α : Type u} [inst : DecidableEq α] {β : Type v} (cap : α → Nat)
            (_hcap : ∀ s, 0 < cap s) (before after : List α) (terminal symbol : α)
            (mark : β → α) (anchor : Anchor) (offset bound : Nat),
          offset < cap symbol → offset + 1 ≤ bound →
          Set.range (fun p : Nat × β =>
            R.readout () ⟨α, inst, β, cap, before, after, terminal, symbol, mark, anchor, offset⟩ p) =
          Set.range (fun p : Fin (bound + 1) × β =>
            child cap before after terminal symbol (mark p.2) anchor offset p.1.val)

private def childRangeActual : Realization ChildRangeSignature.{u, v} :=
  realize ChildRangeSignature.{u, v} (fun _ ⟨α, inst, _, cap, before, after, terminal, symbol, mark, anchor, offset⟩ p =>
      @child α inst cap before after terminal symbol (mark p.2) anchor offset p.1) (fun e => nomatch e)

private def childRangeBad : Realization ChildRangeSignature.{u, v} :=
  realize ChildRangeSignature.{u, v} (fun _ _ _ => []) (fun e => nomatch e)

private theorem childRange_rejected : ¬ childRangeArena.{u, v}.Law childRangeBad := by
  intro h
  have heq := h (α := Sample.{u}) (β := Sample.{v}) (fun _ => 1) (fun _ => by decide)
    [] [] no no (fun _ => yes) .left 0 1 (by decide) (by decide)
  have hm : ([] : List Sample.{u}) ∈ Set.range (fun p : Nat × Sample.{v} =>
    childRangeBad.readout () ⟨Sample.{u}, inferInstance, Sample.{v}, fun _ => 1, [], [],
      no, no, fun _ => yes, .left, 0⟩ p) := ⟨(0, no), rfl⟩
  rw [heq] at hm
  rcases hm with ⟨⟨⟨value, hv⟩, _⟩, hh⟩
  have bound : value = 0 ∨ value = 1 := by omega
  rcases bound with rfl | rfl <;> first
  | exact (by decide : child (fun _ : Sample.{u} => 1) [] [] no no yes .left 0 0 ≠ []) hh
  | exact (by decide : child (fun _ : Sample.{u} => 1) [] [] no no yes .left 0 1 ≠ []) hh

def childRangeEvidence : Registration childRangeArena.{u, v} (type_of% (@anchored_child_range.{u, v})) where
  actual := childRangeActual
  bridge := Iff.rfl
  variation := ⟨(@anchored_child_range.{u, v}), childRangeBad, childRange_rejected⟩
  sensitivity := sensitivity childRangeArena.Law childRangeActual childRangeBad childRange_rejected
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨Sample.{u}, inferInstance, Sample.{v}, fun _ => 1, [], [],
    no, no, fun _ => yes, .left, 0⟩, (0, no), (1, no), by decide⟩

def childRangeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchored_child_range.{u, v}) (Realization ChildRangeSignature.{u, v}) Unit Unit where
  unitName := `BipartiteLadder.SaturatedRun.anchored_child_range.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun.childRangeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨childRangeArena⟩
  objectArena := .source ⟨childRangeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source childRangeArena ⟨childRangeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ChildRangeSignature.{u, v}
    (fun _ ⟨α, inst, _, cap, before, after, terminal, symbol, mark, anchor, offset⟩ p =>
      @child α inst cap before after terminal symbol (mark p.2) anchor offset p.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun
    definition := none
    coordinates := #[0, 2, 3, 5, 6, 7, 8, 9, 10, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.SaturatedRun
