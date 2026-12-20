import Mathlib.Util.TermReduce
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan

noncomputable section


private def singleton (label : Nat) : Tree := .node label []
private def edge : Tree := .node 0 [singleton 1]

private theorem singletonHeap (label : Nat) : (singleton label).Heap := by
  simp [singleton, Tree.Heap]

private theorem leafRun (i : Nat) : ForestRun i [singleton i] [F] :=
  ForestRun.cons [] [] [] (by simp) (ForestRun.nil (i + 1))

private def chainStream : Streams 2 :=
  ⟨⟨1, [B, F]⟩, ⟨by simp [Legal, Trace, Fits, F, B, width, next], rfl⟩⟩

private def forkStream : Streams 2 :=
  ⟨⟨2, [F, F]⟩, ⟨by simp [Legal, Trace, Fits, F, width, next], rfl⟩⟩

private def chainTree : Trees 2 := streamToTree chainStream
private def forkTree : Trees 2 := streamToTree forkStream

private theorem nilOpsOfRun {i : Nat} {ts : List Tree} (h : ForestRun i ts []) :
    ts = [] := by
  cases h
  rfl

private abbrev rootInLabelsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => List Nat)

private def rootInLabelsActual : Realization rootInLabelsSignature :=
  realize rootInLabelsSignature (fun _ _ t => t.labels) (fun e => nomatch e)

private def rootInLabelsRejected : Realization rootInLabelsSignature :=
  realize rootInLabelsSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev rootInLabelsArena : Arena where
  signature := rootInLabelsSignature
  Law r := ∀ (t : Tree), t.label ∈ r.readout () () t

private theorem rootInLabelsRejects : ¬ rootInLabelsArena.Law rootInLabelsRejected := by
  intro h
  have hb := h (singleton 0)
  change 0 ∈ ([] : List Nat) at hb
  simp at hb

def rootInLabelsFamily : Registration rootInLabelsArena (type_of% @Tree.label_mem_labels) where
  actual := rootInLabelsActual
  bridge := Iff.rfl
  variation := ⟨@Tree.label_mem_labels, rootInLabelsRejected, rootInLabelsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    rootInLabelsArena.Law rootInLabelsActual rootInLabelsRejected rootInLabelsRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), singleton 0, singleton 1, ?_⟩
    simp [rootInLabelsActual, realize, singleton, Tree.labels]

private abbrev rootLabelBoundSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => Nat)

private def rootLabelBoundActual : Realization rootLabelBoundSignature :=
  realize rootLabelBoundSignature (fun _ _ t => t.label) (fun e => nomatch e)

private def rootLabelBoundRejected : Realization rootLabelBoundSignature :=
  realize rootLabelBoundSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev rootLabelBoundArena : Arena where
  signature := rootLabelBoundSignature
  Law r := ∀ (t : Tree), t.Heap → ∀ {b : Nat}, b ∈ t.labels → r.readout () () t ≤ b

private theorem rootLabelBoundRejects : ¬ rootLabelBoundArena.Law rootLabelBoundRejected := by
  intro h
  have hb : 1 ≤ (0 : Nat) := h (singleton 0) (singletonHeap 0) (b := 0)
    (by simp [singleton, Tree.labels])
  omega

def rootLabelBoundFamily : Registration rootLabelBoundArena (type_of% @Tree.label_le_of_mem) where
  actual := rootLabelBoundActual
  bridge := Iff.rfl
  variation := ⟨@Tree.label_le_of_mem, rootLabelBoundRejected, rootLabelBoundRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    rootLabelBoundArena.Law rootLabelBoundActual rootLabelBoundRejected rootLabelBoundRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), singleton 0, singleton 1, ?_⟩
    change (0 : Nat) ≠ 1
    decide

private abbrev leafLabelRowSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => List Nat)

private def leafLabelRowActual : Realization leafLabelRowSignature :=
  realize leafLabelRowSignature (fun _ _ t => t.leafLabels) (fun e => nomatch e)

private def leafLabelRowRejected : Realization leafLabelRowSignature :=
  realize leafLabelRowSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev leafLabelRowArena : Arena where
  signature := leafLabelRowSignature
  Law r := ∀ (t : Tree), r.readout () () t ≠ []

private theorem leafLabelRowRejects : ¬ leafLabelRowArena.Law leafLabelRowRejected := by
  exact fun h => h (singleton 0) rfl

def leafLabelRowFamily : Registration leafLabelRowArena (type_of% @Tree.leafLabels_ne_nil) where
  actual := leafLabelRowActual
  bridge := Iff.rfl
  variation := ⟨@Tree.leafLabels_ne_nil, leafLabelRowRejected, leafLabelRowRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    leafLabelRowArena.Law leafLabelRowActual leafLabelRowRejected leafLabelRowRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), singleton 0, edge, ?_⟩
    simp [leafLabelRowActual, realize, edge, singleton, Tree.leafLabels]

private abbrev leafInLabelsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => List Nat)

private def leafInLabelsActual : Realization leafInLabelsSignature :=
  realize leafInLabelsSignature (fun _ _ t => t.labels) (fun e => nomatch e)

private def leafInLabelsRejected : Realization leafInLabelsSignature :=
  realize leafInLabelsSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev leafInLabelsArena : Arena where
  signature := leafInLabelsSignature
  Law r := ∀ (t : Tree) {b : Nat}, b ∈ t.leafLabels → b ∈ r.readout () () t

private theorem leafInLabelsRejects : ¬ leafInLabelsArena.Law leafInLabelsRejected := by
  intro h
  have hb := h edge (b := 1) (by simp [edge, singleton, Tree.leafLabels])
  change 1 ∈ ([] : List Nat) at hb
  simp at hb

def leafInLabelsFamily : Registration leafInLabelsArena (type_of% @Tree.mem_labels_of_mem_leafLabels) where
  actual := leafInLabelsActual
  bridge := Iff.rfl
  variation := ⟨@Tree.mem_labels_of_mem_leafLabels, leafInLabelsRejected, leafInLabelsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    leafInLabelsArena.Law leafInLabelsActual leafInLabelsRejected leafInLabelsRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), singleton 0, edge, ?_⟩
    simp [leafInLabelsActual, realize, edge, singleton, Tree.labels]

private abbrev forestLeafRowSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Tree) (fun _ => List Nat)

private def forestLeafRowActual : Realization forestLeafRowSignature :=
  realize forestLeafRowSignature (fun _ _ ts => forestLeaves ts) (fun e => nomatch e)

private def forestLeafRowRejected : Realization forestLeafRowSignature :=
  realize forestLeafRowSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev forestLeafRowArena : Arena where
  signature := forestLeafRowSignature
  Law r := ∀ {ts : List Tree}, r.readout () () ts = [] ↔ ts = []

private theorem forestLeafRowRejects : ¬ forestLeafRowArena.Law forestLeafRowRejected := by
  intro h
  have he := (h (ts := [singleton 0])).mp rfl
  cases he

def forestLeafRowFamily : Registration forestLeafRowArena (type_of% @forestLeaves_eq_nil) where
  actual := forestLeafRowActual
  bridge := Iff.rfl
  variation := ⟨@forestLeaves_eq_nil, forestLeafRowRejected, forestLeafRowRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    forestLeafRowArena.Law forestLeafRowActual forestLeafRowRejected forestLeafRowRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), [], [singleton 0], ?_⟩
    simp [forestLeafRowActual, realize, forestLeaves, singleton, Tree.leafLabels]

private abbrev packLabelRowSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : Nat => Sigma (fun _ : List Tree => List Tree)))
    (fun _ => List Tree) (fun _ => List Nat)

private def packLabelRowActual : Realization packLabelRowSignature :=
  realize packLabelRowSignature (fun _ p post => forestLabels (p.2.1 ++ Tree.node p.1 p.2.2 :: post)) (fun e => nomatch e)

private def packLabelRowRejected : Realization packLabelRowSignature :=
  realize packLabelRowSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev packLabelRowArena : Arena where
  signature := packLabelRowSignature
  Law r := ∀ (i : Nat) (pre cs post : List Tree),
            (r.readout () ⟨i, pre, cs⟩ post).Perm (i :: forestLabels (pre ++ cs ++ post))

private theorem packLabelRowRejects : ¬ packLabelRowArena.Law packLabelRowRejected := by
  intro h
  have he := (h 0 [] [] []).length_eq
  change (0 : Nat) = 1 at he
  omega

def packLabelRowFamily : Registration packLabelRowArena (type_of% @pack_labels) where
  actual := packLabelRowActual
  bridge := Iff.rfl
  variation := ⟨@pack_labels, packLabelRowRejected, packLabelRowRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    packLabelRowArena.Law packLabelRowActual packLabelRowRejected packLabelRowRejects
  dependence := by
    intro role
    cases role
    refine ⟨⟨0, [], [singleton 1]⟩, [], [singleton 2], ?_⟩
    simp [packLabelRowActual, realize, forestLabels, singleton, Tree.labels]

private abbrev pendingRowLengthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Op) (fun _ => Nat)

private def pendingRowLengthActual : Realization pendingRowLengthSignature :=
  realize pendingRowLengthSignature (fun _ _ xs => xs.length) (fun e => nomatch e)

private def pendingRowLengthRejected : Realization pendingRowLengthSignature :=
  realize pendingRowLengthSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev pendingRowLengthArena : Arena where
  signature := pendingRowLengthSignature
  Law r := ∀ {i : Nat} {ts : List Tree} {xs : List Op}, ForestRun i ts xs → Pending i (r.readout () () xs) ts

private theorem pendingRowLengthRejects : ¬ pendingRowLengthArena.Law pendingRowLengthRejected := by
  intro h
  have he := (h (leafRun 1)).1.length_eq
  simp [forestLabels, singleton, Tree.labels, pendingRowLengthRejected, realize] at he

def pendingRowLengthFamily : Registration pendingRowLengthArena (type_of% @ForestRun.pending) where
  actual := pendingRowLengthActual
  bridge := Iff.rfl
  variation := ⟨@ForestRun.pending, pendingRowLengthRejected, pendingRowLengthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    pendingRowLengthArena.Law pendingRowLengthActual pendingRowLengthRejected pendingRowLengthRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), [], [F], ?_⟩
    change (0 : Nat) ≠ 1
    decide

private abbrev decodeRowSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat)
    (fun _ => List Op) (fun _ => List Tree)

private def decodeRowActual : Realization decodeRowSignature :=
  realize decodeRowSignature (fun _ i xs => decodeForest i xs) (fun e => nomatch e)

private def decodeRowRejected : Realization decodeRowSignature :=
  realize decodeRowSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev decodeRowArena : Arena where
  signature := decodeRowSignature
  Law r := ∀ {i : Nat} {ts : List Tree} {xs : List Op}, ForestRun i ts xs → r.readout () i xs = ts

private theorem decodeRowRejects : ¬ decodeRowArena.Law decodeRowRejected := by
  intro h
  have he := h (leafRun 1)
  change ([] : List Tree) = [singleton 1] at he
  cases he

def decodeRowFamily : Registration decodeRowArena (type_of% @ForestRun.decodeForest_eq) where
  actual := decodeRowActual
  bridge := Iff.rfl
  variation := ⟨@ForestRun.decodeForest_eq, decodeRowRejected, decodeRowRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    decodeRowArena.Law decodeRowActual decodeRowRejected decodeRowRejects
  dependence := by
    intro role
    cases role
    refine ⟨1, [], [F], ?_⟩
    intro he
    change ([] : List Tree) = [singleton 1] at he
    cases he

private abbrev runForestLengthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Tree) (fun _ => Nat)

private def runForestLengthActual : Realization runForestLengthSignature :=
  realize runForestLengthSignature (fun _ _ ts => ts.length) (fun e => nomatch e)

private def runForestLengthRejected : Realization runForestLengthSignature :=
  realize runForestLengthSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev runForestLengthArena : Arena where
  signature := runForestLengthSignature
  Law r := ∀ {w : Nat} {xs : List Op}, Trace w xs → width w xs = 0 → ∀ (i : Nat),
            ∃ ts : List Tree, r.readout () () ts = w ∧ ForestRun i ts xs

private theorem runForestLengthRejects : ¬ runForestLengthArena.Law runForestLengthRejected := by
  intro h
  have ht : Trace (1 : Nat) [F] := by simp [Trace, Fits, F]
  obtain ⟨ts, he, _⟩ := h (w := 1) (xs := [F]) ht rfl 1
  change (0 : Nat) = 1 at he
  omega

def runForestLengthFamily : Registration runForestLengthArena (type_of% @exists_run_of_trace) where
  actual := runForestLengthActual
  bridge := Iff.rfl
  variation := ⟨@exists_run_of_trace, runForestLengthRejected, runForestLengthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    runForestLengthArena.Law runForestLengthActual runForestLengthRejected runForestLengthRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), [], [singleton 1], ?_⟩
    change (0 : Nat) ≠ 1
    decide

private abbrev callanRootSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => Nat)

private def callanRootActual : Realization callanRootSignature :=
  realize callanRootSignature (fun _ _ t => t.label) (fun e => nomatch e)

private def callanRootRejected : Realization callanRootSignature :=
  realize callanRootSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev callanRootArena : Arena where
  signature := callanRootSignature
  Law r := ∀ {n : Nat} {t : Tree}, IsCallanTree n t → r.readout () () t = 0

private theorem callanRootRejects : ¬ callanRootArena.Law callanRootRejected := by
  intro h
  have hc : IsCallanTree 0 (singleton 0) := by
    simp [IsCallanTree, singleton, Tree.labels, Tree.Heap, Tree.leafLabels]
  have he : (1 : Nat) = 0 := h hc
  omega

def callanRootFamily : Registration callanRootArena (type_of% @IsCallanTree.root_zero) where
  actual := callanRootActual
  bridge := Iff.rfl
  variation := ⟨@IsCallanTree.root_zero, callanRootRejected, callanRootRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    callanRootArena.Law callanRootActual callanRootRejected callanRootRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), singleton 0, singleton 1, ?_⟩
    change (0 : Nat) ≠ 1
    decide

private abbrev streamChildRowSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat)
    (fun s => Streams s) (fun _ => List Tree)

private def streamChildRowActual : Realization streamChildRowSignature :=
  realize streamChildRowSignature (fun _ _ x => (delta% Subtype.val (streamToTree x)).children) (fun e => nomatch e)

private def streamChildRowRejected : Realization streamChildRowSignature :=
  realize streamChildRowSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev streamChildRowArena : Arena where
  signature := streamChildRowSignature
  Law r := ∀ {n : Nat} (x : Streams n), ForestRun 1 (r.readout () n x) (delta% Subtype.val x).ops

private theorem streamChildRowRejects : ¬ streamChildRowArena.Law streamChildRowRejected := by
  intro h
  have hp := (h chainStream).pending.1.length_eq
  change (0 : Nat) = 2 at hp
  omega

def streamChildRowFamily : Registration streamChildRowArena (type_of% @streamToTree_run) where
  actual := streamChildRowActual
  bridge := Iff.rfl
  variation := ⟨@streamToTree_run, streamChildRowRejected, streamChildRowRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    streamChildRowArena.Law streamChildRowActual streamChildRowRejected streamChildRowRejects
  dependence := by
    intro role
    cases role
    refine ⟨2, chainStream, forkStream, ?_⟩
    intro he
    have hl := congrArg List.length he
    change (1 : Nat) = 2 at hl
    omega

private abbrev treeOperationRowSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat)
    (fun s => Trees s) (fun _ => List Op)

private def treeOperationRowActual : Realization treeOperationRowSignature :=
  realize treeOperationRowSignature (fun _ _ t => (delta% Subtype.val (treeToStream t)).ops) (fun e => nomatch e)

private def treeOperationRowRejected : Realization treeOperationRowSignature :=
  realize treeOperationRowSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev treeOperationRowArena : Arena where
  signature := treeOperationRowSignature
  Law r := ∀ {n : Nat} (t : Trees n), ForestRun 1 (delta% Subtype.val t).children (r.readout () n t)

private theorem treeOperationRowRejects : ¬ treeOperationRowArena.Law treeOperationRowRejected := by
  intro h
  have he := nilOpsOfRun (h chainTree)
  have hl := congrArg List.length he
  change (1 : Nat) = 0 at hl
  omega

def treeOperationRowFamily : Registration treeOperationRowArena (type_of% @treeToStream_run) where
  actual := treeOperationRowActual
  bridge := Iff.rfl
  variation := ⟨@treeToStream_run, treeOperationRowRejected, treeOperationRowRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    treeOperationRowArena.Law treeOperationRowActual treeOperationRowRejected treeOperationRowRejects
  dependence := by
    intro role
    cases role
    refine ⟨2, chainTree, forkTree, ?_⟩
    change ([B, F] : List Op) ≠ [F, F]
    decide

private abbrev streamRootDegreeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat)
    (fun s => Streams s) (fun _ => Nat)

private def streamRootDegreeActual : Realization streamRootDegreeSignature :=
  realize streamRootDegreeSignature (fun _ _ x => (delta% Subtype.val (streamToTree x)).children.length) (fun e => nomatch e)

private def streamRootDegreeRejected : Realization streamRootDegreeSignature :=
  realize streamRootDegreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev streamRootDegreeArena : Arena where
  signature := streamRootDegreeSignature
  Law r := ∀ {n : Nat} (x : Streams n), r.readout () n x = (delta% Subtype.val x).root

private theorem streamRootDegreeRejects : ¬ streamRootDegreeArena.Law streamRootDegreeRejected := by
  intro h
  have he : (0 : Nat) = 1 := h chainStream
  omega

def streamRootDegreeFamily : Registration streamRootDegreeArena (type_of% @streamToTree_root_degree) where
  actual := streamRootDegreeActual
  bridge := Iff.rfl
  variation := ⟨@streamToTree_root_degree, streamRootDegreeRejected, streamRootDegreeRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    streamRootDegreeArena.Law streamRootDegreeActual streamRootDegreeRejected streamRootDegreeRejects
  dependence := by
    intro role
    cases role
    refine ⟨2, chainStream, forkStream, ?_⟩
    change (1 : Nat) ≠ 2
    decide

def rootInLabelsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.label_mem_labels) (Realization rootInLabelsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.label_mem_labels.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.rootInLabelsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rootInLabelsArena⟩
  objectArena := .source ⟨rootInLabelsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rootInLabelsArena ⟨rootInLabelsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rootInLabelsSignature (fun _ _ t => t.labels) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rootLabelBoundRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.label_le_of_mem) (Realization rootLabelBoundSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.label_le_of_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.rootLabelBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rootLabelBoundArena⟩
  objectArena := .source ⟨rootLabelBoundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rootLabelBoundArena ⟨rootLabelBoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rootLabelBoundSignature (fun _ _ t => t.label) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def leafLabelRowRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.leafLabels_ne_nil) (Realization leafLabelRowSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.leafLabels_ne_nil.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.leafLabelRowFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leafLabelRowArena⟩
  objectArena := .source ⟨leafLabelRowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leafLabelRowArena ⟨leafLabelRowFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leafLabelRowSignature (fun _ _ t => t.leafLabels) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def leafInLabelsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.mem_labels_of_mem_leafLabels) (Realization leafInLabelsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.mem_labels_of_mem_leafLabels.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.leafInLabelsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leafInLabelsArena⟩
  objectArena := .source ⟨leafInLabelsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leafInLabelsArena ⟨leafInLabelsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leafInLabelsSignature (fun _ _ t => t.labels) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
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
  options := #[]

def forestLeafRowRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@forestLeaves_eq_nil) (Realization forestLeafRowSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.forestLeaves_eq_nil.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.forestLeafRowFamily
  realizationSource := none
  generated := false
  arena := .source ⟨forestLeafRowArena⟩
  objectArena := .source ⟨forestLeafRowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source forestLeafRowArena ⟨forestLeafRowFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize forestLeafRowSignature (fun _ _ ts => forestLeaves ts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def packLabelRowRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@pack_labels) (Realization packLabelRowSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.pack_labels.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.packLabelRowFamily
  realizationSource := none
  generated := false
  arena := .source ⟨packLabelRowArena⟩
  objectArena := .source ⟨packLabelRowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source packLabelRowArena ⟨packLabelRowFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize packLabelRowSignature (fun _ p post => forestLabels (p.2.1 ++ Tree.node p.1 p.2.2 :: post)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def pendingRowLengthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@ForestRun.pending) (Realization pendingRowLengthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.ForestRun.pending.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.pendingRowLengthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pendingRowLengthArena⟩
  objectArena := .source ⟨pendingRowLengthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pendingRowLengthArena ⟨pendingRowLengthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pendingRowLengthSignature (fun _ _ xs => xs.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def decodeRowRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@ForestRun.decodeForest_eq) (Realization decodeRowSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.ForestRun.decodeForest_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.decodeRowFamily
  realizationSource := none
  generated := false
  arena := .source ⟨decodeRowArena⟩
  objectArena := .source ⟨decodeRowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source decodeRowArena ⟨decodeRowFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize decodeRowSignature (fun _ i xs => decodeForest i xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def runForestLengthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@exists_run_of_trace) (Realization runForestLengthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.exists_run_of_trace.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.runForestLengthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨runForestLengthArena⟩
  objectArena := .source ⟨runForestLengthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source runForestLengthArena ⟨runForestLengthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize runForestLengthSignature (fun _ _ ts => ts.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def callanRootRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@IsCallanTree.root_zero) (Realization callanRootSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.IsCallanTree.root_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.callanRootFamily
  realizationSource := none
  generated := false
  arena := .source ⟨callanRootArena⟩
  objectArena := .source ⟨callanRootArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source callanRootArena ⟨callanRootFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize callanRootSignature (fun _ _ t => t.label) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def streamChildRowRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@streamToTree_run) (Realization streamChildRowSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.streamToTree_run.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.streamChildRowFamily
  realizationSource := none
  generated := false
  arena := .source ⟨streamChildRowArena⟩
  objectArena := .source ⟨streamChildRowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source streamChildRowArena ⟨streamChildRowFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize streamChildRowSignature (fun _ _ x => (delta% Subtype.val (streamToTree x)).children) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def treeOperationRowRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@treeToStream_run) (Realization treeOperationRowSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.treeToStream_run.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.treeOperationRowFamily
  realizationSource := none
  generated := false
  arena := .source ⟨treeOperationRowArena⟩
  objectArena := .source ⟨treeOperationRowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source treeOperationRowArena ⟨treeOperationRowFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize treeOperationRowSignature (fun _ _ t => (delta% Subtype.val (treeToStream t)).ops) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def streamRootDegreeRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@streamToTree_root_degree) (Realization streamRootDegreeSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.streamToTree_root_degree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees.streamRootDegreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨streamRootDegreeArena⟩
  objectArena := .source ⟨streamRootDegreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source streamRootDegreeArena ⟨streamRootDegreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize streamRootDegreeSignature (fun _ _ x => (delta% Subtype.val (streamToTree x)).children.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
