import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan

noncomputable section


private def witnessEdge : Tree := .node 0 [.node 1 []]

private def witnessFork : Tree := .node 0 [.node 1 [], .node 2 []]

private def decreasingEdge : Tree := .node 1 [.node 0 []]

private abbrev attachDetachSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Tree)
    (fun _ => Tree) (fun _ => Tree)

private def attachDetachActual : Realization attachDetachSignature :=
  realize attachDetachSignature (fun _ u v => attachRight u v) (fun e => nomatch e)

private def attachDetachRejected : Realization attachDetachSignature :=
  realize attachDetachSignature (fun _ _ _ => .node 0 []) (fun e => nomatch e)

private abbrev attachDetachArena : Arena where
  signature := attachDetachSignature
  Law r := ∀ {t u v : Tree}, detachRight t = some (u, v) → r.readout () u v = t

private theorem attachDetachRejects : ¬ attachDetachArena.Law attachDetachRejected := by
  intro h
  have bad := h (t := witnessEdge) (u := .node 0 []) (v := .node 1 []) rfl
  change Tree.node 0 [] = witnessEdge at bad
  simp [witnessEdge] at bad

def attachDetachFamily : Registration attachDetachArena (type_of% @attachRight_detachRight) where
  actual := attachDetachActual
  bridge := Iff.rfl
  variation := ⟨attachRight_detachRight, attachDetachRejected, attachDetachRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    attachDetachArena.Law attachDetachActual attachDetachRejected attachDetachRejects
  dependence := by
    intro role
    cases role
    refine ⟨.node 0 [], .node 1 [], .node 2 [], ?_⟩
    simp [attachDetachActual, realize, attachRight, Tree.label, Tree.children]

private abbrev detachNoneSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => Option (Tree × Tree))

private def detachNoneActual : Realization detachNoneSignature :=
  realize detachNoneSignature (fun _ _ t => detachRight t) (fun e => nomatch e)

private def detachNoneRejected : Realization detachNoneSignature :=
  realize detachNoneSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev detachNoneArena : Arena where
  signature := detachNoneSignature
  Law r := ∀ {t : Tree}, (r.readout () () t = none ↔ t.children = [])

private theorem detachNoneRejects : ¬ detachNoneArena.Law detachNoneRejected := by
  intro h
  have bad := (h (t := witnessEdge)).mp rfl
  simp [witnessEdge, Tree.children] at bad

def detachNoneFamily : Registration detachNoneArena (type_of% @detachRight_eq_none) where
  actual := detachNoneActual
  bridge := Iff.rfl
  variation := ⟨detachRight_eq_none, detachNoneRejected, detachNoneRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    detachNoneArena.Law detachNoneActual detachNoneRejected detachNoneRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), .node 0 [], witnessEdge, ?_⟩
    intro bad
    change none = some (Tree.node 0 [], Tree.node 1 []) at bad
    cases bad

private abbrev graftLabelsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Tree)
    (fun _ => Tree) (fun _ => List Nat)

private def graftLabelsActual : Realization graftLabelsSignature :=
  realize graftLabelsSignature (fun _ u v => (attachRight u v).labels) (fun e => nomatch e)

private def graftLabelsRejected : Realization graftLabelsSignature :=
  realize graftLabelsSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev graftLabelsArena : Arena where
  signature := graftLabelsSignature
  Law r := ∀ (u v : Tree), r.readout () u v = u.labels ++ v.labels

private theorem graftLabelsRejects : ¬ graftLabelsArena.Law graftLabelsRejected := by
  intro h
  have bad := h (.node 0 []) (.node 1 [])
  simp [graftLabelsRejected, realize, Tree.labels] at bad

def graftLabelsFamily : Registration graftLabelsArena (type_of% @attachRight_labels) where
  actual := graftLabelsActual
  bridge := Iff.rfl
  variation := ⟨attachRight_labels, graftLabelsRejected, graftLabelsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    graftLabelsArena.Law graftLabelsActual graftLabelsRejected graftLabelsRejects
  dependence := by
    intro role
    cases role
    refine ⟨.node 0 [], .node 1 [], .node 2 [], ?_⟩
    simp [graftLabelsActual, realize, attachRight_labels, Tree.labels]

private abbrev graftLeafLabelsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Tree)
    (fun _ => Tree) (fun _ => List Nat)

private def graftLeafLabelsActual : Realization graftLeafLabelsSignature :=
  realize graftLeafLabelsSignature (fun _ u v => (attachRight u v).leafLabels) (fun e => nomatch e)

private def graftLeafLabelsRejected : Realization graftLeafLabelsSignature :=
  realize graftLeafLabelsSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev graftLeafLabelsArena : Arena where
  signature := graftLeafLabelsSignature
  Law r := ∀ (u v : Tree), r.readout () u v = forestLeaves u.children ++ v.leafLabels

private theorem graftLeafLabelsRejects : ¬ graftLeafLabelsArena.Law graftLeafLabelsRejected := by
  intro h
  have bad := h (.node 0 []) (.node 1 [])
  simp [graftLeafLabelsRejected, realize, forestLeaves, Tree.children, Tree.leafLabels] at bad

def graftLeafLabelsFamily : Registration graftLeafLabelsArena (type_of% @attachRight_leafLabels) where
  actual := graftLeafLabelsActual
  bridge := Iff.rfl
  variation := ⟨attachRight_leafLabels, graftLeafLabelsRejected, graftLeafLabelsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    graftLeafLabelsArena.Law graftLeafLabelsActual graftLeafLabelsRejected graftLeafLabelsRejects
  dependence := by
    intro role
    cases role
    refine ⟨.node 0 [], .node 1 [], .node 2 [], ?_⟩
    simp [graftLeafLabelsActual, realize, attachRight_leafLabels, forestLeaves,
      Tree.children, Tree.leafLabels]

private abbrev graftDegreeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Tree)
    (fun _ => Tree) (fun _ => Nat)

private def graftDegreeActual : Realization graftDegreeSignature :=
  realize graftDegreeSignature (fun _ v u => (attachRight u v).children.length) (fun e => nomatch e)

private def graftDegreeRejected : Realization graftDegreeSignature :=
  realize graftDegreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev graftDegreeArena : Arena where
  signature := graftDegreeSignature
  Law r := ∀ (u v : Tree), r.readout () v u = u.children.length + 1

private theorem graftDegreeRejects : ¬ graftDegreeArena.Law graftDegreeRejected := by
  intro h
  have bad := h (.node 0 []) (.node 1 [])
  change 0 = 1 at bad
  cases bad

def graftDegreeFamily : Registration graftDegreeArena (type_of% @attachRight_root_degree) where
  actual := graftDegreeActual
  bridge := Iff.rfl
  variation := ⟨attachRight_root_degree, graftDegreeRejected, graftDegreeRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    graftDegreeArena.Law graftDegreeActual graftDegreeRejected graftDegreeRejects
  dependence := by
    intro role
    cases role
    refine ⟨.node 2 [], .node 0 [], witnessEdge, ?_⟩
    simp only [graftDegreeActual, realize, attachRight_root_degree]
    simp [witnessEdge, Tree.children]

private abbrev graftLeafCountSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Tree)
    (fun _ => Tree) (fun _ => Nat)

private def graftLeafCountActual : Realization graftLeafCountSignature :=
  realize graftLeafCountSignature (fun _ u v => (attachRight u v).leafLabels.length) (fun e => nomatch e)

private def graftLeafCountRejected : Realization graftLeafCountSignature :=
  realize graftLeafCountSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev graftLeafCountArena : Arena where
  signature := graftLeafCountSignature
  Law r := ∀ (u v : Tree), r.readout () u v = (forestLeaves u.children).length + v.leafLabels.length

private theorem graftLeafCountRejects : ¬ graftLeafCountArena.Law graftLeafCountRejected := by
  intro h
  have bad := h (.node 0 []) (.node 1 [])
  simp [graftLeafCountRejected, realize, forestLeaves, Tree.children, Tree.leafLabels] at bad

def graftLeafCountFamily : Registration graftLeafCountArena (type_of% @attachRight_leafCount) where
  actual := graftLeafCountActual
  bridge := Iff.rfl
  variation := ⟨attachRight_leafCount, graftLeafCountRejected, graftLeafCountRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    graftLeafCountArena.Law graftLeafCountActual graftLeafCountRejected graftLeafCountRejects
  dependence := by
    intro role
    cases role
    refine ⟨.node 0 [], .node 1 [], witnessFork, ?_⟩
    simp [graftLeafCountActual, realize, attachRight_leafCount, witnessFork, forestLeaves,
      Tree.children, Tree.leafLabels]

private abbrev graftDepthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Tree)
    (fun _ => Tree) (fun _ => Nat)

private def graftDepthActual : Realization graftDepthSignature :=
  realize graftDepthSignature (fun _ u v => (attachRight u v).lastDepth) (fun e => nomatch e)

private def graftDepthRejected : Realization graftDepthSignature :=
  realize graftDepthSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev graftDepthArena : Arena where
  signature := graftDepthSignature
  Law r := ∀ (u v : Tree), r.readout () u v = v.lastDepth + 1

private theorem graftDepthRejects : ¬ graftDepthArena.Law graftDepthRejected := by
  intro h
  have bad := h (.node 0 []) (.node 1 [])
  simp [graftDepthRejected, realize, Tree.lastDepth, Tree.rightPath_node, forestRightPath] at bad

def graftDepthFamily : Registration graftDepthArena (type_of% @attachRight_lastDepth) where
  actual := graftDepthActual
  bridge := Iff.rfl
  variation := ⟨attachRight_lastDepth, graftDepthRejected, graftDepthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    graftDepthArena.Law graftDepthActual graftDepthRejected graftDepthRejects
  dependence := by
    intro role
    cases role
    refine ⟨.node 2 [], .node 0 [], witnessEdge, ?_⟩
    simp only [graftDepthActual, realize, attachRight_lastDepth]
    simp [witnessEdge, Tree.lastDepth, Tree.rightPath_node, forestRightPath]

private abbrev graftParentSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Tree)
    (fun _ => Tree) (fun _ => Option Nat)

private def graftParentActual : Realization graftParentSignature :=
  realize graftParentSignature (fun _ u v => (attachRight u v).lastParent) (fun e => nomatch e)

private def graftParentRejected : Realization graftParentSignature :=
  realize graftParentSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev graftParentArena : Arena where
  signature := graftParentSignature
  Law r := ∀ (u v : Tree), r.readout () u v = some (v.lastParent.getD u.label)

private theorem graftParentRejects : ¬ graftParentArena.Law graftParentRejected := by
  intro h
  have bad := h (.node 2 []) (.node 0 [])
  change none = some _ at bad
  cases bad

def graftParentFamily : Registration graftParentArena (type_of% @attachRight_lastParent) where
  actual := graftParentActual
  bridge := Iff.rfl
  variation := ⟨attachRight_lastParent, graftParentRejected, graftParentRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    graftParentArena.Law graftParentActual graftParentRejected graftParentRejects
  dependence := by
    intro role
    cases role
    refine ⟨.node 2 [], .node 0 [], witnessEdge, ?_⟩
    simp only [graftParentActual, realize, attachRight_lastParent]
    simp [witnessEdge, Tree.lastParent, Tree.rightPath_node, forestRightPath, Tree.label]

private abbrev relabelLabelsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat)
    (fun _ => Tree) (fun _ => List Nat)

private def relabelLabelsActual : Realization relabelLabelsSignature :=
  realize relabelLabelsSignature (fun _ f t => (t.relabel f).labels) (fun e => nomatch e)

private def relabelLabelsRejected : Realization relabelLabelsSignature :=
  realize relabelLabelsSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev relabelLabelsArena : Arena where
  signature := relabelLabelsSignature
  Law r := ∀ (f : Nat → Nat) (t : Tree), r.readout () f t = t.labels.map f

private theorem relabelLabelsRejects : ¬ relabelLabelsArena.Law relabelLabelsRejected := by
  intro h
  have bad := h id (.node 1 [])
  simp [relabelLabelsRejected, realize, Tree.labels] at bad

def relabelLabelsFamily : Registration relabelLabelsArena (type_of% @Tree.labels_relabel) where
  actual := relabelLabelsActual
  bridge := Iff.rfl
  variation := ⟨Tree.labels_relabel, relabelLabelsRejected, relabelLabelsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    relabelLabelsArena.Law relabelLabelsActual relabelLabelsRejected relabelLabelsRejects
  dependence := by
    intro role
    cases role
    refine ⟨id, .node 1 [], .node 2 [], ?_⟩
    simp [relabelLabelsActual, realize, Tree.labels_relabel, Tree.labels]

private abbrev relabelLeavesSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat)
    (fun _ => Tree) (fun _ => List Nat)

private def relabelLeavesActual : Realization relabelLeavesSignature :=
  realize relabelLeavesSignature (fun _ f t => (t.relabel f).leafLabels) (fun e => nomatch e)

private def relabelLeavesRejected : Realization relabelLeavesSignature :=
  realize relabelLeavesSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev relabelLeavesArena : Arena where
  signature := relabelLeavesSignature
  Law r := ∀ (f : Nat → Nat) (t : Tree), r.readout () f t = t.leafLabels.map f

private theorem relabelLeavesRejects : ¬ relabelLeavesArena.Law relabelLeavesRejected := by
  intro h
  have bad := h id (.node 1 [])
  simp [relabelLeavesRejected, realize, Tree.leafLabels] at bad

def relabelLeavesFamily : Registration relabelLeavesArena (type_of% @Tree.leafLabels_relabel) where
  actual := relabelLeavesActual
  bridge := Iff.rfl
  variation := ⟨Tree.leafLabels_relabel, relabelLeavesRejected, relabelLeavesRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    relabelLeavesArena.Law relabelLeavesActual relabelLeavesRejected relabelLeavesRejects
  dependence := by
    intro role
    cases role
    refine ⟨id, .node 1 [], .node 2 [], ?_⟩
    simp [relabelLeavesActual, realize, Tree.leafLabels_relabel, Tree.leafLabels]

private abbrev relabelCompSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : Nat → Nat => Nat → Nat))
    (fun _ => Tree) (fun _ => Tree)

private def relabelCompActual : Realization relabelCompSignature :=
  realize relabelCompSignature (fun _ p t => (t.relabel p.1).relabel p.2) (fun e => nomatch e)

private def relabelCompRejected : Realization relabelCompSignature :=
  realize relabelCompSignature (fun _ _ _ => .node 0 []) (fun e => nomatch e)

private abbrev relabelCompArena : Arena where
  signature := relabelCompSignature
  Law r := ∀ (f g : Nat → Nat) (t : Tree), r.readout () ⟨f, g⟩ t = t.relabel (g ∘ f)

private theorem relabelCompRejects : ¬ relabelCompArena.Law relabelCompRejected := by
  intro h
  have bad := h id id (.node 1 [])
  simp [relabelCompRejected, realize, Tree.relabel] at bad

def relabelCompFamily : Registration relabelCompArena (type_of% @Tree.relabel_comp) where
  actual := relabelCompActual
  bridge := Iff.rfl
  variation := ⟨Tree.relabel_comp, relabelCompRejected, relabelCompRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    relabelCompArena.Law relabelCompActual relabelCompRejected relabelCompRejects
  dependence := by
    intro role
    cases role
    refine ⟨⟨id, id⟩, .node 0 [], .node 1 [], ?_⟩
    simp [relabelCompActual, realize, Tree.relabel]

private abbrev relabelEqOnSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat)
    (fun _ => Tree) (fun _ => Tree)

private def relabelEqOnActual : Realization relabelEqOnSignature :=
  realize relabelEqOnSignature (fun _ f t => t.relabel f) (fun e => nomatch e)

private def relabelEqOnRejected : Realization relabelEqOnSignature :=
  realize relabelEqOnSignature (fun _ _ _ => .node 0 []) (fun e => nomatch e)

private abbrev relabelEqOnArena : Arena where
  signature := relabelEqOnSignature
  Law r := ∀ (f : Nat → Nat) (t : Tree), (∀ a ∈ t.labels, f a = a) → r.readout () f t = t

private theorem relabelEqOnRejects : ¬ relabelEqOnArena.Law relabelEqOnRejected := by
  intro h
  have bad := h id (.node 1 []) (fun _ _ => rfl)
  change Tree.node 0 [] = Tree.node 1 [] at bad
  simp at bad

def relabelEqOnFamily : Registration relabelEqOnArena (type_of% @Tree.relabel_eq_of_eqOn) where
  actual := relabelEqOnActual
  bridge := Iff.rfl
  variation := ⟨Tree.relabel_eq_of_eqOn, relabelEqOnRejected, relabelEqOnRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    relabelEqOnArena.Law relabelEqOnActual relabelEqOnRejected relabelEqOnRejects
  dependence := by
    intro role
    cases role
    refine ⟨id, .node 0 [], .node 1 [], ?_⟩
    simp [relabelEqOnActual, realize, Tree.relabel]

private abbrev relabelHeapSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat)
    (fun _ => Tree) (fun _ => Tree)

private def relabelHeapActual : Realization relabelHeapSignature :=
  realize relabelHeapSignature (fun _ f t => t.relabel f) (fun e => nomatch e)

private def relabelHeapRejected : Realization relabelHeapSignature :=
  realize relabelHeapSignature (fun _ _ _ => decreasingEdge) (fun e => nomatch e)

private abbrev relabelHeapArena : Arena where
  signature := relabelHeapSignature
  Law r := ∀ (f : Nat → Nat) (t : Tree), (∀ a ∈ t.labels, ∀ b ∈ t.labels, a < b → f a < f b) → t.Heap → (r.readout () f t).Heap

private theorem relabelHeapRejects : ¬ relabelHeapArena.Law relabelHeapRejected := by
  intro h
  have bad := h id (.node 0 []) (fun _ _ _ _ hlt => hlt) (by simp [Tree.Heap])
  have hedge : decreasingEdge.Heap := bad
  simp [decreasingEdge, Tree.Heap, Tree.label] at hedge

def relabelHeapFamily : Registration relabelHeapArena (type_of% @Tree.relabel_heap) where
  actual := relabelHeapActual
  bridge := Iff.rfl
  variation := ⟨Tree.relabel_heap, relabelHeapRejected, relabelHeapRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    relabelHeapArena.Law relabelHeapActual relabelHeapRejected relabelHeapRejects
  dependence := by
    intro role
    cases role
    refine ⟨id, .node 0 [], .node 1 [], ?_⟩
    simp [relabelHeapActual, realize, Tree.relabel]

private abbrev relabelIncreasingSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat)
    (fun _ => Tree) (fun _ => List Nat)

private def relabelIncreasingActual : Realization relabelIncreasingSignature :=
  realize relabelIncreasingSignature (fun _ f t => (t.relabel f).leafLabels) (fun e => nomatch e)

private def relabelIncreasingRejected : Realization relabelIncreasingSignature :=
  realize relabelIncreasingSignature (fun _ _ _ => [1, 0]) (fun e => nomatch e)

private abbrev relabelIncreasingArena : Arena where
  signature := relabelIncreasingSignature
  Law r := ∀ (f : Nat → Nat) (t : Tree), (∀ a ∈ t.labels, ∀ b ∈ t.labels, a < b → f a < f b) → t.leafLabels.Pairwise (· < ·) →
    (r.readout () f t).Pairwise (· < ·)

private theorem relabelIncreasingRejects : ¬ relabelIncreasingArena.Law relabelIncreasingRejected := by
  intro h
  have bad := h id (.node 0 []) (fun _ _ _ _ hlt => hlt) (by simp [Tree.leafLabels])
  change ([1, 0] : List Nat).Pairwise (· < ·) at bad
  simp at bad

def relabelIncreasingFamily : Registration relabelIncreasingArena (type_of% @Tree.relabel_leaves_increasing) where
  actual := relabelIncreasingActual
  bridge := Iff.rfl
  variation := ⟨Tree.relabel_leaves_increasing, relabelIncreasingRejected, relabelIncreasingRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    relabelIncreasingArena.Law relabelIncreasingActual relabelIncreasingRejected relabelIncreasingRejects
  dependence := by
    intro role
    cases role
    refine ⟨id, .node 0 [], .node 1 [], ?_⟩
    simp [relabelIncreasingActual, realize, Tree.leafLabels_relabel, Tree.leafLabels]

private abbrev firstLeafBoundSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => Nat)

private def firstLeafBoundActual : Realization firstLeafBoundSignature :=
  realize firstLeafBoundSignature (fun _ _ t => t.firstLeaf) (fun e => nomatch e)

private def firstLeafBoundRejected : Realization firstLeafBoundSignature :=
  realize firstLeafBoundSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev firstLeafBoundArena : Arena where
  signature := firstLeafBoundSignature
  Law r := ∀ (t : Tree), t.leafLabels.Pairwise (· < ·) → ∀ (h : Nat),
    (h ≤ r.readout () () t ↔ ∀ b ∈ t.leafLabels, h ≤ b)

private theorem firstLeafBoundRejects : ¬ firstLeafBoundArena.Law firstLeafBoundRejected := by
  intro h
  have bad := h (.node 1 []) (by simp [Tree.leafLabels]) 1
  have impossible : 1 ≤ 0 := bad.mpr (by simp [Tree.leafLabels])
  exact (by decide : ¬ 1 ≤ 0) impossible

def firstLeafBoundFamily : Registration firstLeafBoundArena (type_of% @Tree.firstLeaf_ge_iff) where
  actual := firstLeafBoundActual
  bridge := Iff.rfl
  variation := ⟨Tree.firstLeaf_ge_iff, firstLeafBoundRejected, firstLeafBoundRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    firstLeafBoundArena.Law firstLeafBoundActual firstLeafBoundRejected firstLeafBoundRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), .node 0 [], .node 1 [], ?_⟩
    simp [firstLeafBoundActual, realize, Tree.firstLeaf, Tree.leafLabels]

private abbrev graftFirstLeafSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Tree)
    (fun _ => Tree) (fun _ => Nat)

private def graftFirstLeafActual : Realization graftFirstLeafSignature :=
  realize graftFirstLeafSignature (fun _ u v => (attachRight u v).firstLeaf) (fun e => nomatch e)

private def graftFirstLeafRejected : Realization graftFirstLeafSignature :=
  realize graftFirstLeafSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev graftFirstLeafArena : Arena where
  signature := graftFirstLeafSignature
  Law r := ∀ (u v : Tree), r.readout () u v = if u.children = [] then v.firstLeaf else u.firstLeaf

private theorem graftFirstLeafRejects : ¬ graftFirstLeafArena.Law graftFirstLeafRejected := by
  intro h
  have bad := h (.node 0 []) (.node 1 [])
  simp [graftFirstLeafRejected, realize, Tree.children, Tree.firstLeaf, Tree.leafLabels] at bad

def graftFirstLeafFamily : Registration graftFirstLeafArena (type_of% @attachRight_firstLeaf) where
  actual := graftFirstLeafActual
  bridge := Iff.rfl
  variation := ⟨attachRight_firstLeaf, graftFirstLeafRejected, graftFirstLeafRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    graftFirstLeafArena.Law graftFirstLeafActual graftFirstLeafRejected graftFirstLeafRejects
  dependence := by
    intro role
    cases role
    refine ⟨.node 0 [], .node 1 [], .node 2 [], ?_⟩
    simp only [graftFirstLeafActual, realize, attachRight_firstLeaf]
    simp [Tree.children, Tree.firstLeaf, Tree.leafLabels]

def attachDetachRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attachRight_detachRight) (Realization attachDetachSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.attachRight_detachRight.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.attachDetachFamily
  realizationSource := none
  generated := false
  arena := .source ⟨attachDetachArena⟩
  objectArena := .source ⟨attachDetachArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attachDetachArena ⟨attachDetachFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize attachDetachSignature (fun _ u v => attachRight u v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def detachNoneRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@detachRight_eq_none) (Realization detachNoneSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.detachRight_eq_none.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.detachNoneFamily
  realizationSource := none
  generated := false
  arena := .source ⟨detachNoneArena⟩
  objectArena := .source ⟨detachNoneArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source detachNoneArena ⟨detachNoneFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize detachNoneSignature (fun _ _ t => detachRight t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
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

def graftLabelsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attachRight_labels) (Realization graftLabelsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.attachRight_labels.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.graftLabelsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨graftLabelsArena⟩
  objectArena := .source ⟨graftLabelsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source graftLabelsArena ⟨graftLabelsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graftLabelsSignature (fun _ u v => (attachRight u v).labels) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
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

def graftLeafLabelsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attachRight_leafLabels) (Realization graftLeafLabelsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.attachRight_leafLabels.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.graftLeafLabelsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨graftLeafLabelsArena⟩
  objectArena := .source ⟨graftLeafLabelsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source graftLeafLabelsArena ⟨graftLeafLabelsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graftLeafLabelsSignature (fun _ u v => (attachRight u v).leafLabels) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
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

def graftDegreeRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attachRight_root_degree) (Realization graftDegreeSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.attachRight_root_degree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.graftDegreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨graftDegreeArena⟩
  objectArena := .source ⟨graftDegreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source graftDegreeArena ⟨graftDegreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graftDegreeSignature (fun _ v u => (attachRight u v).children.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def graftLeafCountRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attachRight_leafCount) (Realization graftLeafCountSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.attachRight_leafCount.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.graftLeafCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨graftLeafCountArena⟩
  objectArena := .source ⟨graftLeafCountArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source graftLeafCountArena ⟨graftLeafCountFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graftLeafCountSignature (fun _ u v => (attachRight u v).leafLabels.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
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

def graftDepthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attachRight_lastDepth) (Realization graftDepthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.attachRight_lastDepth.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.graftDepthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨graftDepthArena⟩
  objectArena := .source ⟨graftDepthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source graftDepthArena ⟨graftDepthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graftDepthSignature (fun _ u v => (attachRight u v).lastDepth) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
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

def graftParentRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attachRight_lastParent) (Realization graftParentSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.attachRight_lastParent.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.graftParentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨graftParentArena⟩
  objectArena := .source ⟨graftParentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source graftParentArena ⟨graftParentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graftParentSignature (fun _ u v => (attachRight u v).lastParent) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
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

def relabelLabelsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.labels_relabel) (Realization relabelLabelsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.labels_relabel.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.relabelLabelsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relabelLabelsArena⟩
  objectArena := .source ⟨relabelLabelsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relabelLabelsArena ⟨relabelLabelsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize relabelLabelsSignature (fun _ f t => (t.relabel f).labels) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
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

def relabelLeavesRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.leafLabels_relabel) (Realization relabelLeavesSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.leafLabels_relabel.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.relabelLeavesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relabelLeavesArena⟩
  objectArena := .source ⟨relabelLeavesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relabelLeavesArena ⟨relabelLeavesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize relabelLeavesSignature (fun _ f t => (t.relabel f).leafLabels) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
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

def relabelCompRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.relabel_comp) (Realization relabelCompSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.relabel_comp.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.relabelCompFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relabelCompArena⟩
  objectArena := .source ⟨relabelCompArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relabelCompArena ⟨relabelCompFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize relabelCompSignature (fun _ p t => (t.relabel p.1).relabel p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def relabelEqOnRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.relabel_eq_of_eqOn) (Realization relabelEqOnSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.relabel_eq_of_eqOn.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.relabelEqOnFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relabelEqOnArena⟩
  objectArena := .source ⟨relabelEqOnArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relabelEqOnArena ⟨relabelEqOnFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize relabelEqOnSignature (fun _ f t => t.relabel f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def relabelHeapRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.relabel_heap) (Realization relabelHeapSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.relabel_heap.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.relabelHeapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relabelHeapArena⟩
  objectArena := .source ⟨relabelHeapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relabelHeapArena ⟨relabelHeapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize relabelHeapSignature (fun _ f t => t.relabel f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def relabelIncreasingRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.relabel_leaves_increasing) (Realization relabelIncreasingSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.relabel_leaves_increasing.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.relabelIncreasingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relabelIncreasingArena⟩
  objectArena := .source ⟨relabelIncreasingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relabelIncreasingArena ⟨relabelIncreasingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize relabelIncreasingSignature (fun _ f t => (t.relabel f).leafLabels) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def firstLeafBoundRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.firstLeaf_ge_iff) (Realization firstLeafBoundSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.firstLeaf_ge_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.firstLeafBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨firstLeafBoundArena⟩
  objectArena := .source ⟨firstLeafBoundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source firstLeafBoundArena ⟨firstLeafBoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize firstLeafBoundSignature (fun _ _ t => t.firstLeaf) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def graftFirstLeafRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attachRight_firstLeaf) (Realization graftFirstLeafSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.attachRight_firstLeaf.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting.graftFirstLeafFamily
  realizationSource := none
  generated := false
  arena := .source ⟨graftFirstLeafArena⟩
  objectArena := .source ⟨graftFirstLeafArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source graftFirstLeafArena ⟨graftFirstLeafFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graftFirstLeafSignature (fun _ u v => (attachRight u v).firstLeaf) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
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

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting
