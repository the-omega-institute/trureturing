import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan

noncomputable section

private abbrev labelAtGetElemSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => Nat) (fun _ => Nat)

private def labelAtGetElemActual : Realization labelAtGetElemSignature :=
  realize labelAtGetElemSignature (fun _ labels i => labelAt labels i) (fun e => nomatch e)

private def labelAtGetElemRejected : Realization labelAtGetElemSignature :=
  realize labelAtGetElemSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev labelAtGetElemArena : Arena where
  signature := labelAtGetElemSignature
  Law r := ∀ {labels : List Nat} {i : Nat} (hi : i < labels.length),
    r.readout () labels i = labels[i]

private theorem labelAtGetElemRejects : ¬ labelAtGetElemArena.Law labelAtGetElemRejected := by
  intro h
  have hbad := h (labels := [1, 2]) (i := 0) (by decide)
  change 0 = 1 at hbad
  cases hbad

def labelAtGetElemFamily : Registration labelAtGetElemArena (type_of% @labelAt_eq_getElem) where
  actual := labelAtGetElemActual
  bridge := Iff.rfl
  variation := ⟨labelAt_eq_getElem, labelAtGetElemRejected, labelAtGetElemRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    labelAtGetElemArena.Law labelAtGetElemActual labelAtGetElemRejected labelAtGetElemRejects
  dependence := by
    intro role
    cases role
    exact ⟨[1, 2], 0, 1, by decide⟩

private theorem singletonCallan : IsCallanTree 0 (.node 0 []) := by
  simp [IsCallanTree, Tree.labels, Tree.Heap, Tree.leafLabels]

private def witnessEdge : Tree := .node 0 [.node 1 []]


private abbrev labelAtMemSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => Nat) (fun _ => Nat)

private def labelAtMemActual : Realization labelAtMemSignature :=
  realize labelAtMemSignature (fun _ labels i => labelAt labels i) (fun e => nomatch e)

private def labelAtMemRejected : Realization labelAtMemSignature :=
  realize labelAtMemSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev labelAtMemArena : Arena where
  signature := labelAtMemSignature
  Law r := ∀ {labels : List Nat} {i : Nat}, i < labels.length → r.readout () labels i ∈ labels

private theorem labelAtMemRejects : ¬ labelAtMemArena.Law labelAtMemRejected := by
  intro h
  have bad := h (labels := [1, 2]) (i := 0) (by decide)
  change 0 ∈ ([1, 2] : List Nat) at bad
  simp at bad

def labelAtMemFamily : Registration labelAtMemArena (type_of% @labelAt_mem) where
  actual := labelAtMemActual
  bridge := Iff.rfl
  variation := ⟨labelAt_mem, labelAtMemRejected, labelAtMemRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    labelAtMemArena.Law labelAtMemActual labelAtMemRejected labelAtMemRejects
  dependence := by
    intro role
    cases role
    exact ⟨[1, 2], 0, 1, by decide⟩

private abbrev labelAtLtSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => Nat) (fun _ => Nat)

private def labelAtLtActual : Realization labelAtLtSignature :=
  realize labelAtLtSignature (fun _ labels i => labelAt labels i) (fun e => nomatch e)

private def labelAtLtRejected : Realization labelAtLtSignature :=
  realize labelAtLtSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev labelAtLtArena : Arena where
  signature := labelAtLtSignature
  Law r := ∀ {labels : List Nat} (_hs : labels.Pairwise (· < ·)) {i j : Nat},
    i < j → j < labels.length → r.readout () labels i < labelAt labels j

private theorem labelAtLtRejects : ¬ labelAtLtArena.Law labelAtLtRejected := by
  intro h
  have bad := h (labels := [1, 2]) (by decide) (i := 0) (j := 1) (by decide) (by decide)
  change 2 < 2 at bad
  exact (Nat.lt_irrefl 2) bad

def labelAtLtFamily : Registration labelAtLtArena (type_of% @labelAt_lt) where
  actual := labelAtLtActual
  bridge := Iff.rfl
  variation := ⟨labelAt_lt, labelAtLtRejected, labelAtLtRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    labelAtLtArena.Law labelAtLtActual labelAtLtRejected labelAtLtRejects
  dependence := by
    intro role
    cases role
    exact ⟨[1, 2], 0, 1, by decide⟩

private abbrev labelRankBoundSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => Nat) (fun _ => Nat)

private def labelRankBoundActual : Realization labelRankBoundSignature :=
  realize labelRankBoundSignature (fun _ labels a => labelRank labels a) (fun e => nomatch e)

private def labelRankBoundRejected : Realization labelRankBoundSignature :=
  realize labelRankBoundSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev labelRankBoundArena : Arena where
  signature := labelRankBoundSignature
  Law r := ∀ {labels : List Nat} {a : Nat}, a ∈ labels → r.readout () labels a < labels.length

private theorem labelRankBoundRejects : ¬ labelRankBoundArena.Law labelRankBoundRejected := by
  intro h
  have bad := h (labels := [1, 2]) (a := 1) (by decide)
  change 2 < 2 at bad
  exact (Nat.lt_irrefl 2) bad

def labelRankBoundFamily : Registration labelRankBoundArena (type_of% @labelRank_lt_length) where
  actual := labelRankBoundActual
  bridge := Iff.rfl
  variation := ⟨labelRank_lt_length, labelRankBoundRejected, labelRankBoundRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    labelRankBoundArena.Law labelRankBoundActual labelRankBoundRejected labelRankBoundRejects
  dependence := by
    intro role
    cases role
    exact ⟨[1, 2], 1, 2, by decide⟩

private abbrev labelAtLabelRankSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => Nat) (fun _ => Nat)

private def labelAtLabelRankActual : Realization labelAtLabelRankSignature :=
  realize labelAtLabelRankSignature (fun _ labels a => labelAt labels (labelRank labels a)) (fun e => nomatch e)

private def labelAtLabelRankRejected : Realization labelAtLabelRankSignature :=
  realize labelAtLabelRankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev labelAtLabelRankArena : Arena where
  signature := labelAtLabelRankSignature
  Law r := ∀ {labels : List Nat} {a : Nat}, a ∈ labels → r.readout () labels a = a

private theorem labelAtLabelRankRejects : ¬ labelAtLabelRankArena.Law labelAtLabelRankRejected := by
  intro h
  have bad := h (labels := [1, 2]) (a := 1) (by decide)
  change 0 = 1 at bad
  cases bad

def labelAtLabelRankFamily : Registration labelAtLabelRankArena (type_of% @labelAt_labelRank) where
  actual := labelAtLabelRankActual
  bridge := Iff.rfl
  variation := ⟨labelAt_labelRank, labelAtLabelRankRejected, labelAtLabelRankRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    labelAtLabelRankArena.Law labelAtLabelRankActual labelAtLabelRankRejected labelAtLabelRankRejects
  dependence := by
    intro role
    cases role
    exact ⟨[1, 2], 1, 2, by decide⟩

private abbrev firstLeafMemSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => Nat)

private def firstLeafMemActual : Realization firstLeafMemSignature :=
  realize firstLeafMemSignature (fun _ _ t => t.firstLeaf) (fun e => nomatch e)

private def firstLeafMemRejected : Realization firstLeafMemSignature :=
  realize firstLeafMemSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev firstLeafMemArena : Arena where
  signature := firstLeafMemSignature
  Law r := ∀ (t : Tree), r.readout () () t ∈ t.leafLabels

private theorem firstLeafMemRejects : ¬ firstLeafMemArena.Law firstLeafMemRejected := by
  intro h
  have bad := h (.node 1 [])
  simp [firstLeafMemRejected, realize, Tree.leafLabels] at bad

def firstLeafMemFamily : Registration firstLeafMemArena (type_of% @Tree.firstLeaf_mem) where
  actual := firstLeafMemActual
  bridge := Iff.rfl
  variation := ⟨Tree.firstLeaf_mem, firstLeafMemRejected, firstLeafMemRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    firstLeafMemArena.Law firstLeafMemActual firstLeafMemRejected firstLeafMemRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), .node 0 [], .node 1 [], by
      simp [firstLeafMemActual, realize, Tree.firstLeaf, Tree.leafLabels]⟩

private abbrev firstLeafRelabelSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat)
    (fun _ => Tree) (fun _ => Nat)

private def firstLeafRelabelActual : Realization firstLeafRelabelSignature :=
  realize firstLeafRelabelSignature (fun _ f t => (t.relabel f).firstLeaf) (fun e => nomatch e)

private def firstLeafRelabelRejected : Realization firstLeafRelabelSignature :=
  realize firstLeafRelabelSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev firstLeafRelabelArena : Arena where
  signature := firstLeafRelabelSignature
  Law r := ∀ (f : Nat → Nat) (t : Tree), r.readout () f t = f t.firstLeaf

private theorem firstLeafRelabelRejects : ¬ firstLeafRelabelArena.Law firstLeafRelabelRejected := by
  intro h
  have bad := h id (.node 1 [])
  simp [firstLeafRelabelRejected, realize, Tree.firstLeaf, Tree.leafLabels] at bad

def firstLeafRelabelFamily : Registration firstLeafRelabelArena (type_of% @Tree.firstLeaf_relabel) where
  actual := firstLeafRelabelActual
  bridge := Iff.rfl
  variation := ⟨Tree.firstLeaf_relabel, firstLeafRelabelRejected, firstLeafRelabelRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    firstLeafRelabelArena.Law firstLeafRelabelActual firstLeafRelabelRejected firstLeafRelabelRejects
  dependence := by
    intro role
    cases role
    exact ⟨id, .node 0 [], .node 1 [], by
      simp [firstLeafRelabelActual, realize, Tree.relabel, Tree.firstLeaf, Tree.leafLabels]⟩

private abbrev lastParentRelabelSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat)
    (fun _ => Tree) (fun _ => Option Nat)

private def lastParentRelabelActual : Realization lastParentRelabelSignature :=
  realize lastParentRelabelSignature (fun _ f t => (t.relabel f).lastParent) (fun e => nomatch e)

private def lastParentRelabelRejected : Realization lastParentRelabelSignature :=
  realize lastParentRelabelSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev lastParentRelabelArena : Arena where
  signature := lastParentRelabelSignature
  Law r := ∀ (f : Nat → Nat) (t : Tree), r.readout () f t = t.lastParent.map f

private theorem lastParentRelabelRejects : ¬ lastParentRelabelArena.Law lastParentRelabelRejected := by
  intro h
  have bad := h id witnessEdge
  simp [lastParentRelabelRejected, realize, witnessEdge, Tree.lastParent,
    Tree.rightPath_node, forestRightPath] at bad

def lastParentRelabelFamily : Registration lastParentRelabelArena (type_of% @Tree.lastParent_relabel) where
  actual := lastParentRelabelActual
  bridge := Iff.rfl
  variation := ⟨Tree.lastParent_relabel, lastParentRelabelRejected, lastParentRelabelRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lastParentRelabelArena.Law lastParentRelabelActual lastParentRelabelRejected lastParentRelabelRejects
  dependence := by
    intro role
    cases role
    exact ⟨id, .node 0 [], witnessEdge, by
      simp [lastParentRelabelActual, realize, witnessEdge, Tree.relabel, Tree.lastParent,
        Tree.rightPath_node, forestRightPath]⟩

private abbrev lastDepthRelabelSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat)
    (fun _ => Tree) (fun _ => Nat)

private def lastDepthRelabelActual : Realization lastDepthRelabelSignature :=
  realize lastDepthRelabelSignature (fun _ f t => (t.relabel f).lastDepth) (fun e => nomatch e)

private def lastDepthRelabelRejected : Realization lastDepthRelabelSignature :=
  realize lastDepthRelabelSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev lastDepthRelabelArena : Arena where
  signature := lastDepthRelabelSignature
  Law r := ∀ (f : Nat → Nat) (t : Tree), r.readout () f t = t.lastDepth

private theorem lastDepthRelabelRejects : ¬ lastDepthRelabelArena.Law lastDepthRelabelRejected := by
  intro h
  have bad := h id witnessEdge
  simp [lastDepthRelabelRejected, realize, witnessEdge, Tree.lastDepth,
    Tree.rightPath_node, forestRightPath] at bad

def lastDepthRelabelFamily : Registration lastDepthRelabelArena (type_of% @Tree.lastDepth_relabel) where
  actual := lastDepthRelabelActual
  bridge := Iff.rfl
  variation := ⟨Tree.lastDepth_relabel, lastDepthRelabelRejected, lastDepthRelabelRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lastDepthRelabelArena.Law lastDepthRelabelActual lastDepthRelabelRejected lastDepthRelabelRejects
  dependence := by
    intro role
    cases role
    exact ⟨id, .node 0 [], witnessEdge, by
      simp [lastDepthRelabelActual, realize, witnessEdge, Tree.relabel, Tree.lastDepth,
        Tree.rightPath_node, forestRightPath]⟩

private abbrev callanLastLeafSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => Option Nat)

private def callanLastLeafActual : Realization callanLastLeafSignature :=
  realize callanLastLeafSignature (fun _ _ t => t.leafLabels.getLast?) (fun e => nomatch e)

private def callanLastLeafRejected : Realization callanLastLeafSignature :=
  realize callanLastLeafSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev callanLastLeafArena : Arena where
  signature := callanLastLeafSignature
  Law r := ∀ {n : Nat} {t : Tree}, IsCallanTree n t → r.readout () () t = some n

private theorem callanLastLeafRejects : ¬ callanLastLeafArena.Law callanLastLeafRejected := by
  intro h
  have bad := h singletonCallan
  change none = some 0 at bad
  cases bad

def callanLastLeafFamily : Registration callanLastLeafArena (type_of% @IsCallanTree.lastLeaf_eq) where
  actual := callanLastLeafActual
  bridge := Iff.rfl
  variation := ⟨IsCallanTree.lastLeaf_eq, callanLastLeafRejected, callanLastLeafRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    callanLastLeafArena.Law callanLastLeafActual callanLastLeafRejected callanLastLeafRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), .node 0 [], witnessEdge, by
      simp [callanLastLeafActual, realize, witnessEdge, Tree.leafLabels]⟩

private abbrev relabelLastLeafSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => Nat) (fun _ => Nat)

private def relabelLastLeafActual : Realization relabelLastLeafSignature :=
  realize relabelLastLeafSignature (fun _ labels i => labelAt labels i) (fun e => nomatch e)

private def relabelLastLeafRejected : Realization relabelLastLeafSignature :=
  realize relabelLastLeafSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev relabelLastLeafArena : Arena where
  signature := relabelLastLeafSignature
  Law r := ∀ {n : Nat} {labels : List Nat} {hlen : labels.length = n + 1}
    {hs : labels.Pairwise (· < ·)} (t : Trees n),
    (relabelEquiv n labels hlen hs t).1.leafLabels.getLast? = some (r.readout () labels n)

private theorem relabelLastLeafRejects : ¬ relabelLastLeafArena.Law relabelLastLeafRejected := by
  intro h
  have bad := h (n := 0) (labels := [1]) (hlen := by decide) (hs := by decide)
    ⟨.node 0 [], singletonCallan⟩
  rw [relabelEquiv_lastLeaf] at bad
  change some 1 = some 0 at bad
  cases bad

def relabelLastLeafFamily : Registration relabelLastLeafArena (type_of% @relabelEquiv_lastLeaf) where
  actual := relabelLastLeafActual
  bridge := Iff.rfl
  variation := ⟨relabelEquiv_lastLeaf, relabelLastLeafRejected, relabelLastLeafRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    relabelLastLeafArena.Law relabelLastLeafActual relabelLastLeafRejected relabelLastLeafRejects
  dependence := by
    intro role
    cases role
    exact ⟨[1, 2], 0, 1, by decide⟩

private abbrev labelAtCutSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : List Nat => List Nat))
    (fun _ => Nat) (fun _ => Nat)

private def labelAtCutActual : Realization labelAtCutSignature :=
  realize labelAtCutSignature (fun _ p i => labelAt (p.1 ++ p.2) i) (fun e => nomatch e)

private def labelAtCutRejected : Realization labelAtCutSignature :=
  realize labelAtCutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev labelAtCutArena : Arena where
  signature := labelAtCutSignature
  Law r := ∀ {low high : List Nat} {h i : Nat},
    (∀ b ∈ low, b < h) → (∀ b ∈ high, h ≤ b) → i < (low ++ high).length →
    (h ≤ r.readout () ⟨low, high⟩ i ↔ low.length ≤ i)

private theorem labelAtCutRejects : ¬ labelAtCutArena.Law labelAtCutRejected := by
  intro h
  have bad := h (low := [0]) (high := [1]) (h := 1) (i := 1) (by simp) (by simp) (by decide)
  have impossible : 1 ≤ 0 := bad.mpr (by decide)
  exact (by decide : ¬ 1 ≤ 0) impossible

def labelAtCutFamily : Registration labelAtCutArena (type_of% @labelAt_cut) where
  actual := labelAtCutActual
  bridge := Iff.rfl
  variation := ⟨labelAt_cut, labelAtCutRejected, labelAtCutRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    labelAtCutArena.Law labelAtCutActual labelAtCutRejected labelAtCutRejects
  dependence := by
    intro role
    cases role
    exact ⟨⟨[0], [1]⟩, 0, 1, by decide⟩

private abbrev relabelFirstLeafCutSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => Nat)

private def relabelFirstLeafCutActual : Realization relabelFirstLeafCutSignature :=
  realize relabelFirstLeafCutSignature (fun _ _ t => t.firstLeaf) (fun e => nomatch e)

private def relabelFirstLeafCutRejected : Realization relabelFirstLeafCutSignature :=
  realize relabelFirstLeafCutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev relabelFirstLeafCutArena : Arena where
  signature := relabelFirstLeafCutSignature
  Law r := ∀ {n h : Nat} {low high : List Nat}
    {hlen : (low ++ high).length = n + 1} {hs : (low ++ high).Pairwise (· < ·)},
    (∀ b ∈ low, b < h) → (∀ b ∈ high, h ≤ b) → ∀ (t : Trees n),
    (h ≤ r.readout () () (relabelEquiv n (low ++ high) hlen hs t).1 ↔
      low.length ≤ t.1.firstLeaf)

private theorem relabelFirstLeafCutRejects : ¬ relabelFirstLeafCutArena.Law relabelFirstLeafCutRejected := by
  intro h
  have bad := h (n := 0) (h := 1) (low := []) (high := [1]) (hlen := by decide)
    (hs := by decide) (by simp) (by simp) ⟨.node 0 [], singletonCallan⟩
  have impossible : 1 ≤ 0 := bad.mpr (by decide)
  exact (by decide : ¬ 1 ≤ 0) impossible

def relabelFirstLeafCutFamily : Registration relabelFirstLeafCutArena (type_of% @relabelEquiv_firstLeaf_cut) where
  actual := relabelFirstLeafCutActual
  bridge := Iff.rfl
  variation := ⟨relabelEquiv_firstLeaf_cut, relabelFirstLeafCutRejected, relabelFirstLeafCutRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    relabelFirstLeafCutArena.Law relabelFirstLeafCutActual relabelFirstLeafCutRejected relabelFirstLeafCutRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), .node 0 [], .node 1 [], by
      simp [relabelFirstLeafCutActual, realize, Tree.firstLeaf, Tree.leafLabels]⟩

private abbrev callanFirstLeafBoundSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Tree) (fun _ => Nat)

private def callanFirstLeafBoundActual : Realization callanFirstLeafBoundSignature :=
  realize callanFirstLeafBoundSignature (fun _ _ t => t.firstLeaf) (fun e => nomatch e)

private def callanFirstLeafBoundRejected : Realization callanFirstLeafBoundSignature :=
  realize callanFirstLeafBoundSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev callanFirstLeafBoundArena : Arena where
  signature := callanFirstLeafBoundSignature
  Law r := ∀ {n : Nat} {t : Tree}, IsCallanTree n t → r.readout () () t ≤ n

private theorem callanFirstLeafBoundRejects : ¬ callanFirstLeafBoundArena.Law callanFirstLeafBoundRejected := by
  intro h
  have bad := h singletonCallan
  change 1 ≤ 0 at bad
  exact (by decide : ¬ 1 ≤ 0) bad

def callanFirstLeafBoundFamily : Registration callanFirstLeafBoundArena (type_of% @IsCallanTree.firstLeaf_le_size) where
  actual := callanFirstLeafBoundActual
  bridge := Iff.rfl
  variation := ⟨IsCallanTree.firstLeaf_le_size, callanFirstLeafBoundRejected, callanFirstLeafBoundRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    callanFirstLeafBoundArena.Law callanFirstLeafBoundActual callanFirstLeafBoundRejected callanFirstLeafBoundRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), .node 0 [], witnessEdge, by
      simp [callanFirstLeafBoundActual, realize, witnessEdge, Tree.firstLeaf, Tree.leafLabels]⟩

def labelAtGetElemRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@labelAt_eq_getElem) (Realization labelAtGetElemSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.labelAt_eq_getElem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.labelAtGetElemFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelAtGetElemArena⟩
  objectArena := .source ⟨labelAtGetElemArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelAtGetElemArena ⟨labelAtGetElemFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelAtGetElemSignature (fun _ labels i => labelAt labels i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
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

def labelAtMemRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@labelAt_mem) (Realization labelAtMemSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.labelAt_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.labelAtMemFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelAtMemArena⟩
  objectArena := .source ⟨labelAtMemArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelAtMemArena ⟨labelAtMemFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelAtMemSignature (fun _ labels i => labelAt labels i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def labelAtLtRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@labelAt_lt) (Realization labelAtLtSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.labelAt_lt.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.labelAtLtFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelAtLtArena⟩
  objectArena := .source ⟨labelAtLtArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelAtLtArena ⟨labelAtLtFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelAtLtSignature (fun _ labels i => labelAt labels i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def labelRankBoundRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@labelRank_lt_length) (Realization labelRankBoundSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.labelRank_lt_length.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.labelRankBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelRankBoundArena⟩
  objectArena := .source ⟨labelRankBoundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelRankBoundArena ⟨labelRankBoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelRankBoundSignature (fun _ labels a => labelRank labels a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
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

def labelAtLabelRankRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@labelAt_labelRank) (Realization labelAtLabelRankSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.labelAt_labelRank.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.labelAtLabelRankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelAtLabelRankArena⟩
  objectArena := .source ⟨labelAtLabelRankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelAtLabelRankArena ⟨labelAtLabelRankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelAtLabelRankSignature (fun _ labels a => labelAt labels (labelRank labels a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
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

def firstLeafMemRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.firstLeaf_mem) (Realization firstLeafMemSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.firstLeaf_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.firstLeafMemFamily
  realizationSource := none
  generated := false
  arena := .source ⟨firstLeafMemArena⟩
  objectArena := .source ⟨firstLeafMemArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source firstLeafMemArena ⟨firstLeafMemFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize firstLeafMemSignature (fun _ _ t => t.firstLeaf) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def firstLeafRelabelRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.firstLeaf_relabel) (Realization firstLeafRelabelSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.firstLeaf_relabel.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.firstLeafRelabelFamily
  realizationSource := none
  generated := false
  arena := .source ⟨firstLeafRelabelArena⟩
  objectArena := .source ⟨firstLeafRelabelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source firstLeafRelabelArena ⟨firstLeafRelabelFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize firstLeafRelabelSignature (fun _ f t => (t.relabel f).firstLeaf) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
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

def lastParentRelabelRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.lastParent_relabel) (Realization lastParentRelabelSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.lastParent_relabel.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.lastParentRelabelFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lastParentRelabelArena⟩
  objectArena := .source ⟨lastParentRelabelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lastParentRelabelArena ⟨lastParentRelabelFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lastParentRelabelSignature (fun _ f t => (t.relabel f).lastParent) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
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

def lastDepthRelabelRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.lastDepth_relabel) (Realization lastDepthRelabelSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.lastDepth_relabel.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.lastDepthRelabelFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lastDepthRelabelArena⟩
  objectArena := .source ⟨lastDepthRelabelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lastDepthRelabelArena ⟨lastDepthRelabelFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lastDepthRelabelSignature (fun _ f t => (t.relabel f).lastDepth) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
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

def callanLastLeafRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@IsCallanTree.lastLeaf_eq) (Realization callanLastLeafSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.IsCallanTree.lastLeaf_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.callanLastLeafFamily
  realizationSource := none
  generated := false
  arena := .source ⟨callanLastLeafArena⟩
  objectArena := .source ⟨callanLastLeafArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source callanLastLeafArena ⟨callanLastLeafFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize callanLastLeafSignature (fun _ _ t => t.leafLabels.getLast?) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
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

def relabelLastLeafRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@relabelEquiv_lastLeaf) (Realization relabelLastLeafSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.relabelEquiv_lastLeaf.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.relabelLastLeafFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relabelLastLeafArena⟩
  objectArena := .source ⟨relabelLastLeafArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relabelLastLeafArena ⟨relabelLastLeafFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize relabelLastLeafSignature (fun _ labels i => labelAt labels i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def labelAtCutRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@labelAt_cut) (Realization labelAtCutSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.labelAt_cut.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.labelAtCutFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelAtCutArena⟩
  objectArena := .source ⟨labelAtCutArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelAtCutArena ⟨labelAtCutFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelAtCutSignature (fun _ p i => labelAt (p.1 ++ p.2) i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def relabelFirstLeafCutRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@relabelEquiv_firstLeaf_cut) (Realization relabelFirstLeafCutSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.relabelEquiv_firstLeaf_cut.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.relabelFirstLeafCutFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relabelFirstLeafCutArena⟩
  objectArena := .source ⟨relabelFirstLeafCutArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relabelFirstLeafCutArena ⟨relabelFirstLeafCutFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize relabelFirstLeafCutSignature (fun _ _ t => t.firstLeaf) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def callanFirstLeafBoundRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@IsCallanTree.firstLeaf_le_size) (Realization callanFirstLeafBoundSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.IsCallanTree.firstLeaf_le_size.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks.callanFirstLeafBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨callanFirstLeafBoundArena⟩
  objectArena := .source ⟨callanFirstLeafBoundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source callanFirstLeafBoundArena ⟨callanFirstLeafBoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize callanFirstLeafBoundSignature (fun _ _ t => t.firstLeaf) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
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

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks
