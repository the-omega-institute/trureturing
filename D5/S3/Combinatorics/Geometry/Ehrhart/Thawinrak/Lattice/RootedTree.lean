/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/RootedTree
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rooted Tree for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.SquarefreeDegrees

/-! A tree rooted at the extra right vertex. Each left vertex chooses its
only edge if it is a leaf and the edge to its right child otherwise. -/

set_option autoImplicit false
open Finset SimpleGraph MatrixTransportation
open scoped Classical

open MatrixTransportation (parentEdge existsUnique_parentEdge right_parent_iff)

namespace ThawinrakSquarefree

variable {L R : Type*} {r : L → Option R → Prop} {P : Edge r → Prop}

abbrev root : L ⊕ Option R := .inr none

def towardChild (P : Edge r → Prop) (e : Edge r) : Prop :=
  ((graph P).deleteEdges {e.key}).Reachable e.left root

theorem exists_leftParent (hT : (graph P).IsTree) (u : L) :
    ∃! e : Edge r, P e ∧ e.val.1 = u ∧ ¬towardChild P e := by
  have h := existsUnique_parentEdge hT (root := root) (a := .inl u) (by simp [root])
  convert h using 2
  rename_i e
  by_cases hEq : e.val.1 = u
  · simp [parentEdge, towardChild, Edge.left, Edge.right, hEq]
  · simp [parentEdge, Edge.left, Edge.right, hEq, Ne.symm hEq]

theorem exists_rightParent (hT : (graph P).IsTree) (j : R) :
    ∃! e : Edge r, P e ∧ e.val.2 = some j ∧ towardChild P e := by
  have h := existsUnique_parentEdge hT (root := root) (a := .inr (some j)) (by simp [root])
  refine (existsUnique_congr ?_).mp h
  intro e
  constructor
  · intro he
    have hright : (Sum.inr (some j) : L ⊕ Option R) = e.right := by
      exact he.2.1.resolve_left (by simp [Edge.left])
    exact ⟨he.1, (Sum.inr.inj hright).symm,
      (right_parent_iff hT root he.1).mp (hright ▸ he)⟩
  · rintro ⟨he, hj, hr⟩
    have hright : e.right = (Sum.inr (some j) : L ⊕ Option R) := congrArg Sum.inr hj
    exact hright ▸ (right_parent_iff hT root he).mpr hr

theorem child_ne_root (hT : (graph P).IsTree) {e : Edge r} (he : P e)
    (hr : towardChild P e) : e.val.2 ≠ none := by
  intro hn
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic
    ((graph_adj_edge P e).mpr he))) (by simpa [towardChild, Edge.key, Edge.right, hn] using hr)

variable [Fintype L] [Fintype R]

noncomputable def incidentEdges (P : Edge r → Prop) (u : L) : Finset (Edge r) :=
  univ.filter (fun e => P e ∧ e.val.1 = u)

theorem mem_incidentEdges (u : L) (e : Edge r) :
    e ∈ incidentEdges P u ↔ P e ∧ e.val.1 = u := by
  simp [incidentEdges]

/-- A degree-two row has one child edge, and a degree-one row has none. -/
theorem incident_shape (hT : (graph P).IsTree) (u : L)
    (hdeg : (incidentEdges P u).card ≤ 2) :
    ∃ e ∈ incidentEdges P u, ¬towardChild P e ∧
      (incidentEdges P u = {e} ∨
        ∃ d ∈ incidentEdges P u, towardChild P d ∧ incidentEdges P u = {d, e}) := by
  obtain ⟨e, he, huniq⟩ := exists_leftParent hT u
  have hm := (mem_incidentEdges u e).mpr ⟨he.1, he.2.1⟩
  refine ⟨e, hm, he.2.2, ?_⟩
  by_cases h : (incidentEdges P u).erase e = ∅
  · left
    simpa [h] using (insert_erase hm).symm
  · right
    have hcard := card_erase_of_mem hm
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    obtain ⟨d, hd⟩ := card_eq_one.mp (show ((incidentEdges P u).erase e).card = 1 by omega)
    have hdm : d ∈ (incidentEdges P u).erase e := by rw [hd]; exact mem_singleton_self _
    obtain ⟨hne, hm'⟩ := mem_erase.mp hdm
    have hde := (mem_incidentEdges u d).mp hm'
    have hc : towardChild P d := by
      by_contra hn
      exact hne (huniq d ⟨hde.1, hde.2, hn⟩)
    exact ⟨d, hm', hc, by simpa [hd, pair_comm] using (insert_erase hm).symm⟩

def baseEdge (P : Edge r → Prop) (e : Edge r) : Prop :=
  P e ∧ (towardChild P e ∨ (incidentEdges P e.val.1).card = 1)

theorem existsUnique_baseEdge (hT : (graph P).IsTree) (u : L)
    (hdeg : (incidentEdges P u).card ≤ 2) :
    ∃! e, baseEdge P e ∧ e.val.1 = u := by
  obtain ⟨e, he, hep, hshape | ⟨d, hd, hdc, hshape⟩⟩ := incident_shape hT u hdeg
  · obtain ⟨heP, heu⟩ := (mem_incidentEdges u e).mp he
    refine ⟨e, ⟨⟨heP, Or.inr ?_⟩, heu⟩, ?_⟩
    · simp [heu, hshape]
    · intro b hb
      have hm := (mem_incidentEdges u b).mpr ⟨hb.1.1, hb.2⟩
      simpa [hshape] using hm
  · obtain ⟨hdP, hdu⟩ := (mem_incidentEdges u d).mp hd
    have hne : d ≠ e := fun h => hep (h ▸ hdc)
    refine ⟨d, ⟨⟨hdP, Or.inl hdc⟩, hdu⟩, ?_⟩
    intro b hb
    have hm := (mem_incidentEdges u b).mpr ⟨hb.1.1, hb.2⟩
    rcases (show b = d ∨ b = e by simpa [hshape] using hm) with h | rfl
    · exact h
    · exact False.elim (hb.1.2.elim hep (by simp [hb.2, hshape, hne]))

noncomputable def baseFlow (P : Edge r → Prop) : Flow r :=
  fun e => if baseEdge P e then 1 else 0

theorem baseFlow_row (hT : (graph P).IsTree) {u : L}
    (hdeg : (incidentEdges P u).card ≤ 2) : row (baseFlow P) u = 1 := by
  obtain ⟨d, hd, huniq⟩ := existsUnique_baseEdge hT u hdeg
  rw [row_eq_sum, sum_eq_single d _ (by simp)]
  · simp [baseFlow, hd.1, hd.2]
  · intro e _ hne
    by_cases hu : e.val.1 = u
    · have hn : ¬baseEdge P e := fun h => hne (huniq e ⟨h, hu⟩)
      simp [baseFlow, hn, hu]
    · simp [Ne.symm hu]

/-- Number of left leaf children at a nonroot right vertex. -/
noncomputable def leafChildren (P : Edge r → Prop) (j : R) : ℕ :=
  (univ.filter fun e => baseEdge P e ∧ e.val.2 = some j ∧ ¬towardChild P e).card

theorem baseFlow_col (hT : (graph P).IsTree) (j : R) :
    col (baseFlow P) (some j) = (leafChildren P j : ℤ) + 1 := by
  classical
  obtain ⟨d, hd, huniq⟩ := exists_rightParent hT j
  let A := univ.filter (fun e => baseEdge P e ∧ e.val.2 = some j)
  have hA : col (baseFlow P) (some j) = (A.card : ℤ) := by
    rw [col_eq_sum, ← sum_boole]
    apply sum_congr rfl
    intro e _
    by_cases h : e.val.2 = some j
    · simp [baseFlow, h]
    · simp [h, Ne.symm h]
  rw [hA]
  have hs : A = insert d (univ.filter fun e =>
      baseEdge P e ∧ e.val.2 = some j ∧ ¬towardChild P e) := by
    ext e
    simp only [A, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨he, hj⟩
      by_cases h : towardChild P e
      · exact Or.inl (huniq e ⟨he.1, hj, h⟩)
      · exact Or.inr ⟨he, hj, h⟩
    · rintro (rfl | ⟨he, hj, _⟩)
      · exact ⟨⟨hd.1, Or.inl hd.2.2⟩, hd.2.1⟩
      · exact ⟨he, hj⟩
  rw [hs, card_insert_of_notMem]
  · simp [leafChildren]
  · simp [hd.2.2]

end ThawinrakSquarefree

