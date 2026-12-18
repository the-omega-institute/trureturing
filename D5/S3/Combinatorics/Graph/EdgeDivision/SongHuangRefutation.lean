/- GID: D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.claim; result=D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.result; claim=D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.claim
   digest: A seventeen-vertex tree has singleton balanced branch-exchange orbit but is not DEDV. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Powerset

/-!
# Song–Huang Problem 5.1

The claim uses all finite simple trees and all balanced branch exchanges.
The certificate checks cut components, the edge histogram and the possible
exchanges from a single witness. Relabeling transports each step, so induction
on the actual exchange sequence suffices for the singleton isomorphism orbit.
-/

-- The required one-line utility header contains three qualified GID fields.
set_option linter.style.longLine.maxLineLength 265

open SimpleGraph

namespace SongHuangModel

/-! ## The source relation and transport -/

abbrev Tree (n : ℕ) := { G : SimpleGraph (Fin n) // G.IsTree }

def Same {n : ℕ} (T U : Tree n) : Prop :=
  Nonempty (T.val ≃g U.val)

def cut {V : Type} (G : SimpleGraph V) (u x : V) : SimpleGraph V :=
  G.deleteEdges {s(u, x)}

def branch {V : Type} (G : SimpleGraph V) (u x : V) : Set V :=
  {w | (cut G u x).Reachable x w}

noncomputable def branchSize {V : Type} (G : SimpleGraph V) (u x : V) : ℕ :=
  Nat.card (branch G u x)

noncomputable def splitSize {n : ℕ} (G : SimpleGraph (Fin n))
    (e : Sym2 (Fin n)) : ℕ :=
  e.lift ⟨fun u v => min (branchSize G u v) (branchSize G v u),
    fun _ _ => min_comm _ _⟩

noncomputable def edv {n : ℕ} (T : Tree n) (i : Fin (n / 2)) : ℕ :=
  Nat.card {e : T.val.edgeSet // splitSize T.val e.val = i.val + 1}

def eligible {V : Type} (G : SimpleGraph V) (u v : V) (S : Finset V) : Prop :=
  ∀ x ∈ S, G.Adj u x ∧ v ∉ branch G u x

def attachments {V : Type} (u : V) (S : Finset V) : Set (Sym2 V) :=
  (fun x => s(u, x)) '' (S : Set V)

noncomputable def sizeSum {V : Type} (G : SimpleGraph V) (u : V) (S : Finset V) : ℕ :=
  Finset.sum S (branchSize G u)

def exchange {V : Type} (G : SimpleGraph V) (u v : V) (S R : Finset V) :
    SimpleGraph V :=
  G.deleteEdges (attachments u S ∪ attachments v R) ⊔
    fromEdgeSet (attachments v S ∪ attachments u R)

def Step {n : ℕ} (T U : Tree n) : Prop :=
  ∃ (u v : Fin n) (S R : Finset (Fin n)),
    u ≠ v ∧ eligible T.val u v S ∧ eligible T.val v u R ∧
    sizeSum T.val u S = sizeSum T.val v R ∧ U.val = exchange T.val u v S R

def DEDV {n : ℕ} (T : Tree n) : Prop :=
  ∀ U : Tree n, edv U = edv T → Same T U

def claim : Prop :=
  ∀ (n : ℕ) (T : Tree n),
    DEDV T ↔ ∀ U : Tree n, Relation.ReflTransGen Step T U → Same T U

private def cutIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u x : V) : cut G u x ≃g cut H (f u) (f x) where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    simp [cut, f.map_rel_iff]

private theorem branch_mem_iff {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u x w : V) :
    f w ∈ branch H (f u) (f x) ↔ w ∈ branch G u x :=
  Iso.reachable_iff (φ := cutIso f u x)

private theorem branchSize_eq {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u x : V) :
    branchSize H (f u) (f x) = branchSize G u x :=
  (Nat.card_congr (f.toEquiv.subtypeEquiv (fun w => (branch_mem_iff f u x w).symm))).symm

private theorem attachments_mem_iff {V W : Type} (f : V ≃ W) (u a b : V) (S : Finset V) :
    s(f a, f b) ∈ attachments (f u) (S.map f.toEmbedding) ↔
      s(a, b) ∈ attachments u S := by
  simp only [attachments, Finset.coe_map, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, by simpa using congrArg (Sym2.map f.symm) h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, congrArg (Sym2.map f) h⟩

private def exchangeIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u v : V) (S R : Finset V) :
    exchange G u v S R ≃g
      exchange H (f.toEquiv u) (f.toEquiv v)
        (S.map f.toEquiv.toEmbedding) (R.map f.toEquiv.toEmbedding) where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    have hadj : H.Adj (f.toEquiv a) (f.toEquiv b) ↔ G.Adj a b := f.map_rel_iff
    simp only [exchange, sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_union, hadj,
      attachments_mem_iff f.toEquiv, ne_eq, Equiv.apply_eq_iff_eq]

private theorem eligible_map_iff {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u v : V) (S : Finset V) :
    eligible H (f u) (f v) (S.map f.toEquiv.toEmbedding) ↔ eligible G u v S := by
  constructor
  · intro h x hx
    have h' := h (f x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    simpa [f.map_rel_iff, branch_mem_iff] using h'
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    simpa [f.map_rel_iff, branch_mem_iff] using h y hy

private theorem sizeSum_map_eq {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u : V) (S : Finset V) :
    sizeSum H (f u) (S.map f.toEquiv.toEmbedding) = sizeSum G u S := by
  simp [sizeSum, branchSize_eq]

private theorem stepTransport {n : ℕ} {T T' U : Tree n} (f : T.val ≃g T'.val)
    (h : Step T U) : ∃ U' : Tree n, Step T' U' ∧ Same U U' := by
  obtain ⟨u, v, S, R, hne, hu, hv, hsum, heq⟩ := h
  let X := exchange T'.val (f u) (f v) (S.map f.toEquiv.toEmbedding)
    (R.map f.toEquiv.toEmbedding)
  have f' : U.val ≃g X := by
    rw [heq]
    exact exchangeIso f u v S R
  refine ⟨⟨X, (f'.isTree_iff).mp U.property⟩, ?_, ⟨f'⟩⟩
  exact ⟨f u, f v, S.map f.toEquiv.toEmbedding, R.map f.toEquiv.toEmbedding,
    f.injective.ne hne, (eligible_map_iff f _ _ _).mpr hu,
    (eligible_map_iff f _ _ _).mpr hv, by simpa only [sizeSum_map_eq], rfl⟩

private def parentGraph (p : Fin 17 → Fin 17) : SimpleGraph (Fin 17) where
  Adj x y := x ≠ y ∧ (p x = y ∨ p y = x)
  symm.symm := by
    intro x y
    exact fun ⟨h, k⟩ => ⟨h.symm, k.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

private def parentsT : Fin 17 → Fin 17 :=
  ![0,0,0,0,3,1,5,6,7,1,9,10,2,12,13,14,2]

private def T : SimpleGraph (Fin 17) := parentGraph parentsT

private def parentsU : Fin 17 → Fin 17 :=
  ![0,0,1,0,3,4,5,0,7,8,9,1,2,12,13,2,15]

private def U : SimpleGraph (Fin 17) := parentGraph parentsU

/-! ## Treehood and cut-component certificates -/

private abbrev V := Fin 17

private def ParentDecreases (p : V → V) : Prop :=
  ∀ w, w ≠ 0 → p w < w

private theorem parentsT_decrease : ParentDecreases parentsT := by
  unfold ParentDecreases
  decide

private theorem parentsU_decrease : ParentDecreases parentsU := by
  unfold ParentDecreases
  decide

private instance (p : V → V) : DecidableRel (parentGraph p).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ (p a = b ∨ p b = a)))

private theorem parent_adj {p : V → V} (hp : ParentDecreases p)
    {w : V} (hw : w ≠ 0) : (parentGraph p).Adj w (p w) :=
  ⟨(ne_of_lt (hp w hw)).symm, Or.inl rfl⟩

/-- Following the parent edges gives a path to the specified terminal vertex.
The decreasing labels make each constructed segment strictly descending. -/
private theorem reachesAlongParents {p : V → V} (hp : ParentDecreases p)
    {G : SimpleGraph V} {P : V → Prop} {root : V}
    (next : ∀ w, P w → w ≠ root → w ≠ 0 ∧ P (p w) ∧ G.Adj w (p w))
    (w : V) (hw : P w) : G.Reachable w root := by
  by_cases h : w = root
  · subst w
    exact SimpleGraph.Reachable.rfl
  · obtain ⟨hn, hP, hadj⟩ := next w hw h
    exact hadj.reachable.trans (reachesAlongParents hp next (p w) hP)
termination_by w.val
decreasing_by exact hp w hn

private def parentEdge {p : V → V} (hp : ParentDecreases p) (w : {w : V // w ≠ 0}) :
    (parentGraph p).edgeSet :=
  ⟨s(p w, (w : V)), (parent_adj hp w.2).symm⟩

private noncomputable def edgeIndex {p : V → V} (hp : ParentDecreases p) (hroot : p 0 = 0) :
    {w : V // w ≠ 0} ≃ (parentGraph p).edgeSet :=
  Equiv.ofBijective (parentEdge hp) (by
    constructor
    · intro a b hab
      have he := Sym2.eq_iff.mp (congrArg Subtype.val hab)
      apply Subtype.ext
      rcases he with ⟨_, h⟩ | ⟨h₁, h₂⟩
      · exact h
      · have ha := hp a a.2
        have hb := hp b b.2
        rw [h₁] at ha
        rw [← h₂] at hb
        exact (lt_asymm ha hb).elim
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | hf a b =>
        change a ≠ b ∧ (p a = b ∨ p b = a) at he
        cases he.2 with
        | inl h =>
          have hne : a ≠ 0 := by
            rintro rfl
            exact he.1 (hroot.symm.trans h)
          exact ⟨⟨a, hne⟩, Subtype.ext (by change s(p a, a) = s(a, b); rw [h]; exact Sym2.eq_swap)⟩
        | inr h =>
          have hne : b ≠ 0 := by
            rintro rfl
            exact he.1 (h.symm.trans hroot)
          exact ⟨⟨b, hne⟩, Subtype.ext (by change s(p b, b) = s(a, b); rw [h])⟩)

private theorem parentGraph_isTree {p : V → V} (hp : ParentDecreases p) (hroot : p 0 = 0) :
    (parentGraph p).IsTree := by
  refine (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨?_, ?_⟩
  · refine (connected_iff_exists_forall_reachable (parentGraph p)).mpr ⟨0, fun w => ?_⟩
    exact (reachesAlongParents (P := fun _ => True) hp
      (fun _ _ hn => ⟨hn, trivial, parent_adj hp hn⟩) w trivial).symm
  · rw [← Nat.card_congr (edgeIndex hp hroot)]
    simp only [Nat.card_eq_fintype_card]
    decide

private def treeT : Tree 17 := ⟨T, parentGraph_isTree parentsT_decrease rfl⟩
private def treeU : Tree 17 := ⟨U, parentGraph_isTree parentsU_decrease rfl⟩

/-- Each row is the side containing the child after its parent edge is removed.
The unused root row is empty. -/
private def masksT : V → Finset V :=
  ![∅, {1,5,6,7,8,9,10,11}, {2,12,13,14,15,16}, {3,4}, {4},
    {5,6,7,8}, {6,7,8}, {7,8}, {8}, {9,10,11}, {10,11}, {11},
    {12,13,14,15}, {13,14,15}, {14,15}, {15}, {16}]

private def masksU : V → Finset V :=
  ![∅, {1,2,11,12,13,14,15,16}, {2,12,13,14,15,16}, {3,4,5,6},
    {4,5,6}, {5,6}, {6}, {7,8,9,10}, {8,9,10}, {9,10}, {10}, {11},
    {12,13,14}, {13,14}, {14}, {15,16}, {16}]

private def MaskValid (p : V → V) (c : V) (M : Finset V) : Prop :=
  c ∈ M ∧ 0 ∉ M ∧ p c ∉ M ∧
  ∀ w, w ≠ c → (w ∈ M ↔ p w ∈ M)

private theorem masksT_valid (c : V) (hc : c ≠ 0) : MaskValid parentsT c (masksT c) := by
  revert hc
  unfold MaskValid
  fin_cases c <;> decide

private theorem masksU_valid (c : V) (hc : c ≠ 0) : MaskValid parentsU c (masksU c) := by
  revert hc
  unfold MaskValid
  fin_cases c <;> decide

private theorem invariantAlongWalk {G : SimpleGraph V} {P : V → Prop}
    (closed : ∀ ⦃a b⦄, G.Adj a b → (P a ↔ P b)) {a b : V} (walk : G.Walk a b) :
    P a ↔ P b := by
  induction walk with
  | nil => rfl
  | cons h _ ih => exact (closed h).trans ih

private theorem branch_parent_masks {p : V → V} (hp : ParentDecreases p)
    {c : V} (hc : c ≠ 0) {M : Finset V} (hm : MaskValid p c M) :
    branch (parentGraph p) (p c) c = (M : Set V) ∧
    branch (parentGraph p) c (p c) = ((Finset.univ \ M : Finset V) : Set V) := by
  obtain ⟨hchild, hzero, hparent, hside⟩ := hm
  let G := cut (parentGraph p) (p c) c
  have parentCut (w : V) (hn : w ≠ 0) (hw : w ≠ c) : G.Adj w (p w) := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨parent_adj hp hn, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · have hwp := hp w hn
      rw [h₂, h₁] at hwp
      exact lt_asymm hwp (hp c hc)
    · exact hw h₁
  have closed ⦃a b : V⦄ (h : G.Adj a b) : a ∈ M ↔ b ∈ M := by
    obtain ⟨⟨_, h⟩, hcut⟩ := SimpleGraph.deleteEdges_adj.mp h
    rcases h with h | h
    · subst b
      refine hside a (fun ha => hcut ?_)
      subst a
      exact Set.mem_singleton_iff.mpr Sym2.eq_swap
    · subst a
      refine (hside b (fun hb => hcut ?_)).symm
      subst b
      exact Set.mem_singleton _
  have onChild (w : V) (hw : w ∈ M) : G.Reachable w c := by
    refine reachesAlongParents hp (P := fun v => v ∈ M) (fun v hv hvc => ?_) w hw
    have hn : v ≠ 0 := fun hv0 => hzero (hv0 ▸ hv)
    exact ⟨hn, (hside v hvc).mp hv, parentCut v hn hvc⟩
  have onRoot (w : V) (hw : w ∉ M) : G.Reachable w 0 := by
    refine reachesAlongParents hp (P := fun v => v ∉ M) (fun v hv hv0 => ?_) w hw
    have hn : v ≠ c := fun hvc => hv (hvc ▸ hchild)
    exact ⟨hv0, fun hv' => hv ((hside v hn).mpr hv'), parentCut v hv0 hn⟩
  have cutSwap : cut (parentGraph p) c (p c) = G := by
    simp only [G, cut]
    rw [Sym2.eq_swap (a := c) (b := p c)]
  constructor
  · ext w
    change G.Reachable c w ↔ w ∈ M
    exact ⟨fun ⟨walk⟩ => (invariantAlongWalk closed walk).mp hchild,
      fun hw => (onChild w hw).symm⟩
  · have branchSwap : branch (parentGraph p) c (p c) = {w | G.Reachable (p c) w} := by
      unfold branch
      rw [cutSwap]
    rw [branchSwap]
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨walk⟩ hw => hparent ((invariantAlongWalk closed walk).mpr hw),
      fun hw => (onRoot (p c) hparent).trans (onRoot w hw).symm⟩

private theorem branchT_masks {c : V} (hc : c ≠ 0) :
    branch T (parentsT c) c = (masksT c : Set V) ∧
    branch T c (parentsT c) = ((Finset.univ \ masksT c : Finset V) : Set V) :=
  branch_parent_masks parentsT_decrease hc (masksT_valid c hc)

/-! ## Exact EDV and nonisomorphism -/

private theorem card_finset_as_set (s : Finset V) : Nat.card (s : Set V) = s.card := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_coe s

private def maskedSplit (masks : V → Finset V) (c : V) : ℕ :=
  min (masks c).card (Finset.univ \ masks c).card

private def histogram (masks : V → Finset V) (size : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : V => c ≠ 0 ∧ maskedSplit masks c = size)).card

private theorem splitSize_parent {p : V → V} (hp : ParentDecreases p)
    {masks : V → Finset V} (hm : ∀ c, c ≠ 0 → MaskValid p c (masks c))
    (c : {w : V // w ≠ 0}) :
    splitSize (parentGraph p) s(p c, (c : V)) = maskedSplit masks c := by
  obtain ⟨hforward, hreverse⟩ := branch_parent_masks hp c.2 (hm c c.2)
  change min (Nat.card (branch (parentGraph p) (p c) c))
    (Nat.card (branch (parentGraph p) c (p c))) = maskedSplit masks c
  rw [hforward, hreverse, card_finset_as_set, card_finset_as_set]
  rfl

private theorem edv_eq_histogram {p : V → V} (hp : ParentDecreases p) (hroot : p 0 = 0)
    {masks : V → Finset V} (hm : ∀ c, c ≠ 0 → MaskValid p c (masks c))
    (i : Fin (17 / 2)) :
    edv (⟨parentGraph p, parentGraph_isTree hp hroot⟩ : Tree 17) i =
      histogram masks (i.val + 1) := by
  unfold edv histogram
  let s := Finset.univ.filter (fun c : V => c ≠ 0 ∧ maskedSplit masks c = i.val + 1)
  let e := (edgeIndex hp hroot).subtypeEquiv
    (p := fun c : {w : V // w ≠ 0} => maskedSplit masks c = i.val + 1)
    (q := fun edge : (parentGraph p).edgeSet => splitSize (parentGraph p) edge.val = i.val + 1)
    (fun c => by
      change maskedSplit masks c = i.val + 1 ↔
        splitSize (parentGraph p) s(p c, (c : V)) = i.val + 1
      rw [splitSize_parent hp hm])
  let e' := (Equiv.subtypeSubtypeEquivSubtypeInter (fun c : V => c ≠ 0)
      (fun c : V => maskedSplit masks c = i.val + 1)).trans
      (Equiv.subtypeEquivRight (q := fun c => c ∈ (s : Set V)) (by simp [s]))
  exact (Nat.card_congr (e.symm.trans e')).trans (card_finset_as_set s)

private def expectedEdv : Fin (17 / 2) → ℕ := ![5, 4, 3, 2, 0, 1, 0, 1]

private theorem edvT_exact : edv treeT = expectedEdv := by
  funext i
  calc
    edv treeT i = histogram masksT (i.val + 1) :=
      edv_eq_histogram parentsT_decrease rfl masksT_valid i
    _ = expectedEdv i := by fin_cases i <;> decide

private theorem edvU_exact : edv treeU = expectedEdv := by
  funext i
  calc
    edv treeU i = histogram masksU (i.val + 1) :=
      edv_eq_histogram parentsU_decrease rfl masksU_valid i
    _ = expectedEdv i := by fin_cases i <;> decide

private def degreeReadout (p : V → V) (v : V) : ℕ :=
  (Finset.univ.filter ((parentGraph p).Adj v)).card

private theorem degree_readout (p : V → V) (v : V) :
    (parentGraph p).degree v = degreeReadout p v := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  rfl

private theorem T_leaf_has_at_most_one_degree_three_neighbor (v : V) :
    (∃ leaf, (parentGraph parentsT).Adj v leaf ∧ degreeReadout parentsT leaf = 1) →
    ∀ a b, (parentGraph parentsT).Adj v a → (parentGraph parentsT).Adj v b →
      degreeReadout parentsT a = 3 → degreeReadout parentsT b = 3 → a = b := by
  fin_cases v <;> decide

private instance : DecidableRel T.Adj := inferInstanceAs (DecidableRel (parentGraph parentsT).Adj)
private instance : DecidableRel U.Adj := inferInstanceAs (DecidableRel (parentGraph parentsU).Adj)

private theorem not_same : ¬ Same treeT treeU := by
  rintro ⟨iso⟩
  let f : U ≃g T := iso.symm
  have leaf : U.Adj 1 11 ∧ U.degree 11 = 1 := by decide
  have left : U.Adj 1 0 ∧ U.degree 0 = 3 := by decide
  have right : U.Adj 1 2 ∧ U.degree 2 = 3 := by decide
  have hleaf : degreeReadout parentsT (f 11) = 1 :=
    (degree_readout parentsT _).symm.trans ((f.degree_eq 11).trans leaf.2)
  have hleft : degreeReadout parentsT (f 0) = 3 :=
    (degree_readout parentsT _).symm.trans ((f.degree_eq 0).trans left.2)
  have hright : degreeReadout parentsT (f 2) = 3 :=
    (degree_readout parentsT _).symm.trans ((f.degree_eq 2).trans right.2)
  have heq := T_leaf_has_at_most_one_degree_three_neighbor (f 1)
    ⟨f 11, f.map_rel_iff.mpr leaf.1, hleaf⟩ (f 0) (f 2)
    (f.map_rel_iff.mpr left.1) (f.map_rel_iff.mpr right.1) hleft hright
  exact (by decide : (0 : V) ≠ 2) (f.injective heq)

/-! ## Complete one-step certificate -/

private def branchMaskT (u x : V) : Finset V :=
  if parentsT x = u then masksT x else Finset.univ \ masksT u

private theorem branch_eq_branchMaskT (u x : V) (h : T.Adj u x) :
    branch T u x = (branchMaskT u x : Set V) := by
  change u ≠ x ∧ (parentsT u = x ∨ parentsT x = u) at h
  unfold branchMaskT
  split
  · rename_i he
    have hx : x ≠ 0 := by
      rintro rfl
      exact h.1 he.symm
    rw [← he]
    exact (branchT_masks hx).1
  · rename_i he
    have hu : parentsT u = x := h.2.resolve_right he
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact h.1 hu
    rw [← hu]
    exact (branchT_masks hu0).2

private def eligibleRootsT (u v : V) : Finset V :=
  Finset.univ.filter (fun x => T.Adj u x ∧ v ∉ branchMaskT u x)

private theorem eligible_iff_subset (u v : V) (S : Finset V) :
    eligible T u v S ↔ S ⊆ eligibleRootsT u v := by
  constructor
  · intro h x hx
    obtain ⟨hadj, hout⟩ := h x hx
    rw [branch_eq_branchMaskT _ _ hadj] at hout
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hout⟩
  · intro h x hx
    obtain ⟨_, hadj, hout⟩ := Finset.mem_filter.mp (h hx)
    exact ⟨hadj, by rwa [branch_eq_branchMaskT _ _ hadj]⟩

private def maskSizeSumT (u : V) (S : Finset V) : ℕ :=
  Finset.sum S (fun x => (branchMaskT u x).card)

private theorem sizeSum_eq_maskSizeSumT (u v : V) (S : Finset V)
    (h : eligible T u v S) : sizeSum T u S = maskSizeSumT u S := by
  unfold sizeSum maskSizeSumT
  refine Finset.sum_congr rfl (fun x hx => ?_)
  unfold branchSize
  rw [branch_eq_branchMaskT _ _ (h x hx).1, card_finset_as_set]

private def attached (u : V) (S : Finset V) (a b : V) : Prop :=
  (a = u ∧ b ∈ S) ∨ (b = u ∧ a ∈ S)

private instance (u : V) (S : Finset V) (a b : V) : Decidable (attached u S a b) := by
  unfold attached
  infer_instance

private theorem attachments_iff (u : V) (S : Finset V) (a b : V) :
    s(a, b) ∈ attachments u S ↔ attached u S a b := by
  simp only [attachments, Set.mem_image, Finset.mem_coe, Sym2.eq_iff, attached]
  constructor
  · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, hx⟩
    · exact Or.inr ⟨rfl, hx⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨b, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, h, Or.inr ⟨rfl, rfl⟩⟩

private def exchangeAdjT (u v : V) (S R : Finset V) (a b : V) : Prop :=
  (T.Adj a b ∧ ¬ (attached u S a b ∨ attached v R a b)) ∨
    ((attached v S a b ∨ attached u R a b) ∧ a ≠ b)

private instance (u v : V) (S R : Finset V) (a b : V) :
    Decidable (exchangeAdjT u v S R a b) := by
  unfold exchangeAdjT
  infer_instance

private theorem exchange_adj_iff (u v : V) (S R : Finset V) (a b : V) :
    (exchange T u v S R).Adj a b ↔ exchangeAdjT u v S R a b := by
  simp only [exchange, sup_adj, deleteEdges_adj, fromEdgeSet_adj,
    Set.mem_union, attachments_iff, exchangeAdjT]

private structure ExchangeRow where
  u : V
  v : V
  x : V
  y : V
  swaps : List (V × V)

private def rows : Fin 20 → ExchangeRow :=
  ![⟨0, 6, 3, 7, [(3, 7), (4, 8)]⟩,
    ⟨0, 9, 3, 10, [(3, 10), (4, 11)]⟩,
    ⟨0, 13, 3, 14, [(3, 14), (4, 15)]⟩,
    ⟨1, 2, 5, 12, [(5, 12), (6, 13), (7, 14), (8, 15)]⟩,
    ⟨1, 5, 9, 6, [(6, 9), (7, 10), (8, 11)]⟩,
    ⟨1, 12, 9, 13, [(9, 13), (10, 14), (11, 15)]⟩,
    ⟨2, 3, 16, 4, [(4, 16)]⟩,
    ⟨2, 7, 16, 8, [(8, 16)]⟩,
    ⟨2, 10, 16, 11, [(11, 16)]⟩,
    ⟨2, 14, 16, 15, [(15, 16)]⟩,
    ⟨3, 7, 4, 8, [(4, 8)]⟩,
    ⟨3, 10, 4, 11, [(4, 11)]⟩,
    ⟨3, 14, 4, 15, [(4, 15)]⟩,
    ⟨5, 12, 6, 13, [(6, 13), (7, 14), (8, 15)]⟩,
    ⟨6, 9, 7, 10, [(7, 10), (8, 11)]⟩,
    ⟨6, 13, 7, 14, [(7, 14), (8, 15)]⟩,
    ⟨7, 10, 8, 11, [(8, 11)]⟩,
    ⟨7, 14, 8, 15, [(8, 15)]⟩,
    ⟨9, 13, 10, 14, [(10, 14), (11, 15)]⟩,
    ⟨10, 14, 11, 15, [(11, 15)]⟩]

private abbrev Choice := V × V × Finset V × Finset V

private def ExchangeRow.key (r : ExchangeRow) : Choice := (r.u, r.v, {r.x}, {r.y})

private def ExchangeRow.perm (r : ExchangeRow) : Equiv.Perm V :=
  r.swaps.foldr (fun (a, b) perm => (Equiv.swap a b).trans perm) (Equiv.refl V)

private def keys : List Choice := List.ofFn (fun i => (rows i).key)

set_option maxHeartbeats 4000000 in
-- Reflect the finite powersets for every increasing pair of anchors.
private theorem coverage (u : V) :
    ∀ v : V, u < v →
      ∀ (S : ↑(eligibleRootsT u v).powerset) (R : ↑(eligibleRootsT v u).powerset),
        maskSizeSumT u S = maskSizeSumT v R →
          ((S : Finset V) = ∅ ∧ (R : Finset V) = ∅) ∨ (u, v, S.val, R.val) ∈ keys := by
  fin_cases u <;> decide

private theorem rows_legal (i : Fin 20) :
    let r := rows i
    r.u < r.v ∧ {r.x} ⊆ eligibleRootsT r.u r.v ∧ {r.y} ⊆ eligibleRootsT r.v r.u ∧
      maskSizeSumT r.u {r.x} = maskSizeSumT r.v {r.y} := by
  fin_cases i <;> decide

/-- Increasing anchors make the certificate exact up to the orientation of an exchange. -/
private theorem balanced_choices (u v : V) (S R : Finset V) (huv : u < v) :
    (eligible T u v S ∧ eligible T v u R ∧ sizeSum T u S = sizeSum T v R) ↔
      (S = ∅ ∧ R = ∅) ∨ (u, v, S, R) ∈ keys := by
  constructor
  · rintro ⟨hS, hR, hsize⟩
    exact coverage u v huv ⟨S, Finset.mem_powerset.mpr ((eligible_iff_subset _ _ _).mp hS)⟩
      ⟨R, Finset.mem_powerset.mpr ((eligible_iff_subset _ _ _).mp hR)⟩
      (by simpa only [← sizeSum_eq_maskSizeSumT u v S hS, ← sizeSum_eq_maskSizeSumT v u R hR])
  · rintro (⟨rfl, rfl⟩ | hrow)
    · simp [eligible, sizeSum]
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hrow
      have h := rows_legal i
      change _ ∧ _ ∧ _ ∧ _ at h
      have htranslate : (eligible T (rows i).u (rows i).v {(rows i).x} ∧
          eligible T (rows i).v (rows i).u {(rows i).y} ∧
          sizeSum T (rows i).u {(rows i).x} = sizeSum T (rows i).v {(rows i).y}) := by
        have hS := (eligible_iff_subset _ _ _).mpr h.2.1
        have hR := (eligible_iff_subset _ _ _).mpr h.2.2.1
        exact ⟨hS, hR, by rw [sizeSum_eq_maskSizeSumT _ _ _ hS,
          sizeSum_eq_maskSizeSumT _ _ _ hR]; exact h.2.2.2⟩
      -- Rewrite the four coordinates at once.
      let legal : Choice → Prop :=
        fun (a, b, L, K) => eligible T a b L ∧ eligible T b a K ∧
          sizeSum T a L = sizeSum T b K
      exact show legal (u, v, S, R) from hi ▸ (show legal (rows i).key from htranslate)

set_option maxHeartbeats 4000000 in
-- Check adjacency at every ordered vertex pair for every certificate row.
private theorem row_adjacency (i : Fin 20) :
    let r := rows i
    ∀ a b : V, exchangeAdjT r.u r.v {r.x} {r.y} (r.perm a) (r.perm b) ↔ T.Adj a b := by
  fin_cases i <;> decide

private def rowIso (i : Fin 20) :
    T ≃g exchange T (rows i).u (rows i).v {(rows i).x} {(rows i).y} where
  toEquiv := (rows i).perm
  map_rel_iff' := fun {a b} => (exchange_adj_iff _ _ _ _ _ _).trans (row_adjacency i a b)

private theorem exchange_empty (u v : V) : exchange T u v ∅ ∅ = T := by
  ext a b
  rw [exchange_adj_iff]
  simp [exchangeAdjT, attached]

private theorem exchange_swap (u v : V) (S R : Finset V) :
    exchange T u v S R = exchange T v u R S := by
  unfold exchange
  rw [Set.union_comm (attachments u S), Set.union_comm (attachments v S)]

private theorem exchange_iso_ordered (u v : V) (S R : Finset V) (huv : u < v)
    (hS : eligible T u v S) (hR : eligible T v u R)
    (hsum : sizeSum T u S = sizeSum T v R) :
    Nonempty (T ≃g exchange T u v S R) := by
  rcases (balanced_choices u v S R huv).mp ⟨hS, hR, hsum⟩ with ⟨rfl, rfl⟩ | hrow
  · rw [exchange_empty]
    exact ⟨SimpleGraph.Iso.refl⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hrow
    let isomorphic : Choice → Prop :=
      fun (a, b, L, K) => Nonempty (T ≃g exchange T a b L K)
    exact show isomorphic (u, v, S, R) from hi ▸ (show isomorphic (rows i).key from ⟨rowIso i⟩)

private theorem step_from_T (W : Tree 17) (h : Step treeT W) : Same treeT W := by
  obtain ⟨u, v, S, R, huv, hS, hR, hsum, hW⟩ := h
  change Nonempty (T ≃g W.val)
  rw [hW]
  change Nonempty (T ≃g exchange T u v S R)
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact exchange_iso_ordered u v S R hlt hS hR hsum
  · rw [exchange_swap]
    exact exchange_iso_ordered v u R S hgt hR hS hsum.symm

/-! ## Reachability and refutation -/

private theorem singleton_reachability (W : Tree 17) (h : Relation.ReflTransGen Step treeT W) :
    Same treeT W := by
  induction h with
  | refl => exact ⟨SimpleGraph.Iso.refl⟩
  | tail _ last ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨W', hstep, ⟨g⟩⟩ := stepTransport f.symm last
    obtain ⟨k⟩ := step_from_T W' hstep
    exact ⟨k.trans g.symm⟩

private theorem not_dedv_T : ¬ DEDV treeT :=
  fun h => not_same (h treeU (edvU_exact.trans edvT_exact.symm))

theorem result : ¬ claim := by
  intro h
  exact not_dedv_T ((h 17 treeT).mpr singleton_reachability)

end SongHuangModel
