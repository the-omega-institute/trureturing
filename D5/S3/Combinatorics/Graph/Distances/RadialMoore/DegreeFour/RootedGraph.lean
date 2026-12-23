/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/RootedGraph
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fin.Basic, mathlib/module/Mathlib.Tactic.FinCases, mathlib/module/Mathlib.Data.Finset.Dedup, mathlib/module/Mathlib.Data.Fintype.Fin, mathlib/module/Mathlib.Order.Fin.Basic, mathlib/module/Mathlib.Data.Fintype.EquivFin, mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Sigma]
   utility: none
   digest: Derive the rooted four-branch structure and complete Boolean block model. -/

module

import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace DegreeFour

abbrev Branch := Fin 4
abbrev Slot := Fin 3
abbrev Arc := Branch × Branch
abbrev Margin := Branch → Slot → Branch → Nat

inductive Vertex where
  | root
  | head (b : Branch)
  | leaf (b : Branch) (i : Slot)
  deriving DecidableEq, Repr

namespace Vertex

def vertices : List Vertex :=
  root :: (List.finRange 4).map head ++
    (List.finRange 4).flatMap (fun b => (List.finRange 3).map (leaf b))

theorem mem_vertices (u : Vertex) : u ∈ vertices := by
  cases u with
  | root => simp [vertices]
  | head b => simp [vertices, List.mem_finRange]
  | leaf b i => simp [vertices, List.mem_finRange]

theorem vertices_nodup : vertices.Nodup := by decide +kernel

end Vertex

abbrev Adjacency := Vertex → Vertex → Bool

def score (a : Adjacency) (u v : Vertex) : Nat :=
  (a u v).toNat + Vertex.vertices.countP (fun w => a u w && a v w)

def ExactRow (a : Adjacency) (u : Vertex) : Prop :=
  (∀ v, v ≠ u → score a u v = 1) ∨
    ∃ o r, o ≠ u ∧ r ≠ u ∧ score a u o = 0 ∧ score a u r = 2 ∧
      ∀ v, v ≠ u → v ≠ o → v ≠ r → score a u v = 1

def compatible (a : Adjacency) (b : Branch) (i : Slot) (c : Branch) : Nat :=
  (List.finRange 3).countP (fun j => a (.leaf b i) (.leaf c j))

structure Blocks where
  b01 : Fin 512
  b02 : Fin 512
  b03 : Fin 512
  b12 : Fin 512
  b13 : Fin 512
  b23 : Fin 512

def Blocks.get (m : Blocks) (b c : Branch) : Fin 512 :=
  match b.val, c.val with
  | 0, 1 => m.b01
  | 0, 2 => m.b02
  | 0, 3 => m.b03
  | 1, 2 => m.b12
  | 1, 3 => m.b13
  | 2, 3 => m.b23
  | _, _ => 0

def cell (mask : Fin 512) (i j : Slot) : Bool :=
  mask.val.testBit (3 * i.val + j.val)

def assemble (m : Blocks) : Adjacency
  | .root, .head _ | .head _, .root => true
  | .head b, .leaf c _ | .leaf c _, .head b => b == c
  | .leaf b i, .leaf c j =>
      if b < c then cell (m.get b c) i j
      else if c < b then cell (m.get c b) j i else false
  | _, _ => false

def options (m : Margin) (b c : Branch) : List (Fin 512) :=
  (List.finRange 512).filter fun mask =>
    (List.finRange 3).all (fun i =>
      (List.finRange 3).countP (cell mask i) == m b i c) &&
    (List.finRange 3).all (fun j =>
      (List.finRange 3).countP (fun i => cell mask i j) == m c j b)

def allBlocks (m : Margin) : List Blocks := do
  let b01 ← options m 0 1
  let b02 ← options m 0 2
  let b03 ← options m 0 3
  let b12 ← options m 1 2
  let b13 ← options m 1 3
  let b23 ← options m 2 3
  pure ⟨b01, b02, b03, b12, b13, b23⟩

abbrev PlacedArc := Arc × Branch

def place : List Arc → List (List PlacedArc)
  | [] => [[]]
  | arc :: rest => do
      let host ← (List.finRange 4).filter (fun b => b != arc.1 && b != arc.2)
      let rest ← place rest
      pure ((arc, host) :: rest)

/-- Label the exceptional leaves in a host by occurrence order, starting at zero. -/
def labelledMargin (arcs : List PlacedArc) : Margin := fun b i c =>
  let inHost := arcs.filter (fun entry => entry.2 == b)
  match inHost[i.val]? with
  | none => 1
  | some ((missing, doubled), _) =>
      if c == missing then 0 else if c == doubled then 2 else 1

def sector : Fin 5 → List Arc
  | 0 => []
  | 1 => [(0,1), (1,0)]
  | 2 => [(0,1), (1,2), (2,0)]
  | 3 => [(0,1), (1,2), (2,3), (3,0)]
  | 4 => [(0,1), (1,0), (2,3), (3,2)]

end DegreeFour

namespace DegreeFour

def RowBound (a : Adjacency) (u : Vertex) : Prop :=
  (∀ v, v ≠ u → score a u v ≤ 2) ∧
    ∀ v w, v ≠ u → w ≠ u → 2 ≤ score a u v → 2 ≤ score a u w → v = w

theorem ExactRow.bound {a u} (h : ExactRow a u) : RowBound a u := by
  rcases h with h | ⟨o, r, _, _, ho, hr, h⟩
  · constructor
    · intro v hv
      rw [h v hv]
      decide
    · intro v w hv _ h2 _
      have := h v hv
      omega
  · have large : ∀ v, v ≠ u → 2 ≤ score a u v → v = r := by
      intro v hv h2
      by_contra hvr
      by_cases hvo : v = o
      · subst v
        omega
      · have := h v hv hvo hvr
        omega
    constructor
    · intro v hv
      by_cases h2 : 2 ≤ score a u v
      · rw [large v hv h2, hr]
      · omega
    · intro v w hv hw h2v h2w
      exact (large v hv h2v).trans (large w hw h2w).symm

def LabelledTree (a : Adjacency) : Prop :=
  (∀ u v, a u v = a v u) ∧
  (∀ v, a .root v = (match v with | .head _ => true | _ => false)) ∧
  (∀ b v, a (.head b) v = (match v with
    | .root => true | .leaf c _ => b == c | _ => false)) ∧
  (∀ b i j, a (.leaf b i) (.leaf b j) = false)

theorem exists_mask (f : Slot → Slot → Bool) : ∃ m : Fin 512, ∀ i j, cell m i j = f i j := by
  let bs := List.ofFn (n := 9) (fun k => f
    ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩)
  let bytes := BitVec.ofBoolListLE bs
  have hlen : bs.length = 9 := List.length_ofFn
  refine ⟨⟨bytes.toNat, ?_⟩, ?_⟩
  · have h := bytes.isLt
    exact h.trans_le (by rw [hlen])
  · intro i j
    have hij : 3 * i.val + j.val < bs.length := by rw [hlen]; omega
    change bytes.getLsbD (3 * i.val + j.val) = f i j
    rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij, Option.getD_some]
    simp only [bs, List.getElem_ofFn]
    congr 1 <;> apply Fin.ext <;> simp <;> omega

theorem exists_blocks {a : Adjacency} (h : LabelledTree a) : ∃ m, assemble m = a := by
  let f (b c : Branch) (i j : Slot) := a (.leaf b i) (.leaf c j)
  obtain ⟨m01, h01⟩ := exists_mask (f 0 1)
  obtain ⟨m02, h02⟩ := exists_mask (f 0 2)
  obtain ⟨m03, h03⟩ := exists_mask (f 0 3)
  obtain ⟨m12, h12⟩ := exists_mask (f 1 2)
  obtain ⟨m13, h13⟩ := exists_mask (f 1 3)
  obtain ⟨m23, h23⟩ := exists_mask (f 2 3)
  let m : Blocks := ⟨m01, m02, m03, m12, m13, m23⟩
  have uphill : ∀ b c i j, b < c → cell (m.get b c) i j = a (.leaf b i) (.leaf c j) := by
    intro b c i j hbc
    fin_cases b <;> fin_cases c <;> first
      | exact h01 i j
      | exact h02 i j
      | exact h03 i j
      | exact h12 i j
      | exact h13 i j
      | exact h23 i j
      | exact ((by decide : ¬ (_ < _)) hbc).elim
  refine ⟨m, ?_⟩
  funext u v
  cases u with
  | root => cases v with
    | root => exact (h.2.1 .root).symm
    | head c => exact (h.2.1 (.head c)).symm
    | leaf c j => exact (h.2.1 (.leaf c j)).symm
  | head b => cases v with
    | root => exact (h.2.2.1 b .root).symm
    | head c => exact (h.2.2.1 b (.head c)).symm
    | leaf c j => exact (h.2.2.1 b (.leaf c j)).symm
  | leaf b i => cases v with
    | root => rw [h.1 _ .root]; exact (h.2.1 (.leaf b i)).symm
    | head c => rw [h.1 _ (.head c)]; simpa [assemble] using (h.2.2.1 c (.leaf b i)).symm
    | leaf c j =>
      rcases lt_trichotomy b c with hbc | rfl | hcb
      · simpa only [assemble, ite_eq_left hbc] using uphill b c i j hbc
      · simpa [assemble] using (h.2.2.2 b i j).symm
      · rw [assemble, ite_eq_right (not_lt_of_gt hcb), ite_eq_left hcb, h.1]
        exact uphill c b j i hcb

theorem mem_options {m : Margin} {mask : Fin 512} {b c : Branch}
    (hr : ∀ i, (List.finRange 3).countP (cell mask i) = m b i c)
    (hc : ∀ j, (List.finRange 3).countP (fun i => cell mask i j) = m c j b) :
    mask ∈ options m b c := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · exact List.all_eq_true.mpr (fun i _ => beq_iff_eq.mpr (hr i))
  · exact List.all_eq_true.mpr (fun j _ => beq_iff_eq.mpr (hc j))

theorem get_mem_options {m : Margin} {blocks : Blocks}
    (h : ∀ b i c, b ≠ c → compatible (assemble blocks) b i c = m b i c)
    {b c : Branch} (hbc : b < c) : blocks.get b c ∈ options m b c := by
  apply mem_options
  · intro i
    simpa only [compatible, assemble, ite_eq_left hbc] using h b i c (ne_of_lt hbc)
  · intro j
    simpa only [compatible, assemble, ite_eq_right (not_lt_of_gt hbc), ite_eq_left hbc] using
      h c j b (ne_of_gt hbc)

theorem mem_allBlocks {a : Adjacency} {m : Margin} (ht : LabelledTree a)
    (h : ∀ b i c, b ≠ c → compatible a b i c = m b i c) :
    ∃ blocks ∈ allBlocks m, assemble blocks = a := by
  obtain ⟨blocks, rfl⟩ := exists_blocks ht
  have opt01 := get_mem_options h (b := 0) (c := 1) (by decide)
  have opt02 := get_mem_options h (b := 0) (c := 2) (by decide)
  have opt03 := get_mem_options h (b := 0) (c := 3) (by decide)
  have opt12 := get_mem_options h (b := 1) (c := 2) (by decide)
  have opt13 := get_mem_options h (b := 1) (c := 3) (by decide)
  have opt23 := get_mem_options h (b := 2) (c := 3) (by decide)
  refine ⟨blocks, ?_, rfl⟩
  unfold allBlocks
  refine List.mem_flatMap.mpr ⟨_, opt01, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, opt02, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, opt03, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, opt12, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, opt13, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, opt23, ?_⟩
  cases blocks
  exact List.mem_cons_self

end DegreeFour

namespace DegreeFour

abbrev Adj (V : Type*) := V → V → Bool

def shortScore (vs : List V) (a : Adj V) (u v : V) : Nat :=
  (a u v).toNat + vs.countP (fun w => a u w && a v w)

def exactShortRow (vs : List V) (a : Adj V) (u : V) : Prop :=
  (∀ v, v ≠ u → shortScore vs a u v = 1) ∨
    ∃ o r, o ≠ u ∧ r ≠ u ∧ shortScore vs a u o = 0 ∧ shortScore vs a u r = 2 ∧
      ∀ v, v ≠ u → v ≠ o → v ≠ r → shortScore vs a u v = 1

def neighbors [Fintype V] (a : Adj V) (u : V) : Finset V :=
  Finset.univ.filter (fun v => a u v = true)

noncomputable abbrev universeList (V : Type*) [Fintype V] := (Finset.univ : Finset V).toList

structure GraphConditions (V : Type*) [Fintype V] (a : Adj V) (root : V) : Prop where
  order : Fintype.card V = 17
  symmetric : ∀ u v, a u v = a v u
  loopless : ∀ u, a u u = false
  regular : ∀ u, (neighbors a u).card = 4
  central : ∀ v, v ≠ root → shortScore (universeList V) a root v = 1
  rows : ∀ u, exactShortRow (universeList V) a u

theorem mem_neighbors [Fintype V] (a : Adj V) (u v : V) :
    v ∈ neighbors a u ↔ a u v = true := by simp [neighbors]

theorem two_le_countP {p : V → Bool} {x y : V} (hxy : x ≠ y)
    {l : List V} (hx : x ∈ l) (hy : y ∈ l) (hpx : p x = true) (hpy : p y = true) :
    2 ≤ l.countP p := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · have hy' : y ∈ l := hy.resolve_left (Ne.symm hxy)
      have h := List.countP_pos_iff.mpr ⟨y, hy', hpy⟩
      simp only [List.countP_cons, hpx, ite_true]
      omega
    · rcases hy with rfl | hy
      · have h := List.countP_pos_iff.mpr ⟨x, hx, hpx⟩
        simp only [List.countP_cons, hpy, ite_true]
        omega
      · have h := ih hx hy
        rw [List.countP_cons]
        omega

theorem exactShortRow.atMostOneLarge {vs : List V} {a : Adj V} {u v w : V}
    (h : exactShortRow vs a u) (hv : v ≠ u) (hw : w ≠ u)
    (hv2 : 2 ≤ shortScore vs a u v) (hw2 : 2 ≤ shortScore vs a u w) : v = w := by
  rcases h with h | ⟨o, r, _, _, ho, hr, other⟩
  · have := h v hv
    omega
  · have large : ∀ z, z ≠ u → 2 ≤ shortScore vs a u z → z = r := by
      intro z hz hz2
      by_contra hzr
      by_cases hzo : z = o
      · subst z
        omega
      · have := other z hz hzo hzr
        omega
    exact (large v hv hv2).trans (large w hw hw2).symm

theorem no_triangle [Fintype V] {a : Adj V} {root : V} (h : GraphConditions V a root)
    {u v w : V} (huv : a u v = true) (huw : a u w = true) (hvw : a v w = true) :
    False := by
  have hv : v ≠ u := by intro e; subst v; simp [h.loopless] at huv
  have hw : w ≠ u := by intro e; subst w; simp [h.loopless] at huw
  have hvw' : v ≠ w := by intro e; subst w; simp [h.loopless] at hvw
  have h1 : 0 < (universeList V).countP (fun z => a u z && a v z) :=
    List.countP_pos_iff.mpr ⟨w, by simp, by simp [huw, hvw]⟩
  have h2 : 0 < (universeList V).countP (fun z => a u z && a w z) :=
    List.countP_pos_iff.mpr ⟨v, by simp, by simp [huv, (h.symmetric w v).trans hvw]⟩
  apply hvw' ((h.rows u).atMostOneLarge hv hw ?_ ?_)
  · simp only [shortScore, huv, Bool.toNat_true]; omega
  · simp only [shortScore, huw, Bool.toNat_true]; omega

instance : Fintype Vertex :=
  ⟨Vertex.vertices.toFinset, fun u => List.mem_toFinset.mpr (Vertex.mem_vertices u)⟩

theorem vertex_card : Fintype.card Vertex = 17 :=
  (List.toFinset_card_of_nodup Vertex.vertices_nodup).trans (by decide +kernel)

theorem score_relabel [Fintype V] [DecidableEq V] (e : Vertex ≃ V)
    (a : Adj V) (u v : Vertex) :
    score (fun x y => a (e x) (e y)) u v = shortScore (universeList V) a (e u) (e v) := by
  have hp : List.Perm (Vertex.vertices.map e) (universeList V) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact Vertex.vertices_nodup.map e.injective
    · exact Finset.nodup_toList _
    · ext w
      simp [Vertex.mem_vertices, e.surjective w]
  unfold score shortScore
  congr 1
  rw [← hp.countP_eq (fun w => a (e u) w && a (e v) w), List.countP_map]
  rfl

theorem rows_relabel [Fintype V] [DecidableEq V] (e : Vertex ≃ V)
    {a : Adj V} (h : ∀ u, exactShortRow (universeList V) a u) :
    ∀ u, ExactRow (fun x y => a (e x) (e y)) u := by
  intro u
  rcases h (e u) with hu | ⟨o, r, ho, hr, h0, h2, hrest⟩
  · exact Or.inl (fun v hv => (score_relabel e a u v).trans (hu (e v) (fun he => hv (e.injective he))))
  · refine Or.inr ⟨e.symm o, e.symm r, ?_, ?_, ?_, ?_, ?_⟩
    · intro he
      exact ho (by simpa using congrArg e he)
    · intro he
      exact hr (by simpa using congrArg e he)
    · simpa [score_relabel] using h0
    · simpa [score_relabel] using h2
    · intro v hv hvo hvr
      rw [score_relabel]
      apply hrest
      · exact fun he => hv (e.injective he)
      · exact fun he => hvo (by simpa using congrArg e.symm he)
      · exact fun he => hvr (by simpa using congrArg e.symm he)

theorem graph_has_labelled_tree [Fintype V] {a : Adj V} {root : V}
    (h : GraphConditions V a root) :
    ∃ e : Vertex ≃ V, e .root = root ∧
      LabelledTree (fun x y => a (e x) (e y)) ∧
      ∀ u, ExactRow (fun x y => a (e x) (e y)) u := by
  classical
  let heads := (Finset.equivFinOfCardEq (h.regular root)).symm
  let H (b : Branch) : V := heads b
  have hH : ∀ b, a root (H b) = true :=
    fun b => (mem_neighbors a root _).mp (heads b).property
  have hHinj : Function.Injective H :=
    fun _ _ e => heads.injective (Subtype.ext e)
  have hHne : ∀ b, H b ≠ root := by
    intro b hb
    simpa [hb, h.loopless] using hH b
  let children (b : Branch) := (neighbors a (H b)).erase root
  have child_count (b : Branch) : (children b).card = 3 := by
    have hr : root ∈ neighbors a (H b) :=
      (mem_neighbors a _ _).mpr ((h.symmetric _ _).trans (hH b))
    unfold children
    rw [Finset.card_erase_of_mem hr, h.regular]
  let childEquiv (b : Branch) := (Finset.equivFinOfCardEq (child_count b)).symm
  let L (b : Branch) (i : Slot) : V := childEquiv b i
  have Lmem (b : Branch) (i : Slot) : L b i ∈ children b := (childEquiv b i).property
  have hLne (b : Branch) (i : Slot) : L b i ≠ root := (Finset.mem_erase.mp (Lmem b i)).1
  have hL (b : Branch) (i : Slot) : a (H b) (L b i) = true :=
    (mem_neighbors a _ _).mp (Finset.mem_erase.mp (Lmem b i)).2
  have hLinj (b : Branch) : Function.Injective (L b) :=
    fun _ _ e => (childEquiv b).injective (Subtype.ext e)
  have no_root_leaf (b : Branch) (i : Slot) : a root (L b i) = false := by
    cases he : a root (L b i)
    · rfl
    · have hc := h.central _ (hLne b i)
      have hpos : 0 < (universeList V).countP (fun w => a root w && a (L b i) w) :=
        List.countP_pos_iff.mpr ⟨H b, by simp, by simp [hH b, (h.symmetric _ _).trans (hL b i)]⟩
      simp only [shortScore, he, Bool.toNat_true] at hc
      omega
  have separate (b c : Branch) (i j : Slot) (eq : L b i = L c j) : b = c := by
    by_contra hb
    have hn : H b ≠ H c := fun e => hb (hHinj e)
    have htwo : 2 ≤ (universeList V).countP (fun w => a root w && a (L b i) w) := by
      apply two_le_countP hn (by simp) (by simp)
      · simp [hH b, (h.symmetric _ _).trans (hL b i)]
      · rw [eq]; simp [hH c, (h.symmetric _ _).trans (hL c j)]
    have hc := h.central _ (hLne b i)
    unfold shortScore at hc
    omega
  let lab : Vertex → V
    | .root => root
    | .head b => H b
    | .leaf b i => L b i
  have hlab : Function.Injective lab := by
    intro u v he
    cases u <;> cases v
    · rfl
    · exact (hHne _ he.symm).elim
    · exact (hLne _ _ he.symm).elim
    · exact (hHne _ he).elim
    · exact congrArg Vertex.head (hHinj he)
    · rename_i b c i
      have hy := hH b
      change H b = L c i at he
      rw [he, no_root_leaf] at hy
      contradiction
    · exact (hLne _ _ he).elim
    · rename_i b i c
      have hy := hH c
      change L b i = H c at he
      rw [← he, no_root_leaf] at hy
      contradiction
    · change L _ _ = L _ _ at he
      obtain rfl := separate _ _ _ _ he
      exact congrArg (Vertex.leaf _) (hLinj _ he)
  let e := Equiv.ofBijective lab ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hlab, vertex_card.trans h.order.symm⟩)
  have head_tail (b : Branch) (v : Vertex) (hv : a (H b) (lab v) = true) :
      v = .root ∨ ∃ i, v = .leaf b i := by
    by_cases he : lab v = root
    · exact Or.inl (hlab he)
    · have hm : lab v ∈ children b := Finset.mem_erase.mpr
        ⟨he, (mem_neighbors a _ _).mpr hv⟩
      obtain ⟨i, hi⟩ := (childEquiv b).surjective ⟨lab v, hm⟩
      exact Or.inr ⟨i, hlab (congrArg Subtype.val hi.symm)⟩
  refine ⟨e, rfl, ⟨fun u v => h.symmetric _ _, ?_, ?_, ?_⟩, rows_relabel e h.rows⟩
  · intro v
    cases v
    · exact h.loopless _
    · exact hH _
    · exact no_root_leaf _ _
  · intro b v
    cases v with
    | root => exact (h.symmetric _ _).trans (hH b)
    | head c =>
      change a (H b) (H c) = false
      cases ha : a (H b) (H c)
      · rfl
      · simpa using head_tail b (.head c) ha
    | leaf c i =>
      change a (H b) (L c i) = (b == c)
      by_cases hbc : b = c
      · subst c; simp [hL]
      · have hn : a (H b) (L c i) = false := by
          cases ha : a (H b) (L c i)
          · rfl
          · have ht := head_tail b (.leaf c i) ha
            simp [Ne.symm hbc] at ht
        rw [hn, beq_eq_false_iff_ne.mpr hbc]
  · intro b i j
    change a (L b i) (L b j) = false
    cases ha : a (L b i) (L b j)
    · rfl
    · exact (no_triangle h (hL b i) (hL b j) ha).elim

end DegreeFour

namespace DegreeFour

open scoped BigOperators

/-- The length-one or length-two reach condition for a pair of distinct vertices. -/
def WithinTwo (a : Adj V) (u v : V) : Prop :=
  a u v = true ∨ ∃ w, a u w = true ∧ a w v = true

theorem shortScore_pos_iff [Fintype V] {a : Adj V}
    (ha : ∀ u v, a u v = a v u) {u v : V} :
    0 < shortScore (universeList V) a u v ↔ WithinTwo a u v := by
  unfold shortScore WithinTwo
  rw [Nat.add_pos_iff_pos_or_pos, List.countP_pos_iff]
  cases a u v <;> simp [ha v]

theorem countP_eq_sum [Fintype V] [DecidableEq V] (p : V → Bool) :
    (universeList V).countP p = ∑ v, (p v).toNat := by
  have he : ((universeList V).filter p).toFinset = Finset.univ.filter (fun v => p v = true) := by
    ext v
    simp
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _), he]
  calc
    _ = ∑ v, (if p v = true then 1 else 0 : Nat) :=
      (Finset.sum_boole (R := Nat) (fun v => p v = true) Finset.univ).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      cases p v <;> rfl

theorem sum_adj [Fintype V] [DecidableEq V] (a : Adj V) (u : V) :
    ∑ v, (a u v).toNat = (neighbors a u).card := by
  calc
    _ = ∑ v, (if a u v = true then 1 else 0 : Nat) := by
      apply Finset.sum_congr rfl
      intro v _
      cases a u v <;> rfl
    _ = _ := Finset.sum_boole (R := Nat) (fun v => a u v = true) Finset.univ

theorem shortScore_total [Fintype V] [DecidableEq V] (a : Adj V)
    (hs : ∀ u v, a u v = a v u) (hl : ∀ u, a u u = false)
    (hd : ∀ u, (neighbors a u).card = 4) (u : V) :
    ∑ v ∈ (Finset.univ.erase u), shortScore (universeList V) a u v = 16 := by
  have common (b c : Bool) : (b && c).toNat = b.toNat * c.toNat := by
    cases b <;> cases c <;> decide
  have total : ∑ v, shortScore (universeList V) a u v = 20 := by
    simp only [shortScore, countP_eq_sum, common, Finset.sum_add_distrib]
    rw [sum_adj, hd, Finset.sum_comm]
    have hterm (w : V) : ∑ v, (a u w).toNat * (a v w).toNat = (a u w).toNat * 4 := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [hs _ w]
      rw [sum_adj, hd]
    simp_rw [hterm]
    rw [← Finset.sum_mul, sum_adj, hd]
    decide
  have self : shortScore (universeList V) a u u = 4 := by
    simp [shortScore, hl, countP_eq_sum, sum_adj, hd]
  have h := Finset.sum_erase_add (s := (Finset.univ : Finset V))
    (f := fun v => shortScore (universeList V) a u v) (Finset.mem_univ u)
  rw [total, self] at h
  omega

theorem row_from_unique_zero {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (f : V → Nat) (hcard : (Finset.univ.erase u).card = 16)
    (hsum : ∑ v ∈ Finset.univ.erase u, f v = 16)
    (hunique : ∀ v w, v ≠ u → w ≠ u → f v = 0 → f w = 0 → v = w) :
    (∀ v, v ≠ u → f v = 1) ∨
      ∃ o r, o ≠ u ∧ r ≠ u ∧ f o = 0 ∧ f r = 2 ∧
        ∀ v, v ≠ u → v ≠ o → v ≠ r → f v = 1 := by
  classical
  let S := Finset.univ.erase u
  have memS (v : V) : v ∈ S ↔ v ≠ u := by simp [S]
  change S.card = 16 at hcard
  change ∑ v ∈ S, f v = 16 at hsum
  have excess {T : Finset V} (hp : ∀ v ∈ T, 0 < f v) :
      (∑ v ∈ T, f v) = T.card + ∑ v ∈ T, (f v - 1) := by
    calc
      _ = ∑ v ∈ T, (1 + (f v - 1)) := Finset.sum_congr rfl (fun v hv => by have := hp v hv; omega)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  by_cases hzero : ∃ o, o ∈ S ∧ f o = 0
  · obtain ⟨o, ho, hfo⟩ := hzero
    let T := S.erase o
    have hp (v : V) (hv : v ∈ T) : 0 < f v := by
      have h := Finset.mem_erase.mp hv
      by_contra! hz
      exact h.1 (hunique v o ((memS v).mp h.2) ((memS o).mp ho) (by omega) hfo)
    have hTcard : T.card = 15 := by rw [Finset.card_erase_of_mem ho, hcard]
    have hTsum : ∑ v ∈ T, f v = 16 := by
      have h := Finset.sum_erase_add S f ho
      rw [hfo, hsum, Nat.add_zero] at h
      exact h
    have hE : ∑ v ∈ T, (f v - 1) = 1 := by
      have h := excess hp
      rw [hTsum, hTcard] at h
      omega
    have he : ∃ r ∈ T, 0 < f r - 1 := by
      by_contra! hn
      have hh : ∑ v ∈ T, (f v - 1) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have := hn v hv
        omega
      omega
    obtain ⟨r, hr, hfr⟩ := he
    have hpairs := Finset.sum_erase_add T (fun v => f v - 1) hr
    rw [hE] at hpairs
    have htwo : f r = 2 := by omega
    refine Or.inr ⟨o,r,(memS o).mp ho,(memS r).mp (Finset.mem_of_mem_erase hr),hfo,htwo,?_⟩
    intro v hv hvo hvr
    have hvt : v ∈ T := Finset.mem_erase.mpr ⟨hvo, (memS v).mpr hv⟩
    have hvr' : v ∈ T.erase r := Finset.mem_erase.mpr ⟨hvr,hvt⟩
    have hle := Finset.sum_erase_add (T.erase r) (fun x => f x - 1) hvr'
    have := hp v hvt
    omega
  · left
    have hp (v : V) (hv : v ∈ S) : 0 < f v := by
      by_contra! hz
      exact hzero ⟨v,hv,by omega⟩
    have h := excess hp
    rw [hsum, hcard] at h
    intro v hv
    have hmem := (memS v).mpr hv
    have hle := Finset.sum_erase_add S (fun x => f x - 1) hmem
    have := hp v hmem
    omega

/-- Radius two at the root and the paper's unique-outlier condition in two-hop form. -/
structure SourceConditions (V : Type*) [Fintype V] (a : Adj V) (root : V) : Prop where
  order : Fintype.card V = 17
  symmetric : ∀ u v, a u v = a v u
  loopless : ∀ u, a u u = false
  regular : ∀ u, (neighbors a u).card = 4
  central : ∀ v, v ≠ root → WithinTwo a root v
  unique_outlier : ∀ u v w, v ≠ u → w ≠ u → ¬ WithinTwo a u v → ¬ WithinTwo a u w → v = w

theorem source_to_graph_conditions [Fintype V] {a : Adj V} {root : V}
    (h : SourceConditions V a root) : GraphConditions V a root := by
  classical
  have rows : ∀ u, exactShortRow (universeList V) a u := by
    intro u
    have hcard : (Finset.univ.erase u).card = 16 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h.order]
    refine row_from_unique_zero u _ hcard
      (shortScore_total a h.symmetric h.loopless h.regular u) ?_
    intro v w hv hw h0 h0'
    exact h.unique_outlier u v w hv hw (fun he => by
      have := (shortScore_pos_iff h.symmetric).mpr he; omega)
      (fun he => by have := (shortScore_pos_iff h.symmetric).mpr he; omega)
  refine ⟨h.order,h.symmetric,h.loopless,h.regular,?_,rows⟩
  intro v hv
  rcases rows root with hr | ⟨o,_,ho,_,hzero,_,_⟩
  · exact hr v hv
  · have hpos := (shortScore_pos_iff h.symmetric).mpr (h.central o ho)
    omega

end DegreeFour
