/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/Trees
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/Trees
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Defs]
   utility: none
   digest: Legal expansion streams and labelled Callan trees are equivalent. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
import Mathlib.Logic.Equiv.Defs

/-! Legal expansion streams and labelled Callan trees are equivalent. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- A plane tree with a natural number at each vertex. Children are in planar order. -/
inductive Tree where
  | node (label : Nat) (children : List Tree)
  deriving Inhabited

def Tree.label : Tree → Nat
  | .node a _ => a

def Tree.children : Tree → List Tree
  | .node _ cs => cs

def Tree.labels : Tree → List Nat
  | .node a cs => a :: cs.flatMap Tree.labels

def Tree.leafLabels : Tree → List Nat
  | .node a cs => if cs.isEmpty then [a] else cs.flatMap Tree.leafLabels

/-- Heap order on each parent-child edge. -/
def Tree.Heap : Tree → Prop
  | .node a cs => ∀ t ∈ cs, a < t.label ∧ t.Heap
termination_by t => sizeOf t
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_ ∈ _›) (by simp only [Tree.node.sizeOf_spec]; omega)

abbrev forestLabels (ts : List Tree) : List Nat := ts.flatMap Tree.labels
abbrev forestLeaves (ts : List Tree) : List Nat := ts.flatMap Tree.leafLabels
def HeapForest (ts : List Tree) : Prop := ∀ t ∈ ts, t.Heap

/-- The source class with labels exactly 0 through n, heap order, and increasing leaves. -/
def IsCallanTree (n : Nat) (t : Tree) : Prop :=
  t.labels.Perm (List.range (n + 1)) ∧ t.Heap ∧ t.leafLabels.Pairwise (· < ·)

abbrev Trees (n : Nat) := {t : Tree // IsCallanTree n t}
abbrev Streams (n : Nat) := {x : Word // Legal x ∧ x.ops.length = n}

theorem Tree.label_mem_labels (t : Tree) : t.label ∈ t.labels := by
  cases t
  simp [Tree.label, Tree.labels]

theorem Tree.label_le_of_mem (t : Tree) (ht : t.Heap) {b : Nat}
    (hb : b ∈ t.labels) : t.label ≤ b := by
  cases t with
  | node a cs =>
    simp only [Tree.labels, List.mem_cons, List.mem_flatMap] at hb
    rcases hb with rfl | ⟨c, hc, hb⟩
    · exact Nat.le_refl _
    · rw [Tree.Heap] at ht
      obtain ⟨hlt, hheap⟩ := ht c hc
      exact Nat.le_trans (Nat.le_of_lt hlt) (c.label_le_of_mem hheap hb)
termination_by sizeOf t
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by subst_vars; simp only [Tree.node.sizeOf_spec]; omega)

theorem Tree.leafLabels_ne_nil (t : Tree) : t.leafLabels ≠ [] := by
  cases t with
  | node a cs =>
    cases cs with
    | nil => simp [Tree.leafLabels]
    | cons c cs =>
      have hc := c.leafLabels_ne_nil
      simp [Tree.leafLabels, hc]
termination_by sizeOf t
decreasing_by simp; omega

theorem Tree.mem_labels_of_mem_leafLabels (t : Tree) {b : Nat}
    (hb : b ∈ t.leafLabels) : b ∈ t.labels := by
  cases t with
  | node a cs =>
    cases cs with
    | nil => simpa [Tree.leafLabels, Tree.labels] using hb
    | cons c cs =>
      simp only [Tree.leafLabels, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.mem_flatMap] at hb
      obtain ⟨v, hv, hb⟩ := hb
      rw [Tree.labels]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, v.mem_labels_of_mem_leafLabels hb⟩)
termination_by sizeOf t
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem hv) (by subst_vars; simp only [Tree.node.sizeOf_spec]; omega)

/-- The pending forest consists of whole, disjoint subtrees, one per open slot. -/
def Pending (i n : Nat) (ts : List Tree) : Prop :=
  (forestLabels ts).Perm (List.range' i n) ∧ HeapForest ts ∧
    (forestLeaves ts).Pairwise (· < ·)

/-- Read label i in the pending forest, or perform the same step backwards. -/
inductive ForestRun : Nat → List Tree → List Op → Prop where
  | nil (i : Nat) : ForestRun i [] []
  | cons {i : Nat} (pre cs post : List Tree) {xs : List Op}
      (leaf_first : cs = [] → pre = [])
      (tail : ForestRun (i + 1) (pre ++ cs ++ post) xs) :
      ForestRun i (pre ++ Tree.node i cs :: post) (⟨pre.length + 1, cs.length⟩ :: xs)

private theorem forestLabels_eq_nil {ts : List Tree} : forestLabels ts = [] ↔ ts = [] := by
  constructor
  · intro h
    cases ts with
    | nil => rfl
    | cons t ts =>
      have hm : t.label ∈ forestLabels (t :: ts) :=
        List.mem_flatMap.mpr ⟨t, List.mem_cons_self, t.label_mem_labels⟩
      rw [h] at hm
      simp at hm
  · rintro rfl
    rfl

theorem forestLeaves_eq_nil {ts : List Tree} : forestLeaves ts = [] ↔ ts = [] := by
  constructor
  · intro h
    cases ts with
    | nil => rfl
    | cons t ts =>
      exact (t.leafLabels_ne_nil (List.flatMap_eq_nil_iff.mp h t (by simp))).elim
  · rintro rfl
    rfl

theorem pack_labels (i : Nat) (pre cs post : List Tree) :
    (forestLabels (pre ++ Tree.node i cs :: post)).Perm
      (i :: forestLabels (pre ++ cs ++ post)) := by
  simp only [List.flatMap_append, List.flatMap_cons, Tree.labels, List.cons_append, List.append_assoc]
  exact List.perm_middle

private theorem Pending.label_ge {i n : Nat} {ts : List Tree} (h : Pending i n ts)
    {b : Nat} (hb : b ∈ forestLabels ts) : i ≤ b := by
  obtain ⟨k, _, rfl⟩ := List.mem_range'.mp (h.1.mem_iff.mp hb)
  omega

private theorem ForestRun.legal {i : Nat} {ts : List Tree} {xs : List Op} (r : ForestRun i ts xs) :
    Trace ts.length xs ∧ width ts.length xs = 0 := by
  induction r with
  | nil => simp [Trace, width]
  | @cons i pre cs post xs hfirst r ih =>
    have hfit : Fits (pre ++ Tree.node i cs :: post).length ⟨pre.length + 1, cs.length⟩ := by
      refine ⟨by simp, by simp; omega, ?_⟩
      intro h
      simp [hfirst (List.eq_nil_of_length_eq_zero h)]
    have hnext :
        next (pre ++ Tree.node i cs :: post).length ⟨pre.length + 1, cs.length⟩ =
          ((pre ++ cs ++ post).length : Int) := by
      simp [next]
      omega
    exact ⟨⟨hfit, hnext ▸ ih.1⟩, by rw [width, hnext]; exact ih.2⟩

theorem ForestRun.pending {i : Nat} {ts : List Tree} {xs : List Op} (r : ForestRun i ts xs) :
    Pending i xs.length ts := by
  induction r with
  | nil => exact ⟨.refl [], by simp [HeapForest], .nil⟩
  | @cons i pre cs post xs hfirst r ih =>
    refine ⟨(pack_labels i pre cs post).trans ?_, ?_, ?_⟩
    · rw [List.length_cons, List.range'_succ]
      exact ih.1.cons _
    · intro t ht
      simp only [List.mem_append, List.mem_cons] at ht
      rcases ht with hp | rfl | hp
      · exact ih.2.1 t (by simp [hp])
      · rw [Tree.Heap]
        intro c hc
        have hm : c ∈ pre ++ cs ++ post := by simp [hc]
        have hge := ih.label_ge (b := c.label)
          (List.mem_flatMap.mpr ⟨c, hm, c.label_mem_labels⟩)
        exact ⟨by omega, ih.2.1 c hm⟩
      · exact ih.2.1 t (by simp [hp])
    · by_cases hc : cs = []
      · subst cs
        obtain rfl := hfirst rfl
        simp only [List.nil_append] at ih
        simp only [List.nil_append, List.flatMap_cons, Tree.leafLabels, List.isEmpty_nil,
          ite_true, List.singleton_append, List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih.2.2⟩
        obtain ⟨t, ht, hb⟩ := List.mem_flatMap.mp hb
        have := ih.label_ge (List.mem_flatMap.mpr ⟨t, ht, t.mem_labels_of_mem_leafLabels hb⟩)
        omega
      · cases cs with
        | nil => contradiction
        | cons c cs =>
          simpa only [List.flatMap_append, List.flatMap_cons, Tree.leafLabels, List.isEmpty_cons,
            Bool.false_eq_true, ite_false, List.append_assoc] using ih.2.2

private theorem Pending.unpack {i n : Nat} {pre cs post : List Tree}
    (h : Pending i (n + 1) (pre ++ Tree.node i cs :: post)) :
    (cs = [] → pre = []) ∧ Pending (i + 1) n (pre ++ cs ++ post) := by
  have hr := (pack_labels i pre cs post).symm.trans h.1
  rw [List.range'_succ] at hr
  have ht := hr.cons_inv
  have hh := h.2.1 (.node i cs) (by simp)
  rw [Tree.Heap] at hh
  refine ⟨?_, ht, ?_, ?_⟩
  · rintro rfl
    by_contra hp
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (fun hf => hp (forestLeaves_eq_nil.mp hf))
    have hs : b < i := by
      have hleaves := h.2.2
      simp only [List.flatMap_append, List.flatMap_cons, Tree.leafLabels, List.isEmpty_nil,
        ite_true, List.singleton_append] at hleaves
      exact (List.pairwise_append.mp hleaves).2.2 b hb i (by simp)
    obtain ⟨t, hm, hb⟩ := List.mem_flatMap.mp hb
    have hge := h.label_ge (List.mem_flatMap.mpr
      ⟨t, List.mem_append_left _ hm, t.mem_labels_of_mem_leafLabels hb⟩)
    omega
  · intro t hm
    simp only [List.mem_append] at hm
    rcases hm with (hp | hc) | hp
    · exact h.2.1 t (by simp [hp])
    · exact (hh t hc).2
    · exact h.2.1 t (by simp [hp])
  · cases cs with
    | nil =>
      simp only [List.append_nil, List.flatMap_append]
      have hl := h.2.2
      simp only [List.flatMap_append, List.flatMap_cons, Tree.leafLabels, List.isEmpty_nil,
        ite_true, List.singleton_append] at hl
      refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hl).1,
        (List.pairwise_cons.mp (List.pairwise_append.mp hl).2.1).2, ?_⟩
      exact fun a ha b hb => (List.pairwise_append.mp hl).2.2 a ha b (by simp [hb])
    | cons c cs =>
      simpa only [List.flatMap_append, List.flatMap_cons, Tree.leafLabels, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, List.append_assoc] using h.2.2

/-- Rebuild the pending forest backwards by gathering the block of child slots. -/
def decodeForest (i : Nat) : List Op → List Tree
  | [] => []
  | a :: xs =>
    let ts := decodeForest (i + 1) xs
    let j := a.slot - 1
    ts.take j ++ Tree.node i ((ts.drop j).take a.degree) :: ts.drop (j + a.degree)

theorem ForestRun.decodeForest_eq {i : Nat} {ts : List Tree} {xs : List Op}
    (r : ForestRun i ts xs) : decodeForest i xs = ts := by
  induction r with
  | nil => rfl
  | @cons i pre cs post xs hfirst r ih =>
    simp only [decodeForest, ih, Nat.add_sub_cancel]
    simp only [List.append_assoc, ← List.drop_drop, List.take_left, List.drop_left]

theorem exists_run_of_trace {w : Nat} {xs : List Op} (ht : Trace w xs)
    (he : width w xs = 0) (i : Nat) : ∃ ts : List Tree, ts.length = w ∧ ForestRun i ts xs := by
  induction xs generalizing i w with
  | nil =>
    have hw : w = 0 := by simpa [width] using he
    exact ⟨[], hw.symm, .nil _⟩
  | cons a xs ih =>
    have hfit := ht.1
    obtain ⟨hpos, hslot, hleaf⟩ := hfit
    let k := w + a.degree - 1
    have hk : (k : Int) = next w a := by simp [k, next]; omega
    rw [width, ← hk] at he
    have ht' : Trace k xs := hk ▸ ht.2
    obtain ⟨ts, hlen, hr⟩ := ih ht' he (i + 1)
    let j := a.slot - 1
    let pre := ts.take j
    let cs := (ts.drop j).take a.degree
    let post := ts.drop (j + a.degree)
    have hpre : pre.length = j := by simp [pre, Nat.min_eq_left (show j ≤ ts.length by omega)]
    have hcs : cs.length = a.degree := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left]
      omega
    have hpost : post.length = ts.length - (j + a.degree) := List.length_drop
    have hsplit : pre ++ cs ++ post = ts := by
      simp [pre, cs, post, List.append_assoc, ← List.drop_drop]
    have hfirst : cs = [] → pre = [] := by
      intro h
      have hd : a.degree = 0 := by rw [h] at hcs; exact hcs.symm
      simp [pre, j, hleaf hd]
    have hoperation : (⟨pre.length + 1, cs.length⟩ : Op) = a := by
      have hindex : pre.length + 1 = a.slot := by omega
      cases a
      congr
    refine ⟨pre ++ Tree.node i cs :: post, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, hpre, hpost]
      omega
    · simpa only [hoperation] using ForestRun.cons pre cs post hfirst (hsplit ▸ hr)

private theorem Pending.exists_run {i n : Nat} {ts : List Tree} (h : Pending i n ts) :
    ∃ xs : List Op, xs.length = n ∧ ForestRun i ts xs := by
  induction n generalizing i ts with
  | zero =>
    have hnil := forestLabels_eq_nil.mp (h.1.eq_nil)
    subst ts
    exact ⟨[], rfl, .nil _⟩
  | succ n ih =>
    have hm : i ∈ forestLabels ts := h.1.mem_iff.mpr (by rw [List.range'_succ]; simp)
    obtain ⟨t, ht, hi⟩ := List.mem_flatMap.mp hm
    have hle := t.label_le_of_mem (h.2.1 t ht) hi
    have hge := h.label_ge (List.mem_flatMap.mpr ⟨t, ht, t.label_mem_labels⟩)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ht
    cases t with
    | node b cs =>
      change b ≤ i at hle
      change i ≤ b at hge
      obtain rfl : b = i := Nat.le_antisymm hle hge
      obtain ⟨hfirst, htail⟩ := h.unpack
      obtain ⟨xs, hlen, hr⟩ := ih htail
      exact ⟨_ :: xs, by simp [hlen], .cons pre cs post hfirst hr⟩

/-- Run for a fixed number of labels, taking the next root from its current slot. -/
def encodeForest (i : Nat) (ts : List Tree) : Nat → List Op
  | 0 => []
  | n + 1 =>
    let j := ts.findIdx (fun t => t.label == i)
    match ts[j]? with
    | none => []
    | some t =>
      ⟨j + 1, t.children.length⟩ ::
        encodeForest (i + 1) (ts.take j ++ t.children ++ ts.drop (j + 1)) n

private theorem ForestRun.encodeForest_eq {i : Nat} {ts : List Tree} {xs : List Op}
    (r : ForestRun i ts xs) : encodeForest i ts xs.length = xs := by
  induction r with
  | nil => rfl
  | @cons i pre cs post xs hfirst r ih =>
    have hlabel : ∀ t ∈ pre, (t.label == i) = false := by
      intro t ht
      have hge := r.pending.label_ge (List.mem_flatMap.mpr
        ⟨t, by simp [ht], t.label_mem_labels⟩)
      exact beq_eq_false_iff_ne.mpr (by omega)
    have hidx : (pre ++ Tree.node i cs :: post).findIdx (fun t => t.label == i) = pre.length := by
      rw [List.findIdx_append, List.findIdx_eq_length_of_false hlabel]
      simp [List.findIdx_cons, Tree.label]
    simp only [List.length_cons, encodeForest, hidx]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Tree.children, List.take_left]
    rw [show pre.length + 1 = pre.length + (Tree.node i cs :: ([] : List Tree)).length by rfl,
      ← List.drop_drop, List.drop_left]
    change _ :: encodeForest (i + 1) (pre ++ cs ++ post) xs.length = _
    rw [ih]

private theorem isCallanTree_iff_pending {n : Nat} {t : Tree} :
    IsCallanTree n t ↔ Pending 0 (n + 1) [t] := by
  simp [IsCallanTree, Pending, HeapForest, List.range_eq_range']

theorem IsCallanTree.root_zero {n : Nat} {t : Tree} (h : IsCallanTree n t) : t.label = 0 := by
  have hmem : 0 ∈ t.labels := h.1.mem_iff.mpr (List.mem_range.mpr (by omega))
  exact Nat.eq_zero_of_le_zero (t.label_le_of_mem h.2.1 hmem)

private theorem IsCallanTree.children_pending {n : Nat} {t : Tree} (h : IsCallanTree n t) :
    Pending 1 n t.children := by
  have hz := h.root_zero
  cases t with
  | node i cs =>
    change i = 0 at hz
    subst i
    have hp := isCallanTree_iff_pending.mp h
    have hu := Pending.unpack (i := 0) (n := n) (pre := []) (post := []) (cs := cs)
      (by simpa using hp)
    simpa [Tree.children] using hu.2

/-- Decode a legal stream via its list of root children. -/
def streamToTree {n : Nat} (x : Streams n) : Trees n := by
  refine ⟨.node 0 (decodeForest 1 x.1.ops), isCallanTree_iff_pending.mpr ?_⟩
  obtain ⟨ts, _, r⟩ := exists_run_of_trace x.2.1.1 x.2.1.2 1
  rw [r.decodeForest_eq, ← x.2.2]
  exact (ForestRun.cons [] ts [] (by simp) (by simpa using r)).pending

/-- Read off a Callan tree's root degree, then process the remaining labels in order. -/
def treeToStream {n : Nat} (t : Trees n) : Streams n := by
  refine ⟨⟨t.1.children.length, encodeForest 1 t.1.children n⟩, ?_⟩
  obtain ⟨xs, hlen, r⟩ := t.2.children_pending.exists_run
  have he := r.encodeForest_eq
  rw [hlen] at he
  rw [he]
  exact ⟨r.legal, hlen⟩

theorem streamToTree_run {n : Nat} (x : Streams n) :
    ForestRun 1 (streamToTree x).1.children x.1.ops := by
  obtain ⟨ts, _, r⟩ := exists_run_of_trace x.2.1.1 x.2.1.2 1
  change ForestRun 1 (decodeForest 1 x.1.ops) x.1.ops
  rw [r.decodeForest_eq]
  exact r

theorem treeToStream_run {n : Nat} (t : Trees n) :
    ForestRun 1 t.1.children (treeToStream t).1.ops := by
  obtain ⟨xs, hlen, r⟩ := t.2.children_pending.exists_run
  change ForestRun 1 t.1.children (encodeForest 1 t.1.children n)
  have he := r.encodeForest_eq
  rw [hlen] at he
  rw [he]
  exact r

/-- Size-preserving correspondence with the independently defined Beaton–Britt class. -/
def streamTreeEquiv (n : Nat) : Streams n ≃ Trees n where
  toFun := streamToTree
  invFun := treeToStream
  left_inv x := by
    obtain ⟨ts, hlen, r⟩ := exists_run_of_trace x.2.1.1 x.2.1.2 1
    apply Subtype.ext
    change Word.mk (decodeForest 1 x.1.ops).length
      (encodeForest 1 (decodeForest 1 x.1.ops) n) = x.1
    have he := r.encodeForest_eq
    rw [x.2.2] at he
    rw [r.decodeForest_eq, hlen, he]
  right_inv t := by
    apply Subtype.ext
    change Tree.node 0 (decodeForest 1 (treeToStream t).1.ops) = t.1
    rw [(treeToStream_run t).decodeForest_eq]
    have hroot := t.2.root_zero
    cases ht : t.1 with
    | node i cs =>
      rw [ht] at hroot
      simp [Tree.label] at hroot
      simp [Tree.children, hroot]

theorem streamToTree_root_degree {n : Nat} (x : Streams n) :
    (streamToTree x).1.children.length = x.1.root := by
  obtain ⟨ts, hlen, r⟩ := exists_run_of_trace x.2.1.1 x.2.1.2 1
  change (decodeForest 1 x.1.ops).length = x.1.root
  rw [r.decodeForest_eq, hlen]

end D5.S3.Combinatorics.Permutation.LinFu.Callan
