/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeReadouts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/TreeReadouts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tree and stream readouts agree for leaf and threshold statistics. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
import D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels

/-! Tree and stream readouts agree for leaf and threshold statistics. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- Emit each leaf label as its operation is read. -/
def leafTrace (i : Nat) : List Op → List Nat
  | [] => []
  | a :: xs => if isLeaf a then i :: leafTrace (i + 1) xs else leafTrace (i + 1) xs

private theorem ForestRun.leafTrace_eq {i : Nat} {ts : List Tree} {xs : List Op}
    (r : ForestRun i ts xs) : leafTrace i xs = forestLeaves ts := by
  induction r with
  | nil => rfl
  | @cons i pre cs post xs hfirst r ih =>
    cases cs with
    | nil =>
      obtain rfl := hfirst rfl
      simp [leafTrace, isLeaf, F, Tree.leafLabels] at ih ⊢
      exact ih
    | cons c cs =>
      simpa [leafTrace, isLeaf, F, Op.mk.injEq, Tree.leafLabels, List.append_assoc] using ih

private theorem leafTrace_head {i : Nat} {xs : List Op} (h : leafTrace i xs ≠ []) :
    (leafTrace i xs).head? = some (i + xs.findIdx isLeaf) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    by_cases ha : isLeaf a
    · simp [leafTrace, List.findIdx_cons, ha]
    · simp only [leafTrace, ha, Bool.false_eq_true, ite_false] at h ⊢
      rw [ih h, List.findIdx_cons]
      simp [ha, Nat.add_right_comm, Nat.add_assoc]

private theorem leafTrace_length (i : Nat) (xs : List Op) :
    (leafTrace i xs).length = leaves xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a = F
    · simp [leafTrace, isLeaf, ha, leaves, ih]
    · simp [leafTrace, isLeaf, ha, leaves, ih]

private theorem streamToTree_leafLabels {n : Nat} (x : Streams n) :
    (streamToTree x).1.leafLabels = if x.1.ops.isEmpty then [0] else leafTrace 1 x.1.ops := by
  have hr := streamToTree_run x
  change (Tree.node 0 (decodeForest 1 x.1.ops)).leafLabels = _
  have hd : decodeForest 1 x.1.ops = [] ↔ x.1.ops = [] := by
    constructor
    · intro h
      have hp := hr.pending.1
      change (forestLabels (decodeForest 1 x.1.ops)).Perm _ at hp
      rw [h] at hp
      simpa using hp.nil_eq.symm
    · intro h
      rw [h]
      rfl
  simp only [Tree.leafLabels, List.isEmpty_iff, hd]
  split
  · rfl
  · exact hr.leafTrace_eq.symm

/-- The first leaf in plane order, which is also the minimum leaf label. -/
def Tree.firstLeaf (t : Tree) : Nat := t.leafLabels.head?.getD 0

theorem streamToTree_firstLeaf {n : Nat} (x : Streams n) :
    (streamToTree x).1.firstLeaf = firstLeaf x.1 := by
  rw [Tree.firstLeaf, streamToTree_leafLabels, firstLeaf]
  split
  · rfl
  · rename_i hx
    have hne : leafTrace 1 x.1.ops ≠ [] := by
      have h := (streamToTree x).1.leafLabels_ne_nil
      rwa [streamToTree_leafLabels, ite_eq_right hx] at h
    rw [leafTrace_head hne]
    simp [Nat.add_comm]

theorem streamToTree_leafCount {n : Nat} (x : Streams n) :
    (streamToTree x).1.leafLabels.length = if n = 0 then 1 else leaves x.1.ops := by
  simp only [streamToTree_leafLabels, List.isEmpty_iff, ← List.length_eq_zero_iff, x.2.2]
  split
  · rfl
  · exact leafTrace_length _ _

theorem streamToTree_ell {n : Nat} (x : Streams n) :
    (streamToTree x).1.leafLabels.length - 1 = leaves x.1.ops - 1 := by
  rw [streamToTree_leafCount]
  split
  · rename_i hn
    have hx : x.1.ops = [] := List.length_eq_zero_iff.mp (x.2.2.trans hn)
    simp [hx, leaves]
  · rfl

/-- The vertex labels of the path from the root to the rightmost leaf. -/
def Tree.rightPath : Tree → List Nat
  | .node a cs => a :: (match _h : cs.getLast? with
      | none => []
      | some c => c.rightPath)
termination_by t => sizeOf t
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.mem_of_getLast? _h))
    (by simp only [Tree.node.sizeOf_spec]; omega)

def forestRightPath (ts : List Tree) : List Nat :=
  ts.getLast?.elim [] Tree.rightPath

theorem Tree.rightPath_node (a : Nat) (cs : List Tree) :
    (Tree.node a cs).rightPath = a :: forestRightPath cs := by
  rw [Tree.rightPath, forestRightPath]
  cases cs.getLast? <;> rfl

private theorem forestRightPath_append {ts us : List Tree} (h : us ≠ []) :
    forestRightPath (ts ++ us) = forestRightPath us := by
  simp [forestRightPath, List.getLast?_eq_some_getLast h]

/-- Emit the labels of internal operations that expand the rightmost slot. -/
def rightInternal (i : Nat) (w : Int) : List Op → List Nat
  | [] => []
  | a :: xs =>
    if rightmost w a then i :: rightInternal (i + 1) (next w a) xs
    else rightInternal (i + 1) (next w a) xs

private theorem ForestRun.ops_nil_iff {i : Nat} {ts : List Tree} {xs : List Op} (r : ForestRun i ts xs) :
    xs = [] ↔ ts = [] := by
  cases r <;> simp

private theorem ForestRun.rightPath_eq {i : Nat} {ts : List Tree} {xs : List Op}
    (r : ForestRun i ts xs) :
    forestRightPath ts =
      rightInternal i ts.length xs ++ (if xs = [] then [] else [i + xs.length - 1]) := by
  induction r with
  | nil => rfl
  | @cons i pre cs post xs hfirst r ih =>
    have hnext :
        next (pre ++ Tree.node i cs :: post).length ⟨pre.length + 1, cs.length⟩ =
          ((pre ++ cs ++ post).length : Int) := by
      simp [next]
      omega
    simp only [rightInternal, hnext, List.cons_ne_nil, ite_false, List.length_cons]
    cases post with
    | nil =>
      simp only [List.append_nil, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.elim_some, forestRightPath, Tree.rightPath_node]
      cases cs with
      | nil =>
        obtain rfl := hfirst rfl
        have hx : xs = [] := r.ops_nil_iff.mpr rfl
        subst xs
        simp [rightmost, rightInternal]
      | cons c cs =>
        have hx : xs ≠ [] := by
          intro hx
          have := r.ops_nil_iff.mp hx
          simp at this
        simp only [List.append_nil] at ih
        have he : rightmost (↑(pre ++ [Tree.node i (c :: cs)]).length)
            ⟨pre.length + 1, (c :: cs).length⟩ := by simp [rightmost]
        rw [ite_eq_left he, List.cons_append]
        change i :: forestRightPath (c :: cs) = _
        rw [← forestRightPath_append (ts := pre) (us := c :: cs) (by simp), ih, ite_eq_right hx]
        rw [show i + 1 + xs.length - 1 = i + (xs.length + 1) - 1 by omega]
    | cons t post =>
      have hx : xs ≠ [] := by
        intro hx
        have := r.ops_nil_iff.mp hx
        simp at this
      have he : ¬rightmost (↑(pre ++ Tree.node i cs :: t :: post).length)
          ⟨pre.length + 1, cs.length⟩ := by
        simp [rightmost]
        omega
      rw [ite_eq_right he]
      rw [show forestRightPath (pre ++ Tree.node i cs :: t :: post) =
          forestRightPath (t :: post) by
            rw [show pre ++ Tree.node i cs :: t :: post = (pre ++ [Tree.node i cs]) ++ t :: post by simp]
            exact forestRightPath_append (by simp)]
      rw [← forestRightPath_append (ts := pre ++ cs) (us := t :: post) (by simp), ih, ite_eq_right hx]
      rw [show i + 1 + xs.length - 1 = i + (xs.length + 1) - 1 by omega]

private theorem rightInternal_getLast (p i : Nat) (w : Int) (xs : List Op) :
    (p :: rightInternal i w xs).getLast? = some (lastRight p i w xs) := by
  induction xs generalizing p i w with
  | nil => rfl
  | cons a xs ih =>
    rw [rightInternal, lastRight]
    split
    · rw [show p :: i :: rightInternal (i + 1) (next w a) xs =
          [p] ++ i :: rightInternal (i + 1) (next w a) xs by rfl,
        List.getLast?_append, ih]
      rfl
    · exact ih _ _ _

private theorem streamToTree_rightPath {n : Nat} (x : Streams n) :
    (streamToTree x).1.rightPath =
      0 :: (rightInternal 1 x.1.root x.1.ops ++ (if n = 0 then [] else [n])) := by
  have r := streamToTree_run x
  have hr := r.rightPath_eq
  simp only [streamToTree_root_degree, ← List.length_eq_zero_iff, x.2.2,
    Nat.add_sub_cancel_left] at hr
  change (Tree.node 0 (streamToTree x).1.children).rightPath = _
  rw [Tree.rightPath_node, hr]

theorem streamToTree_rightPath_last {n : Nat} (x : Streams n) :
    (streamToTree x).1.rightPath.getLast? = some n := by
  by_cases hn : n = 0
  · have hx := List.length_eq_zero_iff.mp (x.2.2.trans hn)
    simp [streamToTree_rightPath, hx, hn, rightInternal]
  · rw [streamToTree_rightPath, ite_eq_right hn]
    change ((0 :: rightInternal 1 x.1.root x.1.ops) ++ [n]).getLast? = some n
    rw [List.getLast?_append]
    rfl

/-- The depth in edges of the rightmost leaf. -/
def Tree.lastDepth (t : Tree) : Nat := t.rightPath.length - 1

/-- The actual parent label of the rightmost leaf, absent in the singleton tree. -/
def Tree.lastParent (t : Tree) : Option Nat := t.rightPath.dropLast.getLast?

theorem streamToTree_lastDepth {n : Nat} (x : Streams n) :
    (streamToTree x).1.lastDepth =
      (rightInternal 1 x.1.root x.1.ops).length + (if n = 0 then 0 else 1) := by
  rw [Tree.lastDepth, streamToTree_rightPath]
  split <;> simp

private theorem streamToTree_lastParent {n : Nat} (x : Streams n) (hn : 0 < n) :
    (streamToTree x).1.lastParent = some (lastRight 0 1 x.1.root x.1.ops) := by
  rw [Tree.lastParent, streamToTree_rightPath, ite_eq_right (Nat.ne_of_gt hn), ← List.cons_append,
    List.dropLast_append_cons]
  simpa using rightInternal_getLast 0 1 x.1.root x.1.ops

theorem streamToTree_lastParentPlusOne {n : Nat} (x : Streams n) (hn : 0 < n) :
    ((streamToTree x).1.lastParent.map (· + 1)) = some (parentPlusOne x.1) := by
  have hx : x.1.ops ≠ [] := by
    intro hx
    simp [hx, ← x.2.2] at hn
  rw [streamToTree_lastParent x hn, parentPlusOne_eq x.2.1 hx]
  rfl

theorem trees_zero_C (V : Trees 0) (j : Nat) : C j (treeToStream V).1 = 0 := by
  have hv := (treeToStream V).2
  rw [(empty_word hv.1 hv.2).1]
  simp [C, branches, unary]

end D5.S3.Combinatorics.Permutation.LinFu.Callan
