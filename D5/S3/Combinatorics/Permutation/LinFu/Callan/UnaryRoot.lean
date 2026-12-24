/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryRoot
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/UnaryRoot
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Factoring a unary root exposes a smaller tree and its threshold readouts. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting

/-! Factoring a unary root exposes a smaller tree and its threshold readouts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- Add a new root of degree one. The old root is filled at label one. -/
def prependRoot (x : Word) : Word := ⟨1, ⟨1, x.root⟩ :: x.ops⟩

def prependRootStream {n : Nat} (x : Streams n) : Streams (n + 1) := by
  have hstep : next 1 ⟨1, x.1.root⟩ = (x.1.root : Int) := by simp [next]; omega
  refine ⟨prependRoot x.1, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · simp [prependRoot, Fits]
  · change Trace (next 1 ⟨1, x.1.root⟩) x.1.ops
    rw [hstep]
    exact x.2.1.1
  · change width (next 1 ⟨1, x.1.root⟩) x.1.ops = 0
    rw [hstep]
    exact x.2.1.2
  · simp [prependRoot, x.2.2]

private theorem ForestRun.shift {i : Nat} {ts : List Tree} {xs : List Op} (r : ForestRun i ts xs)
    (j : Nat) : ForestRun (i + j) (ts.map (Tree.relabel (· + j))) xs := by
  induction r with
  | nil => exact .nil _
  | @cons i pre cs post xs hfirst r ih =>
    simp only [List.map_append, List.map_cons, Tree.relabel]
    have hf : cs.map (Tree.relabel (· + j)) = [] → pre.map (Tree.relabel (· + j)) = [] := by
      simpa using hfirst
    rw [show i + 1 + j = i + j + 1 by omega, List.map_append, List.map_append] at ih
    have h := ForestRun.cons (pre.map (Tree.relabel (· + j))) (cs.map (Tree.relabel (· + j)))
      (post.map (Tree.relabel (· + j))) hf ih
    simpa only [List.length_map] using h

theorem prependRootStream_tree {n : Nat} (x : Streams n) :
    (streamToTree (prependRootStream x)).1 =
      attachRight (.node 0 []) ((streamToTree x).1.relabel (· + 1)) := by
  have rr := (streamToTree_run x).shift 1
  obtain ⟨ts, hlen, r⟩ := exists_run_of_trace x.2.1.1 x.2.1.2 1
  have hdr := r.decodeForest_eq
  have hcs : (streamToTree x).1.children = ts := hdr
  rw [hcs] at rr
  let cs := ts.map (Tree.relabel (· + 1))
  have h : ForestRun 1 [Tree.node 1 cs] (⟨1, x.1.root⟩ :: x.1.ops) := by
    have hc := ForestRun.cons (i := 1) [] cs [] (by simp) (by simpa [cs] using rr)
    simpa [cs, hlen] using hc
  change Tree.node 0 (decodeForest 1 (⟨1, x.1.root⟩ :: x.1.ops)) =
    attachRight (.node 0 []) ((Tree.node 0 (decodeForest 1 x.1.ops)).relabel (· + 1))
  rw [h.decodeForest_eq, hdr]
  simp [attachRight, Tree.relabel, Tree.label, Tree.children, cs]

private theorem prependRoot_C (h : Nat) (x : Word) :
    C h (prependRoot x) = C (h - 1) x + (if h = 0 then 1 else 0) := by
  cases x with
  | mk k xs =>
    cases h with
    | zero =>
      simp only [C, prependRoot, branches, unary, Nat.zero_sub, List.drop_zero, Nat.reduceLeDiff,
        true_and, or_true, ite_true, List.filter_cons, List.count_cons, B]
      cases k with
      | zero => simp ; omega
      | succ k => cases k <;> simp <;> omega
    | succ h =>
      cases h with
      | zero =>
        simp only [C, prependRoot, branches, unary, Nat.reduceLeDiff, Nat.reduceEqDiff,
          and_false, or_false, ite_false, Nat.sub_self, Nat.zero_sub, List.drop_zero,
          List.filter_cons, List.count_cons, B]
        cases k with
        | zero => simp
        | succ k => cases k <;> simp <;> omega
      | succ h =>
        simp only [C, prependRoot, branches, unary, Nat.reduceLeDiff, and_false, or_false,
          ite_false, Nat.add_sub_cancel, List.drop_succ_cons, List.filter_cons, Nat.succ_ne_zero]
        by_cases hk : 2 ≤ k <;> simp [hk, Nat.add_comm]

theorem treeToStream_prependRoot_C {k : Nat} (V : Trees k) (T : Trees (k + 1))
    (he : T.1 = attachRight (.node 0 []) (V.1.relabel (· + 1))) (h : Nat) :
    C h (treeToStream T).1 = C (h - 1) (treeToStream V).1 + (if h = 0 then 1 else 0) := by
  have hV : streamToTree (treeToStream V) = V := (streamTreeEquiv k).apply_symm_apply V
  have hT : streamToTree (prependRootStream (treeToStream V)) = T := by
    apply Subtype.ext
    rw [prependRootStream_tree, hV, he]
  have hstream := (streamTreeEquiv (k + 1)).symm_apply_apply (prependRootStream (treeToStream V))
  change treeToStream (streamToTree _) = _ at hstream
  rw [hT] at hstream
  rw [congrArg Subtype.val hstream]
  exact prependRoot_C h _

end D5.S3.Combinatorics.Permutation.LinFu.Callan
