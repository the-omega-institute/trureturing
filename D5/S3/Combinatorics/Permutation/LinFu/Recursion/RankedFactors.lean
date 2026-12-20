/- GID: D5/S3/Combinatorics/Permutation/LinFu/Recursion/RankedFactors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Recursion/RankedFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The canonical tree cut gives an invertible product with corrected right factors. -/

import D5.S3.Combinatorics.Permutation.LinFu.Recursion.TreeThresholds
import D5.S3.Combinatorics.Permutation.LinFu.Callan.UnaryRoot

/-! The canonical tree cut gives an invertible product with corrected right factors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu
open Callan

theorem single_label_tree {t : Tree} (ht : t.labels.Perm [0]) : t = .node 0 [] := by
  have hlen := ht.length_eq
  cases t with
  | node a cs =>
    cases cs with
    | nil =>
      have hm := ht.mem_iff.mp (show a ∈ (Tree.node a []).labels by simp [Tree.labels])
      simpa using hm
    | cons t ts =>
      have hpos : 0 < t.labels.length := List.length_pos_of_ne_nil
        (List.ne_nil_of_mem t.label_mem_labels)
      simp only [Tree.labels, List.flatMap_cons, List.length_cons] at hlen
      simp only [List.length_append, List.length_nil] at hlen
      omega

def zeroTree : Trees 0 := ⟨.node 0 [], by simp [IsCallanTree, Tree.labels, Tree.Heap, Tree.leafLabels]⟩

theorem tree_zero_unique (t : Trees 0) : t = zeroTree :=
  Subtype.ext (single_label_tree t.2.1)

private theorem Cut.r_nil {n : Nat} (c : Cut n) (hm : c.m = 0) : c.r = [] :=
  List.length_eq_zero_iff.mp (c.m_eq.symm.trans hm)

private theorem Cut.leftTree_zero {n : Nat} (c : Cut n) (hm : c.m = 0) :
    c.leftTree = List.range' 1 (c.k + 1) := by
  have hp : c.l.Perm (List.range' 1 n) := by simpa [c.r_nil hm] using c.perm
  have eq : c.l = List.range' 1 n := List.Perm.eq_of_pairwise
    (fun a b _ _ => Nat.le_antisymm) (c.sortedL.imp Nat.le_of_lt)
    (List.pairwise_le_range' _) hp
  have hk : c.k = n := by rw [c.k_eq, eq, List.length_range']
  rw [Cut.leftTree, eq, hk]
  simpa [Nat.add_comm] using (List.range'_append_1 (s := 1) (m := n) (n := 1))

theorem Cut.leftTree_len {n : Nat} (c : Cut n) : c.leftTree.length = c.k + 1 := by
  simp [Cut.leftTree, c.k_eq]

private theorem Cut.rightTree_len {n : Nat} (c : Cut n) : (0 :: c.r).length = c.m + 1 := by
  simp [c.m_eq]

private theorem relabel_congr (t : Tree) (f g : Nat → Nat)
    (he : ∀ i ∈ t.labels, f i = g i) : t.relabel f = t.relabel g := by
  cases t with
  | node a cs =>
    simp only [Tree.relabel, Tree.node.injEq]
    refine ⟨he a (by simp [Tree.labels]), List.map_congr_left ?_⟩
    intro c hc
    exact relabel_congr c f g (fun i hi =>
      he i (by rw [Tree.labels]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hi⟩)))
termination_by sizeOf t
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by subst_vars; simp only [Tree.node.sizeOf_spec]; omega)

theorem relabel_unary_left {n : Nat} (c : Cut n) (hm : c.m = 0) (V : Trees c.k) :
    V.1.relabel (labelAt c.leftTree) = V.1.relabel (· + 1) := by
  apply relabel_congr
  intro i hi
  have hi' := List.mem_range.mp (V.2.1.mem_iff.mp hi)
  have hd : i < c.leftTree.length := by rw [c.leftTree_len]; exact hi'
  rw [labelAt_eq_getElem hd]
  have he := List.getElem_of_eq (c.leftTree_zero hm) hd
  simpa [Nat.add_comm] using he

noncomputable def unaryFiber {n h : Nat} (c : Cut n) (hm : c.m = 0) :
    TT c.k (h-1) ≃ TreeFiber c h := by
  let el := relabelEquiv c.k c.leftTree c.leftTree_len c.sortedLeftTree
  let ep := labelledProductEquiv (n+1) c.r c.leftTree c.treePerm
  let e : Trees c.k ≃ {t : Tree // ProductTree (n+1) c.r c.leftTree t} := el.trans
    ((Equiv.ofBijective (fun v : TreesOn c.leftTree =>
      (⟨(.node 0 [],v.1), by
        refine ⟨?_, v.2, ?_⟩
        · simp [c.r_nil hm, IsTreeOn, Tree.labels, Tree.Heap, Tree.leafLabels]
        · simp [Tree.children]⟩ : {uv : Tree × Tree // ProductFactors c.r c.leftTree uv})) (by
      constructor
      · intro v w he
        exact Subtype.ext (congrArg (fun z : {uv : Tree × Tree // ProductFactors c.r c.leftTree uv} =>
          z.1.2) he)
      · rintro ⟨⟨u,v⟩, hu, hv, _⟩
        have he : u = .node 0 [] := single_label_tree (by simpa [c.r_nil hm] using hu.1)
        subst u
        exact ⟨⟨v,hv⟩, rfl⟩)).trans ep)
  refine (e.subtypeEquiv (q := fun t => h ≤ t.1.firstLeaf) ?_).trans ?_
  · intro v
    change h - 1 ≤ v.1.firstLeaf ↔ h ≤ (attachRight (.node 0 [])
    (v.1.relabel (labelAt c.leftTree))).firstLeaf
    rw [relabel_unary_left c hm]
    exact (rankedProduct_emptyRight_threshold_iff h v.1).symm
  · exact ⟨fun t => ⟨t.1.1,t.1.2,t.2⟩, fun t => ⟨⟨t.1,t.2.1⟩,t.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩

theorem unaryFiber_apply {n h : Nat} (c : Cut n) (hm : c.m = 0) (v : TT c.k (h-1)) :
    (unaryFiber c hm v : TreeFiber c h).1 =
      attachRight (.node 0 []) (v.1.1.relabel (· + 1)) := by
  change attachRight (.node 0 []) (v.1.1.relabel (labelAt c.leftTree)) = _
  rw [relabel_unary_left c hm]

theorem rankedFiber_apply {n h : Nat} (c : Cut n) (hm : 0 < c.m)
    (p : {p : Trees c.m × Trees c.k // c.s h < p.1.1.firstLeaf ∧ c.j ≤ p.2.1.firstLeaf}) :
    (rankedFiber c hm p : TreeFiber c h).1 =
      attachRight (p.1.1.1.relabel (labelAt (0 :: c.r)))
        (p.1.2.1.relabel (labelAt c.leftTree)) := by
  let r := c.rsplit h
  let l := c.lsplit
  change attachRight (p.1.1.1.relabel (labelAt ((0 :: r.low) ++ r.high)))
    (p.1.2.1.relabel (labelAt (l.low ++ l.high))) = _
  rw [List.cons_append, r.append_eq, l.append_eq]

theorem rankedFiber_C {n h : Nat} (c : Cut n) (hm : 0 < c.m)
    (p : {p : Trees c.m × Trees c.k // c.s h < p.1.1.firstLeaf ∧ c.j ≤ p.2.1.firstLeaf}) :
    let t := rankedFiber c hm p
    C h (treeToStream (⟨t.1, t.2.1.1⟩ : Trees (n+1))).1 =
      D (c.s h) (treeToStream p.1.1).1 + C c.j (treeToStream p.1.2).1 := by
  intro t
  let r := c.rsplit h
  let l := c.lsplit
  have er := r.append_eq
  have el := l.append_eq
  have elabel : labelAt ((0 :: r.low) ++ r.high) c.m + 1 = c.lastR := by
    simpa only [List.cons_append, Cut.lastR] using congrArg (fun a => labelAt (0 :: a) c.m + 1) er
  have hc := attachRight_C_of_rankCuts (rlo := r.low) (rhi := r.high) (llo := l.low) (lhi := l.high)
    (by rw [List.cons_append, er]; exact c.rightTree_len)
    (by rw [List.cons_append, er]; exact c.sortedRightTree)
    (by rw [el]; exact c.leftTree_len) (by rw [el]; exact c.sortedLeftTree)
    hm r.below r.above (by rw [elabel]; exact l.below) (by rw [elabel]; exact l.above)
    p.1.1 p.1.2 (⟨t.1,t.2.1.1⟩ : Trees (n+1)) (by
      change t.1 = _
      rw [rankedFiber_apply c hm p]
      simp only [relabelEquiv, Equiv.coe_fn_mk, List.cons_append, er, el]) t.2.2
  exact hc.trans (congrArg₂ (· + ·)
    (congrArg (D · (treeToStream p.1.1).1) (c.rsplit_size (h := h)))
    (congrArg (C · (treeToStream p.1.2).1) c.lsplit_size))

end D5.S3.Combinatorics.Permutation.LinFu
