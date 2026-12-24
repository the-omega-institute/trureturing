/- GID: D5/S3/Combinatorics/Permutation/LinFu/Recursion/MatchedStatistics
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Recursion/MatchedStatistics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The corrected product transports the four permutation statistics through the cut. -/

import D5.S3.Combinatorics.Permutation.LinFu.Recursion.RankedFactors
import D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeCorrection

/-! The corrected product transports the four permutation statistics through the cut. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu
open Callan

structure Matches {n : Nat} (h : Nat) (p : Avoiders n) (t : Trees n) : Prop where
  parent : t.1.parentStat = read p.1.1 0
  depth : t.1.lastDepth = lmin p.1.1
  leaves : t.1.leafLabels.length - 1 = asc p.1.1
  maxima : C h (treeToStream t).1 = rmaxAbove h p.1.1
  degree : h = 0 → t.1.children.length = rmin p.1.1

private theorem relabel_degree (v : Tree) (f : Nat → Nat) :
    (v.relabel f).children.length = v.children.length := by
  cases v
  simp [Tree.relabel, Tree.children]

private theorem relabel_root (v : Tree) (f : Nat → Nat) :
    (v.relabel f).label = f v.label := by cases v; simp [Tree.relabel, Tree.label]

private theorem Cut.s_zero {n : Nat} (c : Cut n) : c.s 0 = 0 := by simp [c.s_eq]

theorem Cut.k_of_m_zero {n : Nat} (c : Cut n) (hm : c.m = 0) : c.k = n := by
  have hh := c.size
  rw [← c.m_eq, ← c.k_eq, hm] at hh
  simpa using hh

private theorem attach_parent {n h : Nat} (c : Cut n) (q : PermFiber c h) (V : Trees c.k) (u : Tree)
    (hu : u.label = 0) (hv : V.1.parentStat = read q.1.1.1.1 0) :
    (attachRight u (V.1.relabel (labelAt c.leftTree))).parentStat =
      read (c.join q).1.1.1 0 := by
  change _ = read (joinMin (c.pack _ _ q.2.1)).1.1 0
  rw [joinMin_first, Tree.parentStat, attachRight_lastParent, Tree.lastParent_relabel, hu]
  by_cases hk : c.k = 0
  · have hp := (zero_word_iff q.1.1).mpr hk
    have hzero : V.1 = .node 0 [] := by
      apply single_label_tree
      simpa [hk] using V.2.1
    simp [hp, hzero, Tree.lastParent, Tree.rightPath_node, forestRightPath]
  · have hn := fun e => hk ((zero_word_iff q.1.1).mp e)
    have hmem := read_mem (w := q.1.1.1.1) (i := 0) (List.length_pos_iff.mpr hn)
    have hb := (standard_mem q.1.1.1).mp hmem
    rw [ite_eq_right hn, c.label_left hb]
    cases hp : V.1.lastParent with
    | none => simp [Tree.parentStat, hp] at hv; omega
    | some a =>
      simp [Tree.parentStat, hp] at hv
      simp [← hv]

private theorem corrected_zero_degree {m s : Nat} (hs : s < m) (X : TreeThresholdSource m s)
    (hz : s = 0) : (treeThresholdEquiv m s hs X).1.1.children.length = X.1.1.children.length := by
  subst s
  rw [treeThresholdEquiv_zero hs X]

private theorem tree_word_congr {a b : Nat} (T : Trees a) (V : Trees b) (he : T.1 = V.1) :
    (treeToStream T).1 = (treeToStream V).1 := by
  have ha := T.2.1.length_eq
  have hb := V.2.1.length_eq
  rw [he, List.length_range] at ha
  rw [List.length_range] at hb
  have e : a = b := by omega
  subst b
  exact congrArg (fun t : Trees a => (treeToStream t).1) (Subtype.ext he)

private theorem unary_C {n k : Nat} (V : Trees k) (T : Trees n)
    (he : T.1 = attachRight (.node 0 []) (V.1.relabel (· + 1))) (h : Nat) :
    C h (treeToStream T).1 = C (h-1) (treeToStream V).1 + (if h = 0 then 1 else 0) := by
  let W := streamToTree (prependRootStream (treeToStream V))
  have hw : W.1 = T.1 := by
    rw [he, prependRootStream_tree]
    exact congrArg (fun x : Trees k => attachRight (.node 0 []) (x.1.relabel (· + 1)))
      ((streamTreeEquiv k).apply_symm_apply V)
  rw [tree_word_congr T W hw.symm]
  exact treeToStream_prependRoot_C V W (hw.trans he) h

theorem positive_matches {n h : Nat} (c : Cut n) (hm : 0 < c.m) (hs : c.s h < c.m)
    (q : PermFiber c h) (X : TreeThresholdSource c.m (c.s h)) (V : TT c.k c.j)
    (hX : Matches (c.s h) q.1.2 X.1) (hV : Matches c.j q.1.1 V.1) :
    let U := treeThresholdEquiv c.m (c.s h) hs X
    let t := rankedFiber c hm ⟨(U.1,V.1),U.2,V.2⟩
    Matches h (c.join q).1 ⟨t.1,t.2.1.1⟩ := by
  intro U t
  let z := c.pack q.1.1 q.1.2 q.2.1
  let u := U.1.1.relabel (labelAt (0 :: c.r))
  let v := V.1.1.relabel (labelAt c.leftTree)
  have he : t.1 = attachRight u v := rankedFiber_apply c hm _
  have hu : u.label = 0 := by
    dsimp [u]
    rw [relabel_root, U.1.2.root_zero]
    rfl
  have hR : z.right.1.1 ≠ [] := fun e => by
    exact Nat.ne_of_gt hm ((zero_word_iff q.1.2).mp e)
  constructor
  · change t.1.parentStat = _
    rw [he]
    exact attach_parent c q V.1 u hu hV.parent
  · change t.1.lastDepth = lmin (joinMin z).1.1
    rw [he, attachRight_lastDepth, Tree.lastDepth_relabel, hV.depth, joinMin_lmin]
  · change t.1.leafLabels.length - 1 = asc (joinMin z).1.1
    have hu' : u.children ≠ [] := by
      intro hnil
      have hh := U.1.2.children_ne_nil hm
      apply hh
      apply List.length_eq_zero_iff.mp
      rw [← relabel_degree U.1.1 (labelAt (0 :: c.r))]
      exact List.length_eq_zero_iff.mpr hnil
    have huLen : u.leafLabels.length = X.1.1.leafLabels.length := by
      change (U.1.1.relabel _).leafLabels.length = _
      rw [Tree.leafLabels_relabel, List.length_map]
      exact treeThresholdEquiv_leafCount hs X
    have hvLen : v.leafLabels.length = V.1.1.leafLabels.length := by simp [v, Tree.leafLabels_relabel]
    rw [he, attachRight_leafCount, u.forestLeaves_children_of_ne_nil hu', huLen, hvLen,
      joinMin_asc, ite_eq_right hR, ← hX.leaves, ← hV.leaves]
    have hposU := List.length_pos_of_ne_nil X.1.1.leafLabels_ne_nil
    have hposV := List.length_pos_of_ne_nil V.1.1.leafLabels_ne_nil
    omega
  · change C h (treeToStream (⟨t.1,t.2.1.1⟩ : Trees (n+1))).1 = rmaxAbove h (joinMin z).1.1
    have hmax := (maxLabel_right_gt_of_ascentsAbove z hR q.2.2).le
    have hf := joinMin_rmaxAbove_of_right_nonempty z hR hmax
    change rmaxAbove h (joinMin z).1.1 =
      rmaxAbove (((letters c.l).filter (· < maxLabel (restore (letters c.r) q.1.2.1).val)).card)
        q.1.1.1.1 + rmaxAbove (c.s h) q.1.2.1.1 at hf
    rw [c.maxLabel_eq hm] at hf
    change _ = rmaxAbove c.j q.1.1.1.1 + rmaxAbove (c.s h) q.1.2.1.1 at hf
    rw [rankedFiber_C c hm, treeThresholdEquiv_stat hs X, hX.maxima, hV.maxima, hf, Nat.add_comm]
  · intro hz
    change t.1.children.length = rmin (joinMin z).1.1
    have hz' : c.s h = 0 := hz ▸ c.s_zero
    rw [he, attachRight_root_degree, relabel_degree, corrected_zero_degree hs X hz',
      hX.degree hz', joinMin_rmin]

theorem unary_matches {n h : Nat} (c : Cut n) (hm : c.m = 0) (hh : h ≤ n+1)
    (q : PermFiber c h) (V : TT c.k (h-1)) (hV : Matches (h-1) q.1.1 V.1) :
    let t := unaryFiber c hm V
    Matches h (c.join q).1 ⟨t.1,t.2.1.1⟩ := by
  intro t
  let z := c.pack q.1.1 q.1.2 q.2.1
  have hR : z.right.1.1 = [] := (zero_word_iff q.1.2).mpr hm
  let u : Tree := .node 0 []
  let v := V.1.1.relabel (· + 1)
  have he : t.1 = attachRight u v := unaryFiber_apply c hm V
  constructor
  · change t.1.parentStat = _
    rw [he]
    change (attachRight u (V.1.1.relabel (· + 1))).parentStat = _
    rw [← relabel_unary_left c hm]
    exact attach_parent c q V.1 u rfl hV.parent
  · change t.1.lastDepth = lmin (joinMin z).1.1
    rw [he, attachRight_lastDepth, Tree.lastDepth_relabel, hV.depth, joinMin_lmin]
  · change t.1.leafLabels.length - 1 = asc (joinMin z).1.1
    rw [he, attachRight_leafCount, joinMin_asc, hR]
    simpa [u, Tree.children, v, Tree.leafLabels_relabel, asc] using hV.leaves
  · change C h (treeToStream (⟨t.1,t.2.1.1⟩ : Trees (n+1))).1 = rmaxAbove h (joinMin z).1.1
    rw [unary_C V.1 _ he, hV.maxima, joinMin_rmaxAbove_of_right_empty z hR hh]
  · intro _
    change t.1.children.length = rmin (joinMin z).1.1
    rw [he, attachRight_root_degree, joinMin_rmin, hR]
    rfl

end D5.S3.Combinatorics.Permutation.LinFu
