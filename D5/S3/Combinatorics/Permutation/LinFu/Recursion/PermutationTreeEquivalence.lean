/- GID: D5/S3/Combinatorics/Permutation/LinFu/Recursion/PermutationTreeEquivalence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Recursion/PermutationTreeEquivalence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Induction on order gives a threshold-preserving permutation-to-tree equivalence. -/

import D5.S3.Combinatorics.Permutation.LinFu.Recursion.MatchedStatistics

/-! Induction on order gives a threshold-preserving permutation-to-tree equivalence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu
open Callan

/-- The recursive invariant includes the first letter, which controls the right factor. -/
structure TreeMatch (n h : Nat) where
  equiv : PT n h ≃ TT n h
  preserves : ∀ p, Matches h p.1 (equiv p).1

structure FiberMatch {n : Nat} (c : Cut n) (h : Nat) where
  equiv : PermFiber c h ≃ TreeFiber c h
  preserves : ∀ p, Matches h (c.join p).1 ⟨(equiv p).1, (equiv p).2.1.1⟩

def rightMap {m s : Nat} (a : TreeMatch m s) : PR m s ≃ TreeThresholdSource m s :=
  (Equiv.mk (fun p : PR m s => (⟨⟨p.1,p.2.1⟩,p.2.2⟩ :
      {p : PT m s // s < read p.1.1.1 0}))
    (fun p => ⟨p.1.1,p.1.2,p.2⟩) (fun _ => rfl) (fun _ => rfl)).trans
    ((a.equiv.subtypeEquiv (q := fun t => s < t.1.1.parentStat) (fun p => by rw [(a.preserves p).parent])).trans
      (Equiv.mk (fun t => ⟨t.1.1,t.1.2,t.2⟩) (fun t => ⟨⟨t.1,t.2.1⟩,t.2.2⟩)
        (fun _ => rfl) (fun _ => rfl)))

def treeFactors {m k s j : Nat} :
    TT k j × TreeThresholdTarget m s ≃
      {p : Trees m × Trees k // s < p.1.1.firstLeaf ∧ j ≤ p.2.1.firstLeaf} where
  toFun p := ⟨(p.2.1,p.1.1),p.2.2,p.1.2⟩
  invFun p := (⟨p.1.2,p.2.2⟩,⟨p.1.1,p.2.1⟩)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def positiveFiberMatch {n h : Nat} (c : Cut n) (hm : 0 < c.m) (hs : c.s h < c.m)
    (left : TreeMatch c.k c.j) (right : TreeMatch c.m (c.s h)) : FiberMatch c h := by
  let P := permFiberPos (h := h) c hm
  let A := rightMap right
  let B := treeThresholdEquiv c.m (c.s h) hs
  let E := P.trans ((Equiv.prodCongr left.equiv (A.trans B)).trans
    (treeFactors.trans (rankedFiber c hm)))
  refine ⟨E, ?_⟩
  intro p
  let V := left.equiv (P p).1
  let X := A (P p).2
  have hV : Matches c.j p.1.1 V.1 := left.preserves (P p).1
  have hX : Matches (c.s h) p.1.2 X.1 := right.preserves ⟨(P p).2.1,(P p).2.2.1⟩
  exact positive_matches c hm hs p X V hX hV

noncomputable def unaryFiberMatch {n h : Nat} (c : Cut n) (hm : c.m = 0) (hh : h ≤ n+1)
    (left : TreeMatch c.k (h-1)) : FiberMatch c h := by
  let P := permFiberZero c hm hh
  refine ⟨P.trans (left.equiv.trans (unaryFiber c hm)), ?_⟩
  intro p
  exact unary_matches c hm hh p (left.equiv (P p)) (left.preserves (P p))

noncomputable def emptyFiberMatch {n h : Nat} (c : Cut n) (hm : 0 < c.m) (hs : c.m ≤ c.s h) :
    FiberMatch c h := by
  have permEmpty (p : PermFiber c h) : False := by
    let r := (permFiberPos c hm p).2
    have hb : r.1.1.1 ≠ [] := fun e => Nat.ne_of_gt hm ((zero_word_iff r.1).mp e)
    have hm' := (standard_mem r.1.1).mp
      (read_mem (i := 0) (List.length_pos_iff.mpr hb))
    exact (Nat.not_lt_of_ge (hm'.2.trans hs)) r.2.2
  have treeEmpty (t : TreeFiber c h) : False := by
    let u := (rankedFiber c hm).symm t
    exact (Nat.not_lt_of_ge (u.1.1.2.firstLeaf_le_size.trans hs)) u.2.1
  exact ⟨⟨fun p => (permEmpty p).elim,fun t => (treeEmpty t).elim,
    fun p => (permEmpty p).elim, fun t => (treeEmpty t).elim⟩, fun p => (permEmpty p).elim⟩

noncomputable def matchStep (n h : Nat) (hh : h ≤ n+1)
    (ih : ∀ m < n+1, ∀ s ≤ m, TreeMatch m s) : TreeMatch (n+1) h := by
  let P := permCutEquiv n h
  let T := treeCutEquiv n h
  let F (c : Cut n) : FiberMatch c h :=
    if hm : 0 < c.m then
      if hs : c.s h < c.m then
        positiveFiberMatch c hm hs
          (ih c.k c.k_lt c.j (Finset.card_filter_le _ _))
          (ih c.m c.m_lt (c.s h) hs.le)
      else emptyFiberMatch c hm (Nat.le_of_not_gt hs)
    else
      have hz : c.m = 0 := by omega
      unaryFiberMatch c hz hh
        (ih c.k c.k_lt (h - 1) (by rw [c.k_of_m_zero hz]; omega))
  let E := Equiv.sigmaCongrRight (fun c => (F c).equiv)
  refine ⟨P.symm.trans (E.trans T), ?_⟩
  intro p
  obtain ⟨⟨c,q⟩, rfl⟩ := P.surjective p
  change Matches h (P ⟨c,q⟩).1 (T (E (P.symm (P ⟨c,q⟩)))).1
  rw [P.symm_apply_apply]
  exact (F c).preserves q

def matchZero (h : Nat) (hh : h ≤ 0) : TreeMatch 0 h := by
  have he : h = 0 := by omega
  subst h
  let t : TT 0 0 := ⟨zeroTree, Nat.zero_le _⟩
  let p : PT 0 0 := ⟨zeroAvoider, by simp [zeroAvoider, AscentsAbove]⟩
  refine ⟨⟨fun _ => t, fun _ => p,
    fun q => Subtype.ext (zeroAvoider_unique q.1).symm,
    fun s => Subtype.ext (tree_zero_unique s.1).symm⟩, ?_⟩
  intro q
  have heq := avoiders_zero_word q.1
  constructor
  · rw [heq]
    change (Tree.node 0 []).parentStat = _
    simp [Tree.parentStat, Tree.lastParent, Tree.rightPath_node, forestRightPath, read]
  · rw [heq]
    change (Tree.node 0 []).lastDepth = _
    simp [Tree.lastDepth, Tree.rightPath_node, forestRightPath, lmin, rmin, rightRecords]
  · rw [heq]
    change (Tree.node 0 []).leafLabels.length - 1 = _
    simp [Tree.leafLabels, asc]
  · rw [heq]; exact trees_zero_C zeroTree 0
  · intro _
    rw [heq]; rfl

/-- The all-order threshold bijection, obtained by recursion on the two smaller factors. -/
noncomputable def thresholdTreeMatch (n h : Nat) (hh : h ≤ n) : TreeMatch n h :=
  Nat.strongRecOn (motive := fun size => ∀ t ≤ size, TreeMatch size t) n
    (fun size ih t ht =>
      match size with
      | 0 => matchZero t ht
      | k + 1 => matchStep k t ht ih) h hh

def permThresholdZero (n : Nat) : Avoiders n ≃ PT n 0 where
  toFun p := ⟨p, by
    intro i hi _
    exact ((standard_mem p.1).mp (read_mem hi)).1⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

def treeThresholdZero (n : Nat) : TT n 0 ≃ Trees n where
  toFun := Subtype.val
  invFun t := ⟨t, Nat.zero_le _⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def permutationTreeEquiv (n : Nat) : Avoiders n ≃ Trees n :=
  (permThresholdZero n).trans
    ((thresholdTreeMatch n 0 (Nat.zero_le n)).equiv.trans (treeThresholdZero n))

theorem permutationTreeEquiv_matches {n : Nat} (p : Avoiders n) :
    Matches 0 p (permutationTreeEquiv n p) :=
  (thresholdTreeMatch n 0 (Nat.zero_le n)).preserves (permThresholdZero n p)

end D5.S3.Combinatorics.Permutation.LinFu
