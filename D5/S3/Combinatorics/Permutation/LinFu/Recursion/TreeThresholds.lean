/- GID: D5/S3/Combinatorics/Permutation/LinFu/Recursion/TreeThresholds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Recursion/TreeThresholds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The global tree threshold translates to the local cut conditions. -/

import D5.S3.Combinatorics.Permutation.LinFu.Recursion.TreeCut
import D5.S3.Combinatorics.Permutation.LinFu.Callan.ProductStatistics
import D5.S3.Combinatorics.Permutation.LinFu.Permutations.ThresholdCases

/-! The global tree threshold translates to the local cut conditions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu
open Callan

abbrev Cut.k {n : Nat} (c : Cut n) := (letters c.l).card
abbrev Cut.m {n : Nat} (c : Cut n) := (letters c.r).card

theorem Cut.k_eq {n : Nat} (c : Cut n) : c.k = c.l.length := letters_card c.sortedL
theorem Cut.m_eq {n : Nat} (c : Cut n) : c.m = c.r.length := letters_card c.sortedR
theorem Cut.k_lt {n : Nat} (c : Cut n) : c.k < n+1 := by
  have := c.size
  rw [c.k_eq]
  omega
theorem Cut.m_lt {n : Nat} (c : Cut n) : c.m < n+1 := by
  have := c.size
  rw [c.m_eq]
  omega

def Cut.lastR {n : Nat} (c : Cut n) : Nat :=
  labelAt (0 :: c.r) c.m + 1

def Cut.s {n : Nat} (c : Cut n) (h : Nat) := cutRank (letters c.r) h
def Cut.j {n : Nat} (c : Cut n) := ((letters c.l).filter (· < c.lastR)).card

private theorem sorted_letters {xs : List Nat} (hs : xs.Pairwise (· < ·)) :
    (letters xs).sort = xs.map (· + 1) := by
  have hp : (xs.map (· + 1)).Pairwise (· < ·) :=
    List.pairwise_map.mpr (hs.imp (fun h => by omega))
  apply List.Perm.eq_of_pairwise (fun a b _ _ => Nat.le_antisymm)
    ((Finset.sortedLT_sort _).pairwise.imp Nat.le_of_lt) (hp.imp Nat.le_of_lt)
  apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup ..) (hp.imp Nat.ne_of_lt)).mpr
  intro x
  simp [letters]

private theorem label_letters {xs : List Nat} (hs : xs.Pairwise (· < ·)) {a : Nat}
    (ha : 0 < a ∧ a ≤ (letters xs).card) :
    label (letters xs) a = labelAt xs (a-1) + 1 := by
  rw [label, dite_eq_left ha, Finset.orderEmbOfFin_apply]
  have hi : a - 1 < xs.length := by
    have := letters_card hs
    omega
  rw [labelAt_eq_getElem hi]
  have hh : a - 1 < ((letters xs).sort).length := by rw [sorted_letters hs, List.length_map]; exact hi
  have e := List.getElem_of_eq (i := a - 1) (sorted_letters hs) hh
  simpa only [List.getElem_map, Fin.getElem_fin] using e

private theorem letters_filter_card {xs : List Nat} (hs : xs.Pairwise (· < ·))
    (p : Nat → Prop) [DecidablePred p] :
    ((letters xs).filter p).card = (xs.filter (fun a => decide (p (a+1)))).length := by
  have he : (letters xs).filter p = letters (xs.filter (fun a => decide (p (a+1)))) := by
    ext x
    rw [Finset.mem_filter, mem_letters, mem_letters]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hp⟩
      exact ⟨a, List.mem_filter.mpr ⟨ha, by simpa using hp⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have hh := List.mem_filter.mp ha
      exact ⟨⟨a, hh.1, rfl⟩, by simpa using hh.2⟩
  rw [he, letters_card (hs.filter _)]

theorem Cut.s_eq {n h : Nat} (c : Cut n) :
    c.s h = (c.r.filter (· < h)).length := by
  rw [Cut.s, cutRank, letters_filter_card c.sortedR]
  congr 1

private theorem Cut.lastR_le {n : Nat} (c : Cut n) : c.lastR ≤ n+1 := by
  have hm : c.m < (0 :: c.r).length := by simp [c.m_eq]
  rcases List.mem_cons.mp (labelAt_mem hm) with h | h
  · simp [Cut.lastR, h]
  · have := c.bounds (List.mem_append_left _ h)
    unfold Cut.lastR
    omega

private theorem Cut.j_eq {n : Nat} (c : Cut n) :
    c.j = (c.leftTree.filter (· < c.lastR)).length := by
  rw [Cut.j, letters_filter_card c.sortedL, Cut.leftTree, List.filter_append]
  have hl : ¬ n+1 < c.lastR := Nat.not_lt_of_ge c.lastR_le
  simp only [List.filter_cons, hl, decide_false, Bool.false_eq_true, ite_false, List.filter_nil,
    List.append_nil]
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [decide_eq_decide]
  have hi : c.m < (0 :: c.r).length := by simp [c.m_eq]
  have hne : x ≠ labelAt (0 :: c.r) c.m := by
    intro e
    rcases List.mem_cons.mp (labelAt_mem hi) with hz | hr
    · have := (c.bounds (List.mem_append_right _ hx)).1
      omega
    · have hdis := (List.nodup_append.mp (c.perm.nodup_iff.mpr List.nodup_range')).2.2
      exact hdis _ hr _ hx e.symm
  unfold Cut.lastR
  omega

theorem Cut.maxLabel_eq {n : Nat} (c : Cut n) (hm : 0 < c.m) (R : Avoiders c.m) :
    maxLabel (restore (letters c.r) R.1).val = c.lastR := by
  let w := (restore (letters c.r) R.1).val
  have hx : c.m - 1 < c.r.length := by rw [← c.m_eq]; omega
  have he : c.lastR = labelAt c.r (c.m - 1) + 1 := by
    unfold Cut.lastR
    rw [show c.m = c.m - 1 + 1 by omega, labelAt_cons_succ]
    simp
  have hmem : c.lastR ∈ w := by
    apply (onLabels_mem _).mpr
    rw [he]
    exact mem_letters.mpr ⟨_, labelAt_mem hx, rfl⟩
  apply le_antisymm _ (le_maxLabel w hmem)
  have hn : w ≠ [] := List.ne_nil_of_mem hmem
  have hb := (onLabels_mem _).mp (maxLabel_mem hn : maxLabel w ∈ w)
  obtain ⟨y, hy, e⟩ := mem_letters.mp hb
  rw [← e, he]
  have hi := labelRank_lt_length hy
  have hj : labelRank c.r y ≤ c.m - 1 := by rw [← c.m_eq] at hi; omega
  rcases hj.eq_or_lt with hj | hj
  · rw [← hj, labelAt_labelRank hy]
  · have hlt := labelAt_lt c.sortedR hj hx
    rw [labelAt_labelRank hy] at hlt
    omega

theorem Cut.label_left {n a : Nat} (c : Cut n) (ha : 0 < a ∧ a ≤ c.k) :
    label (letters c.l) a = labelAt c.leftTree (a-1) + 1 := by
  rw [label_letters c.sortedL ha]
  have hi : a - 1 < c.l.length := by rw [← c.k_eq]; omega
  rw [labelAt_eq_getElem hi, labelAt_eq_getElem (by simp [Cut.leftTree]; omega)]
  simp [Cut.leftTree, List.getElem_append_left hi]

abbrev Cut.pack {n : Nat} (c : Cut n) (L : Avoiders c.k) (R : Avoiders c.m)
    (H : ShuffleBound (restore _ L.1).val (restore _ R.1).val) : MinSplit n :=
  ⟨letters c.l, letters c.r, L, R, c.disjoint, c.union, H⟩

theorem zero_word_iff {n : Nat} (w : Avoiders n) : w.val.val = [] ↔ n = 0 := by
  constructor
  · intro e
    simpa [e] using (standard_length w.val).symm
  · intro h
    subst n
    exact avoiders_zero_word w

abbrev PR (m s : Nat) := {p : Avoiders m // AscentsAbove s p.val.val ∧ s < read p.val.val 0}

noncomputable def permFiberPos {n h : Nat} (c : Cut n) (hm : 0 < c.m) :
    PermFiber c h ≃ PT c.k c.j × PR c.m (c.s h) := by
  have hR (R : Avoiders c.m) : R.1.1 ≠ [] := fun e => by
    have := (zero_word_iff R).mp e
    omega
  have hShuffle (L : Avoiders c.k) (R : Avoiders c.m) :
      ShuffleBound (restore _ L.1).val (restore _ R.1).val ↔ AscentsAbove c.j L.1.1 := by
    rw [shuffleBound_restore_iff _ _ (hR R),
      shuffleCut_eq_card_lt R.1 c.disjoint (hR R), c.maxLabel_eq hm R]
    rfl
  exact
    { toFun := fun p => ⟨⟨p.1.1, (hShuffle _ _).mp p.2.1⟩,
        ⟨p.1.2, (joinMin_ascentsAbove_of_right_nonempty
          (c.pack _ _ p.2.1) (hR _) ).mp p.2.2⟩⟩
      invFun := fun q => by
        have hs := (hShuffle q.1.1 q.2.1).mpr q.1.2
        exact ⟨(q.1.1, q.2.1), hs,
          (joinMin_ascentsAbove_of_right_nonempty (c.pack _ _ hs) (hR _)).mpr q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def zeroAvoider : Avoiders 0 :=
  ⟨⟨[], List.Perm.refl []⟩, by simp [Avoid2314]⟩

theorem zeroAvoider_unique (w : Avoiders 0) : w = zeroAvoider :=
  Subtype.ext (Subtype.ext (avoiders_zero_word w))

noncomputable def permFiberZero {n h : Nat} (c : Cut n) (hm : c.m = 0) (hh : h ≤ n+1) :
    PermFiber c h ≃ PT c.k (h-1) := by
  let R : Avoiders c.m := hm.symm ▸ zeroAvoider
  have hr (w : Avoiders c.m) : w.val.val = [] := (zero_word_iff w).mpr hm
  have uniq (w : Avoiders c.m) : w = R := Subtype.ext (Subtype.ext ((hr w).trans (hr R).symm))
  have hShuffle (L : Avoiders c.k) : ShuffleBound (restore _ L.1).val (restore _ R.1).val := by
    rw [(restore_eq_nil_iff R.1).mpr (hr R)]
    simp [ShuffleBound]
  exact
    { toFun := fun p => ⟨p.1.1, (joinMin_ascentsAbove_of_right_empty
        (c.pack _ _ p.2.1) (hr _) hh).mp p.2.2⟩
      invFun := fun q => ⟨(q.1,R), hShuffle q.1,
        (joinMin_ascentsAbove_of_right_empty (c.pack _ _ (hShuffle q.1)) (hr _) hh).mpr q.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (uniq p.1.2).symm)
      right_inv := fun _ => rfl }

structure LabelSplit (xs : List Nat) (h : Nat) where
  low : List Nat
  high : List Nat
  append_eq : low ++ high = xs
  below : ∀ b ∈ low, b < h
  above : ∀ b ∈ high, h ≤ b

noncomputable def splitLabels {xs : List Nat} (hs : xs.Pairwise (· < ·)) (h : Nat) :
    LabelSplit xs h :=
  Classical.choice (by
    obtain ⟨l, r, e, hl, hr⟩ := exists_label_cut hs h
    exact ⟨⟨l, r, e.symm, hl, hr⟩⟩)

private theorem LabelSplit.low_eq {xs : List Nat} {h : Nat} (a : LabelSplit xs h) :
    a.low = xs.filter (· < h) := by
  exact (label_cut_low h a.below a.above).symm.trans (congrArg _ a.append_eq)

noncomputable def Cut.rsplit {n : Nat} (c : Cut n) (h : Nat) :=
  splitLabels c.sortedR h

noncomputable def Cut.lsplit {n : Nat} (c : Cut n) :=
  splitLabels c.sortedLeftTree c.lastR

theorem Cut.rsplit_size {n h : Nat} (c : Cut n) : (c.rsplit h).low.length = c.s h := by
  rw [(c.rsplit h).low_eq, c.s_eq]
theorem Cut.lsplit_size {n : Nat} (c : Cut n) : c.lsplit.low.length = c.j := by
  rw [c.lsplit.low_eq, c.j_eq]

noncomputable def rankedFiber {n h : Nat} (c : Cut n) (hm : 0 < c.m) :
    {p : Trees c.m × Trees c.k // c.s h < p.1.1.firstLeaf ∧ c.j ≤ p.2.1.firstLeaf} ≃
      TreeFiber c h := by
  let r := c.rsplit h
  let l := c.lsplit
  have er := r.append_eq
  have el := l.append_eq
  have elabel : labelAt ((0 :: r.low) ++ r.high) c.m + 1 = c.lastR := by
    simpa only [List.cons_append, Cut.lastR] using congrArg (fun a => labelAt (0 :: a) c.m + 1) er
  let e := rankedProductEquiv c.m c.k (n+1) h r.low r.high l.low l.high
    (by rw [List.cons_append, er]; simp [c.m_eq])
    (by simpa only [List.cons_append, er] using c.sortedRightTree)
    (by rw [el]; simp [Cut.leftTree, c.k_eq])
    (by rw [el]; exact c.sortedLeftTree)
    (by rw [er, el]; exact c.treePerm)
    hm r.below r.above (by rw [elabel]; exact l.below) (by rw [elabel]; exact l.above)
  exact (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => by
    rw [c.rsplit_size (h := h), c.lsplit_size]
    rfl)).trans
      (e.trans (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => by
        rw [er, el]
        rfl)))

end D5.S3.Combinatorics.Permutation.LinFu
