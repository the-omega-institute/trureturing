/- GID: D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/MaximumSites
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/InversionSequences/MaximumSites
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Maximal sites of a 110 avoider correspond to the depth of the largest tree label. -/

import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence
import D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeReadouts

/-! Maximal sites of a 110 avoider correspond to the depth of the largest tree label. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110

/-- Positions i at which the entry reaches the inversion bound i - 1. -/
def maximaFrom (i : Nat) : List Nat → List Nat
  | [] => []
  | a :: xs =>
    if a + 1 = i then i :: maximaFrom (i + 1) xs else maximaFrom (i + 1) xs

def maxPositions (xs : List Nat) : List Nat := maximaFrom 1 xs
def maxCount (xs : List Nat) : Nat := (maxPositions xs).length
private theorem maximaFrom_collapse {i : Nat} (hi : 2 ≤ i) (xs : List Nat) :
    maximaFrom (i + 1) xs = (maximaFrom i (collapse xs)).map (· + 1) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    have he : a.pred + 1 = i ↔ a + 1 = i + 1 := by
      simp only [Nat.pred_eq_sub_one]
      omega
    simp only [collapse_cons, maximaFrom, he]
    rw [ih (i := i + 1) (by omega)]
    split <;> rfl

private theorem promotionMask_head_one {k : Nat} {op : Op} :
    (promotionMask k op).head? = some 1 ↔
      op.degree ≠ 0 ∧ k ≤ op.slot := by
  by_cases hd : op.degree = 0
  · simp [promotionMask, hd, List.head?_replicate]
  · by_cases hs : k ≤ op.slot
    · simp [promotionMask, hd, Nat.sub_eq_zero_of_le hs, hs]
    · have hks : k - op.slot ≠ 0 := by omega
      simp [promotionMask, hd, List.head?_append, List.head?_replicate, hks, hs]

private theorem encode_rightmost (ys : List Nat) (hv : Valid (collapse ys))
    (hm : ¬ List.Sublist [1, 1, 0] (low ys)) :
    rightmost (((0 :: ys).count 0 : Nat) : Int) (promotionOp (low ys)) ↔
      ys.head? = some 1 := by
  have hb : ∀ a ∈ low ys, a ≤ 1 := fun _ hm => low_mem hm
  have hf := promotionOp_fits (low ys) hb hm
  have hf' : Fits (((0 :: ys).count 0 : Nat) : Int) (promotionOp (low ys)) := by
    simpa [low_count_zero] using hf
  have hk : (promotionOp (low ys)).slot ≤ (0 :: ys).count 0 := by
    exact_mod_cast hf'.2.1
  have he : rightmost (((0 :: ys).count 0 : Nat) : Int) (promotionOp (low ys)) ↔
      (promotionOp (low ys)).degree ≠ 0 ∧ (0 :: ys).count 0 ≤ (promotionOp (low ys)).slot := by
    unfold rightmost
    simp only [Int.ofNat_inj]
    omega
  rw [he, ← promotionMask_head_one, List.count_cons_self, ← low_count_zero ys,
    mask_promotionOp hb hm]
  cases ys with
  | nil => rfl
  | cons a xs =>
    have ha := hv.1.1
    have hal : a ≤ 1 := by simp only [Nat.pred_eq_sub_one] at ha; omega
    simp [hal]

private theorem maximaPositions_step (ys : List Nat) (hv : Valid (collapse ys)) :
    maxPositions (0 :: ys) =
      1 :: ((if ys.head? = some 1 then [2] else []) ++
      ((maxPositions (collapse ys)).tail.map (· + 1))) := by
  cases ys with
  | nil => rfl
  | cons a xs =>
    have ha := hv.1.1
    have haz : a.pred = 0 := by omega
    simp only [maxPositions, maximaFrom, collapse_cons, haz, List.head?_cons,
      Option.some.injEq, Nat.zero_add, ite_true, List.tail_cons]
    rw [maximaFrom_collapse (i := 2) (by decide)]
    by_cases he : a = 1 <;> simp [he]

private theorem rightInternal_succ (i : Nat) (w : Int) (as : List Op) :
    rightInternal (i + 1) w as = (rightInternal i w as).map (· + 1) := by
  induction as generalizing i w with
  | nil => rfl
  | cons a as ih =>
    simp only [rightInternal]
    rw [ih (i + 1)]
    split <;> rfl

private theorem maxPositions_encode (xs : List Nat) (hx : Valid xs) :
    maxPositions xs =
      if xs.isEmpty then [] else 1 :: (rightInternal 1 (xs.count 0) (encodeOps xs)).map (· + 1) := by
  cases hxs : xs with
  | nil => rfl
  | cons a ys =>
    rw [hxs] at hx
    obtain ⟨rfl, hv, hm⟩ := valid_cons_iff.mp hx
    rw [maximaPositions_step ys hv, encodeOps]
    simp only [rightInternal, encode_rightmost ys hv hm, encode_next]
    have hr := maxPositions_encode (collapse ys) hv
    rw [hr]
    by_cases he : ys.head? = some 1
    · simp only [he, ite_true, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        List.map_cons, List.singleton_append]
      cases hys : ys with
      | nil => simp [hys] at he
      | cons b zs => simp [collapse, rightInternal_succ (i := 1)]
    · simp only [he, ite_false, List.isEmpty_cons, Bool.false_eq_true, List.nil_append,
        List.cons.injEq, true_and]
      cases hys : ys with
      | nil => simp [collapse, encodeOps, rightInternal]
      | cons b zs => simp [collapse, rightInternal_succ (i := 1)]
termination_by xs.length
decreasing_by simp [hxs, collapse]

theorem treeEquiv_maxCount {n : Nat} (x : Sequences n) :
    (treeEquiv n x).1.lastDepth = maxCount x.1 := by
  change (streamToTree (toStream x)).1.lastDepth = _
  rw [streamToTree_lastDepth, maxCount, maxPositions_encode x.1 x.2.1]
  have he : x.1.isEmpty = true ↔ n = 0 := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, x.2.2]
  by_cases hn : n = 0
  · have hx : x.1 = [] := List.length_eq_zero_iff.mp (x.2.2.trans hn)
    simp [hn, toStream, hx, encodeOps, rightInternal]
  · simp [hn, he, toStream, Nat.add_comm]

end D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110
