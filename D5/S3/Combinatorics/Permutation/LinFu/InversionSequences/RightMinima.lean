/- GID: D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/RightMinima
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/InversionSequences/RightMinima
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict right minima correspond to the weighted zero-threshold tree statistic. -/

import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence

/-! Strict right minima correspond to the weighted zero-threshold tree statistic. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110

/-- Values at positions strictly smaller than every position to their right. -/
def rightMinima : List Nat → List Nat
  | [] => []
  | a :: xs => if xs.all (fun b => a < b) then a :: rightMinima xs else rightMinima xs

def strictRmin (xs : List Nat) : Nat := (rightMinima xs).length

private theorem all_lt_filter {a m : Nat} (ha : a ≤ m) (xs : List Nat) :
    (xs.filter (fun b => b ≤ m)).all (fun b => a < b) = xs.all (fun b => a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hh b hb
    by_cases hbm : b ≤ m
    · exact hh b ⟨hb, hbm⟩
    · omega
  · intro hh b hb
    exact hh b hb.1

private theorem rightMinima_filter_le (m : Nat) (xs : List Nat) :
    (rightMinima xs).filter (fun b => b ≤ m) =
      rightMinima (xs.filter (fun b => b ≤ m)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a ≤ m
    · simp only [List.filter_cons, decide_eq_true_eq, ha, ite_true, rightMinima,
        all_lt_filter ha]
      split
      · simp [ha, ih]
      · exact ih
    · simp only [List.filter_cons, decide_eq_true_eq, ha, ite_false, rightMinima]
      split
      · simp [ha, ih]
      · exact ih

private theorem all_lt_collapse {a : Nat} (ha : 1 < a) (xs : List Nat) :
    (collapse xs).all (fun b => a.pred < b) = xs.all (fun b => a < b) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hh : a.pred < b.pred ↔ a < b := by
      simp only [Nat.pred_eq_sub_one]
      omega
    simp only [collapse_cons, List.all_cons, hh, ih]

private theorem rightMinima_collapse_pos (xs : List Nat) :
    collapse ((rightMinima xs).filter (fun b => 1 < b)) =
      (rightMinima (collapse xs)).filter (fun b => 0 < b) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : 1 < a
    · have hp : 0 < a.pred := by simpa [Nat.pred_eq_sub_one] using
        (show 0 < a - 1 by omega)
      simp only [collapse_cons, rightMinima, all_lt_collapse ha]
      split
      · simp only [List.filter_cons, decide_eq_true_eq, ha, hp, ite_true, collapse_cons, ih]
      · exact ih
    · have hp : ¬ 0 < a.pred := by simp [Nat.pred_eq_sub_one]; omega
      simp only [collapse_cons, rightMinima]
      split <;> split <;> simpa only [List.filter_cons, decide_eq_true_eq, ha, hp, ite_false] using ih

private theorem rightMinima_binary {xs : List Nat} (hb : ∀ a ∈ xs, a ≤ 1) :
    rightMinima xs = (if 0 ∈ xs then [0] else []) ++
      (if xs.getLast? = some 1 then [1] else []) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := hb a (by simp)
    have ht : ∀ a ∈ xs, a ≤ 1 := fun a hm => hb a (by simp [hm])
    have hz : xs.all (fun b => 0 < b) = decide (0 ∉ xs) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, decide_eq_true_eq]
      constructor
      · exact fun h hm => Nat.lt_irrefl 0 (h 0 hm)
      · exact fun h b hm => Nat.pos_of_ne_zero (fun he => h (he ▸ hm))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · cases xs with
      | nil => rfl
      | cons b xs =>
        rw [rightMinima, hz, ih ht]
        by_cases hm : 0 ∈ b :: xs <;> simp [hm]
    · cases xs with
      | nil => rfl
      | cons b xs =>
        have hb' := ht b (by simp)
        have hn : ¬ 1 < b := by omega
        simp [rightMinima.eq_2 1, List.all_cons, hn, ih ht]

private theorem rightMinima_length_split (m : Nat) (xs : List Nat) :
    strictRmin xs = ((rightMinima xs).filter (fun b => b ≤ m)).length +
      ((rightMinima xs).filter (fun b => m < b)).length := by
  have h : (fun b : Nat => !decide (b ≤ m)) = (fun b : Nat => decide (m < b)) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp
  simpa only [strictRmin, h] using
    (List.length_eq_length_filter_add (l := rightMinima xs) (fun b => decide (b ≤ m)))

private theorem strictRmin_cons (ys : List Nat) (hv : Valid (collapse ys)) :
    strictRmin (0 :: ys) = strictRmin (collapse ys) +
      (if ys = [] ∨ (low ys).getLast? = some 1 then 1 else 0) := by
  cases ys with
  | nil => rfl
  | cons a ys =>
    have hl : low (a :: ys) ≠ [] := by
      have ha := hv.1.1
      have ha' : a.pred = 0 := by omega
      have hle : a ≤ 1 := by simp only [Nat.pred_eq_sub_one] at ha'; omega
      simp [hle]
    have hz : 0 ∈ collapse (a :: ys) := by
      have ha := hv.1.1
      have ha' : a.pred = 0 := by omega
      exact List.mem_cons.mpr (Or.inl ha'.symm)
    rw [rightMinima_length_split 1, rightMinima_length_split 0 (collapse (a :: ys))]
    have hhigh := congrArg List.length (rightMinima_collapse_pos (0 :: a :: ys))
    simp only [collapse, List.length_map] at hhigh
    change ((rightMinima (0 :: a :: ys)).filter (fun b => 1 < b)).length =
      ((rightMinima (0 :: collapse (a :: ys))).filter (fun b => 0 < b)).length at hhigh
    have hfalse : ¬ (collapse (a :: ys)).all (fun b => 0 < b) = true := by
      intro h
      exact Nat.lt_irrefl 0 (of_decide_eq_true ((List.all_eq_true.mp h) 0 hz))
    have hright' : rightMinima (0 :: collapse (a :: ys)) = rightMinima (collapse (a :: ys)) := by
      rw [rightMinima, ite_eq_right hfalse]
    rw [hhigh, hright', rightMinima_filter_le, rightMinima_filter_le]
    change (rightMinima (low (0 :: a :: ys))).length +
        ((rightMinima (collapse (a :: ys))).filter (fun b => 0 < b)).length =
      (rightMinima ((collapse (a :: ys)).filter (fun b => b ≤ 0))).length +
        ((rightMinima (collapse (a :: ys))).filter (fun b => 0 < b)).length + _
    have hleft := rightMinima_binary (xs := low (0 :: a :: ys)) (fun _ hb => low_mem hb)
    have hright := rightMinima_binary
      (xs := (collapse (a :: ys)).filter (fun b => b ≤ 0)) (by
        intro b hb
        have he := of_decide_eq_true (List.mem_filter.mp hb).2
        omega)
    have hz' : 0 ∈ (collapse (a :: ys)).filter (fun b => b ≤ 0) := List.mem_filter.mpr ⟨hz, by decide⟩
    have hlast : ((collapse (a :: ys)).filter (fun b => b ≤ 0)).getLast? ≠ some 1 := by
      intro hlast
      have hm := List.mem_of_getLast? hlast
      simp at hm
    rw [hleft, hright]
    rw [low_cons, ite_eq_left (by decide : 0 ≤ 1), List.getLast?_cons_of_ne_nil hl]
    have hzleft : 0 ∈ 0 :: low (a :: ys) := List.mem_cons_self
    by_cases he : (low (a :: ys)).getLast? = some 1 <;>
      simp only [hzleft, hz', hlast, he, ite_true, ite_false, List.cons_ne_nil,
        false_or, List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem promotionMask_last_one {k : Nat} {a : Op} (hf : Fits (k : Int) a) :
    (promotionMask k a).getLast? = some 1 ↔ 2 ≤ a.degree ∨ a = B := by
  obtain ⟨s, d⟩ := a
  have hs : 1 ≤ s := hf.1
  rcases d with _ | _ | d
  · simp [promotionMask, List.getLast?_replicate, B]
  · by_cases hh : s = 1
    · subst s
      simp [promotionMask, List.getLast?_append, B]
    · have ht : s - 1 ≠ 0 := by omega
      simp [promotionMask, List.getLast?_append, List.getLast?_replicate, List.getLast?_cons, ht, B, hh]
  · simp [promotionMask, List.getLast?_append, List.getLast?_replicate, List.getLast?_cons]

private theorem low_last_one_iff {ys : List Nat} (hm : ¬ List.Sublist [1, 1, 0] (low ys)) :
    (low ys).getLast? = some 1 ↔
      2 ≤ (promotionOp (low ys)).degree ∨ promotionOp (low ys) = B := by
  have hb : ∀ a ∈ low ys, a ≤ 1 := fun _ h => low_mem h
  have hf := promotionOp_fits (low ys) hb hm
  rw [← promotionMask_last_one hf, mask_promotionOp hb hm]

private theorem D_cons (k k' : Nat) (a : Op) (as : List Op) :
    D 0 ⟨k, a :: as⟩ = D 0 ⟨k', as⟩ + (if 2 ≤ a.degree ∨ a = B then 1 else 0) := by
  by_cases hd : 2 ≤ a.degree <;> by_cases hb : a = B
  · subst a
    simp [B] at hd
  · simp [D, branches, unary, hd, hb]; omega
  · subst a
    simp [D, branches, unary, B]; omega
  · simp [D, branches, unary, hd, hb]

private theorem strictRmin_encode (xs : List Nat) (hx : Valid xs) :
    strictRmin xs = if xs.isEmpty then 0 else D 0 ⟨xs.count 0, encodeOps xs⟩ := by
  cases hxs : xs with
  | nil => rfl
  | cons a ys =>
    rw [hxs] at hx
    obtain ⟨rfl, hv, hm⟩ := valid_cons_iff.mp hx
    cases hys : ys with
    | nil => simp [strictRmin, rightMinima, encodeOps, D, branches, unary, low, collapse, promotionOp, B]
    | cons b zs =>
      have hne : (collapse ys).isEmpty = false := by simp [hys, collapse]
      have hr := strictRmin_encode (collapse ys) hv
      simp only [hne, Bool.false_eq_true, ite_false] at hr
      rw [← hys, strictRmin_cons _ hv, hr]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      have hn : ys ≠ [] := by simp [hys]
      simp only [hn, false_or, low_last_one_iff hm]
      rw [encodeOps, D_cons]
termination_by xs.length
decreasing_by simp [hxs, collapse]

/-- The tree statistic counts the singleton base step, all nonroot branching
vertices, and unary vertices inserted in the leftmost active slot. -/
def TreeRightMin {n : Nat} (t : Trees n) : Nat :=
  if n = 0 then 0 else D 0 (treeToStream t).1

private theorem treeEquiv_strictRmin {n : Nat} (x : Sequences n) :
    TreeRightMin (treeEquiv n x) = strictRmin x.1 := by
  unfold TreeRightMin
  rw [strictRmin_encode x.1 x.2.1]
  have h : x.1.isEmpty = true ↔ n = 0 := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, x.2.2]
  have hs : treeToStream (treeEquiv n x) = toStream x :=
    (streamTreeEquiv n).symm_apply_apply (toStream x)
  simp only [h, hs, toStream]

/-- At threshold zero, the existing Callan statistic counts strict right minima
under the sequence correspondence. The empty tree has count zero. -/
private theorem treeRightMin_eq_C_zero {n : Nat} (t : Trees n) :
    TreeRightMin t = C 0 (treeToStream t).1 := by
  let x := treeToStream t
  change (if n = 0 then 0 else D 0 x.1) = C 0 x.1
  by_cases hn : n = 0
  · have he : x.1.ops = [] := List.length_eq_zero_iff.mp (x.2.2.trans hn)
    have hroot : x.1.root = 0 := by
      have hw := x.2.1.2
      rw [he, width] at hw
      omega
    simp [hn, C, hroot, he, branches, unary]
  · have he : x.1.ops ≠ [] := by
      intro he
      exact hn (x.2.2.symm.trans (by simp [he]))
    have hroot := legal_root_pos x.2.1 he
    simp [hn, C, D]
    omega

theorem treeEquiv_strictRmin_C_zero {n : Nat} (x : Sequences n) :
    C 0 (treeToStream (treeEquiv n x)).1 = strictRmin x.1 :=
  (treeRightMin_eq_C_zero (treeEquiv n x)).symm.trans (treeEquiv_strictRmin x)

end D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110
