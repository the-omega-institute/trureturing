/- GID: D5/S3/Combinatorics/BigDescents/IncBlocksBigDescents
   generality: G
   mirror-B: none(waiver:covered-by-big-descent-distribution-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Big descents of skew sums of increasing blocks. -/

import D5.S3.Combinatorics.Nonnesting.NonnestingBasicRoyalIncBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.BigDescents

open D5.S3.Combinatorics.Nonnesting.NonnestingBasicRoyalIncBlocks

theorem consecutivePairs_append_cons {α : Type*}
    (xs : List α) (hx : xs ≠ []) (y : α) (ys : List α) :
    (xs ++ y :: ys).consecutivePairs =
      xs.consecutivePairs ++ [(xs.getLast hx, y)] ++ (y :: ys).consecutivePairs := by
  induction xs with
  | nil => exact (hx rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.consecutivePairs]
    | cons z zs =>
      simpa [List.consecutivePairs] using
        congrArg (fun pairs => (x, z) :: pairs) (ih (by simp))

/-- The number of adjacent descending gaps of size at least two. -/
def bigDescents (w : List ℕ) : ℕ :=
  w.consecutivePairs.countP (fun p => decide (p.2 + 1 < p.1))

private theorem count_big_descents_range (start length : ℕ) :
    (List.range' start length).consecutivePairs.countP
      (fun p => decide (p.2 + 1 < p.1)) = 0 := by
  induction length generalizing start with
  | zero => simp [List.consecutivePairs]
  | succ length ih =>
    cases length with
    | zero => simp [List.consecutivePairs, List.range'_succ]
    | succ length =>
      have hstep : ¬ (start + 1 + 1 < start) := by omega
      simpa only [List.range'_succ, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
        List.countP_cons, decide_eq_false hstep, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
        ih (start + 1)

/-- For positive compositions of `n`, big descents in the produced permutation
are counted by adjacent parts whose sum is at least three. -/
theorem incBlocks_big_descents (n : ℕ) (ks : List ℕ)
    (hpos : ∀ k ∈ ks, 0 < k) (hsum : ks.sum = n) :
    (incBlocks n ks).consecutivePairs.countP (fun p => decide (p.2 + 1 < p.1)) =
      ks.consecutivePairs.countP (fun p => decide (3 ≤ p.1 + p.2)) := by
  induction ks generalizing n with
  | nil => simp [incBlocks, List.consecutivePairs]
  | cons k ks ih =>
    have hk : 0 < k := hpos k (by simp)
    have htail : ∀ l ∈ ks, 0 < l := fun l hl => hpos l (List.mem_cons_of_mem k hl)
    have hsum_tail : ks.sum = n - k := by
      simp only [List.sum_cons] at hsum
      omega
    cases ks with
    | nil => simpa [incBlocks, List.consecutivePairs] using
               count_big_descents_range (n - k + 1) k
    | cons l ls =>
      have hl : 0 < l := htail l (by simp)
      have hright : incBlocks (n - k) (l :: ls) =
          (n - k - l + 1) ::
            (List.range' (n - k - l + 1 + 1) (l - 1) ++ incBlocks (n - k - l) ls) := by
        cases l with
        | zero => omega
        | succ l => simp [incBlocks, List.range'_succ]
      have hleft : List.range' (n - k + 1) k ≠ [] := by
        simpa using Nat.ne_of_gt hk
      have hgap :
          (List.range' (n - k + 1) k).getLast hleft - (n - k - l + 1) = k + l - 1 := by
        simp only [List.getLast_range']
        simp only [List.sum_cons] at hsum
        omega
      have hboundary : n - k - l + 1 + 1 < (List.range' (n - k + 1) k).getLast hleft ↔
          3 ≤ k + l := by
        omega
      change ((List.range' (n - k + 1) k ++ incBlocks (n - k) (l :: ls)).consecutivePairs).countP
        (fun p => decide (p.2 + 1 < p.1)) = _
      rw [hright, consecutivePairs_append_cons _ hleft, List.countP_append, List.countP_append,
        count_big_descents_range, zero_add, ← hright, ih (n - k) htail hsum_tail]
      simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.countP_cons,
        List.countP_nil, hboundary]
      omega

end D5.S3.Combinatorics.BigDescents
