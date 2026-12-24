/- GID: D5/S3/Combinatorics/Permutation/LinFu/Permutations/SplitStatistics
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Permutations/SplitStatistics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Restoring the factor alphabets transports the permutation statistics in rank coordinates. -/

import D5.S3.Combinatorics.Permutation.LinFu.Permutations.AscentThresholds
import D5.S3.Combinatorics.Permutation.LinFu.Permutations.MinimumSplit

/-! Restoring the factor alphabets transports the permutation statistics in rank coordinates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu

private theorem rmin_map {f : ℕ → ℕ} {w : List ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y) :
    rmin (w.map f) = rmin w := by
  unfold rmin
  rw [rightRecords_map, List.length_map]
  intro x hx y hy
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using hf x hx y hy

private theorem lmin_map {f : ℕ → ℕ} {w : List ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y) :
    lmin (w.map f) = lmin w := by
  rw [lmin, lmin, ← List.map_reverse]
  exact rmin_map fun x hx y hy => hf x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)

private theorem asc_map {f : ℕ → ℕ} {w : List ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y) :
    asc (w.map f) = asc w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h := hf x List.mem_cons_self y (by simp)
      have ht := ih (fun u hu v hv => hf u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
      change asc ((y :: ys).map f) + (if f x < f y then 1 else 0) =
        asc (y :: ys) + (if x < y then 1 else 0)
      simp only [ht, h]

private theorem rmin_restore {s : Finset ℕ} (w : Standard s.card) :
    rmin (restore s w).val = rmin w.val :=
  rmin_map fun _ hx _ hy => label_lt ((standard_mem w).mp hx) ((standard_mem w).mp hy)

private theorem lmin_restore {s : Finset ℕ} (w : Standard s.card) :
    lmin (restore s w).val = lmin w.val :=
  lmin_map fun _ hx _ hy => label_lt ((standard_mem w).mp hx) ((standard_mem w).mp hy)

private theorem asc_restore {s : Finset ℕ} (w : Standard s.card) :
    asc (restore s w).val = asc w.val :=
  asc_map fun _ hx _ hy => label_lt ((standard_mem w).mp hx) ((standard_mem w).mp hy)

private theorem rmaxAbove_restore {s : Finset ℕ} (w : Standard s.card) (t : ℕ) :
    rmaxAbove t (restore s w).val = rmaxAbove (cutRank s t) w.val := by
  let cmp := fun x y : ℕ => decide (y < x)
  change (rightRecords cmp (w.val.map (label s))).countP (fun x => decide (t < x)) =
    (rightRecords cmp w.val).countP (fun x => decide (cutRank s t < x))
  have hc : ∀ x ∈ w.val, ∀ y ∈ w.val, cmp (label s x) (label s y) = cmp x y := by
    intro x hx y hy
    apply Bool.eq_iff_iff.mpr
    simpa only [cmp, decide_eq_true_eq] using label_lt ((standard_mem w).mp hy) ((standard_mem w).mp hx)
  rw [rightRecords_map cmp hc, List.countP_map]
  simp only [List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  have hr := (standard_mem w).mp (rightRecords_subset cmp _ hx)
  simpa only [Function.comp_apply, decide_eq_true_eq] using label_gt_iff hr t

theorem restore_eq_nil_iff {s : Finset ℕ} (w : Standard s.card) :
    (restore s w).val = [] ↔ w.val = [] := by
  change w.val.map (label s) = [] ↔ _
  exact List.map_eq_nil_iff

theorem joinMin_rmin {n : ℕ} (p : MinSplit n) :
    rmin (joinMin p).val.val = rmin p.right.val.val + 1 := by
  have h := restored_labels_gt_one p
  rw [joinMin_word, plain_rmin_splice h.1 h.2, rmin_restore]

theorem joinMin_lmin {n : ℕ} (p : MinSplit n) :
    lmin (joinMin p).val.val = lmin p.left.val.val + 1 := by
  have h := restored_labels_gt_one p
  rw [joinMin_word, plain_lmin_splice h.1 h.2, lmin_restore]

theorem joinMin_asc {n : ℕ} (p : MinSplit n) :
    asc (joinMin p).val.val =
      asc p.left.val.val + asc p.right.val.val + (if p.right.val.val = [] then 0 else 1) := by
  have h := restored_labels_gt_one p
  rw [joinMin_word, plain_asc_splice h.1 h.2, asc_restore, asc_restore]
  simp only [restore_eq_nil_iff]

theorem joinMin_rmaxAbove {n : ℕ} (p : MinSplit n) (t : ℕ) :
    rmaxAbove t (joinMin p).val.val =
      rmaxAbove (cutRank p.leftLabels (max t (maxLabel (restore p.rightLabels p.right.val).val))) p.left.val.val +
        rmaxAbove (cutRank p.rightLabels t) p.right.val.val +
        (if p.right.val.val = [] ∧ t = 0 then 1 else 0) := by
  have h := restored_labels_gt_one p
  rw [joinMin_word, plain_rmaxAbove_splice t h.1 h.2, rmaxAbove_restore, rmaxAbove_restore]
  simp only [restore_eq_nil_iff]

theorem joinMin_first {n : ℕ} (p : MinSplit n) :
    read (joinMin p).val.val 0 =
      if p.left.val.val = [] then 1 else label p.leftLabels (read p.left.val.val 0) := by
  rw [joinMin_word]
  by_cases h : p.left.val.val = []
  · have hL := (restore_eq_nil_iff _).mpr h
    simp [h, hL, Splice, read]
  · have hL : (restore p.leftLabels p.left.val).val ≠ [] := by
      exact fun hnil => h ((restore_eq_nil_iff _).mp hnil)
    rw [ite_eq_right h, read_splice_left (List.length_pos_iff.mpr hL), read_restore_first _ h]

end D5.S3.Combinatorics.Permutation.LinFu
