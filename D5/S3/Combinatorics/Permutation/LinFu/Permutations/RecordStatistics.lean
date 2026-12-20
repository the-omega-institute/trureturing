/- GID: D5/S3/Combinatorics/Permutation/LinFu/Permutations/RecordStatistics
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Permutations/RecordStatistics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The minimum split gives exact recurrences for records and adjacent ascents. -/

import D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance

/-! The minimum split gives exact recurrences for records and adjacent ascents. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu

/-- The entries satisfying the specified strict comparison with every entry to their right. -/
def rightRecords (cmp : ℕ → ℕ → Bool) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if xs.all (cmp x) then x :: rightRecords cmp xs else rightRecords cmp xs

private theorem rightRecords_append (cmp : ℕ → ℕ → Bool) (L R : List ℕ) :
    rightRecords cmp (L ++ R) =
      (rightRecords cmp L).filter (fun x => R.all (cmp x)) ++ rightRecords cmp R := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases ha : xs.all (cmp x) <;> cases hb : R.all (cmp x) <;>
      simp [rightRecords, List.all_append, ha, hb, ih]

theorem rightRecords_subset (cmp : ℕ → ℕ → Bool) (w : List ℕ) : rightRecords cmp w ⊆ w := by
  induction w with
  | nil => simp [rightRecords]
  | cons x xs ih =>
    intro y hy
    by_cases hh : xs.all (cmp x)
    · simp only [rightRecords, hh, ite_true, List.mem_cons] at hy ⊢
      exact hy.imp_right (fun h => ih h)
    · simp only [rightRecords, hh] at hy
      exact List.mem_cons_of_mem _ (ih hy)

theorem rightRecords_map (cmp : ℕ → ℕ → Bool) {f : ℕ → ℕ} {w : List ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, cmp (f x) (f y) = cmp x y) :
    rightRecords cmp (w.map f) = (rightRecords cmp w).map f := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hAll : (xs.map f).all (cmp (f x)) = xs.all (cmp x) := by
      rw [List.all_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Function.comp_apply]
      constructor
      · intro h y hy
        simpa only [hf x List.mem_cons_self y (List.mem_cons_of_mem _ hy)] using h y hy
      · intro h y hy
        rw [hf x List.mem_cons_self y (List.mem_cons_of_mem _ hy)]
        exact h y hy
    have ht := ih (fun u hu v hv => hf u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    by_cases h : xs.all (cmp x) <;> simp [rightRecords, hAll, h, ht]

def rmin (w : List ℕ) : ℕ := (rightRecords (fun x y => decide (x < y)) w).length

def lmin (w : List ℕ) : ℕ := rmin w.reverse

/-- Strict right-to-left maxima whose label exceeds the given threshold. -/
def rmaxAbove (t : ℕ) (w : List ℕ) : ℕ :=
  (rightRecords (fun x y => decide (y < x)) w).countP (fun x => decide (t < x))

def rmax (w : List ℕ) : ℕ := rmaxAbove 0 w

def asc : List ℕ → ℕ
  | x :: y :: zs => asc (y :: zs) + (if x < y then 1 else 0)
  | _ => 0

theorem plain_rmin_splice {L R : List ℕ} (hL : ∀ x ∈ L, 1 < x) (hR : ∀ x ∈ R, 1 < x) :
    rmin (Splice L R) = rmin R + 1 := by
  unfold rmin Splice
  rw [rightRecords_append]
  have hEmpty : (rightRecords (fun x y => decide (x < y)) L).filter
      (fun x => (1 :: R).all (fun y => decide (x < y))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hxall
    have hx1 := (List.all_eq_true.mp hxall) 1 (List.mem_cons_self)
    have := hL x (rightRecords_subset _ _ hx)
    simp at hx1
    omega
  have hOne : R.all (fun y => decide (1 < y)) := by simpa using hR
  rw [hEmpty]
  simp only [List.nil_append, rightRecords, hOne, ite_true, List.length_cons]

theorem plain_lmin_splice {L R : List ℕ} (hL : ∀ x ∈ L, 1 < x) (hR : ∀ x ∈ R, 1 < x) :
    lmin (Splice L R) = lmin L + 1 := by
  have h : (Splice L R).reverse = Splice R.reverse L.reverse := by simp [Splice, List.append_assoc]
  simpa only [lmin, h] using plain_rmin_splice (L := R.reverse) (R := L.reverse)
    (fun x hx => hR x (List.mem_reverse.mp hx)) (fun x hx => hL x (List.mem_reverse.mp hx))

theorem plain_asc_splice {L R : List ℕ} (hL : ∀ x ∈ L, 1 < x) (hR : ∀ x ∈ R, 1 < x) :
    asc (Splice L R) = asc L + asc R + (if R = [] then 0 else 1) := by
  induction L with
  | nil =>
    cases R with
    | nil => rfl
    | cons y ys =>
      have hy := hR y (List.mem_cons_self)
      simp [Splice, asc, hy]
  | cons x xs ih =>
    have ih' := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    cases xs with
    | nil =>
      have hx : ¬ x < 1 := by have := hL x List.mem_cons_self; omega
      change asc (1 :: R) + (if x < 1 then 1 else 0) = _
      simpa [asc, hx, Splice] using ih'
    | cons y ys =>
      change asc (Splice (y :: ys) R) + (if x < y then 1 else 0) =
        asc (y :: ys) + (if x < y then 1 else 0) + asc R + (if R = [] then 0 else 1)
      rw [ih']
      omega

def maxLabel (w : List ℕ) : ℕ := w.foldr max 0

theorem le_maxLabel (w : List ℕ) {x : ℕ} (hx : x ∈ w) : x ≤ maxLabel w := by
  induction w with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    change x ≤ max y (maxLabel ys)
    rcases hx with h | h
    · exact h ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxLabel_mem {w : List ℕ} (hw : w ≠ []) : maxLabel w ∈ w := by
  induction w with
  | nil => exact False.elim (hw rfl)
  | cons x xs ih =>
    change max x (maxLabel xs) ∈ x :: xs
    cases xs with
    | nil => simp [maxLabel]
    | cons y ys =>
      rcases le_total x (maxLabel (y :: ys)) with h | h
      · rw [max_eq_right h]
        exact List.mem_cons_of_mem _ (ih (by simp))
      · rw [max_eq_left h]
        exact List.mem_cons_self

private theorem maxLabel_lt_iff {x : ℕ} {w : List ℕ} (hw : w ≠ []) :
    maxLabel w < x ↔ ∀ y ∈ w, y < x :=
  ⟨fun h _ hy => (le_maxLabel w hy).trans_lt h, fun h => h _ (maxLabel_mem hw)⟩

theorem shuffleBound_iff_maxLabel {L R : List ℕ} (hR : R ≠ []) :
    ShuffleBound L R ↔ AscentsAbove (maxLabel R) L := by
  constructor
  · intro h
    exact h _ (maxLabel_mem hR)
  · intro h x hx i hi ha
    exact (le_maxLabel _ hx).trans_lt (h i hi ha)

theorem plain_rmaxAbove_splice {L R : List ℕ} (t : ℕ)
    (hL : ∀ x ∈ L, 1 < x) (hR : ∀ x ∈ R, 1 < x) :
    rmaxAbove t (Splice L R) =
      rmaxAbove (max t (maxLabel R)) L + rmaxAbove t R + (if R = [] ∧ t = 0 then 1 else 0) := by
  let cmp := fun x y : ℕ => decide (y < x)
  have keep (x : ℕ) (hx : 1 < x) : (1 :: R).all (cmp x) = decide (maxLabel R < x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, cmp, decide_eq_true_eq, List.mem_cons, or_imp, forall_and]
    constructor
    · intro h
      by_cases hRnil : R = []
      · subst R
        exact Nat.zero_lt_of_lt hx
      · exact (maxLabel_lt_iff hRnil).mpr h.2
    · intro h
      refine ⟨?_, fun _ hy => (le_maxLabel _ hy).trans_lt h⟩
      rintro _ rfl
      exact hx
  have hFilter : ((rightRecords cmp L).filter (fun x => (1 :: R).all (cmp x))).filter
      (fun x => decide (t < x)) =
      (rightRecords cmp L).filter (fun x => decide (max t (maxLabel R) < x)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    rw [keep x (hL x (rightRecords_subset _ _ hx))]
    apply Bool.eq_iff_iff.mpr
    simp [max_lt_iff]
  have hRnil : R.all (cmp 1) = true ↔ R = [] := by
    cases R with
    | nil => simp
    | cons x xs =>
      have hx : ¬ x < 1 := by have := hR x List.mem_cons_self; omega
      simp only [List.cons_ne_nil, iff_false]
      intro hh
      exact hx (of_decide_eq_true (List.all_eq_true.mp hh x List.mem_cons_self))
  simp only [rmaxAbove, List.countP_eq_length_filter]
  change ((rightRecords cmp (L ++ 1 :: R)).filter (fun x => decide (t < x))).length =
    ((rightRecords cmp L).filter (fun x => decide (max t (maxLabel R) < x))).length +
      ((rightRecords cmp R).filter (fun x => decide (t < x))).length +
      (if R = [] ∧ t = 0 then 1 else 0)
  rw [rightRecords_append, List.filter_append, List.length_append, hFilter]
  by_cases hnil : R = []
  · subst R
    by_cases ht : t = 0
    · simp [rightRecords, ht]
    · have ht' : ¬ t < 1 := by omega
      simp [rightRecords, ht, ht']
  · have hb : ¬ R.all (cmp 1) := fun h => hnil (hRnil.mp h)
    simp [rightRecords, hb, hnil]

end D5.S3.Combinatorics.Permutation.LinFu
