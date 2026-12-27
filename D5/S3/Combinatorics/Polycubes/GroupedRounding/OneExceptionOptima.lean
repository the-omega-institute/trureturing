/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionOptima
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionOptima
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three row-pair minima determine the real and grid optima with one exceptional pattern. -/

import D5.S3.Combinatorics.Polycubes.IntervalHeightDual
import D5.S3.Combinatorics.Polycubes.IntervalGroupedScore

set_option autoImplicit false

open Finset
open D5.S3.Combinatorics.Polycubes.IntervalHeightDual
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima

section

variable {G : Type} [Fintype G] {m : ℕ}

def realPairCost (B : Matrix (Fin (m + 1)) G ℤ) (d : Fin (m + 1) → ℝ)
    (c : G → ℝ) (i j : Fin (m + 1)) : ℝ :=
  d i + d j + ∑ g, if B i g = 0 ∧ B j g = 0 then c g else 0

private theorem real_exceptional_slice_pair_iff
    (B : Matrix (Fin (m + 1)) G ℤ)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (d : Fin (m + 1) → ℝ) (c : G → ℝ) (pos : ∀ g, 0 ≤ c g)
    (u : Fin (m + 1) → ℝ) (z S : ℝ) :
    (∃ (t : ℝ) (x : G → ℝ), (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
      (∀ i, t + ∑ g, (B i g : ℝ) * x g ≤ d i - u i * z) ∧
      S ≤ 2 * t + (∑ g, x g) + z) ↔
    (∀ i j, S ≤ realPairCost B d c i j + (1 - u i - u j) * z) := by
  constructor
  · rintro ⟨t, x, box, rows, score⟩ i j
    have cap (g : G) : x g - (B i g : ℝ) * x g - (B j g : ℝ) * x g ≤
        if B i g = 0 ∧ B j g = 0 then c g else 0 := by
      obtain ⟨lo, hi⟩ := box g
      rcases bit i g with h | h <;> rcases bit j g with k | k <;>
        simp [h, k] <;> linarith
    have h := sum_le_sum (fun g (_ : g ∈ univ) => cap g)
    simp only [sum_sub_distrib] at h
    unfold realPairCost
    nlinarith [rows i, rows j]
  · intro bound
    obtain ⟨t, x, i, j, box, rows, optimum, _⟩ :=
      height_pair_of_intervals B bit interval (fun i => d i - u i * z) c pos
    refine ⟨t, x, box, rows, ?_⟩
    have h := bound i j
    unfold realPairCost at h
    nlinarith

private theorem integer_exceptional_slice_pair_iff
    (B : Matrix (Fin (m + 1)) G ℤ)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (d : Fin (m + 1) → ℤ) (c : G → ℤ) (pos : ∀ g, 0 ≤ c g)
    (u : Fin (m + 1) → ℤ) (z S : ℤ) :
    (∃ (t : ℤ) (x : G → ℤ), (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
      (∀ i, t + ∑ g, B i g * x g ≤ d i - u i * z) ∧
      S ≤ 2 * t + (∑ g, x g) + z) ↔
    (∀ i j, (S : ℝ) ≤ realPairCost B (fun k => d k) (fun g => c g) i j +
      (1 - (u i : ℝ) - (u j : ℝ)) * (z : ℝ)) := by
  have real_iff := real_exceptional_slice_pair_iff B bit interval
    (fun k => (d k : ℝ)) (fun g => (c g : ℝ)) (fun g => by exact_mod_cast pos g)
    (fun k => (u k : ℝ)) (z : ℝ) (S : ℝ)
  constructor
  · rintro ⟨t, x, box, rows, score⟩
    apply real_iff.mp
    refine ⟨(t : ℝ), fun g => (x g : ℝ), ?_, ?_, ?_⟩
    · intro g
      change (0 : ℝ) ≤ (x g : ℝ) ∧ (x g : ℝ) ≤ (c g : ℝ)
      exact_mod_cast box g
    · intro i
      change (t : ℝ) + ∑ g, (B i g : ℝ) * (x g : ℝ) ≤
        (d i : ℝ) - (u i : ℝ) * (z : ℝ)
      exact_mod_cast rows i
    · change (S : ℝ) ≤ 2 * (t : ℝ) + (∑ g, (x g : ℝ)) + (z : ℝ)
      exact_mod_cast score
  · intro bound
    obtain ⟨t, x, box, rows, score⟩ := real_iff.mpr bound
    obtain ⟨a, b, bbox, brows, optimum⟩ :=
      D5.S3.Combinatorics.Polycubes.interval_height_optimization B c
        (fun i => d i - u i * z) bit interval pos
    refine ⟨a, b, bbox, brows, ?_⟩
    have h := optimum t x box (fun i => by push_cast; exact rows i)
    have hscore : (S : ℝ) ≤ ((2 * a + (∑ g, b g) + z : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hscore

end

section

variable {G : Type} [Fintype G] {m : ℕ}

private theorem integer_exceptional_score_pair_iff
    (B : Matrix (Fin (m + 1)) G ℤ)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (a : Fin (m + 1) → ℤ) (c : G → ℤ) (pos : ∀ g, 0 ≤ c g)
    (u : Fin (m + 1) → ℤ) (z q : ℤ) :
    (∃ x : G → ℤ, (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
      ∀ i, q ≤ a i + (∑ g, x g) + z - 2 * ((∑ g, B i g * x g) + u i * z)) ↔
    (∃ e ∈ ({0, 1} : Finset ℤ), ∀ i j, (q - e : ℤ) ≤
      realPairCost B (fun k => (((a k - e) / 2 : ℤ) : ℝ)) (fun g => c g) i j +
        (1 - (u i : ℝ) - (u j : ℝ)) * (z : ℝ)) := by
  have pair (e : ℤ) := integer_exceptional_slice_pair_iff B bit interval
    (fun i => (a i - e) / 2) c pos u z (q - e)
  constructor
  · rintro ⟨x, box, rows⟩
    let s := q - (∑ g, x g) - z
    let e := s % 2
    let t := s / 2
    refine ⟨e, ?_, (pair e).mp ⟨t, x, box, fun i => ?_, ?_⟩⟩
    · simp only [mem_insert, mem_singleton]
      dsimp [e]
      omega
    · have := rows i
      dsimp [t, e, s]
      omega
    · dsimp [t, e, s]
      omega
  · rintro ⟨e, _, pairs⟩
    obtain ⟨t, x, box, rows, score⟩ := (pair e).mpr pairs
    refine ⟨x, box, fun i => ?_⟩
    have h := rows i
    omega

private theorem real_exceptional_score_pair_iff
    (B : Matrix (Fin (m + 1)) G ℤ)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (a : Fin (m + 1) → ℝ) (c : G → ℝ) (pos : ∀ g, 0 ≤ c g)
    (u : Fin (m + 1) → ℝ) (z q : ℝ) :
    (∃ x : G → ℝ, (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
      ∀ i, q ≤ a i + (∑ g, x g) + z - 2 * ((∑ g, (B i g : ℝ) * x g) + u i * z)) ↔
    (∀ i j, q ≤ realPairCost B (fun k => a k / 2) c i j + (1 - u i - u j) * z) := by
  rw [← real_exceptional_slice_pair_iff B bit interval (fun k => a k / 2) c pos u z q]
  constructor
  · rintro ⟨x, box, rows⟩
    refine ⟨(q - (∑ g, x g) - z) / 2, x, box, fun i => ?_, by linarith⟩
    linarith [rows i]
  · rintro ⟨t, x, box, rows, threshold⟩
    refine ⟨x, box, fun i => ?_⟩
    linarith [rows i]

end

section

variable {G : Type} [Fintype G] {m : ℕ}

private theorem oriented_row_as_load {R : Type*} [CommRing R]
    (member : Fin (m + 1) → G → Bool) (off : Fin (m + 1) → ℤ) (cap : G → ℤ)
    (x : G → R) (i : Fin (m + 1)) :
    orientedRow member off cap x i =
      (orientedOffset member off cap i : R) + 2 * (∑ g, x g) -
        4 * (∑ g, (opposedCol member i g : R) * x g) := by
  have bit (g : G) : (opposedCol member i g : R) =
      if member i g ≠ member 0 g then (1 : R) else 0 := by
    by_cases h : member i g ≠ member 0 g <;> simp [opposedCol, h]
  simp only [orientedRow, bit]

end

private theorem grouped_threshold_iff_normalized {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (q : ℤ) :
    let member := groupMember rows
    let off := rowOffset M r (fun i => (rows i).val)
    let cap : ↥(groups M) → ℤ := groupCapacity r
    let O := orientedOffset member off cap
    let p := O 0 % 2
    let a := fun i => (O i - p) / 2
    achieves (groupedBest M r rows) (2 * q + p) ↔
      ∃ y : ↥(groups M) → ℤ, (∀ g, 0 ≤ y g ∧ y g ≤ cap g) ∧
        ∀ i, q ≤ a i + (∑ g, y g) - 2 * (∑ g, opposedCol member i g * y g) := by
  intro member off cap O p a
  have eq (i : Fin (m + 1)) : O i = 2 * a i + p := by
    have h : off i % 2 = off 0 % 2 := offsets_same_parity M r rows i
    dsimp [a, p, O, orientedOffset]
    omega
  rw [cover_oriented_threshold M r rows complete]
  constructor <;> rintro ⟨y, box, score⟩ <;> refine ⟨y, box, fun i => ?_⟩
  · have h := score i
    rw [oriented_row_as_load] at h
    simp only [Int.cast_id] at h
    change 2 * q + p ≤ O i + 2 * (∑ g, y g) -
      4 * (∑ g, opposedCol member i g * y g) at h
    rw [eq i] at h
    omega
  · have h := score i
    rw [oriented_row_as_load]
    simp only [Int.cast_id]
    change 2 * q + p ≤ O i + 2 * (∑ g, y g) -
      4 * (∑ g, opposedCol member i g * y g)
    rw [eq i]
    omega

private theorem real_threshold_iff_normalized {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (q : ℝ) :
    let member := groupMember rows
    let off := rowOffset M r (fun i => (rows i).val)
    let cap : ↥(groups M) → ℤ := groupCapacity r
    let O := orientedOffset member off cap
    let p := O 0 % 2
    let a := fun i => (O i - p) / 2
    2 * q + (p : ℝ) ∈ realScores M r rows ↔
      ∃ y : ↥(groups M) → ℝ, (∀ g, 0 ≤ y g ∧ y g ≤ (cap g : ℝ)) ∧
        ∀ i, q ≤ (a i : ℝ) + (∑ g, y g) - 2 * (∑ g, (opposedCol member i g : ℝ) * y g) := by
  intro member off cap O p a
  let c : ↥(groups M) → ℝ := fun g => cap g
  have eq (i : Fin (m + 1)) : O i = 2 * a i + p := by
    have h : off i % 2 = off 0 % 2 := offsets_same_parity M r rows i
    dsimp [a, p, O, orientedOffset]
    omega
  have rowEq (y : ↥(groups M) → ℝ) (i : Fin (m + 1)) :
      originalRows member off (reflect member c y) i =
        2 * ((a i : ℝ) + (∑ g, y g) - 2 * (∑ g, (opposedCol member i g : ℝ) * y g)) + p := by
    rw [orient_exact, oriented_row_as_load]
    change (O i : ℝ) + 2 * (∑ g, y g) -
      4 * (∑ g, (opposedCol member i g : ℝ) * y g) = _
    rw [eq i]
    push_cast
    ring
  constructor
  · rintro ⟨x, box, rowsScore⟩
    refine ⟨reflect member c x, reflect_bounds member c x box, fun i => ?_⟩
    have h := rowEq (reflect member c x) i
    rw [reflect_involutive] at h
    have hi : 2 * q + (p : ℝ) ≤ originalRows member off x i := rowsScore i
    linarith
  · rintro ⟨y, box, rowsScore⟩
    refine ⟨reflect member c y, reflect_bounds member c y box, fun i => ?_⟩
    change 2 * q + (p : ℝ) ≤ originalRows member off (reflect member c y) i
    rw [rowEq]
    linarith [rowsScore i]

private theorem split_score_coordinate {R : Type} [CommRing R] [Preorder R]
    {G : Type} [Fintype G] [DecidableEq G] {I : Type} (exception : G)
    (cap : G → R) (B : I → G → R) (a : I → R) (q : R) :
    (∃ y : G → R, (∀ g, 0 ≤ y g ∧ y g ≤ cap g) ∧
      ∀ i, q ≤ a i + (∑ g, y g) - 2 * (∑ g, B i g * y g)) ↔
      ∃ z : R, 0 ≤ z ∧ z ≤ cap exception ∧
        ∃ x : {g : G // g ≠ exception} → R,
          (∀ g, 0 ≤ x g ∧ x g ≤ cap g.val) ∧
          ∀ i, q ≤ a i + (∑ g, x g) + z -
            2 * ((∑ g, B i g.val * x g) + B i exception * z) := by
  classical
  let H := {g : G // g ≠ exception}
  have split (f : G → R) : (∑ g, f g) = (∑ g : H, f g.val) + f exception := by
    rw [← sum_erase_add _ _ (mem_univ exception)]
    congr 1
    exact (sum_subtype (univ.erase exception) (p := fun g => g ≠ exception)
      (fun g => by simp) f)
  constructor
  · rintro ⟨y, box, rows⟩
    refine ⟨y exception, (box exception).1, (box exception).2,
      fun g => y g.val, fun g => box g.val, fun i => ?_⟩
    have h := rows i
    rwa [split y, split (fun g => B i g * y g), ← add_assoc] at h
  · rintro ⟨z, lo, hi, x, box, rows⟩
    let y (g : G) : R := if h : g = exception then z else x ⟨g, h⟩
    have here : y exception = z := by simp [y]
    have elsewhere (g : H) : y g.val = x g := by simp [y, g.property]
    refine ⟨y, fun g => ?_, fun i => ?_⟩
    · by_cases h : g = exception
      · subst g
        rw [here]
        exact ⟨lo, hi⟩
      · simpa [y, h] using box ⟨g, h⟩
    · rw [split y, split (fun g => B i g * y g), here, ← add_assoc]
      simpa only [elsewhere] using rows i

private theorem grouped_integer_pair_threshold {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (exception : ↥(groups M))
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) (q : ℤ) :
    let member := groupMember rows
    let off := rowOffset M r (fun i => (rows i).val)
    let cap : ↥(groups M) → ℤ := groupCapacity r
    let O := orientedOffset member off cap
    let p := O 0 % 2
    let a := fun i => (O i - p) / 2
    let B : Matrix (Fin (m + 1)) {g : ↥(groups M) // g ≠ exception} ℤ :=
      fun i g => opposedCol member i g.val
    let u := fun i => opposedCol member i exception
    achieves (groupedBest M r rows) (2 * q + p) ↔
      ∃ z : ℤ, 0 ≤ z ∧ z ≤ cap exception ∧
        ∃ e ∈ ({0, 1} : Finset ℤ), ∀ i j, (q - e : ℤ) ≤
          realPairCost B (fun l => (((a l - e) / 2 : ℤ) : ℝ)) (fun g => cap g.val) i j +
            (1 - (u i : ℝ) - (u j : ℝ)) * (z : ℝ) := by
  intro member off cap O p a B u
  have normalized := grouped_threshold_iff_normalized (r := r) M rows complete q
  dsimp only at normalized
  rw [normalized]
  change (∃ y : ↥(groups M) → ℤ, (∀ g, 0 ≤ y g ∧ y g ≤ cap g) ∧
    ∀ i, q ≤ a i + (∑ g, y g) - 2 * (∑ g, opposedCol member i g * y g)) ↔ _
  rw [split_score_coordinate exception cap (opposedCol member) a q]
  have bit (i : Fin (m + 1)) (g : {g : ↥(groups M) // g ≠ exception}) :
      B i g = 0 ∨ B i g = 1 := by
    by_cases h : member i g.val ≠ member 0 g.val <;> simp [B, opposedCol, h]
  have interval (i j l : Fin (m + 1)) (g : {g : ↥(groups M) // g ≠ exception}) :
      i ≤ j → j ≤ l → B i g = 1 → B l g = 1 → B j g = 1 := by
    let column := fun i (_ : Unit) => member i g.val
    exact opposedCol_interval column (fun ⟨⟩ => regular g.val g.property) i j l ()
  have pairs (z : ℤ) := integer_exceptional_score_pair_iff B bit interval a (fun g => cap g.val)
    (fun g => Int.natCast_nonneg _) u z q
  exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => pairs z

private theorem grouped_real_pair_threshold {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (exception : ↥(groups M))
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) (q : ℝ) :
    let member := groupMember rows
    let off := rowOffset M r (fun i => (rows i).val)
    let cap : ↥(groups M) → ℤ := groupCapacity r
    let O := orientedOffset member off cap
    let p := O 0 % 2
    let a := fun i => (O i - p) / 2
    let B : Matrix (Fin (m + 1)) {g : ↥(groups M) // g ≠ exception} ℤ :=
      fun i g => opposedCol member i g.val
    let u := fun i => opposedCol member i exception
    2 * q + (p : ℝ) ∈ realScores M r rows ↔
      ∃ z : ℝ, 0 ≤ z ∧ z ≤ (cap exception : ℝ) ∧
        ∀ i j, q ≤ realPairCost B (fun l => (a l : ℝ) / 2) (fun g => cap g.val) i j +
          (1 - (u i : ℝ) - (u j : ℝ)) * z := by
  intro member off cap O p a B u
  have normalized := real_threshold_iff_normalized (r := r) M rows q
  dsimp only at normalized
  rw [normalized]
  change (∃ y : ↥(groups M) → ℝ, (∀ g, 0 ≤ y g ∧ y g ≤ (cap g : ℝ)) ∧
    ∀ i, q ≤ (a i : ℝ) + (∑ g, y g) - 2 * (∑ g, (opposedCol member i g : ℝ) * y g)) ↔ _
  rw [split_score_coordinate exception (fun g => (cap g : ℝ))
    (fun i g => (opposedCol member i g : ℝ)) (fun i => (a i : ℝ)) q]
  have bit (i : Fin (m + 1)) (g : {g : ↥(groups M) // g ≠ exception}) :
      B i g = 0 ∨ B i g = 1 := by
    by_cases h : member i g.val ≠ member 0 g.val <;> simp [B, opposedCol, h]
  have interval (i j l : Fin (m + 1)) (g : {g : ↥(groups M) // g ≠ exception}) :
      i ≤ j → j ≤ l → B i g = 1 → B l g = 1 → B j g = 1 := by
    let column := fun i (_ : Unit) => member i g.val
    exact opposedCol_interval column (fun ⟨⟩ => regular g.val g.property) i j l ()
  have pairs (z : ℝ) := real_exceptional_score_pair_iff B bit interval (fun i => (a i : ℝ))
    (fun g => cap g.val) (fun g => by dsimp [cap, groupCapacity]; positivity)
    (fun i => (u i : ℝ)) z q
  exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => pairs z

/-- The maximum over one bounded integer coordinate from the least of the three pair bounds. -/
private theorem integer_pair_envelope (L M R c : ℤ) (capacity : 0 ≤ c) :
    IsGreatest
      {q : ℤ | ∃ z : ℤ, 0 ≤ z ∧ z ≤ c ∧ q ≤ L + z ∧ q ≤ M ∧ q ≤ R - z}
      (min M (min (L + c) (min R ((L + R) / 2)))) := by
  let q := min M (min (L + c) (min R ((L + R) / 2)))
  have flat : q ≤ M := min_le_left _ _
  have boundL : q ≤ L + c := (min_le_right _ _).trans (min_le_left _ _)
  have boundR : q ≤ R :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have crossing : q ≤ (L + R) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨max 0 (q - L), le_max_left _ _, max_le capacity (by omega), ?_,
    flat, ?_⟩, ?_⟩
  · have := le_max_right 0 (q - L)
    omega
  · have hi : max 0 (q - L) ≤ R - q := max_le (by omega) (by omega)
    omega
  · rintro v ⟨z, lo, hi, rising, middle, falling⟩
    exact le_min middle (le_min (by omega) (le_min (by omega) (by omega)))

/-- The continuous maximum has the same clipping bounds and an unrounded crossing. -/
private theorem real_pair_envelope (L M R c : ℝ) (capacity : 0 ≤ c) :
    IsGreatest
      {q : ℝ | ∃ z : ℝ, 0 ≤ z ∧ z ≤ c ∧ q ≤ L + z ∧ q ≤ M ∧ q ≤ R - z}
      (min M (min (L + c) (min R ((L + R) / 2)))) := by
  let q := min M (min (L + c) (min R ((L + R) / 2)))
  have flat : q ≤ M := min_le_left _ _
  have boundL : q ≤ L + c := (min_le_right _ _).trans (min_le_left _ _)
  have boundR : q ≤ R :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have crossing : q ≤ (L + R) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨max 0 (q - L), le_max_left _ _, max_le capacity (by linarith), ?_,
    flat, ?_⟩, ?_⟩
  · have := le_max_right 0 (q - L)
    linarith
  · have hi : max 0 (q - L) ≤ R - q := max_le (by linarith) (by linarith)
    linarith
  · rintro v ⟨z, lo, hi, rising, middle, falling⟩
    exact le_min middle (le_min (by linarith) (le_min (by linarith) (by linarith)))

def pairCostsWithBits {I : Type} (cost : I → I → ℝ) (u : I → Bool)
    (a b : Bool) : Set ℝ :=
  {v | ∃ i j, u i = a ∧ u j = b ∧ v = cost i j}

/-- The three minima of symmetric pair costs give every affine constraint on the slice. -/
private theorem pair_classes_iff {I : Type} (cost : I → I → ℝ) (u : I → Bool)
    (symm : ∀ i j, cost i j = cost j i) (L M R z S : ℝ)
    (left : IsLeast (pairCostsWithBits cost u false false) L)
    (mid : IsLeast (pairCostsWithBits cost u false true) M)
    (right : IsLeast (pairCostsWithBits cost u true true) R) :
    (∀ i j, S ≤ cost i j + (1 - (if u i then 1 else 0) - (if u j then 1 else 0)) * z) ↔
      S ≤ L + z ∧ S ≤ M ∧ S ≤ R - z := by
  constructor
  · intro bound
    obtain ⟨i, j, hi, hj, hL⟩ := left.1
    obtain ⟨a, b, ha, hb, hM⟩ := mid.1
    obtain ⟨v, w, hv, hw, hR⟩ := right.1
    have h₁ := bound i j
    have h₂ := bound a b
    have h₃ := bound v w
    simp only [hi, hj, Bool.false_eq_true, ite_false, sub_zero, one_mul] at h₁
    simp only [ha, hb, Bool.false_eq_true, ite_false, ite_true, sub_zero, sub_self,
      zero_mul, add_zero] at h₂
    simp only [hv, hw, ite_true, sub_self, zero_sub, neg_mul, one_mul] at h₃
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hL, hM, hR⟩ i j
    cases hi : u i <;> cases hj : u j
    · have h := left.2 ⟨i, j, hi, hj, rfl⟩
      simp
      linarith
    · have h := mid.2 ⟨i, j, hi, hj, rfl⟩
      simp
      linarith
    · have h := mid.2 ⟨j, i, hj, hi, symm i j⟩
      simp
      linarith
    · have h := right.2 ⟨i, j, hi, hj, rfl⟩
      simp
      linarith

/-- An occurring bit on each side supplies a least cost for the corresponding pair class. -/
private theorem pair_class_minimum {I : Type} [Fintype I] (cost : I → I → ℝ) (u : I → Bool)
    (a b : Bool) (ha : ∃ i, u i = a) (hb : ∃ j, u j = b) :
    ∃ v, IsLeast (pairCostsWithBits cost u a b) v := by
  classical
  let pairs : Finset (I × I) := univ.filter (fun p => u p.1 = a ∧ u p.2 = b)
  let costs : Finset ℝ := pairs.image (fun p => cost p.1 p.2)
  have inClass (v : ℝ) : v ∈ costs ↔ v ∈ pairCostsWithBits cost u a b := by
    constructor
    · intro hv
      obtain ⟨⟨i, j⟩, hij, hv⟩ := mem_image.mp hv
      have h : u i = a ∧ u j = b := (mem_filter.mp hij).2
      exact ⟨i, j, h.1, h.2, hv.symm⟩
    · rintro ⟨i, j, hi, hj, rfl⟩
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hi, hj⟩, rfl⟩
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have nonempty : costs.Nonempty := ⟨cost i j, (inClass _).mpr ⟨i, j, hi, hj, rfl⟩⟩
  refine ⟨costs.min' nonempty, (inClass _).mp (costs.min'_mem _), fun v hv => ?_⟩
  exact costs.min'_le v ((inClass _).mpr hv)

private theorem real_exact_pair_optimum {I : Type} [Fintype I]
    (cost : I → I → ℝ) (u : I → Bool) (symm : ∀ i j, cost i j = cost j i)
    (has0 : ∃ i, u i = false) (has1 : ∃ i, u i = true) (c : ℝ) (cap : 0 ≤ c) :
    ∃ L M R : ℝ, IsLeast (pairCostsWithBits cost u false false) L ∧
      IsLeast (pairCostsWithBits cost u false true) M ∧ IsLeast (pairCostsWithBits cost u true true) R ∧
      IsGreatest {q : ℝ | ∃ z : ℝ, 0 ≤ z ∧ z ≤ c ∧
        ∀ i j, q ≤ cost i j + (1 - (if u i then 1 else 0) - (if u j then 1 else 0)) * z}
        (min M (min (L + c) (min R ((L + R) / 2)))) := by
  obtain ⟨L, left⟩ := pair_class_minimum cost u false false has0 has0
  obtain ⟨M, mid⟩ := pair_class_minimum cost u false true has0 has1
  obtain ⟨R, right⟩ := pair_class_minimum cost u true true has1 has1
  refine ⟨L, M, R, left, mid, right, ?_⟩
  have heq : {q : ℝ | ∃ z : ℝ, 0 ≤ z ∧ z ≤ c ∧
      (∀ i j, q ≤ cost i j + (1 - (if u i then 1 else 0) - (if u j then 1 else 0)) * z)} =
      {q : ℝ | ∃ z : ℝ, 0 ≤ z ∧ z ≤ c ∧ q ≤ L + z ∧ q ≤ M ∧ q ≤ R - z} := by
    ext q
    exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ =>
      pair_classes_iff cost u symm L M R z q left mid right
  rw [heq]
  exact real_pair_envelope L M R c cap

private theorem integer_exact_pair_optimum {I : Type} [Fintype I]
    (cost : I → I → ℤ) (u : I → Bool) (symm : ∀ i j, cost i j = cost j i)
    (has0 : ∃ i, u i = false) (has1 : ∃ i, u i = true) (c : ℤ) (cap : 0 ≤ c) :
    let costR : I → I → ℝ := fun i j => cost i j
    ∃ L M R : ℤ, IsLeast (pairCostsWithBits costR u false false) (L : ℝ) ∧
      IsLeast (pairCostsWithBits costR u false true) (M : ℝ) ∧ IsLeast (pairCostsWithBits costR u true true) (R : ℝ) ∧
      IsGreatest {q : ℤ | ∃ z : ℤ, 0 ≤ z ∧ z ≤ c ∧
        ∀ i j, (q : ℝ) ≤ (cost i j : ℝ) +
          (1 - (if u i then 1 else 0) - (if u j then 1 else 0)) * (z : ℝ)}
        (min M (min (L + c) (min R ((L + R) / 2)))) := by
  intro costR
  obtain ⟨l, left⟩ := pair_class_minimum costR u false false has0 has0
  obtain ⟨m, mid⟩ := pair_class_minimum costR u false true has0 has1
  obtain ⟨r, right⟩ := pair_class_minimum costR u true true has1 has1
  obtain ⟨i, j, _, _, rfl⟩ := left.1
  obtain ⟨a, b, _, _, rfl⟩ := mid.1
  obtain ⟨v, w, _, _, rfl⟩ := right.1
  let L := cost i j
  let M := cost a b
  let R := cost v w
  refine ⟨L, M, R, left, mid, right, ?_⟩
  have hs (q z : ℤ) :
      (∀ i j, (q : ℝ) ≤ (cost i j : ℝ) + (1 - (if u i then 1 else 0) -
        (if u j then 1 else 0)) * (z : ℝ)) ↔ q ≤ L + z ∧ q ≤ M ∧ q ≤ R - z := by
    have hsymm (i j : I) : costR i j = costR j i := congrArg (fun n : ℤ => (n : ℝ)) (symm i j)
    refine (pair_classes_iff costR u hsymm (L : ℝ) (M : ℝ) (R : ℝ) (z : ℝ) (q : ℝ)
      left mid right).trans ?_
    exact_mod_cast Iff.rfl
  have hset : {q : ℤ | ∃ z : ℤ, 0 ≤ z ∧ z ≤ c ∧
      ∀ i j, (q : ℝ) ≤ (cost i j : ℝ) +
        (1 - (if u i then 1 else 0) - (if u j then 1 else 0)) * (z : ℝ)} =
      {q : ℤ | ∃ z : ℤ, 0 ≤ z ∧ z ≤ c ∧ q ≤ L + z ∧ q ≤ M ∧ q ≤ R - z} := by
    ext q
    exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => hs q z
  rw [hset]
  exact integer_pair_envelope L M R c cap

theorem grouped_real_optimum_one_exception {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (exception : ↥(groups M))
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (changes : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    let member := groupMember rows
    let off := rowOffset M r (fun i => (rows i).val)
    let cap : ↥(groups M) → ℤ := groupCapacity r
    let O := orientedOffset member off cap
    let p := O 0 % 2
    let a := fun i => (O i - p) / 2
    let B : Matrix (Fin (m + 1)) {g : ↥(groups M) // g ≠ exception} ℤ :=
      fun i g => opposedCol member i g.val
    let u : Fin (m + 1) → Bool := fun i => decide (member i exception ≠ member 0 exception)
    let A := realPairCost B (fun l => (a l : ℝ) / 2) (fun g => cap g.val)
    ∃ L N R : ℝ, IsLeast (pairCostsWithBits A u false false) L ∧
      IsLeast (pairCostsWithBits A u false true) N ∧ IsLeast (pairCostsWithBits A u true true) R ∧
      IsGreatest (realScores M r rows)
        (2 * min N (min (L + (cap exception : ℝ)) (min R ((L + R) / 2))) + (p : ℝ)) := by
  intro member off cap O p a B u A
  have symm (i j : Fin (m + 1)) : A i j = A j i := by
    unfold A realPairCost
    rw [add_comm ((a i : ℝ) / 2) ((a j : ℝ) / 2)]
    simp only [and_comm]
  have colorEq (i : Fin (m + 1)) : (opposedCol member i exception : ℝ) =
      if u i then (1 : ℝ) else 0 := by
    by_cases h : member i exception ≠ member 0 exception <;> simp [u, opposedCol, h]
  have has0 : ∃ i, u i = false := ⟨0, by simp [u]⟩
  have has1 : ∃ i, u i = true := by
    obtain ⟨i, hi⟩ := changes
    exact ⟨i, by simp [u, member, hi]⟩
  have cpos : 0 ≤ (cap exception : ℝ) := by dsimp [cap, groupCapacity]; positivity
  obtain ⟨L, N, R, lmin, nmin, rmin, best⟩ :=
    real_exact_pair_optimum A u symm has0 has1 (cap exception : ℝ) cpos
  have criterion (q : ℝ) :
      2 * q + (p : ℝ) ∈ realScores M r rows ↔
        ∃ z : ℝ, 0 ≤ z ∧ z ≤ (cap exception : ℝ) ∧
          ∀ i j, q ≤ A i j +
            (1 - (if u i then 1 else 0) - (if u j then 1 else 0)) * z := by
    have h := grouped_real_pair_threshold (r := r) M rows exception regular q
    dsimp only at h
    change 2 * q + (p : ℝ) ∈ realScores M r rows ↔
      ∃ z : ℝ, 0 ≤ z ∧ z ≤ (cap exception : ℝ) ∧
        ∀ i j, q ≤ A i j +
          (1 - (opposedCol member i exception : ℝ) - (opposedCol member j exception : ℝ)) * z at h
    simpa only [colorEq] using h
  refine ⟨L, N, R, lmin, nmin, rmin, ⟨(criterion _).mpr best.1, ?_⟩⟩
  intro s hs
  let q := (s - (p : ℝ)) / 2
  have hq : 2 * q + (p : ℝ) = s := by dsimp [q]; ring
  have h := best.2 ((criterion q).mp (hq.symm ▸ hs))
  change q ≤ _ at h
  linarith

def integerPairCost {G : Type} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (d : Fin (m + 1) → ℤ) (c : G → ℤ)
    (i j : Fin (m + 1)) : ℤ :=
  d i + d j + ∑ g, if B i g = 0 ∧ B j g = 0 then c g else 0

private theorem integerPairCost_cast {G : Type} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (d : Fin (m + 1) → ℤ) (c : G → ℤ)
    (i j : Fin (m + 1)) :
    (integerPairCost B d c i j : ℝ) =
      realPairCost B (fun l => (d l : ℝ)) (fun g => (c g : ℝ)) i j := by
  unfold integerPairCost realPairCost
  push_cast
  rfl

theorem grouped_integer_optimum_one_exception {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (exception : ↥(groups M))
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (vary : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    let member := groupMember rows
    let off := rowOffset M r (fun i => (rows i).val)
    let cap : ↥(groups M) → ℤ := groupCapacity r
    let O := orientedOffset member off cap
    let p := O 0 % 2
    let a := fun i => (O i - p) / 2
    let B : Matrix (Fin (m + 1)) {g : ↥(groups M) // g ≠ exception} ℤ :=
      fun i g => opposedCol member i g.val
    let u : Fin (m + 1) → Bool := fun i => decide (member i exception ≠ member 0 exception)
    let A := fun e i j => integerPairCost B (fun l => (a l - e) / 2)
      (fun g => cap g.val) i j
    let opt := fun L N R : ℤ => min N (min (L + cap exception) (min R ((L + R) / 2)))
    ∃ L₀ N₀ R₀ L₁ N₁ R₁ : ℤ,
      IsLeast (pairCostsWithBits (fun i j => (A 0 i j : ℝ)) u false false) (L₀ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 0 i j : ℝ)) u false true) (N₀ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 0 i j : ℝ)) u true true) (R₀ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 1 i j : ℝ)) u false false) (L₁ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 1 i j : ℝ)) u false true) (N₁ : ℝ) ∧
      IsLeast (pairCostsWithBits (fun i j => (A 1 i j : ℝ)) u true true) (R₁ : ℝ) ∧
      groupedBest M r rows = some (2 * max (opt L₀ N₀ R₀) (opt L₁ N₁ R₁ + 1) + p) := by
  intro member off cap O p a B u A opt
  have symm (e : ℤ) (i j : Fin (m + 1)) : A e i j = A e j i := by
    unfold A integerPairCost
    rw [add_comm ((a i - e) / 2) ((a j - e) / 2)]
    simp only [and_comm]
  have colorEq (i : Fin (m + 1)) : (opposedCol member i exception : ℝ) =
      if u i then (1 : ℝ) else 0 := by
    by_cases h : member i exception ≠ member 0 exception <;> simp [u, opposedCol, h]
  have has0 : ∃ i, u i = false := ⟨0, by simp [u]⟩
  have has1 : ∃ i, u i = true := by
    obtain ⟨i, hi⟩ := vary
    exact ⟨i, by simp [u, member, hi]⟩
  have cpos : 0 ≤ cap exception := Int.natCast_nonneg _
  let values (e : ℤ) : Set ℤ := {q | ∃ z : ℤ, 0 ≤ z ∧ z ≤ cap exception ∧
    ∀ i j, (q : ℝ) ≤ (A e i j : ℝ) +
      (1 - (if u i then 1 else 0) - (if u j then 1 else 0)) * (z : ℝ)}
  have layer (e : ℤ) := integer_exact_pair_optimum (A e) u (symm e) has0 has1 (cap exception) cpos
  obtain ⟨L₀, N₀, R₀, l₀, n₀, r₀, v₀⟩ := layer 0
  obtain ⟨L₁, N₁, R₁, l₁, n₁, r₁, v₁⟩ := layer 1
  change IsGreatest (values 0) (opt L₀ N₀ R₀) at v₀
  change IsGreatest (values 1) (opt L₁ N₁ R₁) at v₁
  have criterion (q : ℤ) :
      achieves (groupedBest M r rows) (2 * q + p) ↔
      (∃ e ∈ ({0, 1} : Finset ℤ), q - e ∈ values e) := by
    have h := grouped_integer_pair_threshold (r := r) M rows complete exception regular q
    dsimp only at h
    have hcast (e : ℤ) (i j : Fin (m + 1)) :
        (A e i j : ℝ) = realPairCost B (fun l => (((a l - e) / 2 : ℤ) : ℝ))
          (fun g => cap g.val) i j := integerPairCost_cast B _ _ _ _
    rw [h]
    constructor
    · rintro ⟨z, lo, hi, e, he, row⟩
      exact ⟨e, he, z, lo, hi, fun i j => by simpa only [hcast, ← colorEq] using row i j⟩
    · rintro ⟨e, he, z, lo, hi, row⟩
      exact ⟨z, lo, hi, e, he, fun i j => by simpa only [hcast, ← colorEq] using row i j⟩
  let q₀ := opt L₀ N₀ R₀
  let q₁ := opt L₁ N₁ R₁ + 1
  have attain₀ : achieves (groupedBest M r rows) (2 * q₀ + p) :=
    (criterion _).mpr ⟨0, by simp, by simpa [q₀] using v₀.1⟩
  have attain₁ : achieves (groupedBest M r rows) (2 * q₁ + p) :=
    (criterion _).mpr ⟨1, by simp, by simpa [q₁] using v₁.1⟩
  obtain ⟨actual, eq, ge₀⟩ := attain₀
  obtain ⟨other, eq', ge₁⟩ := attain₁
  simp only [eq, Option.some.injEq] at eq'
  subst other
  have actualParity : actual % 2 = p := by
    obtain ⟨y, box, row_ge⟩ :=
      (cover_oriented_threshold M r rows complete actual).mp ⟨actual, eq, le_rfl⟩
    let v (i : Fin (m + 1)) : ℤ := orientedRow member off cap y i
    let w := rowMinimum v
    have wLower : actual ≤ w := (le_rowMinimum _ _).mpr row_ge
    obtain ⟨i, hi⟩ := row_minimum_attained v
    have wProof : achieves (groupedBest M r rows) w :=
      (cover_oriented_threshold M r rows complete w).mpr ⟨y, box, (le_rowMinimum _ _).mp le_rfl⟩
    obtain ⟨v', hv', up⟩ := wProof
    simp only [eq, Option.some.injEq] at hv'
    subst v'
    have eqw : actual = w := le_antisymm wLower up
    have pred : O i % 2 = p := by
      have h : off i % 2 = off 0 % 2 := offsets_same_parity M r rows i
      dsimp [O, p, orientedOffset]
      omega
    rw [eqw, show w = v i from hi]
    change orientedRow member off cap y i % 2 = p
    rw [oriented_row_as_load]
    simp only [Int.cast_id]
    change (O i + 2 * (∑ g, y g) - 4 * ∑ g, opposedCol member i g * y g) % 2 = p
    omega
  let q := (actual - p) / 2
  have qa : 2 * q + p = actual := by dsimp [q]; omega
  obtain ⟨e, he, hz⟩ := (criterion q).mp ⟨actual, eq, le_of_eq qa⟩
  have bound : q ≤ max q₀ q₁ := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · have h := v₀.2 hz
      exact (by omega : q ≤ q₀).trans (le_max_left _ _)
    · have h := v₁.2 hz
      exact (by omega : q ≤ q₁).trans (le_max_right _ _)
  have low : 2 * max q₀ q₁ + p ≤ actual := by
    rcases le_total q₀ q₁ with h | h
    · simpa only [max_eq_right h] using ge₁
    · simpa only [max_eq_left h] using ge₀
  have high : actual ≤ 2 * max q₀ q₁ + p := by omega
  exact ⟨L₀, N₀, R₀, L₁, N₁, R₁, l₀, n₀, r₀, l₁, n₁, r₁,
    eq.trans (congrArg some (le_antisymm high low))⟩

end D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
