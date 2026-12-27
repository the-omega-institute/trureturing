/- GID: D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusMultiples
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusMultiples
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A two-point gap at even radius persists exactly at odd multiples. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionHalfGrid

/-! Scaling a fixed cover that attains the two-exception rounding loss. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples
open D5.S3.Combinatorics.Polycubes
open Finset GroupedTwoExceptionHalfGrid
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open private oriented_residue row_minimum_attained cover_oriented_threshold
  from D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
open private score fixed_slice round_box
  from D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionHalfGrid

private theorem oriented_gap_forces_midpoints {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (cap : G → ℤ) (d : Fin (m + 1) → ℤ)
    (a b : G) (ab : a ≠ b)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, g ≠ a → g ≠ b →
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (x : G → ℝ) (box : ∀ g, 0 ≤ x g ∧ x g ≤ (cap g : ℝ))
    (s : ℝ) (hs : ∀ i, s ≤ score B d x i)
    (gap : ¬ ∃ z : G → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      ∀ i, s - 2 < score B d (fun g => (z g : ℝ)) i) :
    (∃ u : ℤ, 2 * x a = 2 * (u : ℝ) + 1) ∧
      (∃ v : ℤ, 2 * x b = 2 * (v : ℝ) + 1) := by
  classical
  let E : Finset G := {a, b}
  have intervals (i j k : Fin (m + 1)) (g : G) (hg : g ∉ E) :
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1 := by
    have h : g ≠ a ∧ g ≠ b := by simpa [E] using hg
    exact interval i j k g h.1 h.2
  let t (g : G) := round (x g)
  let u (g : G) := if g ∈ E then ((t g : ℤ) : ℝ) else x g
  let loss := 2 * (|x a - (t a : ℝ)| + |x b - (t b : ℝ)|)
  have closeness (i : Fin (m + 1)) : score B d x i - loss ≤ score B d u i := by
    have sum_diff (f : G → ℝ) :
        (∑ g, f g * x g) - (∑ g, f g * u g) =
          f a * (x a - (t a : ℝ)) + f b * (x b - (t b : ℝ)) := by
      rw [← sum_sub_distrib]
      simp_rw [← mul_sub]
      have restrict :
          (∑ g, f g * (x g - u g)) = ∑ g ∈ E, f g * (x g - u g) := by
        symm
        exact sum_subset (subset_univ E) (fun g _ hg => by simp [u, hg])
      rw [restrict]
      simp [E, ab, u]
    have h₁ := sum_diff (fun _ => 1)
    simp only [one_mul] at h₁
    have h₂ := sum_diff (fun g => (B i g : ℝ))
    rw [score, score]
    dsimp only [loss]
    have aerr := abs_le.mp (le_refl (|x a - (t a : ℝ)|))
    have berr := abs_le.mp (le_refl (|x b - (t b : ℝ)|))
    rcases bit i a with ha | ha <;> rcases bit i b with hb | hb <;>
      rw [ha, hb] at h₂ <;> norm_num at h₂ <;>
      linarith [aerr.1, aerr.2, berr.1, berr.2]
  have tloss : 2 ≤ loss := by
    by_contra! hlt
    apply gap
    have ub (g : G) : 0 ≤ u g ∧ u g ≤ (cap g : ℝ) := by
      by_cases h : g ∈ E
      · simpa only [u, ite_eq_left h] using
          (show 0 ≤ (t g : ℝ) ∧ (t g : ℝ) ≤ (cap g : ℝ) by
            exact_mod_cast round_box (x g) (cap g) (box g).1 (box g).2)
      · simpa [u, h] using box g
    obtain ⟨z, bounds, certified⟩ := fixed_slice B cap d E bit intervals u ub t
      (fun g h => ite_eq_left h) (s - loss) (fun i => by linarith [hs i, closeness i])
    exact ⟨z, bounds, fun i => by linarith [certified i]⟩
  have ha : |x a - (round (x a) : ℝ)| = 1 / 2 := by
    dsimp only [loss, t] at tloss
    linarith [abs_sub_round (x a), abs_sub_round (x b)]
  have hb : |x b - (round (x b) : ℝ)| = 1 / 2 := by
    dsimp only [loss, t] at tloss
    linarith [abs_sub_round (x a), abs_sub_round (x b)]
  have midpoint (v : ℝ) (hv : |v - (round v : ℝ)| = 1 / 2) :
      ∃ u : ℤ, 2 * v = 2 * (u : ℝ) + 1 := by
    by_cases nonneg : 0 ≤ v - (round v : ℝ)
    · rw [abs_of_nonneg nonneg] at hv
      exact ⟨round v, by linarith⟩
    · rw [abs_of_neg (lt_of_not_ge nonneg)] at hv
      exact ⟨round v - 1, by push_cast; linarith⟩
  exact ⟨midpoint (x a) ha, midpoint (x b) hb⟩

private theorem original_gap_forces_midpoints {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p)
    (s : ℝ) (gap : (p : ℝ) + 2 ≤ s)
    (x : ↥(groups M) → ℝ) (hx : ∀ g, 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ))
    (hxrows : ∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i) :
    (∃ u : ℤ, 2 * x a = 2 * (u : ℝ) + 1) ∧
      (∃ v : ℤ, 2 * x b = 2 * (v : ℝ) + 1) := by
  classical
  let member := groupMember rows
  let cap : ↥(groups M) → ℤ := groupCapacity r
  let off := rowOffset M r (fun j => (rows j).val)
  let o := orientedOffset member off cap
  let B := opposedCol member
  let d (i : Fin (m + 1)) := (o i - o 0) / 4
  have off_eq (i : Fin (m + 1)) : off i = 0 := by
    simp [off, rowOffset, low, even]
  have o_eq (i : Fin (m + 1)) : o i = 4 * d i + o 0 := by
    have h := oriented_residue member off cap i
    change (o i - o 0) % 4 = (off i - off 0) % 4 at h
    rw [off_eq, off_eq, sub_self] at h
    dsimp [d]
    omega
  have hbit (i : Fin (m + 1)) (g : ↥(groups M)) : B i g = 0 ∨ B i g = 1 := by
    by_cases h : member i g ≠ member 0 g <;> simp [B, opposedCol, h]
  have intervals (i j l : Fin (m + 1)) (g : ↥(groups M)) (ha : g ≠ a) (hb : g ≠ b) :
      i ≤ j → j ≤ l → B i g = 1 → B l g = 1 → B j g = 1 := by
    let col := fun a (_ : Unit) => member a g
    exact opposedCol_interval col (fun ⟨⟩ => bound g ha hb) i j l ()
  have score_eq (y : ↥(groups M) → ℝ) (i : Fin (m + 1)) :
      orientedRow member off cap y i = (o 0 : ℝ) + score B d y i := by
    unfold orientedRow score
    have bit_cast (g : ↥(groups M)) : (B i g : ℝ) =
        if member i g ≠ member 0 g then 1 else 0 := by
      by_cases h : member i g ≠ member 0 g <;> simp [B, opposedCol, h]
    simp_rw [bit_cast]
    change (o i : ℝ) + 2 * (∑ g, y g) -
      4 * (∑ g, (if member i g ≠ member 0 g then (1 : ℝ) else 0) * y g) = _
    rw [o_eq]
    push_cast
    ring
  let y := reflect member (fun g => (cap g : ℝ)) x
  have ybox := reflect_bounds member (fun g => (cap g : ℝ)) x hx
  have sy (i : Fin (m + 1)) : s - (o 0 : ℝ) ≤ score B d y i := by
    have eqn := orient_exact (R := ℝ) member off cap y i
    change originalRows member off (reflect member (fun g => (cap g : ℝ))
      (reflect member (fun g => (cap g : ℝ)) x)) i = _ at eqn
    rw [reflect_involutive, score_eq] at eqn
    have h : s ≤ originalRows member off x i := hxrows i
    linarith
  have no_improvement : ¬ ∃ z : ↥(groups M) → ℤ,
      (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      ∀ i, s - (o 0 : ℝ) - 2 < score B d (fun g => (z g : ℝ)) i := by
    rintro ⟨z, box, better⟩
    let v (i : Fin (m + 1)) : ℤ := orientedRow member off cap z i
    let q := rowMinimum v
    have lower := (le_rowMinimum v q).1 le_rfl
    obtain ⟨i, hi⟩ := row_minimum_attained v
    change q = v i at hi
    have cast : (v i : ℝ) = orientedRow member off cap (fun g => (z g : ℝ)) i := by
      simp only [v, orientedRow, Int.cast_id, Int.cast_sub, Int.cast_add,
        Int.cast_mul, Int.cast_sum, Int.cast_ofNat, apply_ite, Int.cast_one, Int.cast_zero]
    have pq : (p : ℝ) < (q : ℝ) := by
      rw [hi, cast, score_eq]
      linarith [better i]
    obtain ⟨q', hq', le⟩ := (cover_oriented_threshold M r rows onto q).2 ⟨z, box, lower⟩
    rw [grid] at hq'
    have hqp : q ≤ p := (Option.some.inj hq').symm ▸ le
    exact (not_lt_of_ge (by exact_mod_cast hqp)) pq
  obtain ⟨ha, hb⟩ :=
    oriented_gap_forces_midpoints B cap d a b ab hbit intervals y ybox (s - (o 0 : ℝ)) sy no_improvement
  have restore (g : ↥(groups M)) (h : ∃ n : ℤ, 2 * y g = 2 * (n : ℝ) + 1) :
      ∃ n : ℤ, 2 * x g = 2 * (n : ℝ) + 1 := by
    obtain ⟨n, hn⟩ := h
    by_cases inside : member 0 g
    · exact ⟨n, by simpa [y, reflect, inside] using hn⟩
    · refine ⟨cap g - n - 1, ?_⟩
      simp only [y, reflect, inside, Bool.false_eq_true, ite_false] at hn
      push_cast
      linarith
  exact ⟨restore a ha, restore b hb⟩

private theorem real_scale {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (h n : ℕ) (hn : 0 < n) (s : ℝ) :
    (n : ℝ) * s ∈ realScores M (2 * (n * h)) rows ↔ s ∈ realScores M (2 * h) rows := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have cap (g : ↥(groups M)) :
      (groupCapacity (2 * (n * h)) g : ℝ) = (n : ℝ) * (groupCapacity (2 * h) g : ℝ) := by
    simp [groupCapacity, Nat.mul_comm 2]
    ring
  have zeroOff (j : Fin (m+1)) (a : ℕ) :
      rowOffset M (2*a) (fun i => (rows i).val) j = 0 := by
    simp [rowOffset, low, show (2*a) % 2 = 0 from by omega]
  have score (x : ↥(groups M) → ℝ) (j : Fin (m+1)) :
      originalRows (groupMember rows) (rowOffset M (2*(n*h)) (fun i => (rows i).val))
          (fun g => (n : ℝ) * x g) j =
        (n : ℝ) * originalRows (groupMember rows)
          (rowOffset M (2*h) (fun i => (rows i).val)) x j := by
    simp only [originalRows, zeroOff, Int.cast_zero, zero_add]
    have hs : (∑ g, (coeff (groupMember rows j g) : ℝ) * ((n : ℝ) * x g)) =
        (n : ℝ) * ∑ g, (coeff (groupMember rows j g) : ℝ) * x g := by
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by ring
    rw [hs]
    ring
  constructor
  · rintro ⟨y, hy, hs⟩
    let x (g : ↥(groups M)) := y g / (n : ℝ)
    refine ⟨x, ?_, fun j => ?_⟩
    · intro g
      refine ⟨div_nonneg (hy g).1 np.le, (div_le_iff₀ np).2 ?_⟩
      rw [mul_comm, ← cap]
      exact (hy g).2
    · have row := score x j
      have restore : (fun g => (n : ℝ) * x g) = y := by
        funext g
        dsimp [x]
        field_simp [np.ne']
      rw [restore] at row
      exact (mul_le_mul_iff_of_pos_left np).1 ((hs j).trans_eq row)
  · rintro ⟨x, hx, hscore⟩
    refine ⟨fun g => (n : ℝ) * x g, ?_, fun j => ?_⟩
    · intro g
      refine ⟨mul_nonneg np.le (hx g).1, ?_⟩
      rw [cap]
      exact mul_le_mul_of_nonneg_left (hx g).2 np.le
    · rw [score]
      exact mul_le_mul_of_nonneg_left (hscore j) np.le


open D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionHalfGrid

private theorem grid_threshold {k m r : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (even : r % 2 = 0) (p : ℤ) :
    achieves (groupedBest M r rows) p ↔
      ∃ z : ↥(groups M) → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ groupCapacity r g) ∧
        ∀ i, p ≤ originalRows (groupMember rows) (fun _ => 0) z i := by
  let member := groupMember rows
  let cap : ↥(groups M) → ℤ := groupCapacity r
  let off := rowOffset M r (fun j => (rows j).val)
  have zeroOff : off = fun _ => 0 := by
    funext i
    simp [off, rowOffset, low, even]
  rw [cover_oriented_threshold M r rows onto p]
  change (∃ y : ↥(groups M) → ℤ, (∀ g, 0 ≤ y g ∧ y g ≤ cap g) ∧
    ∀ i, p ≤ orientedRow member off cap y i) ↔ _
  rw [zeroOff]
  constructor
  · rintro ⟨y, hy, hscore⟩
    exact ⟨reflect member cap y, reflect_bounds member cap y hy, fun i => by
      have eqn := orient_exact (R := ℤ) member (fun _ => 0) cap y i
      simp only [Int.cast_id] at eqn
      exact (hscore i).trans_eq eqn.symm⟩
  · rintro ⟨z, hz, hscore⟩
    refine ⟨reflect member cap z, reflect_bounds member cap z hz, fun i => ?_⟩
    have eqn := orient_exact (R := ℤ) member (fun _ => 0) cap (reflect member cap z) i
    simp only [Int.cast_id, reflect_involutive] at eqn
    exact (hscore i).trans_eq eqn

private theorem cast_rows {m : ℕ} {G : Type*} [Fintype G]
    (member : Fin (m + 1) → G → Bool) (z : G → ℤ) (i : Fin (m + 1)) :
    (originalRows (R := ℤ) member (fun _ => 0) z i : ℝ) =
      originalRows member (fun _ => 0) (fun g => (z g : ℝ)) i := by
  simp [originalRows]

private theorem zero_offset {k m h : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) :
    rowOffset M (2 * h) (fun j => (rows j).val) = fun _ => 0 := by
  funext j
  simp [rowOffset, low, show (2*h) % 2 = 0 from by omega]

private theorem cap_scale {k h n : ℕ} {M : Finset (Finset (Fin k))}
    (g : ↥(groups M)) :
    groupCapacity (2 * (n * h)) g = (n : ℤ) * groupCapacity (2 * h) g := by
  simp [groupCapacity, Nat.mul_comm 2]
  ring

private theorem row_even {m : ℕ} {G : Type*} [Fintype G]
    (member : Fin (m + 1) → G → Bool) (z : G → ℤ) (i : Fin (m + 1)) :
    originalRows member (fun _ => 0) z i % 2 = 0 := by
  simp [originalRows]

private theorem row_combine {m : ℕ} {G R : Type*} [Fintype G] [CommRing R]
    (member : Fin (m + 1) → G → Bool) (x y : G → R) (a b : R) (i : Fin (m + 1)) :
    originalRows member (fun _ => 0) (fun g => a * x g + b * y g) i =
      a * originalRows member (fun _ => 0) x i + b * originalRows member (fun _ => 0) y i := by
  have hs : (∑ g, (coeff (member i g) : R) * (a * x g + b * y g)) =
      a * (∑ g, (coeff (member i g) : R) * x g) +
        b * (∑ g, (coeff (member i g) : R) * y g) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by ring
  simp only [originalRows, Int.cast_zero, zero_add, hs]
  ring

private theorem row_scale {m : ℕ} {G R : Type*} [Fintype G] [CommRing R]
    (member : Fin (m + 1) → G → Bool) (x : G → R) (a : R) (i : Fin (m + 1)) :
    originalRows member (fun _ => 0) (fun g => a * x g) i =
      a * originalRows member (fun _ => 0) x i := by
  simpa only [zero_mul, add_zero] using row_combine member x x a 0 i

private theorem actual_even {k m r : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p) :
    p % 2 = 0 := by
  obtain ⟨z, hz, score⟩ := (grid_threshold M rows onto even p).1 ⟨p, grid, le_rfl⟩
  let w i := originalRows (groupMember rows) (fun _ => 0) z i
  let q := rowMinimum w
  have lower := (le_rowMinimum w q).1 le_rfl
  have hpq := (le_rowMinimum w p).2 score
  obtain ⟨p', eqn, upper⟩ := (grid_threshold M rows onto even q).2 ⟨z, hz, lower⟩
  have same : p = p' := Option.some.inj (grid.symm.trans eqn)
  obtain ⟨i, hi⟩ := row_minimum_attained w
  have qp : q = p := le_antisymm (same.symm ▸ upper) hpq
  have eq : p = w i := qp.symm.trans hi
  exact eq ▸ row_even (groupMember rows) z i

/-- A two-point base gap disappears at even multiples and persists at odd multiples. -/
theorem grouped_gap_at_radius_multiples {k m h : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows) (a b : ↥(groups M)) (ab : a ≠ b)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (p : ℤ) (grid : groupedBest M (2 * h) rows = some p)
    (optimal : IsGreatest (realScores M (2 * h) rows) ((p : ℝ) + 2))
    (n : ℕ) (hn : 0 < n) :
    groupedBest M (2 * (n*h)) rows = some ((n : ℤ) * (p+2) - 2 * (n%2 : ℕ)) ∧
    IsGreatest (realScores M (2 * (n*h)) rows) ((n : ℝ) * ((p : ℝ) + 2)) := by
  let member := groupMember rows
  let top : ℤ := (n : ℤ) * (p+2)
  let q : ℤ := (n / 2 : ℕ)
  let e : ℤ := (n % 2 : ℕ)
  have decomposition : (n : ℤ) = 2*q+e := by dsimp [q, e]; omega
  have hq : 0 ≤ q := by positivity
  have he : 0 ≤ e := by positivity
  have eras : e = 0 ∨ e = 1 := by dsimp [e]; omega
  have baseEven : (2 * h) % 2 = 0 := by omega
  have newEven : (2 * (n*h)) % 2 = 0 := by omega
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have realBest : IsGreatest (realScores M (2 * (n*h)) rows) ((n : ℝ) * ((p : ℝ) + 2)) := by
    refine ⟨(real_scale M rows h n hn _).2 optimal.1, ?_⟩
    intro v hv
    have restore : (n : ℝ) * (v / n) = v := by field_simp [np.ne']
    have lower : v / (n : ℝ) ∈ realScores M (2*h) rows :=
      (real_scale M rows h n hn _).1 (restore.symm ▸ hv)
    exact (div_le_iff₀ np).1 (optimal.2 lower) |>.trans_eq (mul_comm _ _)
  have topCast : (top : ℝ) = (n : ℝ) * ((p : ℝ) + 2) := by
    dsimp [top]
    push_cast
    rfl
  refine ⟨?_, realBest⟩
  obtain ⟨z, hz, hs⟩ :=
    half_grid_of_two_point_gap M rows onto a b ab bound baseEven p grid _ optimal.1 le_rfl
  obtain ⟨v, hv, hvs⟩ := (grid_threshold M rows onto baseEven p).1 ⟨p, grid, le_rfl⟩
  have twice (i : Fin (m+1)) : 2*(p+2) ≤ originalRows member (fun _ => 0) z i := by
    have h := hs i
    rw [zero_offset] at h
    have eqn := row_scale member (fun g => (z g : ℝ) / 2) 2 i
    have f : (fun g => 2 * ((z g : ℝ) / 2)) = fun g => (z g : ℝ) := by
      funext g
      ring
    rw [f, ← cast_rows] at eqn
    exact_mod_cast (show (2 * ((p : ℝ) + 2)) ≤
      (originalRows (R := ℤ) member (fun _ => 0) z i : ℝ) by linarith)
  let w (g : ↥(groups M)) := q * z g + e * v g
  have wbox (g : ↥(groups M)) : 0 ≤ w g ∧ w g ≤ groupCapacity (2*(n*h)) g := by
    rw [cap_scale, decomposition, add_mul]
    dsimp only [w]
    refine ⟨add_nonneg (mul_nonneg hq (hz g).1) (mul_nonneg he (hv g).1), ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left (hz g).2 hq
    have h₂ := mul_le_mul_of_nonneg_left (hv g).2 he
    nlinarith only [h₁, h₂]
  have wrows (i : Fin (m+1)) : top - 2*e ≤ originalRows member (fun _ => 0) w i := by
    dsimp only [w, top]
    rw [row_combine, decomposition]
    have h₁ := mul_le_mul_of_nonneg_left (twice i) hq
    have h₂ := mul_le_mul_of_nonneg_left (hvs i) he
    nlinarith only [h₁, h₂]
  obtain ⟨actual, actualGrid, lower⟩ :=
    (grid_threshold M rows onto newEven (top-2*e)).2 ⟨w, wbox, wrows⟩
  obtain ⟨u, hu, hur⟩ := (grid_threshold M rows onto newEven actual).1 ⟨actual, actualGrid, le_rfl⟩
  have uReal : (actual : ℝ) ∈ realScores M (2*(n*h)) rows := by
    refine ⟨fun g => (u g : ℝ), fun g => ?_, fun i => ?_⟩
    · change 0 ≤ (u g : ℝ) ∧ (u g : ℝ) ≤ (groupCapacity (2*(n*h)) g : ℝ)
      exact_mod_cast hu g
    · rw [zero_offset, ← cast_rows]
      exact_mod_cast hur i
  have actualUpper : actual ≤ top := by
    exact_mod_cast (show (actual : ℝ) ≤ (top : ℝ) from (realBest.2 uReal).trans_eq topCast.symm)
  have exact : actual = top-2*e := by
    rcases eras with he0 | he1
    · omega
    · have pEven := actual_even M rows onto baseEven p grid
      have topEven : top % 2 = 0 := by simp [top, Int.mul_emod, pEven]
      have aEven := actual_even M rows onto newEven actual actualGrid
      by_contra! unequal
      have eq : actual = top := by omega
      let x (g : ↥(groups M)) := (u g : ℝ) / (n : ℝ)
      have xbox (g : ↥(groups M)) : 0 ≤ x g ∧ x g ≤ (groupCapacity (2*h) g : ℝ) := by
        have hu_lo : 0 ≤ (u g : ℝ) := by exact_mod_cast (hu g).1
        have hu_hi : (u g : ℝ) ≤ (groupCapacity (2*(n*h)) g : ℝ) := by exact_mod_cast (hu g).2
        refine ⟨div_nonneg hu_lo np.le, (div_le_iff₀ np).2 ?_⟩
        rw [mul_comm]
        rw [cap_scale] at hu_hi
        push_cast at hu_hi
        exact hu_hi
      have xrows (i : Fin (m+1)) : (p : ℝ) + 2 ≤
          originalRows member (rowOffset M (2*h) (fun j => (rows j).val)) x i := by
        have eqn := row_scale member x (n : ℝ) i
        have f : (fun g => (n : ℝ) * x g) = fun g => (u g : ℝ) := by
          funext g
          dsimp [x]
          field_simp [np.ne']
        rw [f, ← cast_rows] at eqn
        have hRow : (actual : ℝ) ≤ (originalRows (R := ℤ) member (fun _ => 0) u i : ℝ) :=
          Int.cast_le.mpr (hur i)
        rw [eq, topCast, eqn] at hRow
        rw [zero_offset]
        exact (mul_le_mul_iff_of_pos_left np).1 hRow
      obtain ⟨⟨j, hj⟩, _⟩ := original_gap_forces_midpoints M rows onto a b ab bound
        baseEven p grid _ le_rfl x xbox xrows
      have mids : (n : ℝ) * (2*(j : ℝ)+1) = 2 * (u a : ℝ) := by
        rw [← hj]
        dsimp [x]
        field_simp [np.ne']
      have contra : (n : ℤ) * (2*j+1) = 2 * u a := by exact_mod_cast mids
      have oddN : (n : ℤ) % 2 = 1 := by dsimp [e] at he1; omega
      have diff := congrArg (fun i : ℤ => i % 2) contra
      simp [Int.mul_emod, Int.add_emod, oddN] at diff
  rw [actualGrid, exact]

end D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples
