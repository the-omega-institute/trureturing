/- GID: D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Round]
   utility: none
   digest: A two-point gap forces midpoint counts, a half-grid witness and four tight membership patterns. -/

import D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
import Mathlib.Algebra.Order.Round

/-! Midpoint necessity and half-grid witnesses for a two-point gap. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

private def score {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (d : Fin (m + 1) → ℤ) (x : G → ℝ)
    (i : Fin (m + 1)) : ℝ :=
  4 * (d i : ℝ) + 2 * (∑ g, x g) - 4 * ∑ g, (B i g : ℝ) * x g

private theorem fixed_slice {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (cap : G → ℤ) (d : Fin (m + 1) → ℤ)
    (E : Finset G)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, g ∉ E →
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (x : G → ℝ) (box : ∀ g, 0 ≤ x g ∧ x g ≤ (cap g : ℝ))
    (a : G → ℤ) (fixed : ∀ g ∈ E, x g = (a g : ℝ))
    (s : ℝ) (hs : ∀ i, s ≤ score B d x i) :
    ∃ z : G → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      ∀ i, s ≤ score B d (fun g => (z g : ℝ)) i := by
  classical
  let R := {g : G // g ∉ E}
  let C : Matrix (Fin (m + 1)) R ℤ := fun i g => B i g.val
  let off (i : Fin (m + 1)) := d i - ∑ g ∈ E, B i g * a g
  let height := (s - 2 * ∑ g, x g) / 4
  have split (f : G → ℝ) : (∑ g, f g) = (∑ g ∈ E, f g) + ∑ g : R, f g.val := by
    rw [← sum_filter_add_sum_filter_not univ (fun g => g ∈ E)]
    congr 1
    · congr 1
      ext g
      simp
    · exact sum_subtype (univ.filter (fun g => g ∉ E)) (p := fun g => g ∉ E) (by simp) f
  have rows (i : Fin (m + 1)) :
      height + ∑ g : R, (C i g : ℝ) * x g.val ≤ (off i : ℝ) := by
    have hi := hs i
    rw [score, split (fun g => (B i g : ℝ) * x g)] at hi
    have eqn : (∑ g ∈ E, (B i g : ℝ) * x g) = ∑ g ∈ E, (B i g : ℝ) * (a g : ℝ) :=
      sum_congr rfl fun g h => by rw [fixed g h]
    dsimp [height, C, off]
    push_cast
    linarith
  obtain ⟨t, y, bounds, attained, optimal⟩ :=
    interval_height_optimization C (fun g => cap g.val) off
      (fun i g => bit i g.val)
      (fun i j k g => interval i j k g.val g.property)
      (fun g => by exact_mod_cast (box g.val).1.trans (box g.val).2)
  let z (g : G) : ℤ := if h : g ∈ E then a g else y ⟨g, h⟩
  refine ⟨z, ?_, ?_⟩
  · intro g
    by_cases h : g ∈ E
    · have hbox := box g
      rw [fixed g h] at hbox
      simp only [z, dite_eq_left h]
      exact_mod_cast hbox
    · simpa [z, h] using bounds ⟨g, h⟩
  · intro i
    have opt := optimal height (fun g : R => x g.val) (fun g => box g.val) rows
    have row : (t : ℝ) + ∑ g : R, (C i g : ℝ) * (y g : ℝ) ≤ (off i : ℝ) := by
      exact_mod_cast attained i
    have same (f : G → ℝ) :
        (∑ g ∈ E, f g * (z g : ℝ)) = ∑ g ∈ E, f g * x g :=
      sum_congr rfl fun g h => by simp [z, h, fixed g h]
    have simple : (∑ g ∈ E, (z g : ℝ)) = ∑ g ∈ E, x g := by
      simpa using same (fun _ => 1)
    have reg (g : R) : z g.val = y g := dite_eq_right g.property
    have off_eq : (off i : ℝ) = (d i : ℝ) - ∑ g ∈ E, (B i g : ℝ) * (z g : ℝ) := by
      dsimp [off]
      push_cast
      congr 1
      exact sum_congr rfl fun g h => by simp [z, h]
    rw [score, split (fun g => (z g : ℝ)), split (fun g => (B i g : ℝ) * (z g : ℝ)), simple]
    simp only [reg]
    rw [off_eq] at row
    dsimp [height, C] at opt row
    rw [split x] at opt
    linarith

private theorem round_box (x : ℝ) (c : ℤ) (lo : 0 ≤ x) (hi : x ≤ (c : ℝ)) :
    0 ≤ round x ∧ round x ≤ c := by
  rw [round_eq]
  exact ⟨Int.floor_nonneg.mpr (by linarith), Int.floor_le_iff.mpr (by linarith)⟩

private theorem half_integral_of_round_error (x : ℝ) (h : |x - (round x : ℝ)| = 1 / 2) :
    ∃ a : ℤ, 2 * x = (a : ℝ) := by
  by_cases hx : 0 ≤ x - (round x : ℝ)
  · rw [abs_of_nonneg hx] at h
    refine ⟨2 * round x + 1, ?_⟩
    push_cast
    linarith
  · rw [abs_of_neg (lt_of_not_ge hx)] at h
    refine ⟨2 * round x - 1, ?_⟩
    push_cast
    linarith


private theorem midpoint_rounding_errors {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (cap : G → ℤ) (d : Fin (m + 1) → ℤ)
    (a b : G) (ab : a ≠ b)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, g ≠ a → g ≠ b →
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (x : G → ℝ) (box : ∀ g, 0 ≤ x g ∧ x g ≤ (cap g : ℝ))
    (s : ℝ) (hs : ∀ i, s ≤ score B d x i)
    (gap : ¬ ∃ z : G → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      ∀ i, s - 2 < score B d (fun g => (z g : ℝ)) i) :
    |x a - (round (x a) : ℝ)| = 1 / 2 ∧
      |x b - (round (x b) : ℝ)| = 1 / 2 := by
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
  exact ⟨ha, hb⟩

private theorem oriented_half_grid {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (cap : G → ℤ) (d : Fin (m + 1) → ℤ)
    (a b : G) (ab : a ≠ b)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, g ≠ a → g ≠ b →
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (x : G → ℝ) (box : ∀ g, 0 ≤ x g ∧ x g ≤ (cap g : ℝ))
    (s : ℝ) (hs : ∀ i, s ≤ score B d x i)
    (gap : ¬ ∃ z : G → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      ∀ i, s - 2 < score B d (fun g => (z g : ℝ)) i) :
    ∃ z : G → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ 2 * cap g) ∧
      ∀ i, s ≤ score B d (fun g => (z g : ℝ) / 2) i := by
  classical
  let E : Finset G := {a, b}
  have intervals (i j k : Fin (m + 1)) (g : G) (hg : g ∉ E) :
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1 := by
    have h : g ≠ a ∧ g ≠ b := by simpa [E] using hg
    exact interval i j k g h.1 h.2
  obtain ⟨ha, hb⟩ := midpoint_rounding_errors B cap d a b ab bit interval x box s hs gap
  obtain ⟨na, hna⟩ := half_integral_of_round_error (x a) ha
  obtain ⟨nb, hnb⟩ := half_integral_of_round_error (x b) hb
  let n (g : G) := if g = a then na else nb
  have scaled (y : G → ℝ) (i : Fin (m + 1)) :
      score B (fun j => 2 * d j) (fun g => 2 * y g) i = 2 * score B d y i := by
    have eqn : (∑ g, (B i g : ℝ) * (2 * y g)) = 2 * ∑ g, (B i g : ℝ) * y g := by
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by ring
    simp only [score, Int.cast_mul, Int.cast_ofNat, eqn]
    rw [← mul_sum]
    ring
  obtain ⟨z, zb, zs⟩ := fixed_slice B (fun g => 2 * cap g) (fun i => 2 * d i)
    E bit intervals (fun g => 2 * x g)
    (fun g => by push_cast; constructor <;> linarith [(box g).1, (box g).2])
    n (fun g h => by
      have hg : g = a ∨ g = b := by simpa [E] using h
      rcases hg with rfl | rfl
      · simpa [n] using hna
      · simpa [n, ab.symm] using hnb)
    (2 * s) (fun i => by rw [scaled]; linarith [hs i])
  refine ⟨z, zb, fun i => ?_⟩
  have h : (fun g => 2 * ((z g : ℝ) / 2)) = fun g => (z g : ℝ) := by
    funext g
    ring
  have eqn := scaled (fun g => (z g : ℝ) / 2) i
  rw [h] at eqn
  linarith [zs i]


private theorem with_oriented_gap {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p)
    (s : ℝ) (gap : (p : ℝ) + 2 ≤ s)
    (x : ↥(groups M) → ℝ) (hx : ∀ g, 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ))
    (hxrows : ∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i)
    (P : Prop)
    (use : ∀ (member : Fin (m + 1) → ↥(groups M) → Bool)
      (cap : ↥(groups M) → ℤ) (off : Fin (m + 1) → ℤ)
      (B : Matrix (Fin (m + 1)) ↥(groups M) ℤ) (d : Fin (m + 1) → ℤ) (root : ℤ)
      (y : ↥(groups M) → ℝ),
      member = groupMember rows → cap = groupCapacity r →
      off = rowOffset M r (fun j => (rows j).val) →
      B = opposedCol member →
      reflect member (fun g => (cap g : ℝ)) y = x →
      (∀ i g, B i g = 0 ∨ B i g = 1) →
      (∀ i j k g, g ≠ a → g ≠ b →
        i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1) →
      (∀ g, 0 ≤ y g ∧ y g ≤ (cap g : ℝ)) →
      (∀ i, s - (root : ℝ) ≤ score B d y i) →
      (∀ (z : ↥(groups M) → ℝ) i,
        orientedRow member off cap z i = (root : ℝ) + score B d z i) →
      (¬ ∃ z : ↥(groups M) → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
        ∀ i, s - (root : ℝ) - 2 < score B d (fun g => (z g : ℝ)) i) → P) : P := by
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
  exact use member cap off B d (o 0) y rfl rfl rfl rfl (reflect_involutive member _ _) hbit
    intervals ybox sy score_eq no_improvement

private theorem midpoint (v : ℝ) (hv : |v - (round v : ℝ)| = 1 / 2) :
    ∃ u : ℤ, 2 * v = 2 * (u : ℝ) + 1 := by
  by_cases nonneg : 0 ≤ v - (round v : ℝ)
  · rw [abs_of_nonneg nonneg] at hv
    exact ⟨round v, by linarith⟩
  · rw [abs_of_neg (lt_of_not_ge nonneg)] at hv
    exact ⟨round v - 1, by push_cast; linarith⟩

private theorem tight_corner {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (cap : G → ℤ) (d : Fin (m + 1) → ℤ)
    (a b : G) (ab : a ≠ b)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, g ≠ a → g ≠ b →
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (x : G → ℝ) (box : ∀ g, 0 ≤ x g ∧ x g ≤ (cap g : ℝ))
    (s : ℝ) (hs : ∀ i, s ≤ score B d x i)
    (gap : ¬ ∃ z : G → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      ∀ i, s - 2 < score B d (fun g => (z g : ℝ)) i)
    (ea eb : ℤ) (eaBit : ea = 0 ∨ ea = 1) (ebBit : eb = 0 ∨ eb = 1) :
    ∃ i, B i a = ea ∧ B i b = eb ∧ score B d x i = s := by
  classical
  obtain ⟨ha, hb⟩ := midpoint_rounding_errors B cap d a b ab bit interval x box s hs gap
  obtain ⟨u, hu⟩ := midpoint (x a) ha
  obtain ⟨v, hv⟩ := midpoint (x b) hb
  let E : Finset G := {a, b}
  have intervals (i j k : Fin (m + 1)) (g : G) (hg : g ∉ E) :
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1 := by
    have ne : g ≠ a ∧ g ≠ b := by simpa [E] using hg
    exact interval i j k g ne.1 ne.2
  let t (g : G) : ℤ := if g = a then u + ea else v + eb
  let y (g : G) := if g ∈ E then (t g : ℝ) else x g
  have round_inside (c j e : ℤ) (he : e = 0 ∨ e = 1)
      (lo : (0 : ℝ) ≤ (j : ℝ) + 1 / 2) (hi : (j : ℝ) + 1 / 2 ≤ (c : ℝ)) :
      0 ≤ j + e ∧ j + e ≤ c := by
    have jl : 0 ≤ j := by
      by_contra! h
      have neg : j ≤ -1 := by omega
      have negR : (j : ℝ) ≤ -1 := by exact_mod_cast neg
      linarith
    have jc : j + 1 ≤ c := by
      by_contra! h
      have le : c ≤ j := by omega
      have leR : (c : ℝ) ≤ (j : ℝ) := by exact_mod_cast le
      linarith
    rcases he with rfl | rfl <;> omega
  have ybox (g : G) : 0 ≤ y g ∧ y g ≤ (cap g : ℝ) := by
    by_cases h : g ∈ E
    · have choices : g = a ∨ g = b := by simpa [E] using h
      rcases choices with eq | eq
      · subst g
        have inside := round_inside (cap a) u ea eaBit (by linarith [(box a).1])
          (by linarith [(box a).2])
        have cast : (0 : ℝ) ≤ ((u + ea : ℤ) : ℝ) ∧ ((u + ea : ℤ) : ℝ) ≤ (cap a : ℝ) := by
          exact_mod_cast inside
        simpa [y, t, E] using cast
      · subst g
        have inside := round_inside (cap b) v eb ebBit (by linarith [(box b).1])
          (by linarith [(box b).2])
        have cast : (0 : ℝ) ≤ ((v + eb : ℤ) : ℝ) ∧ ((v + eb : ℤ) : ℝ) ≤ (cap b : ℝ) := by
          exact_mod_cast inside
        simpa [y, t, E, ab.symm] using cast
    · simpa [y, h] using box g
  have delta (f : G → ℝ) :
      (∑ g, f g * y g) - (∑ g, f g * x g) =
        f a * ((ea : ℝ) - 1 / 2) + f b * ((eb : ℝ) - 1 / 2) := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    have restrict :
        (∑ g, f g * (y g - x g)) = ∑ g ∈ E, f g * (y g - x g) := by
      symm
      exact sum_subset (subset_univ E) fun g _ hg => by simp [y, hg]
    rw [restrict]
    have y_a : y a - x a = (ea : ℝ) - 1 / 2 := by
      simp only [y, E, mem_insert_self, ite_true, t, Int.cast_add]
      linarith
    have y_b : y b - x b = (eb : ℝ) - 1 / 2 := by
      simp [y, t, E, ab.symm]
      linarith
    simp [E, ab, y_a, y_b]
  by_contra! miss
  have strict (i : Fin (m + 1)) : s - 2 < score B d y i := by
    have mass := delta (fun _ => (1 : ℝ))
    simp only [one_mul] at mass
    have row := delta (fun g => (B i g : ℝ))
    have hi := hs i
    have absent := miss i
    change _ < 4 * (d i : ℝ) + 2 * (∑ g, y g) - 4 * ∑ g, (B i g : ℝ) * y g
    unfold score at hi
    rcases eaBit with hea | hea <;> rcases ebBit with heb | heb <;>
      rcases bit i a with ha | ha <;> rcases bit i b with hb | hb <;>
      simp [hea, heb, ha, hb] at mass row absent <;>
      try linarith only [mass, row, hi]
    all_goals
      have hsStrict := lt_of_le_of_ne (hs i) (Ne.symm absent)
      unfold score at hsStrict
      linarith only [mass, row, hsStrict]
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image (univ : Finset (Fin (m + 1))) (score B d y) univ_nonempty
  obtain ⟨z, hz, hrows⟩ := fixed_slice B cap d E bit intervals y ybox t
    (fun g hg => ite_eq_left hg) (score B d y i) (fun j => hi j (mem_univ j))
  exact gap ⟨z, hz, fun j => (strict i).trans_le (hrows j)⟩

/-- Each pair of exceptional membership bits occurs at a row attaining the real threshold
of any feasible probe two points above the even-radius grid optimum. -/
theorem tight_exception_rows {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p)
    (s : ℝ) (gap : (p : ℝ) + 2 ≤ s)
    (x : ↥(groups M) → ℝ) (hx : ∀ g, 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ))
    (hxrows : ∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i) :
    ∀ ea eb : Bool, ∃ i,
      groupMember rows i a = ea ∧ groupMember rows i b = eb ∧
      originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i = s := by
  refine with_oriented_gap M rows onto a b ab bound even p grid s gap x hx hxrows _ ?_
  intro member cap off B d root y hmember _ hoff hB hy hbit intervals ybox sy score_eq
    noImprovement ea eb
  let ba : ℤ := if ea ≠ member 0 a then 1 else 0
  let bb : ℤ := if eb ≠ member 0 b then 1 else 0
  have baBit : ba = 0 ∨ ba = 1 := by dsimp [ba]; split <;> simp
  have bbBit : bb = 0 ∨ bb = 1 := by dsimp [bb]; split <;> simp
  obtain ⟨i, hi, hj, ht⟩ :=
    tight_corner B cap d a b ab hbit intervals y ybox (s - (root : ℝ)) sy noImprovement
      ba bb baBit bbBit
  have decode (g : ↥(groups M)) (e : Bool)
      (he : B i g = (if e ≠ member 0 g then 1 else 0)) : member i g = e := by
    rw [hB, opposedCol] at he
    generalize member i g = actual at he ⊢
    generalize member 0 g = first at he
    cases actual <;> cases e <;> cases first <;> simp_all
  rw [← hmember, ← hoff]
  refine ⟨i, decode a ea hi, decode b eb hj, ?_⟩
  have eqn := orient_exact (R := ℝ) member off cap y i
  rw [score_eq] at eqn
  change originalRows member off (reflect member (fun g => (cap g : ℝ)) y) i = _ at eqn
  rw [hy] at eqn
  linarith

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
  refine with_oriented_gap M rows onto a b ab bound even p grid s gap x hx hxrows _ ?_
  intro member cap off B d root y _ _ _ _ hy hbit intervals ybox sy _ noImprovement
  obtain ⟨ha, hb⟩ := midpoint_rounding_errors B cap d a b ab hbit intervals y ybox
    (s - (root : ℝ)) sy noImprovement
  have restore (g : ↥(groups M)) (h : ∃ n : ℤ, 2 * y g = 2 * (n : ℝ) + 1) :
      ∃ n : ℤ, 2 * x g = 2 * (n : ℝ) + 1 := by
    obtain ⟨n, hn⟩ := h
    have eq := congrFun hy g
    rw [← eq]
    by_cases inside : member 0 g
    · exact ⟨n, by simpa [reflect, inside] using hn⟩
    · refine ⟨cap g - n - 1, ?_⟩
      simp only [reflect, inside, Bool.false_eq_true, ite_false]
      push_cast
      linarith
  exact ⟨restore a (midpoint (y a) ha), restore b (midpoint (y b) hb)⟩

/-- At even radius, any real threshold two points above the grid optimum has a half-grid
witness if all but two occupied membership columns have at most two changes. -/
private theorem half_grid_of_two_point_gap {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p)
    (s : ℝ) (hs : s ∈ realScores M r rows) (gap : (p : ℝ) + 2 ≤ s) :
    ∃ z : ↥(groups M) → ℤ,
      (∀ g, 0 ≤ z g ∧ z g ≤ 2 * groupCapacity r g) ∧
      ∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val))
        (fun g => (z g : ℝ) / 2) i := by
  obtain ⟨x, hx, hxrows⟩ := hs
  refine with_oriented_gap M rows onto a b ab bound even p grid s gap x hx hxrows _ ?_
  intro member cap off B d root y hmember hcap hoff _ _ hbit intervals ybox sy score_eq no_improvement
  obtain ⟨z, box, sz⟩ :=
    oriented_half_grid B cap d a b ab hbit intervals y ybox (s - (root : ℝ)) sy no_improvement
  let w := reflect member (fun g => 2 * cap g) z
  refine ⟨w, hcap ▸ reflect_bounds member (fun g => 2 * cap g) z box, fun i => ?_⟩
  have cast : (fun g => (w g : ℝ) / 2) =
      reflect member (fun g => (cap g : ℝ)) (fun g => (z g : ℝ) / 2) := by
    funext g
    cases h : member 0 g <;> simp [w, reflect, h] <;> push_cast <;> ring
  rw [← hmember, ← hoff]
  change s ≤ originalRows member off (fun g => (w g : ℝ) / 2) i
  rw [cast, orient_exact, score_eq]
  linarith [sz i]

/-- A two-point gap forces midpoint counts at both exceptional patterns for every
feasible probe and admits a half-grid witness on the entire cover. -/
theorem midpoints_and_half_grid_of_two_point_gap {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p)
    (s : ℝ) (hs : s ∈ realScores M r rows) (gap : (p : ℝ) + 2 ≤ s) :
    (∀ (x : ↥(groups M) → ℝ),
      (∀ g, 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ)) →
      (∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i) →
      (∃ u : ℤ, 2 * x a = 2 * (u : ℝ) + 1) ∧
      (∃ v : ℤ, 2 * x b = 2 * (v : ℝ) + 1)) ∧
    (∃ z : ↥(groups M) → ℤ,
      (∀ g, 0 ≤ z g ∧ z g ≤ 2 * groupCapacity r g) ∧
      ∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val))
        (fun g => (z g : ℝ) / 2) i) := by
  refine ⟨fun x hx hrows => ?_, half_grid_of_two_point_gap M rows onto a b ab bound even p grid s hs gap⟩
  exact original_gap_forces_midpoints M rows onto a b ab bound even p grid s gap x hx hrows

end D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap
