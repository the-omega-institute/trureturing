/- GID: D5/S3/Geometry/Polygons/Roldan/DefectBounds
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Arithmetic bounds for the three-piece area spread. -/

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Arithmetic bounds for the three-piece area spread. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.Defect

def deviation (n x : ℤ) : ℤ := x ^ 2 - 3 * n ^ 2

def spread (a b c : ℤ) : ℤ := max a (max b c) - min a (min b c)

def residueDistance (m : ℤ) : ℤ := min (m % 4) (4 - m % 4)

def bestOffset (m : ℤ) : ℤ := (m + 1) / 4

-- Values are twice the area defect, so the formula needs no division.
def tDefect (n x : ℤ) : ℤ :=
  let loss := (3 * n - x) * residueDistance (x - n)
  max (2 * loss) (3 * |deviation n x| + loss)

def fullDefect (n x y : ℤ) : ℤ :=
  let a := deviation n x
  let b := deviation n y
  2 * spread a b (-a - b)

def candidate (n k : ℤ) : ℤ :=
  if n < 4 then tDefect n k
  else min (tDefect n k) (min (tDefect n (k + 1)) (fullDefect n k (k + 1)))

theorem offset_spec {m : ℤ} (hm : 0 < m) :
    0 ≤ bestOffset m ∧ bestOffset m < m ∧
    |m - 4 * bestOffset m| = residueDistance m := by
  unfold bestOffset residueDistance
  rw [abs_eq_max_neg]
  omega

private theorem residue_le (m w : ℤ) : residueDistance m ≤ |m - 4 * w| := by
  unfold residueDistance
  rw [abs_eq_max_neg]
  omega

private theorem residue_bounds (m : ℤ) : 0 ≤ residueDistance m ∧ residueDistance m ≤ 2 := by
  unfold residueDistance
  omega

private theorem t_area_spread (e a b : ℤ) (hs : e + a + b = 0) :
    2 * spread e a b = max (2 * |a - b|) (3 * |e| + |a - b|) := by
  simp only [spread, abs_eq_max_neg]
  omega

theorem piece_lower_bound (a b c : ℤ) (hs : a + b + c = 0) :
    3 * |a| ≤ 2 * spread a b c := by
  rw [t_area_spread _ _ _ hs, abs_eq_max_neg, abs_eq_max_neg]
  omega

private theorem second_cut_min {n m w : ℤ} (hm : 0 < m) (hmn : m < n) (hw : -n < w) :
    let gamma := 2 * n - m
    let imbalance :=
      if 0 ≤ w then gamma * (m - 4 * w)
      else gamma * m + 2 * (-w) * (2 * gamma + w)
    gamma * residueDistance m ≤ |imbalance| := by
  dsimp only
  have hg : 0 ≤ 2 * n - m := by omega
  split
  · rw [abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (residue_le m w) hg
  · rename_i hwneg
    have hρ : residueDistance m ≤ m := by
      simpa [abs_of_pos hm] using residue_le m 0
    have ha : 0 ≤ 2 * (-w) := by omega
    have hb : 0 ≤ 2 * (2 * n - m) + w := by omega
    exact le_trans (mul_le_mul_of_nonneg_left hρ hg)
      (le_trans (le_add_of_nonneg_right (mul_nonneg ha hb)) (le_abs_self _))

private theorem square_le {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  nlinarith [mul_nonneg (show 0 ≤ b - a by omega) (show 0 ≤ b + a by omega)]

private theorem square_lt {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) : a^2 < b^2 := by
  nlinarith [mul_pos (show 0 < b - a by omega) (show 0 < b + a by omega)]

private theorem bracket_unique {n j k : ℤ} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hjl : j^2 ≤ 3*n^2) (hju : 3*n^2 < (j+1)^2)
    (hkl : k^2 ≤ 3*n^2) (hku : 3*n^2 < (k+1)^2) : j = k := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have := square_le (a := j + 1) (b := k) (by omega) (by omega)
    omega
  · have := square_le (a := k + 1) (b := j) (by omega) (by omega)
    omega

private theorem small_bracket {n k : ℤ} (hn : 2 ≤ n) (hn' : n ≤ 4) (hk : 0 ≤ k)
    (hl : k^2 ≤ 3*n^2) (hu : 3*n^2 < (k+1)^2) :
    (n = 2 ∧ k = 3) ∨ (n = 3 ∧ k = 5) ∨ (n = 4 ∧ k = 6) := by
  interval_cases n
  · exact Or.inl ⟨rfl, bracket_unique hk (by decide) hl hu (by decide) (by decide)⟩
  · exact Or.inr (Or.inl
      ⟨rfl, bracket_unique hk (by decide) hl hu (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr
      ⟨rfl, bracket_unique hk (by decide) hl hu (by decide) (by decide)⟩)

theorem floor_range {n k : ℤ} (hn : 2 ≤ n) (hk : 0 ≤ k)
    (hl : k^2 ≤ 3*n^2) (hu : 3*n^2 < (k+1)^2) :
    3*n ≤ 2*k ∧ n < k ∧ k < 2*n ∧ (k+1 < 2*n ↔ 4 ≤ n) := by
  by_cases hs : n ≤ 4
  · rcases small_bracket hn hs hk hl hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals omega
  have hr : 3*n ≤ 2*k := by
    by_contra h
    have hsq := square_le (a := 2*(k+1)) (b := 3*n+1) (by omega) (by omega)
    have hp : 0 ≤ n * (n - 3) := mul_nonneg (by omega) (by omega)
    nlinarith
  have hu' : k+1 < 2*n := by
    by_contra h
    have hsq := square_le (a := 2*n-1) (b := k) (by omega) (by omega)
    have hp : 0 ≤ n * (n - 4) := mul_nonneg (by omega) (by omega)
    nlinarith
  omega

private theorem t_upper {n x : ℤ} (hx : x < 2*n) (hn : 0 ≤ n) :
    tDefect n x ≤ 3*|deviation n x| + 4*(3*n-x) := by
  have hγ : 0 ≤ 3*n-x := by omega
  have hρ := mul_le_mul_of_nonneg_left (residue_bounds (x-n)).2 hγ
  have ha := abs_nonneg (deviation n x)
  simp only [tDefect]
  omega

private theorem farther_below {n k x : ℤ} (hn : 2 ≤ n) (hr : 3*n ≤ 2*k)
    (hk : k < 2*n) (hl : k^2 ≤ 3*n^2) (hx : 0 ≤ x) (hxk : x < k) :
    tDefect n k < 3*|deviation n x| := by
  have hsq := square_le (a := x) (b := k-1) hx (by omega)
  have hkneg : deviation n k ≤ 0 := by unfold deviation; omega
  have hxneg : deviation n x ≤ 0 := by unfold deviation; nlinarith
  have ht := t_upper (n := n) hk (by omega)
  rw [abs_of_nonpos hkneg] at ht
  rw [abs_of_nonpos hxneg]
  unfold deviation at ht ⊢
  nlinarith

private theorem farther_above {n k x : ℤ} (hn : 2 ≤ n) (hr : 3*n ≤ 2*k)
    (hk : k < 2*n) (hl : 3*n^2 ≤ k^2) (hxk : k < x) :
    tDefect n k < 3*|deviation n x| := by
  have hsq := square_le (a := k+1) (b := x) (by omega) (by omega)
  have hkpos : 0 ≤ deviation n k := by unfold deviation; omega
  have hxpos : 0 ≤ deviation n x := by unfold deviation; nlinarith
  have ht := t_upper (n := n) hk (by omega)
  rw [abs_of_nonneg hkpos] at ht
  rw [abs_of_nonneg hxpos]
  unfold deviation at ht ⊢
  nlinarith

private theorem full_upper {n k : ℤ} (hl : k^2 ≤ 3*n^2) (hu : 3*n^2 < (k+1)^2) :
    fullDefect n k (k+1) ≤ 8*k+4 := by
  have hsum : deviation n (k+1) - deviation n k = 2*k+1 := by unfold deviation; ring
  have hl' : deviation n k ≤ 0 := by unfold deviation; omega
  have hu' : 0 ≤ deviation n (k+1) := by unfold deviation; omega
  simp only [fullDefect, spread]
  omega

private theorem candidate_large_and_y {n k : ℤ} (hn : 2 ≤ n) (hk : 0 ≤ k)
    (hl : k^2 ≤ 3*n^2) (hu : 3*n^2 < (k+1)^2) :
    candidate n k ≤ 3*n^2 ∧ candidate n k < 2*(12*n-5) := by
  by_cases hs : n ≤ 4
  · rcases small_bracket hn hs hk hl hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals decide
  have hr := (floor_range hn hk hl hu).2.2.2.mpr (by omega)
  have hc : candidate n k ≤ fullDefect n k (k+1) := by
    simp only [candidate, ite_eq_right (show ¬n < 4 by omega)]
    omega
  have hf := full_upper hl hu
  have hp : 0 ≤ (n-5)*(3*n-1) := mul_nonneg (by omega) (by omega)
  constructor <;> nlinarith

private theorem candidate_le_t {n k x : ℤ} (hn : 2 ≤ n) (hk : 0 ≤ k)
    (hl : k^2 ≤ 3*n^2) (hu : 3*n^2 < (k+1)^2) (hx : n < x) (hx' : x < 2*n) :
    candidate n k ≤ tDefect n x ∧
    (x ≠ k → x ≠ k+1 → candidate n k < 3*|deviation n x|) := by
  have ⟨hr, _, hkb, hnext⟩ := floor_range hn hk hl hu
  have hc : candidate n k ≤ tDefect n k := by unfold candidate; omega
  have ht : 3*|deviation n x| ≤ tDefect n x := by
    have hγ : 0 ≤ 3*n-x := by omega
    have hp := mul_nonneg hγ (residue_bounds (x-n)).1
    simp only [tDefect]
    omega
  rcases lt_trichotomy x k with h | rfl | h
  · have hf := farther_below hn hr hkb hl (by omega) h
    omega
  · omega
  have hn' : 4 ≤ n := hnext.mp (by omega)
  have hc' : candidate n k ≤ tDefect n (k+1) := by unfold candidate; omega
  by_cases heq : x = k+1
  · rw [heq]
    exact ⟨hc', fun _ impossible => (impossible rfl).elim⟩
  · have hxk : k+1 < x := by omega
    have hf := farther_above (k := k+1) (x := x) hn (by omega) (hnext.mpr hn') hu.le hxk
    omega

-- Classification and witnesses for the geometric admissibility predicate are explicit.
theorem minimum_of_classification (attainable : ℤ → Prop) {n k : ℤ}
    (hn : 2 ≤ n) (hk : 0 ≤ k) (hl : k^2 ≤ 3*n^2) (hu : 3*n^2 < (k+1)^2)
    (classification : ∀ d, attainable d →
      3*n^2 ≤ d ∨ 2*(12*n-5) ≤ d ∨
      (∃ x, n < x ∧ x < 2*n ∧ tDefect n x ≤ d) ∨
      (∃ x y, n < x ∧ x < y ∧ y < 2*n ∧ d = fullDefect n x y))
    (tWitness : ∀ x, n < x → x < 2*n → attainable (tDefect n x))
    (fullWitness : 4 ≤ n → attainable (fullDefect n k (k+1))) :
    attainable (candidate n k) ∧ ∀ d, attainable d → candidate n k ≤ d := by
  have ⟨_, hlo, hhi, hnext⟩ := floor_range hn hk hl hu
  constructor
  · have hfirst := tWitness k hlo hhi
    by_cases hs : n < 4
    · simpa [candidate, hs] using hfirst
    simp only [candidate, ite_eq_right hs]
    have hsecond := tWitness (k+1) (by omega) (hnext.mpr (by omega))
    have hthird := fullWitness (by omega)
    by_cases hr : tDefect n (k+1) ≤ fullDefect n k (k+1)
    · rw [min_eq_left hr]
      by_cases ht : tDefect n k ≤ tDefect n (k+1)
      · simpa [min_eq_left ht] using hfirst
      · simpa [min_eq_right (show tDefect n (k+1) ≤ tDefect n k by omega)] using hsecond
    · rw [min_eq_right (show fullDefect n k (k+1) ≤ tDefect n (k+1) by omega)]
      by_cases ht : tDefect n k ≤ fullDefect n k (k+1)
      · simpa [min_eq_left ht] using hfirst
      · simpa [min_eq_right (show fullDefect n k (k+1) ≤ tDefect n k by omega)] using hthird
  · intro d hd
    have ⟨hlarge, hy⟩ := candidate_large_and_y hn hk hl hu
    rcases classification d hd with h | h | ⟨x, h₁, h₂, h₃⟩ | ⟨x, y, h₁, h₂, h₃, rfl⟩
    · omega
    · omega
    · exact le_trans (candidate_le_t hn hk hl hu h₁ h₂).1 h₃
    · have hx₂ : x < 2*n := by omega
      have hy₁ : n < y := by omega
      have hxb : 3*|deviation n x| ≤ fullDefect n x y :=
        piece_lower_bound _ _ _ (by omega)
      have hyb : 3*|deviation n y| ≤ fullDefect n x y := by
        simp only [fullDefect]
        rw [show spread (deviation n x) (deviation n y) (-deviation n x - deviation n y) =
            spread (deviation n y) (deviation n x) (-deviation n x - deviation n y) by
          unfold spread; omega]
        exact piece_lower_bound _ _ _ (by omega)
      by_cases hx : x = k ∨ x = k+1
      · by_cases hyy : y = k ∨ y = k+1
        · have heq : x = k ∧ y = k+1 := by omega
          rcases heq with ⟨rfl, rfl⟩
          have hs : ¬n < 4 := by have := hnext.mp h₃; omega
          unfold candidate
          omega
        · have := (candidate_le_t hn hk hl hu hy₁ h₃).2 (by omega) (by omega)
          omega
      · have := (candidate_le_t hn hk hl hu h₁ hx₂).2 (by omega) (by omega)
        omega

theorem nat_sqrt_bracket (n : ℕ) :
    let k : ℤ := (Nat.sqrt (3*n^2) : ℕ)
    0 ≤ k ∧ k^2 ≤ 3*(n : ℤ)^2 ∧ 3*(n : ℤ)^2 < (k+1)^2 := by
  dsimp only
  constructor
  · exact Int.natCast_nonneg _
  constructor
  · exact_mod_cast Nat.sqrt_le' (3*n^2)
  · exact_mod_cast Nat.lt_succ_sqrt' (3*n^2)

theorem source_floor (n : ℕ) : ⌊(n : ℝ) * Real.sqrt 3⌋₊ = Nat.sqrt (3*n^2) := by
  have hroot : 0 ≤ (n : ℝ) * Real.sqrt 3 := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hsq : ((n : ℝ) * Real.sqrt 3)^2 = 3 * (n : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [Nat.floor_eq_iff hroot]
  constructor
  · apply (sq_le_sq₀ (Nat.cast_nonneg _) hroot).mp
    rw [hsq]
    exact_mod_cast Nat.sqrt_le' (3*n^2)
  · apply (sq_lt_sq₀ hroot (by positivity)).mp
    rw [hsq]
    exact_mod_cast Nat.lt_succ_sqrt' (3*n^2)

abbrev Point := ℤ × ℤ

private def edges (points : List Point) : List (Point × Point) :=
  points.zip (points.drop 1 ++ points.take 1)

def areaInTriangles (points : List Point) : ℤ :=
  ((edges points).map fun (a, b) => a.1*b.2 - a.2*b.1).sum

def squaredSides (points : List Point) : List ℤ :=
  (edges points).map fun (a, b) =>
    let u := a.1 - b.1
    let v := a.2 - b.2
    u^2 + u*v + v^2

def topTrapezoid (n m : ℤ) : List Point :=
  [(m, n-m), (0, n), (-n, n), (-n, n-m)]

def leftAtZero (n m : ℤ) : List Point :=
  [(0, n-m), (-n, n-m), (-n, 0), (0, -n)]

def leftAtPositive (n m w : ℤ) : List Point :=
  [(w, n-m), (-n, n-m), (-n, 0), (0, -n), (w, -n)]

def rightAtNonnegative (n m w : ℤ) : List Point :=
  [(w, -n), (n, -n), (n, 0), (m, n-m), (w, n-m)]

def rightAtNegative (n m w : ℤ) : List Point :=
  [(w, -n-w), (0, -n), (n, -n), (n, 0), (m, n-m), (w, n-m)]

theorem top_area (n m : ℤ) :
    areaInTriangles (topTrapezoid n m) = (n+m)^2 - n^2 := by
  simp [areaInTriangles, edges, topTrapezoid]
  ring

theorem right_area_nonnegative (n m w : ℤ) :
    areaInTriangles (rightAtNonnegative n m w) = 3*n^2 - m^2 - 2*(2*n-m)*w := by
  simp [areaInTriangles, edges, rightAtNonnegative]
  ring

theorem right_area_negative (n m w : ℤ) :
    areaInTriangles (rightAtNegative n m w) = 3*n^2 - m^2 - 2*(2*n-m)*w - w^2 := by
  simp [areaInTriangles, edges, rightAtNegative]
  ring

private theorem right_imbalance (n m w : ℤ) :
    let right := if 0 ≤ w then rightAtNonnegative n m w else rightAtNegative n m w
    2 * areaInTriangles right - (6*n^2 - areaInTriangles (topTrapezoid n m)) =
      if 0 ≤ w then (2*n-m)*(m-4*w) else (2*n-m)*m + 2*(-w)*(2*(2*n-m)+w) := by
  dsimp only
  split
  · rw [right_area_nonnegative, top_area]
    ring
  · rw [right_area_negative, top_area]
    ring

theorem short_t_defect_lower {n m w : ℤ} (hm : 0 < m) (hmn : m < n) (hw : -n < w) :
    let right := if 0 ≤ w then rightAtNonnegative n m w else rightAtNegative n m w
    let a := areaInTriangles (topTrapezoid n m) - 2*n^2
    let b := areaInTriangles right - 2*n^2
    tDefect n (n+m) ≤ 2 * spread a b (-a-b) := by
  dsimp only
  rw [t_area_spread _ _ _ (by omega)]
  have ha : areaInTriangles (topTrapezoid n m) - 2*n^2 = deviation n (n+m) := by
    rw [top_area, deviation]
    ring
  rw [ha]
  have hgap (b : ℤ) : b - 2*n^2 - (-deviation n (n+m) - (b - 2*n^2)) =
      2*b - (6*n^2 - areaInTriangles (topTrapezoid n m)) := by rw [← ha]; ring
  rw [hgap, right_imbalance]
  have hbound := second_cut_min hm hmn hw
  simp only [tDefect, show 3*n-(n+m) = 2*n-m by omega, show n+m-n = m by omega]
  dsimp only at hbound
  exact max_le_max (by omega) (by omega)

theorem short_t_defect_attained {n m : ℤ} (hm : 0 < m) (hmn : m < n) :
    let a := areaInTriangles (topTrapezoid n m) - 2*n^2
    let b := areaInTriangles (rightAtNonnegative n m (bestOffset m)) - 2*n^2
    2 * spread a b (-a-b) = tDefect n (n+m) := by
  dsimp only
  have h := offset_spec hm
  rw [t_area_spread _ _ _ (by omega), top_area, right_area_nonnegative]
  have hγ : 0 ≤ 2*n-m := by omega
  have hgap :
      3*n^2 - m^2 - 2*(2*n-m)*bestOffset m - 2*n^2 -
        (-( (n+m)^2 - n^2 - 2*n^2) -
          (3*n^2 - m^2 - 2*(2*n-m)*bestOffset m - 2*n^2)) =
      (2*n-m)*(m - 4*bestOffset m) := by ring
  rw [hgap, abs_mul, abs_of_nonneg hγ, h.2.2]
  simp only [tDefect, deviation, show 3*n-(n+m) = 2*n-m by omega, show n+m-n = m by omega,
    show (n+m)^2-n^2-2*n^2 = (n+m)^2-3*n^2 by ring]

theorem top_sides (n m : ℤ) :
    squaredSides (topTrapezoid n m) = [m^2, n^2, m^2, (n+m)^2] := by
  simp [squaredSides, edges, topTrapezoid]
  ring_nf
  simp

theorem left_zero_sides (n m : ℤ) :
    squaredSides (leftAtZero n m) = [n^2, (n-m)^2, n^2, (2*n-m)^2] := by
  simp [squaredSides, edges, leftAtZero]
  ring_nf
  simp

theorem left_positive_sides (n m w : ℤ) :
    squaredSides (leftAtPositive n m w) =
      [(n+w)^2, (n-m)^2, n^2, w^2, (2*n-m)^2] := by
  simp [squaredSides, edges, leftAtPositive]
  ring_nf
  simp

theorem right_nonnegative_sides (n m w : ℤ) :
    squaredSides (rightAtNonnegative n m w) =
      [(n-w)^2, n^2, (n-m)^2, (m-w)^2, (2*n-m)^2] := by
  simp [squaredSides, edges, rightAtNonnegative]
  ring_nf
  simp

theorem t_witness_side_invariants {n m w : ℤ} (hm : 0 < m) (hmn : m < n)
    (hw : 0 ≤ w) (hwm : w < m) :
    ((squaredSides (topTrapezoid n m)).countP (· == n^2) = 1 ∧
      (squaredSides (leftAtZero n m)).countP (· == n^2) = 2) ∧
    (0 < w → (squaredSides (leftAtPositive n m w)).countP (fun s => n^2 < s) = 2 ∧
      (squaredSides (rightAtNonnegative n m w)).countP (fun s => n^2 < s) = 1) := by
  have hmSq := square_lt hm.le hmn
  have hαSq := square_lt (a := n-m) (b := n) (by omega) (by omega)
  have hγSq := square_lt (a := n) (b := 2*n-m) (by omega) (by omega)
  have hxSq := square_lt (a := n) (b := n+m) (by omega) (by omega)
  constructor
  · rw [top_sides, left_zero_sides]
    simp [ne_of_lt hmSq, ne_of_lt hαSq, ne_of_gt hγSq, ne_of_gt hxSq]
  · intro hw'
    have hleft := square_lt (a := n) (b := n+w) (by omega) (by omega)
    have hright := square_le (a := n-w) (b := n) (by omega) (by omega)
    have hwSq := square_le hw (show w ≤ n by omega)
    have hmw := square_le (a := m-w) (b := n) (by omega) (by omega)
    rw [left_positive_sides, right_nonnegative_sides]
    simp [hleft, hγSq, not_lt_of_ge hαSq.le, not_lt_of_ge hright,
      not_lt_of_ge hwSq, not_lt_of_ge hmw]

end D5.S3.Geometry.Polygons.Roldan.Defect
