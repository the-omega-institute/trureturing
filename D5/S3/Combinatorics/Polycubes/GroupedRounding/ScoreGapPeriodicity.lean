/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/ScoreGapPeriodicity
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Score increments give eventual floor-gap periods that can be transported to a known onset. -/
import D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

/-! Shared stabilization of two scores bounded by the same affine rate. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.ScoreGapPeriodicity

open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.RationalShift

theorem eventual_floor_gap_period (realScore : ℕ → ℝ) (gridScore : ℕ → ℤ)
    (q : ℕ) (positive : 0 < q) (increment intercept : ℤ)
    (gridLe : ∀ n, (gridScore n : ℝ) ≤ realScore n)
    (upper : ∀ n, (q : ℝ) * (realScore n - (intercept : ℝ)) ≤
      (n : ℝ) * (increment : ℝ))
    (realStep : ∀ n, realScore n + increment ≤ realScore (n + q))
    (gridStep : ∀ n, gridScore n + increment ≤ gridScore (n + q)) :
    ∃ K : ℕ, ∀ n ≥ K,
      ⌊(realScore (n + q) - (gridScore (n + q) : ℝ)) / 2⌋ =
        ⌊(realScore n - (gridScore n : ℝ)) / 2⌋ := by
  let realShifted (n : ℕ) := ⌊realScore n⌋ - intercept
  let gridShifted (n : ℕ) := gridScore n - intercept
  have realUpper (n : ℕ) : (q : ℤ) * realShifted n ≤ (n : ℤ) * increment := by
    have bound := (mul_le_mul_of_nonneg_left (sub_le_sub_right (Int.floor_le (realScore n))
      (intercept : ℝ)) (by positivity : (0 : ℝ) ≤ q)).trans (upper n)
    exact_mod_cast (show (q : ℝ) * (realShifted n : ℝ) ≤ (n : ℝ) * (increment : ℝ) by
      simpa only [realShifted, Int.cast_sub] using bound)
  have gridUpper (n : ℕ) : (q : ℤ) * gridShifted n ≤ (n : ℤ) * increment :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (Int.le_floor.mpr (gridLe n)) intercept)
      (by positivity : (0 : ℤ) ≤ q)).trans (realUpper n)
  have realAdvance (n : ℕ) : realShifted n + increment ≤ realShifted (n + q) := by
    have step := Int.floor_mono (realStep n)
    rw [Int.floor_add_intCast] at step
    dsimp [realShifted]
    omega
  have gridAdvance (n : ℕ) : gridShifted n + increment ≤ gridShifted (n + q) := by
    have step := gridStep n
    dsimp [gridShifted]
    omega
  obtain ⟨Kr, nextR⟩ := eventual_integer_increment realShifted q increment positive realUpper realAdvance
  obtain ⟨Kg, nextG⟩ := eventual_integer_increment gridShifted q increment positive gridUpper gridAdvance
  have gap (n : ℕ) :
      ⌊(realScore n - (gridScore n : ℝ)) / 2⌋ = (realShifted n - gridShifted n) / 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Int.floor_div_natCast, Int.floor_sub_intCast]
    congr 1
    dsimp [realShifted, gridShifted]
    ring
  refine ⟨max Kr Kg, fun n hn => ?_⟩
  rw [gap, gap, nextR n ((le_max_left _ _).trans hn), nextG n ((le_max_right _ _).trans hn)]
  congr 1
  ring

/-- An eventual period is valid from any onset of an established positive period. -/
theorem period_at_fixed_onset {α : Type*} (f : ℕ → α) {p q K : ℕ}
    (positive : 0 < q) (period : ∀ n ≥ K, f (n + q) = f n)
    (eventual : ∃ J : ℕ, ∀ n ≥ J, f (n + p) = f n) :
    ∀ n ≥ K, f (n + p) = f n := by
  obtain ⟨J, stable⟩ := eventual
  have advance (n : ℕ) (hn : K ≤ n) (j : ℕ) : f (n + q * j) = f n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (period _ (hn.trans (Nat.le_add_right _ _))).trans ih
  have enough : J ≤ q * J := by
    simpa using Nat.mul_le_mul_right J (show 1 ≤ q by omega)
  intro n hn
  calc
    f (n + p) = f (n + p + q * J) := (advance _ (by omega) J).symm
    _ = f (n + q * J + p) := by congr 1; omega
    _ = f (n + q * J) := stable _ (by omega)
    _ = f n := advance n hn J

end D5.S3.Combinatorics.Polycubes.GroupedRounding.ScoreGapPeriodicity
