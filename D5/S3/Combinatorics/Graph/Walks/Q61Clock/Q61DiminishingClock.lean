/- GID: D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.NumberTheory.DiophantineApproximation.Basic]
   utility: none
   digest: Three-state min-plus clock with an exact mark reset and a positive reciprocal-length gain bound. -/
import D5.S3.Combinatorics.Graph.Walks.MeyerovitchYoungQ61AssignmentGuards
import D5.S3.Combinatorics.Graph.Walks.Q61ClosedCircleTransfer
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! The three-state complete Bob clock of §2 of
`q61-fixed-payoff-undecidability-proof.txt`. A mark restores the profile
`(0, 1, 1)` up to a common scalar. The greatest scalar after `n` unmarked
steps and one mark is the minimum of the initial score 1 and the first
`n` distances of the irrational rotation to the integers. -/

namespace Q61DiminishingClock

open Q61AssignmentGuards
open Q61ClosedCircleTransfer (theta theta_bounds theta_irrational)
open MeyerovitchYoungQ61Complete (matrixMinimum)

noncomputable section

/-- The three physical Bob vertices. -/
inductive State
  | plus | minus | m
  deriving DecidableEq, Inhabited

instance : Fintype State where
  elems := {.plus, .minus, .m}
  complete i := by cases i <;> simp

/-- The two parallel unmarked Alice choices. -/
def displacement : Bool → ℝ
  | false => theta
  | true => theta - 1

/-- All nine edges are present. Rows are sources and columns are destinations. -/
def unmarkedMatrix (d : ℝ) : Matrix State State ℝ
  | .plus, .plus | .plus, .m => d
  | .minus, .minus | .minus, .m => -d
  | .m, .m => 0
  | _, _ => 3

def phaseProfile (t b : ℝ) : State → ℝ
  | .plus => t
  | .minus => 1 - t
  | .m => b

/-- The score profile immediately after a mark, with its common scalar removed. -/
def profile : State → ℝ := phaseProfile 0 1

def markOffset : State → ℝ
  | .plus | .minus => 3
  | .m => 0

def markMatrix : Matrix State State ℝ :=
  fun i j => markOffset i + profile j

/-- `none` is the mark and `some b` is the unmarked copy with displacement `b`. -/
def clockMatrix : Option Bool → Matrix State State ℝ
  | none => markMatrix
  | some b => unmarkedMatrix (displacement b)

def scores (x : State → ℝ) (w : List Bool) : State → ℝ :=
  endpointScores (fun b => unmarkedMatrix (displacement b)) x w

def markScalar (x : State → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => x i + markOffset i)

/-- The actual gain from the restored profile through the given pre-mark word
and its final mark. The `plus` coordinate is the common scalar at reset. -/
def gain (w : List Bool) : ℝ :=
  endpointScores clockMatrix profile (w.map some ++ [none]) .plus

private theorem inf_three (f : State → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f .plus) (min (f .minus) (f .m)) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le f (Finset.mem_univ State.plus))
      (le_min (Finset.inf'_le f (Finset.mem_univ State.minus))
        (Finset.inf'_le f (Finset.mem_univ State.m)))
  · apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem update_eq_min (M : Matrix State State ℝ) (x : State → ℝ) (j : State) :
    endpointUpdate M x j =
      min (x .plus + M .plus j) (min (x .minus + M .minus j) (x .m + M .m j)) :=
  inf_three _

private theorem min_add_right (a b c : ℝ) :
    min (a + c) (b + c) = min a b + c := by
  rcases le_total a b with h | h
  · rw [min_eq_left (add_le_add h (le_refl c)), min_eq_left h]
  · rw [min_eq_right (add_le_add h (le_refl c)), min_eq_right h]

/-- Reset from every real score vector, with the offset given by the true
minimum over the three incoming edge costs. -/
theorem mark_reset (x : State → ℝ) :
    endpointUpdate markMatrix x = fun j => markScalar x + profile j := by
  funext j
  rw [update_eq_min, markScalar, inf_three]
  simp only [markMatrix, ← add_assoc, min_add_right]

private theorem scores_snoc (x : State → ℝ) (w : List Bool) (b : Bool) :
    scores x (w ++ [b]) = endpointUpdate (unmarkedMatrix (displacement b)) (scores x w) :=
  endpointScores_snoc _ _ _ _

private theorem scores_map_some (x : State → ℝ) (w : List Bool) :
    endpointScores clockMatrix x (w.map some) = scores x w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [List.map_append]
    change endpointScores clockMatrix x (w.map some ++ [some b]) = _
    simp only [endpointScores_snoc, scores_snoc, ih, clockMatrix]

theorem scores_mark (x : State → ℝ) (w : List Bool) :
    endpointScores clockMatrix x (w.map some ++ [none]) =
      fun j => markScalar (scores x w) + profile j := by
  rw [endpointScores_snoc, scores_map_some]
  exact mark_reset _

theorem gain_eq_markScalar (w : List Bool) : gain w = markScalar (scores profile w) := by
  simp [gain, scores_mark, profile, phaseProfile]

/-- The reset gain is also the least final score from the physical profile. -/
theorem gain_eq_min_endpoint (w : List Bool) :
    gain w = Finset.univ.inf' Finset.univ_nonempty
      (endpointScores clockMatrix profile (w.map some ++ [none])) := by
  rw [gain_eq_markScalar, scores_mark, inf_three]
  simp only [profile, phaseProfile, sub_zero, add_zero, min_self]
  exact (min_eq_left (le_add_of_nonneg_right zero_le_one)).symm

/-- Starting from zero, an initial mark prepares the physical profile at zero cost. -/
theorem mark_zero : endpointUpdate markMatrix (fun _ => 0) = profile := by
  have hz : markScalar (fun _ => 0) = 0 := by
    rw [markScalar, inf_three]
    norm_num [markOffset, min_def]
  simpa [hz] using mark_reset (fun _ => 0)

/-- The gain is also the free-endpoint payoff of the word with its preparing
mark included and all Bob starting scores zero. -/
theorem gain_eq_physical_payoff (w : List Bool) :
    gain w = matrixMinimum clockMatrix (none :: (w.map some ++ [none])) := by
  rw [gain_eq_min_endpoint, matrixMinimum_eq_inf]
  change _ = Finset.univ.inf' Finset.univ_nonempty
    (endpointScores clockMatrix (endpointUpdate markMatrix (fun _ => 0))
      (w.map some ++ [none]))
  rw [mark_zero]

theorem scores_m_snoc_le (x : State → ℝ) (w : List Bool) (b : Bool) :
    scores x (w ++ [b]) .m ≤ scores x w .m := by
  rw [scores_snoc]
  simpa only [unmarkedMatrix, add_zero] using
    (endpointUpdate_le (unmarkedMatrix (displacement b)) (scores x w) .m .m)

/-- The `m` score can never increase on an unmarked suffix. -/
theorem suffix_m_le (x : State → ℝ) (w : List Bool) : scores x w .m ≤ x .m := by
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w b ih => exact (scores_m_snoc_le x w b).trans ih

theorem suffix_profile_m_le (w : List Bool) : scores profile w .m ≤ 1 :=
  suffix_m_le profile w

theorem suffix_zero_m_le (w : List Bool) : scores (fun _ => 0) w .m ≤ 0 :=
  suffix_m_le (fun _ => 0) w

private theorem markScalar_le_m (x : State → ℝ) : markScalar x ≤ x .m := by
  unfold markScalar
  simpa only [markOffset, add_zero] using
    (Finset.inf'_le (fun i => x i + markOffset i) (Finset.mem_univ State.m))

/-- A physical prefix through the first mark has nonpositive free-endpoint payoff. -/
theorem first_mark_payoff_le_zero (w : List Bool) :
    matrixMinimum clockMatrix (w.map some ++ [none]) ≤ 0 := by
  rw [matrixMinimum_eq_inf, scores_mark]
  exact (Finset.inf'_le _ (Finset.mem_univ State.plus)).trans
    (by simpa [profile, phaseProfile] using
      (markScalar_le_m (scores (fun _ => 0) w)).trans (suffix_zero_m_le w))

theorem unmarked_payoff_le_zero (w : List Bool) :
    matrixMinimum clockMatrix (w.map some) ≤ 0 := by
  rw [matrixMinimum_eq_inf, scores_map_some]
  exact (Finset.inf'_le _ (Finset.mem_univ State.m)).trans (suffix_zero_m_le w)

/-- The orbit representative in the half-open unit interval. -/
def phase (n : ℕ) : ℝ := Int.fract ((n : ℝ) * theta)

private theorem phase_succ_fract (n : ℕ) :
    phase (n + 1) = Int.fract (phase n + theta) := by
  unfold phase
  rw [Int.fract_fract_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

def orbitDistance (n : ℕ) : ℝ := min (phase n) (1 - phase n)

theorem orbitDistance_eq_abs_sub_round (n : ℕ) :
    orbitDistance n = |(n : ℝ) * theta - round ((n : ℝ) * theta)| := by
  rw [abs_sub_round_eq_min]
  rfl

/-- The exact greatest reset gain for `n` unmarked letters and one mark. -/
def optimalGain : ℕ → ℝ
  | 0 => 1
  | n + 1 => min (optimalGain n) (orbitDistance (n + 1))

private theorem optimalGain_le_one (n : ℕ) : optimalGain n ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (min_le_left _ _).trans ih

private theorem optimalGain_le_distance {j n : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    optimalGain n ≤ orbitDistance j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le hjn with h | rfl
    · exact (min_le_left _ _).trans (ih (Nat.le_of_lt_succ h))
    · exact min_le_right _ _

private theorem phase_pos {n : ℕ} (hn : 0 < n) : 0 < phase n :=
  Int.fract_pos.mpr ((theta_irrational.natCast_mul hn.ne').ne_int _)

private theorem optimalGain_pos (n : ℕ) : 0 < optimalGain n := by
  induction n with
  | zero => norm_num [optimalGain]
  | succ n ih =>
    exact lt_min ih (lt_min (phase_pos (Nat.succ_pos _))
      (sub_pos.mpr (Int.fract_lt_one _)))

private theorem optimalGain_le_inv (n : ℕ) : optimalGain n ≤ 1 / ((n : ℝ) + 1) := by
  cases n with
  | zero => norm_num [optimalGain]
  | succ n =>
    obtain ⟨j, hj, hjn, hdist⟩ := Real.exists_nat_abs_mul_sub_round_le theta (Nat.succ_pos n)
    rw [← orbitDistance_eq_abs_sub_round] at hdist
    exact (optimalGain_le_distance hj hjn).trans hdist

private def totalShift (w : List Bool) : ℝ := (w.map displacement).sum

private theorem totalShift_snoc (w : List Bool) (b : Bool) :
    totalShift (w ++ [b]) = totalShift w + displacement b := by
  simp [totalShift, List.sum_append]

private theorem totalShift_fract (w : List Bool) : Int.fract (totalShift w) = phase w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [totalShift, phase]
  | append_singleton w b ih =>
    rw [totalShift_snoc, ← Int.fract_fract_add (totalShift w), ih,
      List.length_append, List.length_singleton, phase_succ_fract]
    cases b
    · rfl
    · rw [displacement, ← add_sub_assoc, Int.fract_sub_one]

private theorem min_totalShift_le_distance (w : List Bool) :
    min (totalShift w) (1 - totalShift w) ≤ orbitDistance w.length := by
  rw [orbitDistance, ← totalShift_fract]
  by_cases hlo : 0 ≤ totalShift w
  · by_cases hhi : totalShift w < 1
    · rw [Int.fract_eq_self.mpr ⟨hlo, hhi⟩]
    · exact (min_le_right _ _).trans (le_trans (by linarith)
        (le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)))
  · exact (min_le_left _ _).trans (le_trans (le_of_not_ge hlo)
      (le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)))

private theorem scores_upper (w : List Bool) :
    scores profile w .plus ≤ totalShift w ∧
    scores profile w .minus ≤ 1 - totalShift w ∧
    scores profile w .m ≤ optimalGain w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [scores, endpointScores, profile, phaseProfile, totalShift, optimalGain]
  | append_singleton w b ih =>
    rcases ih with ⟨hp, hn, hm⟩
    let d := displacement b
    have hplus : scores profile w .plus + d ≤ totalShift w + d :=
      add_le_add hp le_rfl
    have hminus : scores profile w .minus + -d ≤ 1 - (totalShift w + d) := by
      linarith only [hn]
    rw [scores_snoc, totalShift_snoc, List.length_append, List.length_singleton, optimalGain]
    have hcol (i j : State) :=
      endpointUpdate_le (unmarkedMatrix d) (scores profile w) i j
    refine ⟨(hcol .plus .plus).trans hplus, (hcol .minus .minus).trans hminus, ?_⟩
    refine le_min ?_ ?_
    · exact (by simpa only [unmarkedMatrix, add_zero] using hcol .m .m :
        endpointUpdate (unmarkedMatrix d) (scores profile w) .m ≤ scores profile w .m).trans hm
    have hdist := min_totalShift_le_distance (w ++ [b])
    rw [totalShift_snoc, List.length_append, List.length_singleton] at hdist
    exact (le_min ((hcol .plus .m).trans hplus) ((hcol .minus .m).trans hminus)).trans
      hdist

/-- No word of a given pre-mark length beats the orbit running minimum. -/
theorem gain_le_optimal (w : List Bool) : gain w ≤ optimalGain w.length := by
  rw [gain_eq_markScalar]
  exact (markScalar_le_m _).trans (scores_upper w).2.2

/-- All words of `n` unmarked edges followed by the mark gain at most `1/(n+1)`. -/
theorem gain_le_inv (w : List Bool) : gain w ≤ 1 / ((w.length : ℝ) + 1) :=
  (gain_le_optimal w).trans (optimalGain_le_inv w.length)

private def rotationChoice (n : ℕ) : Bool := decide (1 ≤ phase n + theta)

private theorem phase_succ (n : ℕ) :
    phase (n + 1) = phase n + displacement (rotationChoice n) := by
  rw [phase_succ_fract]
  by_cases h : 1 ≤ phase n + theta
  · have ht : phase n < 1 := Int.fract_lt_one _
    have hw : Int.fract (phase n + theta - 1) = phase n + theta - 1 :=
      Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h, by linarith only [ht, theta_bounds.2]⟩
    rw [Int.fract_sub_one] at hw
    simpa [rotationChoice, displacement, h, add_sub_assoc] using hw
  · have hw : 0 ≤ phase n + theta := add_nonneg (Int.fract_nonneg _) theta_bounds.1.le
    rw [Int.fract_eq_self.mpr ⟨hw, lt_of_not_ge h⟩]
    simp [rotationChoice, displacement, h]

/-- Follow the half-open physical rotation by choosing the subtract-one edge
precisely when the next step reaches or crosses 1. -/
def rotationWord : ℕ → List Bool
  | 0 => []
  | n + 1 => rotationWord n ++ [rotationChoice n]

@[simp] theorem rotationWord_length (n : ℕ) : (rotationWord n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rotationWord, ih]

private theorem unmarked_update_on_phase (t b d : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hb : 0 ≤ b)
    (hu₀ : 0 ≤ t + d) (hu₁ : t + d ≤ 1) :
    endpointUpdate (unmarkedMatrix d) (phaseProfile t b) =
      phaseProfile (t + d) (min b (min (t + d) (1 - (t + d)))) := by
  have hsub : 1 - t + -d = 1 - (t + d) := by ring
  funext j
  cases j with
  | plus =>
    simp only [update_eq_min, unmarkedMatrix, phaseProfile]
    exact min_eq_left (le_min (by linarith) (by linarith))
  | minus =>
    simp only [update_eq_min, unmarkedMatrix, phaseProfile, hsub]
    rw [min_eq_left (show 1 - (t + d) ≤ b + 3 by linarith),
      min_eq_right (show 1 - (t + d) ≤ t + 3 by linarith)]
  | m =>
    simp only [update_eq_min, unmarkedMatrix, phaseProfile, hsub, add_zero]
    ac_rfl

/-- The rotation word realizes all three scores of the exact physical clock
profile at every length, including the initial profile at length zero. -/
theorem rotation_scores (n : ℕ) :
    scores profile (rotationWord n) = phaseProfile (phase n) (optimalGain n) := by
  induction n with
  | zero => simp [phase, rotationWord, optimalGain, scores, endpointScores, profile]
  | succ n ih =>
    rw [rotationWord, scores_snoc, ih]
    have ht₀ : 0 ≤ phase n := Int.fract_nonneg _
    have ht₁ : phase n ≤ 1 := (Int.fract_lt_one _).le
    have hu₀ : 0 ≤ phase (n + 1) := Int.fract_nonneg _
    have hu₁ : phase (n + 1) ≤ 1 := (Int.fract_lt_one _).le
    rw [phase_succ n] at hu₀ hu₁
    rw [unmarked_update_on_phase _ _ _ ht₀ ht₁ (optimalGain_pos n).le hu₀ hu₁,
      ← phase_succ n]
    rfl

private theorem markScalar_phaseProfile {t b : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hb : b ≤ 1) :
    markScalar (phaseProfile t b) = b := by
  apply le_antisymm
  · exact markScalar_le_m _
  · unfold markScalar
    apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    cases i <;> simp only [phaseProfile, markOffset, add_zero] <;> linarith

theorem rotation_gain (n : ℕ) : gain (rotationWord n) = optimalGain n := by
  rw [gain_eq_markScalar, rotation_scores]
  exact markScalar_phaseProfile (Int.fract_nonneg _) (Int.fract_lt_one _).le
    (optimalGain_le_one n)

@[simp] theorem gain_nil : gain [] = 1 := rotation_gain 0

/-- The exact maximum is attained and strictly positive for every pre-mark
length. For `n = 0` the attaining word is empty and the gain is 1. -/
theorem attained_positive_gain (n : ℕ) :
    0 < optimalGain n ∧ optimalGain n ≤ 1 / ((n : ℝ) + 1) ∧
      (∃ w : List Bool, w.length = n ∧ gain w = optimalGain n) ∧
      ∀ w : List Bool, w.length = n → gain w ≤ optimalGain n := by
  refine ⟨optimalGain_pos n, optimalGain_le_inv n,
    ⟨rotationWord n, rotationWord_length n, rotation_gain n⟩, ?_⟩
  intro w hw
  simpa only [hw] using gain_le_optimal w

private theorem orbitDistance_quadraticInteger (n : ℕ) :
    ∃ a b : ℤ, orbitDistance n = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  let a : ℤ := -(n : ℤ) - round ((n : ℝ) * theta)
  let b : ℤ := n
  have h : (n : ℝ) * theta - round ((n : ℝ) * theta) =
      (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
    simp [a, b, Q61ClosedCircleTransfer.theta]
    ring
  rw [orbitDistance_eq_abs_sub_round, h]
  by_cases hpos : 0 ≤ (a : ℝ) + (b : ℝ) * Real.sqrt 2
  · exact ⟨a, b, abs_of_nonneg hpos⟩
  · refine ⟨-a, -b, ?_⟩
    rw [abs_of_neg (lt_of_not_ge hpos)]
    push_cast
    ring

/-- The exact optimal gain lies in the fixed quadratic integer ring. -/
theorem optimalGain_quadraticInteger (n : ℕ) :
    ∃ a b : ℤ, optimalGain n = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  induction n with
  | zero => exact ⟨1, 0, by simp [optimalGain]⟩
  | succ n ih =>
    rw [optimalGain]
    rcases le_total (optimalGain n) (orbitDistance (n + 1)) with h | h
    · rw [min_eq_left h]
      exact ih
    · rw [min_eq_right h]
      exact orbitDistance_quadraticInteger (n + 1)

end

end Q61DiminishingClock
