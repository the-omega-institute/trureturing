/- GID: D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure
   generality: I
   mirror-B: D5/B/S3/Analysis/MeasureTheory/HidaTerminatingMeasure
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.claim; result=D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.result; claim=D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.claim
   digest: Hida’s irrational terminating set is Lebesgue measurable with planar measure zero. -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A countable affine-line cover for terminating positions in Hida's real game. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set

namespace D5.S3.Analysis.MeasureTheory.HidaTerminatingMeasure

/-- The initial positions of Hida's real game with modulus one. -/
def positionDomain : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 < 1}

/-- The ceiling digit of a position with positive second coordinate. -/
def digit (p : ℝ × ℝ) : ℤ :=
  ⌈(1 - p.1) / p.2⌉

/-- The affine update for a fixed wrapping digit. -/
def branch (k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, p.1 + (k : ℝ) * p.2 - 1)

/-- A grouped wrapping step from Theorem 3, with terminal positions fixed. -/
def groupedStep (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 = 0 then p else branch (digit p) p

/-- The author characterizes all-play termination by a finite grouped orbit. -/
def terminatingPositions : Set (ℝ × ℝ) :=
  {p | p ∈ positionDomain ∧ ∃ n : ℕ, (groupedStep^[n] p).2 = 0}

/-- The image of rational pairs in the real plane. -/
def rationalPlane : Set (ℝ × ℝ) :=
  Set.range (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)))

/-- Exclude precisely the image of rational pairs in the real plane. -/
def irrationalTerminatingPositions : Set (ℝ × ℝ) :=
  terminatingPositions \ rationalPlane

/-- The affirmative proposition in Hida's measure question, with completed volume. -/
def claim : Prop :=
  NullMeasurableSet irrationalTerminatingPositions (volume : Measure (ℝ × ℝ)) ∧
    0 < (volume : Measure (ℝ × ℝ)).completion irrationalTerminatingPositions

private theorem groupedStep_mem (p : ℝ × ℝ) (hp : p ∈ positionDomain) (hy : p.2 ≠ 0) :
    groupedStep p ∈ positionDomain := by
  rcases hp with ⟨hy0, hyx, hx1⟩
  have hypos : 0 < p.2 := lt_of_le_of_ne hy0 hy.symm
  have hlo : 1 - p.1 ≤ (digit p : ℝ) * p.2 :=
    (div_le_iff₀ hypos).mp (Int.le_ceil ((1 - p.1) / p.2))
  have hhi : (digit p : ℝ) * p.2 < (1 - p.1) + p.2 := by
    have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((1 - p.1) / p.2)) hypos
    rw [add_mul, div_mul_cancel₀ _ hy, one_mul] at h
    exact h
  unfold groupedStep
  rw [ite_eq_right hy]
  change 0 ≤ p.1 + (digit p : ℝ) * p.2 - 1 ∧
    p.1 + (digit p : ℝ) * p.2 - 1 ≤ p.2 ∧ p.2 < 1
  exact ⟨by linarith only [hlo], by linarith only [hhi], hyx.trans_lt hx1⟩

private abbrev PositiveDigit := {k : ℤ // 0 < k}

private def followWord : List PositiveDigit → (ℝ × ℝ) → ℝ × ℝ
  | [], p => p
  | k :: rest, p => followWord rest (branch k.val p)

private theorem terminating_word (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ positionDomain)
    (hzero : (groupedStep^[n] p).2 = 0) :
    ∃ w : List PositiveDigit, (followWord w p).2 = 0 := by
  induction n generalizing p with
  | zero =>
      exact ⟨[], hzero⟩
  | succ n ih =>
      by_cases hy : p.2 = 0
      · exact ⟨[], hy⟩
      · have hk : 0 < digit p :=
          Int.ceil_pos.mpr (div_pos (sub_pos.mpr hp.2.2) (lt_of_le_of_ne hp.1 (fun h => hy h.symm)))
        rw [Function.iterate_succ_apply] at hzero
        obtain ⟨w, hw⟩ := ih (groupedStep p) (groupedStep_mem p hp hy) hzero
        refine ⟨⟨digit p, hk⟩ :: w, ?_⟩
        change (followWord w (branch (digit p) p)).2 = 0
        simpa only [groupedStep, ite_eq_right hy] using hw

/-- Integer coefficients of the second coordinate, in the order u, v, c. -/
private def coefficients : List PositiveDigit → ℤ × ℤ × ℤ
  | [] => (0, 1, 0)
  | k :: rest =>
      let a := coefficients rest
      (a.2.1, a.1 + k.val * a.2.1, a.2.2 - a.2.1)

private theorem coefficients_sign (w : List PositiveDigit) :
    0 ≤ (coefficients w).1 ∧ 0 < (coefficients w).2.1 := by
  induction w with
  | nil => simp [coefficients]
  | cons k rest ih =>
      change 0 ≤ (coefficients rest).2.1 ∧
        0 < (coefficients rest).1 + k.val * (coefficients rest).2.1
      exact ⟨ih.2.le, add_pos_of_nonneg_of_pos ih.1 (mul_pos k.property ih.2)⟩

private theorem followWord_snd (w : List PositiveDigit) (p : ℝ × ℝ) :
    (followWord w p).2 =
      ((coefficients w).1 : ℝ) * p.1 + ((coefficients w).2.1 : ℝ) * p.2 +
        ((coefficients w).2.2 : ℝ) := by
  induction w generalizing p with
  | nil => simp [followWord, coefficients]
  | cons k rest ih =>
      simp only [followWord, ih, branch, coefficients, Int.cast_add, Int.cast_mul, Int.cast_sub]
      ring

private def affineLine (u v c : ℝ) : Set (ℝ × ℝ) :=
  {p | u * p.1 + v * p.2 + c = 0}

private theorem affineLine_null (u v c : ℝ) (hv : 0 < v) :
    (volume : Measure (ℝ × ℝ)) (affineLine u v c) = 0 := by
  have hlinear : Continuous (fun p : ℝ × ℝ => u * p.1 + v * p.2 + c) :=
    ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)).add continuous_const
  have hclosed : IsClosed (affineLine u v c) := isClosed_eq hlinear continuous_const
  rw [Measure.volume_eq_prod]
  apply Measure.measure_prod_null_of_ae_null hclosed.measurableSet
  apply Filter.Eventually.of_forall
  intro x
  have hsection : Prod.mk x ⁻¹' affineLine u v c ⊆ {-(u * x + c) / v} := by
    intro y hy
    change u * x + v * y + c = 0 at hy
    apply Set.mem_singleton_iff.mpr
    apply (eq_div_iff hv.ne').mpr
    rw [mul_comm y v]
    linarith only [hy]
  exact measure_mono_null hsection (measure_singleton _)

private theorem terminatingPositions_null :
    (volume : Measure (ℝ × ℝ)) terminatingPositions = 0 := by
  let line (w : List PositiveDigit) : Set (ℝ × ℝ) :=
    affineLine ((coefficients w).1 : ℝ) ((coefficients w).2.1 : ℝ)
      ((coefficients w).2.2 : ℝ)
  have hcover : terminatingPositions ⊆ ⋃ w, line w := by
    rintro p ⟨hp, n, hn⟩
    obtain ⟨w, hw⟩ := terminating_word n p hp hn
    refine Set.mem_iUnion.mpr ⟨w, ?_⟩
    change ((coefficients w).1 : ℝ) * p.1 + ((coefficients w).2.1 : ℝ) * p.2 +
      ((coefficients w).2.2 : ℝ) = 0
    rw [← followWord_snd w p]
    exact hw
  refine measure_mono_null hcover (measure_iUnion_null ?_)
  intro w
  exact affineLine_null _ _ _ (Int.cast_pos.mpr (coefficients_sign w).2)

private theorem measurable_and_zero :
    NullMeasurableSet irrationalTerminatingPositions (volume : Measure (ℝ × ℝ)) ∧
      (volume : Measure (ℝ × ℝ)).completion irrationalTerminatingPositions = 0 := by
  have hnull : (volume : Measure (ℝ × ℝ)) irrationalTerminatingPositions = 0 :=
    measure_mono_null Set.sdiff_subset terminatingPositions_null
  exact ⟨NullMeasurableSet.of_null hnull, by
    rw [Measure.completion_apply]
    exact hnull⟩

/-- Hida's set has zero completed planar volume, refuting positive measure. -/
theorem result : ¬ claim := by
  unfold claim
  rintro ⟨_, hpos⟩
  rw [measurable_and_zero.2] at hpos
  exact (lt_irrefl 0) hpos

end D5.S3.Analysis.MeasureTheory.HidaTerminatingMeasure
