/- GID: D5/S3/Observer/Conditioning/WeightedMedianAngularStability
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/WeightedMedianAngularStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite weighted absolute-error loss has sharp one-sided growth at its pivot, and the pivot uniquely minimizes it exactly when both outward slopes are positive. -/
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace D5.S3.Observer.Conditioning.WeightedMedianAngularStability

def loss {ι : Type*} [Fintype ι] (r w : ι → ℝ) (x : ℝ) :=
  ∑ i, w i * |x - r i|

def rightSlope {ι : Type*} [Fintype ι] (r w : ι → ℝ) (x : ℝ) :=
  ∑ i, w i * (if r i ≤ x then (1 : ℝ) else -1)

def leftSlope {ι : Type*} [Fintype ι] (r w : ι → ℝ) (x : ℝ) :=
  rightSlope (fun i => -r i) w (-x)

private lemma component (t x d : ℝ) (hd : 0 ≤ d) :
    (if t ≤ x then (1 : ℝ) else -1) * d ≤ |x + d - t| - |x - t| := by
  by_cases h : t ≤ x
  · rw [ite_eq_left h, abs_of_nonneg (show 0 ≤ x + d - t by linarith), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · rw [ite_eq_right h, abs_of_nonpos (by linarith : x - t ≤ 0)]
    linarith [neg_le_abs (x + d - t)]

private lemma component_exact (t x d : ℝ) (hd : 0 ≤ d) (h : t ≤ x ∨ x + d ≤ t) :
    (if t ≤ x then (1 : ℝ) else -1) * d = |x + d - t| - |x - t| := by
  by_cases left : t ≤ x
  · rw [ite_eq_left left, abs_of_nonneg (by linarith : 0 ≤ x + d - t), abs_of_nonneg (sub_nonneg.mpr left)]
    ring
  · have stay : x + d ≤ t := h.resolve_left left
    rw [ite_eq_right left, abs_of_nonpos (by linarith : x + d - t ≤ 0), abs_of_nonpos (by linarith : x - t ≤ 0)]
    ring

private lemma gap {ι : Type*} (r : ι → ℝ) (s : Finset ι) (x : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ i ∈ s, r i ≤ x ∨ x + e ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨e, he, ok⟩ := ih
    let d := if r j ≤ x then e else min e (r j - x)
    have hd : 0 < d := by dsimp [d]; split_ifs with h <;> simp_all
    have de : d ≤ e := by dsimp [d]; split_ifs <;> simp
    refine ⟨d, hd, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · by_cases h : r i ≤ x
      · exact Or.inl h
      · exact Or.inr (by dsimp [d]; rw [ite_eq_right h]; linarith [min_le_right e (r i - x)])
    · exact (ok i h).imp_right (fun h' => by linarith)

private lemma ray {ι : Type*} [Fintype ι] (r w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ℝ) :
    (∀ d : ℝ, 0 ≤ d → rightSlope r w x * d ≤ loss r w (x + d) - loss r w x) ∧
    ∃ e : ℝ, 0 < e ∧ ∀ d : ℝ, 0 ≤ d → d ≤ e → rightSlope r w x * d = loss r w (x + d) - loss r w x := by
  have sums (d : ℝ) : loss r w (x + d) - loss r w x =
      ∑ i, w i * (|x + d - r i| - |x - r i|) := by simp only [loss, mul_sub, Finset.sum_sub_distrib]
  have slopes (d : ℝ) : rightSlope r w x * d =
      ∑ i, w i * ((if r i ≤ x then (1 : ℝ) else -1) * d) := by simp only [rightSlope, Finset.sum_mul, mul_assoc]
  constructor
  · intro d hd
    rw [sums, slopes]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (component (r i) x d hd) (hw i))
  · obtain ⟨e, he, h⟩ := gap r Finset.univ x
    refine ⟨e, he, fun d hd de => ?_⟩
    rw [sums, slopes]
    exact Finset.sum_congr rfl (fun i hi => congrArg (w i * ·)
      (component_exact (r i) x d hd ((h i hi).imp_right (fun h' => by linarith))))

private lemma reflect_loss {ι : Type*} [Fintype ι] (r w : ι → ℝ) (x : ℝ) :
    loss (fun i => -r i) w (-x) = loss r w x := by
  unfold loss
  apply Finset.sum_congr rfl
  intro i _
  rw [show -x - -r i = -(x - r i) by ring, abs_neg]

/-- The two outward slopes bound the whole two rays and are both attained on a common neighborhood.
The pivot is a strict global minimizer exactly when each of those slopes is positive. -/
theorem sharp_median {ι : Type*} [Fintype ι] (r w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ℝ) :
    (∀ d : ℝ, 0 ≤ d → rightSlope r w x * d ≤ loss r w (x + d) - loss r w x ∧
      leftSlope r w x * d ≤ loss r w (x - d) - loss r w x) ∧
    (∃ e : ℝ, 0 < e ∧ ∀ d : ℝ, 0 ≤ d → d ≤ e →
      rightSlope r w x * d = loss r w (x + d) - loss r w x ∧
      leftSlope r w x * d = loss r w (x - d) - loss r w x) ∧
    ((∀ y : ℝ, y ≠ x → loss r w x < loss r w y) ↔ 0 < rightSlope r w x ∧ 0 < leftSlope r w x) := by
  obtain ⟨right, er, hr, localR⟩ := ray r w hw x
  obtain ⟨left, el, hl, localL⟩ := ray (fun i => -r i) w hw (-x)
  have flip (d : ℝ) : loss (fun i => -r i) w (-x + d) = loss r w (x - d) := by
    rw [show -x + d = -(x - d) by ring, reflect_loss]
  simp only [flip, reflect_loss] at left localL
  let e := min er el
  have he : 0 < e := lt_min hr hl
  have low (d : ℝ) (hd : 0 ≤ d) := And.intro (right d hd) (left d hd)
  have exactNear (d : ℝ) (hd : 0 ≤ d) (de : d ≤ e) := And.intro
    (localR d hd (de.trans (min_le_left _ _))) (localL d hd (de.trans (min_le_right _ _)))
  refine ⟨low, ⟨e, he, exactNear⟩, ?_⟩
  constructor
  · intro unique
    obtain ⟨R, L⟩ := exactNear e he.le le_rfl
    have rpos := unique (x + e) (by linarith)
    have lpos := unique (x - e) (by linarith)
    exact ⟨pos_of_mul_pos_left (by linarith : 0 < rightSlope r w x * e) he.le,
      pos_of_mul_pos_left (by linarith : 0 < rightSlope (fun i => -r i) w (-x) * e) he.le⟩
  · rintro ⟨rpos, lpos⟩ y h
    rcases lt_or_gt_of_ne h with lt | gt
    · have bound := (low (x - y) (by linarith)).2
      rw [show x - (x - y) = y by ring] at bound
      change 0 < rightSlope (fun i => -r i) w (-x) at lpos
      linarith [mul_pos lpos (sub_pos.mpr lt)]
    · have bound := (low (y - x) (by linarith)).1
      rw [show x + (y - x) = y by ring] at bound
      linarith [mul_pos rpos (sub_pos.mpr gt)]

end D5.S3.Observer.Conditioning.WeightedMedianAngularStability
