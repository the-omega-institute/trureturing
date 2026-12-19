/- GID: D5/S3/Geometry/FixedPoint/StrictBoxFaceZero
   generality: G
   mirror-B: D5/B/S3/Geometry/FixedPoint/StrictBoxFaceZero
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A continuous vector field strict on opposite cube faces has an interior zero. -/

import D5.S3.Geometry.FixedPoint.Brouwer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CFMPBoxExistence
noncomputable section
open scoped BigOperators

abbrev Cube (n : ℕ) := {x : Fin n → ℝ // ∀ i, x i ∈ Set.Icc 0 1}

-- A cube is a retract of a containing simplex; no affine equivalence is claimed.
/-- Cube retraction extracted from the admitted FourCycleExistence proof. -/
private theorem cube_fixed_point (n : ℕ) (f : Cube n → Cube n)
    (hf : Continuous f) : ∃ x, f x = x := by
  let m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by dsimp [m]; positivity
  let up : Cube n → stdSimplex ℝ (Fin (n+1)) := fun x =>
    ⟨Fin.cons (1 - ∑ i, x.1 i / m) (fun i => x.1 i / m), by
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          have hsum : ∑ i, x.1 i ≤ (n : ℝ) := by
            calc
              ∑ i, x.1 i ≤ ∑ _i : Fin n, (1 : ℝ) :=
                Finset.sum_le_sum (fun i _ => (x.2 i).2)
              _ = (n : ℝ) := by simp
          rw [← Finset.sum_div]
          have hdiv : (∑ i, x.1 i) / m ≤ 1 :=
            (div_le_one hm).2 (by dsimp [m]; linarith)
          linarith
        · simpa only [Fin.cons_succ] using div_nonneg (x.2 j).1 hm.le
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring⟩
  let down : stdSimplex ℝ (Fin (n+1)) → Cube n := fun y =>
    ⟨fun i => max 0 (min 1 (m * y.1 i.succ)), fun i =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hdownup : ∀ x, down (up x) = x := by
    intro x
    apply Subtype.ext
    funext i
    change max 0 (min 1 (m * (x.1 i / m))) = x.1 i
    have heq : m * (x.1 i / m) = x.1 i  := by field_simp [hm.ne']
    rw [heq, min_eq_right (x.2 i).2, max_eq_right (x.2 i).1]
  have hcoord : ∀ i, Continuous (fun x : Cube n => x.1 i) := by
    intro i
    exact (continuous_apply i).comp continuous_subtype_val
  have hup : Continuous up := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous (fun x : Cube n => 1 - ∑ i, x.1 i / m)
      exact continuous_const.sub (continuous_finsetSum _
        (fun i _ => (hcoord i).div_const m))
    · change Continuous (fun x : Cube n => x.1 j / m)
      exact (hcoord j).div_const m
  have hdown : Continuous down := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun y : stdSimplex ℝ (Fin (n+1)) =>
      max 0 (min 1 (m * y.1 i.succ)))
    exact continuous_const.max (continuous_const.min
      (continuous_const.mul ((continuous_apply i.succ).comp continuous_subtype_val)))
  obtain ⟨y, hy⟩ := D5.S3.Geometry.FixedPoint.Brouwer
    ⟨n+1, Nat.succ_pos n⟩ (up ∘ f ∘ down) (hup.comp (hf.comp hdown))
  refine ⟨down y, ?_⟩
  have h := congrArg down hy
  change down (up (f (down y))) = down y at h
  rwa [hdownup] at h

-- Boundary signs exclude both clamp-active cases before cancellation.
private theorem clamp_fixed_zero (t v : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hfix : max 0 (min 1 (t + v)) = t)
    (hlo : t = 0 → 0 < v) (hhi : t = 1 → v < 0) :
    0 < t ∧ t < 1 ∧ v = 0 := by
  have ht0 : 0 < t := by
    by_contra h
    have heq : t = 0 := le_antisymm (le_of_not_gt h) ht.1
    have hv := hlo heq
    have hp : 0 < min 1 (t + v) := lt_min (by norm_num) (by linarith)
    have hp' := hp.trans_le (le_max_right 0 (min 1 (t + v)))
    rw [hfix] at hp'
    linarith
  have ht1 : t < 1 := by
    by_contra h
    have heq : t = 1 := le_antisymm ht.2 (le_of_not_gt h)
    have hv := hhi heq
    have hp : max 0 (min 1 (t + v)) < 1 :=
      max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))
    rw [hfix] at hp
    linarith
  have hmin : min 1 (t + v) = t := by
    by_cases h : 0 ≤ min 1 (t + v)
    · rwa [max_eq_right h] at hfix
    · rw [max_eq_left (le_of_not_ge h)] at hfix
      linarith
  have hsum : t + v = t := by
    by_cases h : t + v ≤ 1
    · rwa [min_eq_right h] at hmin
    · rw [min_eq_left (le_of_not_ge h)] at hmin
      linarith
  exact ⟨ht0, ht1, by linarith⟩


theorem strict_face_zero (n : ℕ) (F : Cube n → Fin n → ℝ)
    (hc : ∀ i, Continuous (fun x => F x i))
    (hlo : ∀ x i, x.1 i = 0 → 0 < F x i)
    (hhi : ∀ x i, x.1 i = 1 → F x i < 0) :
    ∃ x, ∀ i, 0 < x.1 i ∧ x.1 i < 1 ∧ F x i = 0 := by
  let G : Cube n → Cube n := fun x =>
    ⟨fun i => max 0 (min 1 (x.1 i + F x i)),
      fun _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hG : Continuous G := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min
      (((continuous_apply i).comp continuous_subtype_val).add (hc i)))
  obtain ⟨x, hx⟩ := cube_fixed_point n G hG
  refine ⟨x, fun i => clamp_fixed_zero _ _ (x.2 i) ?_ (hlo x i) (hhi x i)⟩
  exact congrArg (fun z : Cube n => z.1 i) hx
end
end CFMPBoxExistence
