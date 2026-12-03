/- GID: D5/S3/Observer/Conditioning/PhaseApertureStability
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/PhaseApertureStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first two circular moments provide a global angular-center stability bound and characterize equality by endpoint support after tilting away from one phase. -/
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace D5.S3.Observer.Conditioning.PhaseApertureStability

structure CircleLaw (ι : Type*) [Fintype ι] where
  x : ι → ℝ
  y : ι → ℝ
  w : ι → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  circle : ∀ i, (x i) ^ 2 + (y i) ^ 2 = 1

variable {ι : Type*} [Fintype ι]

def avg (P : CircleLaw ι) (f : ι → ℝ) := ∑ i, P.w i * f i

def tiltMass (P : CircleLaw ι) (a b : ℝ) :=
  2 - 2 * a * avg P P.x - 2 * b * avg P P.y

def tiltX (P : CircleLaw ι) (a b : ℝ) :=
  2 * avg P P.x - a * (avg P (fun i => P.x i ^ 2 - P.y i ^ 2) + 1) -
    b * avg P (fun i => 2 * P.x i * P.y i)

def tiltY (P : CircleLaw ι) (a b : ℝ) :=
  2 * avg P P.y - a * avg P (fun i => 2 * P.x i * P.y i) -
    b * (1 - avg P (fun i => P.x i ^ 2 - P.y i ^ 2))

private def distSq (x y a b : ℝ) := (x - a) ^ 2 + (y - b) ^ 2

private theorem expanded (P : CircleLaw ι) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (∑ i, P.w i * distSq (P.x i) (P.y i) a b) = tiltMass P a b ∧
    (∑ i, P.w i * distSq (P.x i) (P.y i) a b * P.x i) = tiltX P a b ∧
    (∑ i, P.w i * distSq (P.x i) (P.y i) a b * P.y i) = tiltY P a b := by
  have g (i : ι) : distSq (P.x i) (P.y i) a b = 2 - 2*a*P.x i - 2*b*P.y i := by
    unfold distSq
    linear_combination P.circle i + h
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ∑ i, (2 * P.w i - 2*a*(P.w i*P.x i) - 2*b*(P.w i*P.y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [g]
        ring
      _ = _ := by simp only [tiltMass, avg, Finset.sum_sub_distrib, ← Finset.mul_sum, P.total, mul_one]
  · calc
      _ = ∑ i, (2 * (P.w i * P.x i) - a * (P.w i * (P.x i^2-P.y i^2) + P.w i) -
          b * (P.w i * (2*P.x i*P.y i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [g]
        linear_combination -a * P.w i * P.circle i
      _ = _ := by simp only [tiltX, avg, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_add_distrib, P.total]
  · calc
      _ = ∑ i, (2 * (P.w i * P.y i) - a * (P.w i * (2*P.x i*P.y i)) -
          b * (P.w i - P.w i * (P.x i^2-P.y i^2))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [g]
        linear_combination -b * P.w i * P.circle i
      _ = _ := by simp only [tiltY, avg, Finset.sum_sub_distrib, ← Finset.mul_sum, P.total]

/-- A positive moment certificate controls the squared deviation of every admissible unit center.
Equality holds just when all positive-mass phases except the tilting phase lie at threshold. -/
theorem sharp_center_bound (P : CircleLaw ι) (a b e f t c d s : ℝ)
    (anchor : a^2 + b^2 = 1) (winner : e^2 + f^2 = 1) (trial : c^2 + d^2 = 1)
    (positive : 0 < t) (mass : 0 < tiltMass P a b)
    (mx : tiltX P a b = tiltMass P a b * t * e)
    (my : tiltY P a b = tiltMass P a b * t * f)
    (cover : ∀ i, 0 < P.w i → s ≤ c * P.x i + d * P.y i) :
    t / 2 * ((c-e)^2 + (d-f)^2) ≤ t-s ∧
    (t / 2 * ((c-e)^2 + (d-f)^2) = t-s ↔
      ∀ i, 0 < P.w i → (P.x i = a ∧ P.y i = b) ∨ c * P.x i + d * P.y i = s) ∧
    (t ≤ s → c=e ∧ d=f) := by
  classical
  let w (i : ι) := P.w i * distSq (P.x i) (P.y i) a b
  let r (i : ι) := c * P.x i + d * P.y i - s
  obtain ⟨hm, hx, hy⟩ := expanded P a b anchor
  have total : (∑ i, w i * r i) =
      tiltMass P a b * ((t-s) - t/2*((c-e)^2+(d-f)^2)) := by
    calc
      _ = ∑ i, (c*(w i*P.x i)+d*(w i*P.y i)-s*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [r]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, w, hm, hx, hy, mx, my]
        linear_combination (tiltMass P a b*t/2) * trial + (tiltMass P a b*t/2) * winner
  have nonneg (i : ι) : 0 ≤ w i * r i := by
    by_cases h : 0 < P.w i
    · exact mul_nonneg (mul_nonneg h.le (by dsimp [distSq]; positivity)) (sub_nonneg.mpr (cover i h))
    · have zero := le_antisymm (le_of_not_gt h) (P.nonneg i)
      simp [w,zero]
  have lo := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => nonneg i)
  rw [total] at lo
  have gap := nonneg_of_mul_nonneg_right lo mass
  refine ⟨by linarith, ?_, ?_⟩
  · constructor
    · intro eq i wi
      have sum0 : ∑ i, w i*r i = 0 := by rw [total]; rw [eq]; ring
      have zi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp sum0 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp zi with hw|hr
      · have hd := (mul_eq_zero.mp hw).resolve_left wi.ne'
        left
        dsimp [distSq] at hd
        constructor <;> nlinarith [sq_nonneg (P.x i-a), sq_nonneg (P.y i-b)]
      · exact Or.inr (sub_eq_zero.mp hr)
    · intro support
      have zeros (i : ι) : w i*r i=0 := by
        by_cases h : 0<P.w i
        · rcases support i h with ⟨hx,hy⟩|eq
          · simp [w,distSq,hx,hy]
          · simp [r,eq]
        · have z := le_antisymm (le_of_not_gt h) (P.nonneg i)
          simp [w,z]
      have sum0 : ∑ i, w i*r i = 0 := by simp [zeros]
      rw [total] at sum0
      linarith [(mul_eq_zero.mp sum0).resolve_left mass.ne']
  · intro hs
    have zero : (c-e)^2+(d-f)^2 ≤ 0 := by
      by_contra! h
      linarith [mul_pos (half_pos positive) h]
    have hx : (c-e)^2 = 0 := le_antisymm (by linarith only [zero, sq_nonneg (d-f)]) (sq_nonneg _)
    have hy : (d-f)^2 = 0 := le_antisymm (by linarith only [zero, sq_nonneg (c-e)]) (sq_nonneg _)
    exact ⟨sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp hx), sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp hy)⟩

end D5.S3.Observer.Conditioning.PhaseApertureStability
