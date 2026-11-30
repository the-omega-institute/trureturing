/- GID: D5/S3/Geometry/Distances/SignedRootMargin
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/SignedRootMargin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separated signed coordinate pairs force a quantitative squared-distance bound. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.Distances.SignedRootMargin

/-- A common lower bound on the absolute values of all two-coordinate signed sums. -/
def HasMargin {n : ℕ} (x : Fin n → ℝ) (g : ℝ) : Prop :=
  ∀ i j, i ≠ j → g ≤ |x i + x j| ∧ g ≤ |x i - x j|

private theorem separated_abs {a b g : ℝ} (order : |a| ≤ |b|)
    (plus : g ≤ |b + a|) (minus : g ≤ |b - a|) : |a| + g ≤ |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at order ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ b-a)] at minus
    linarith
  · rw [abs_of_nonneg ha, abs_of_nonpos hb] at order ⊢
    rw [abs_of_nonpos (by linarith : b+a ≤ 0)] at plus
    linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb] at order ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ b+a)] at plus
    linarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb] at order ⊢
    rw [abs_of_nonpos (by linarith : b-a ≤ 0)] at minus
    linarith

/-- The squared displacement from the evenly spaced profile fits in the excess squared norm.
The evenly spaced profile itself has the claimed margin. -/
theorem margin_stability {n : ℕ} (x : Fin (n+1) → ℝ) {g : ℝ} (hg : 0 ≤ g)
    (h : HasMargin x g) :
    (∃ σ : Equiv.Perm (Fin (n+1)), Monotone (fun i => |x (σ i)|) ∧
      ∑ i, ((|x (σ i)| - (i.val : ℝ)*g)^2 + ((i.val : ℝ)*g)^2) ≤ ∑ i, x i ^ 2) ∧
    HasMargin (fun i : Fin (n+1) => (i.val : ℝ)*g) g := by
  constructor
  · let f : Fin (n+1) → ℝ := fun i => |x i|
    let σ := Tuple.sort f
    have sorted : Monotone (f ∘ σ) := Tuple.monotone_sort f
    refine ⟨σ, sorted, ?_⟩
    have profile (i : Fin (n+1)) : (i.val : ℝ)*g ≤ f (σ i) := by
      induction i using Fin.induction with
      | zero => simp [f]
      | succ i ih =>
        have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
        obtain ⟨hp, hm⟩ := h (σ i.succ) (σ i.castSucc) (fun e => lt.ne (σ.injective e.symm))
        have gap := separated_abs (sorted lt.le) hp hm
        change (i.succ.val : ℝ)*g ≤ |x (σ i.succ)|
        change (i.val : ℝ)*g ≤ |x (σ i.castSucc)| at ih
        change |x (σ i.castSucc)| + g ≤ |x (σ i.succ)| at gap
        rw [Fin.val_succ, Nat.cast_succ, add_mul, one_mul]
        linarith
    calc
      _ ≤ ∑ i, (x (σ i))^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := profile i
        change (i.val : ℝ)*g ≤ |x (σ i)| at hi
        have nonneg : 0 ≤ (i.val : ℝ)*g := mul_nonneg (Nat.cast_nonneg _) hg
        nlinarith [mul_nonneg nonneg (sub_nonneg.mpr hi), sq_abs (x (σ i))]
      _ = _ := Equiv.sum_comp σ (fun i => x i^2)
  · intro i j hij
    have diff (a b : Fin (n+1)) (hlt : a < b) : g ≤ (b.val : ℝ)*g-(a.val : ℝ)*g := by
      have hstep : a.val+1 ≤ b.val := hlt
      have hreal : (a.val : ℝ)+1 ≤ b.val := by exact_mod_cast hstep
      nlinarith [mul_nonneg (sub_nonneg.mpr hreal) hg]
    have ai : 0 ≤ (i.val : ℝ)*g := mul_nonneg (Nat.cast_nonneg _) hg
    have aj : 0 ≤ (j.val : ℝ)*g := mul_nonneg (Nat.cast_nonneg _) hg
    rcases lt_or_gt_of_ne hij with hi | hi
    · have hd := diff i j hi
      exact ⟨le_trans (by linarith) (le_abs_self _), le_trans hd (by rw [abs_sub_comm]; exact le_abs_self _)⟩
    · have hd := diff j i hi
      exact ⟨le_trans (by linarith) (le_abs_self _), le_trans hd (le_abs_self _)⟩

end D5.S3.Geometry.Distances.SignedRootMargin
