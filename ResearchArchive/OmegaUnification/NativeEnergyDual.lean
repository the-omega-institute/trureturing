import NativePrimeEnergy

namespace NativeWords
open Filter NativeFive
noncomputable section

theorem energy_complement (p q : Quaternion ℝ)
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    fourEnergy p = fourEnergy q ↔ p.re^2 = q.re^2 ∨ p.re^2 + q.re^2 = 1 := by
  rw [energy_identity,energy_identity,hp,hq]
  have hf : 64*p.re^2*(1-p.re^2) - 64*q.re^2*(1-q.re^2) =
      64*((p.re^2-q.re^2)*(1-(p.re^2+q.re^2))) := by ring
  rw [← sub_eq_zero,hf,mul_eq_zero,mul_eq_zero]
  simp only [sub_eq_zero,show (64:ℝ) ≠ 0 by norm_num,false_or]
  exact or_congr_right eq_comm

theorem energy_deficit (p : Quaternion ℝ) (hp : Quaternion.normSq p = 1) :
    16 - fourEnergy p = 64 * (p.re^2-1/2)^2 := by
  rw [energy_identity,hp]
  ring

theorem inverse_bound (p q : Quaternion ℝ)
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    64 * min |p.re^2-q.re^2| |p.re^2+q.re^2-1| ^ 2 ≤ |fourEnergy p - fourEnergy q| := by
  have hf : fourEnergy p - fourEnergy q =
      -64*((p.re^2-q.re^2)*(p.re^2+q.re^2-1)) := by
    rw [energy_identity,energy_identity,hp,hq]
    ring
  rw [hf,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<64),sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (by norm_num)

theorem inverse_outer (p q : Quaternion ℝ)
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1)
    (ap : 3/4 ≤ p.re^2) (aq : 3/4 ≤ q.re^2) :
    32 * |p.re^2-q.re^2| ≤ |fourEnergy p - fourEnergy q| := by
  have hf : fourEnergy p - fourEnergy q =
      -64*((p.re^2-q.re^2)*(p.re^2+q.re^2-1)) := by
    rw [energy_identity,energy_identity,hp,hq]
    ring
  rw [hf,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<64),
    abs_of_nonneg (show 0 ≤ p.re^2+q.re^2-1 by linarith)]
  linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ p.re^2+q.re^2-1 by linarith)
    (abs_nonneg (p.re^2-q.re^2))]

theorem dual_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) (q : ℕ → Quaternion ℝ)
    (h : ∀ᶠ n in atTop, Quaternion.normSq (q n) = 1 ∧
      ((q n).re^2 = (primeArc (residual S k n)).re^2 ∨
       (q n).re^2 + (primeArc (residual S k n)).re^2 = 1)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, fourEnergy (q n) ≤ C * windowRate n ^ 2)
      ↔ RiemannHypothesis := by
  rw [← energy_iff_rh S k (fun n => primeArc (residual S k n))
    (Eventually.of_forall fun n => ⟨primeArc_unit _,rfl⟩)]
  refine exists_congr fun C => and_congr_right fun _ => eventually_congr ?_
  filter_upwards [h] with n hn
  rw [(energy_complement _ _ hn.1 (primeArc_unit _)).mpr hn.2]

#print axioms dual_iff_rh
#print axioms energy_complement
#print axioms energy_deficit
#print axioms inverse_bound
#print axioms inverse_outer
end
end NativeWords
