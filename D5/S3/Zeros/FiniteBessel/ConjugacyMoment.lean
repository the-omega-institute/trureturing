/- GID: D5/S3/Zeros/FiniteBessel/ConjugacyMoment
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/ConjugacyMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite conjugacy average bound from an orthogonal conjugate family. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section
open Classical Finset Complex
namespace FiniteBesselMoment
variable {G J : Type} [Group G] [Fintype G] [Fintype J]

def conjMean (f : G → ℂ) (s : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g * s * g⁻¹)

private theorem conjMean_pull (f : G → ℂ) (a : G) :
    conjMean (fun s ↦ f (a * s * a⁻¹)) = conjMean f := by
  funext s
  unfold conjMean
  congr 1
  simpa only [mul_assoc, mul_inv_rev] using
    (Equiv.mulLeft a).sum_comp (fun g : G ↦ f (g * s * g⁻¹))

private theorem conjMean_sum (f : J → G → ℂ) :
    conjMean (fun s ↦ ∑ j, f j s) = fun s ↦ ∑ j, conjMean (f j) s := by
  funext s
  simp only [conjMean, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem conjMean_l2_contract (f : G → ℂ) :
    ∑ s, ‖conjMean f s‖ ^ 2 ≤ ∑ s, ‖f s‖ ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpoint (s : G) : ‖conjMean f s‖ ^ 2 ≤
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f (g * s * g⁻¹)‖ ^ 2 := by
    have hnorm := norm_sum_le (univ : Finset G) (fun g ↦ f (g * s * g⁻¹))
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := (univ : Finset G)) (f := fun g ↦ ‖f (g * s * g⁻¹)‖)
    simp only [Finset.card_univ] at hcs
    have hsq : ‖∑ g : G, f (g * s * g⁻¹)‖ ^ 2 ≤
        (Fintype.card G : ℝ) * ∑ g : G, ‖f (g * s * g⁻¹)‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _ ↦ norm_nonneg _))).2 hnorm |>.trans hcs
    simp only [conjMean, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    apply (mul_le_mul_of_nonneg_left hsq (sq_nonneg ((Fintype.card G : ℝ)⁻¹))).trans
    exact le_of_eq (by field_simp; ring)
  calc
    _ ≤ ∑ s : G, (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f (g * s * g⁻¹)‖ ^ 2 :=
      sum_le_sum (fun s _ ↦ hpoint s)
    _ = ∑ s : G, ‖f s‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [(MulAut.conj _).sum_comp]
      simp [hn.ne', ← mul_assoc]

/-- The conjugate family is in the same actual group and has no independently chosen characters. -/
theorem norm_sq_conjMean_le_of_orthogonal_conjugates (f : G → ℂ) (c : J → G)
    (horth : ∀ j k : J, j ≠ k →
      ∑ s : G, star (f (c j * s * (c j)⁻¹)) * f (c k * s * (c k)⁻¹) = 0) :
    (Fintype.card J : ℝ) * (∑ s : G, ‖conjMean f s‖ ^ 2) ≤ ∑ s : G, ‖f s‖ ^ 2 := by
  by_cases hj : Fintype.card J = 0
  · simp [hj, sum_nonneg (fun _ _ ↦ sq_nonneg _)]
  have hjpos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Nat.pos_of_ne_zero hj
  let F : G → ℂ := fun s ↦ ∑ j : J, f (c j * s * (c j)⁻¹)
  have hmean : conjMean F = fun s ↦ (Fintype.card J : ℂ) * conjMean f s := by
    rw [show F = fun s ↦ ∑ j : J, f (c j * s * (c j)⁻¹) from rfl, conjMean_sum]
    simp only [conjMean_pull, sum_const, card_univ, nsmul_eq_mul]
  have henergy : ∑ s : G, ‖F s‖ ^ 2 =
      (Fintype.card J : ℝ) * ∑ s : G, ‖f s‖ ^ 2 := by
    have hc : ∑ s : G, star (F s) * F s =
        (Fintype.card J : ℂ) * ∑ s : G, star (f s) * f s := by
      simp only [F, star_sum, sum_mul, mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      have hdiag (j : J) :
          (∑ k : J, ∑ s : G,
            star (f (c j * s * (c j)⁻¹)) * f (c k * s * (c k)⁻¹)) =
          ∑ s : G, star (f s) * f s := by
        rw [Finset.sum_eq_single j]
        · exact (MulAut.conj (c j)).sum_comp _
        · intro k _ hkj; exact horth j k (Ne.symm hkj)
        · simp
      simp_rw [hdiag]
      simp
    have hre := congrArg Complex.re hc
    simpa only [map_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, RCLike.star_def, Complex.conj_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] using hre
  have h := conjMean_l2_contract F
  rw [hmean, henergy] at h
  simp only [norm_mul, Complex.norm_natCast, mul_pow, ← Finset.mul_sum] at h
  nlinarith [sum_nonneg (fun s : G _ ↦ sq_nonneg ‖conjMean f s‖)]
end FiniteBesselMoment
