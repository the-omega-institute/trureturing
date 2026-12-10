/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/PositiveEnergy
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/PositiveEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Chebyshev, mathlib/module/Mathlib.Analysis.Matrix.Spectrum, mathlib/module/Mathlib.Analysis.Real.Sqrt, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Polynomial bounds for the squared positive parts of real spectra. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial bounds for the squared positive parts of real spectra. -/

open scoped BigOperators
namespace Jadav42427

noncomputable def posSq (x : ℝ) : ℝ := max x 0 ^ 2

theorem posSq_nonneg (x : ℝ) : 0 ≤ posSq x := sq_nonneg _

theorem posSq_mono : Monotone posSq := fun _ _ h =>
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ h) _

theorem posSq_le_sq (x : ℝ) : posSq x ≤ x ^ 2 := by
  rcases le_total x 0 with h | h
  · simpa [posSq, max_eq_right h] using sq_nonneg x
  · simp [posSq, max_eq_left h]

theorem signedSquare_certificate (x : ℝ) :
    |x * |x| - (3/5 : ℝ) * x - (3/10 : ℝ) * x^3| ≤
      1/10 + x^2/8 + x^4/40 := by
  have nonneg_case (y : ℝ) (hy : 0 ≤ y) :
      |y * y - (3/5 : ℝ) * y - (3/10 : ℝ) * y^3| ≤
        1/10 + y^2/8 + y^4/40 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (y^2 - 6*y + 2), sq_nonneg y]
    · nlinarith [sq_nonneg (y^2 - 2),
        mul_nonneg hy (sq_nonneg (y - 4/3)), sq_nonneg y]
  rcases le_total 0 x with h | h
  · simpa only [abs_of_nonneg h] using nonneg_case x h
  · have hs := nonneg_case (-x) (neg_nonneg.mpr h)
    rw [show (-x) * (-x) - (3/5 : ℝ) * (-x) - (3/10 : ℝ) * (-x)^3 =
      -(x * (-x) - (3/5 : ℝ) * x - (3/10 : ℝ) * x^3) by ring, abs_neg] at hs
    rw [abs_of_nonpos h]
    convert hs using 1
    ring

theorem two_posSq (x : ℝ) : 2 * posSq x = x^2 + x * |x| := by
  rcases le_total 0 x with h | h
  · simp only [posSq, max_eq_left h, abs_of_nonneg h]
    ring
  · simp only [posSq, max_eq_right h, abs_of_nonpos h]
    ring

theorem two_negSq (x : ℝ) : 2 * posSq (-x) = x^2 - x * |x| := by
  rw [two_posSq, neg_sq, abs_neg]
  ring

variable {ι : Type*} [Fintype ι]

noncomputable def moment (x : ι → ℝ) (k : ℕ) : ℝ := ∑ i, x i ^ k
noncomputable def energy (x : ι → ℝ) : ℝ := ∑ i, posSq (x i)

theorem twice_energy_bounds (x : ι → ℝ) :
    |2 * energy x - (moment x 2 + (3/5)*moment x 1 + (3/10)*moment x 3)| ≤
        (Fintype.card ι : ℝ)/10 + moment x 2/8 + moment x 4/40 ∧
    |2 * energy (fun i => -x i) -
        (moment x 2 - (3/5)*moment x 1 - (3/10)*moment x 3)| ≤
        (Fintype.card ι : ℝ)/10 + moment x 2/8 + moment x 4/40 := by
  have rhs : (∑ i, (1/10 + (x i)^2/8 + (x i)^4/40 : ℝ)) =
      (Fintype.card ι : ℝ)/10 + moment x 2/8 + moment x 4/40 := by
    simp only [moment, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have h : |∑ i, (x i * |x i| - (3/5 : ℝ) * x i - (3/10 : ℝ) * (x i)^3)| ≤ _ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => signedSquare_certificate (x i))
  rw [rhs] at h
  constructor
  · convert h using 1
    congr 1
    simp only [energy, moment, Finset.mul_sum, two_posSq, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, pow_one]
    ring
  · rw [← abs_neg] at h
    convert h using 1
    congr 1
    simp only [energy, moment, Finset.mul_sum, two_negSq, Finset.sum_sub_distrib, pow_one]
    ring

theorem trace_pow_eq_moment {𝕜 : Type*} [RCLike 𝕜] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    (A^k).trace = (moment hA.eigenvalues k : 𝕜) := by
  calc
    _ = (Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
        ((Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) ^ k)).trace := by
      rw [map_pow, ← hA.spectral_theorem]
    _ = ((Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) ^ k).trace := by
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
        Unitary.coe_star_mul_self, one_mul]
    _ = _ := by simp [Matrix.diagonal_pow, moment]

theorem bound_chain {n lam a l c K ω : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (hwa : lam < Real.sqrt a) (hal : a < l) (hc : 0 ≤ c) (hc1 : c < 1)
    (hlc : l ≤ c * n ^ 2) (hK : 1 / (1 - Real.sqrt c) < K) (hω : K ≤ ω) :
    0 < n - lam ∧ 0 < n - Real.sqrt a ∧ 0 < n - Real.sqrt l ∧
      n / (n - lam) < n / (n - Real.sqrt a) ∧
      n / (n - Real.sqrt a) < n / (n - Real.sqrt l) ∧
      n / (n - Real.sqrt l) < ω := by
  have hs := Real.sqrt_lt_sqrt hc hc1
  rw [Real.sqrt_one] at hs
  have hal' := Real.sqrt_lt_sqrt ha hal
  have hlc' := Real.sqrt_le_sqrt hlc
  rw [Real.sqrt_mul hc, Real.sqrt_sq hn.le] at hlc'
  have hpos : 0 < n - Real.sqrt l := by nlinarith
  have hca : n / (n - Real.sqrt l) ≤ 1 / (1 - Real.sqrt c) := by
    apply (div_le_div_iff₀ hpos (by linarith)).mpr
    nlinarith
  exact ⟨by linarith, by linarith, hpos, div_lt_div_of_pos_left hn (by linarith)
    (by linarith), div_lt_div_of_pos_left hn hpos (by linarith),
    (hca.trans_lt hK).trans_le hω⟩

end Jadav42427
