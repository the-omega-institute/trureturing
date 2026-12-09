/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressFilters
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressFilters
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Whole Hilbert space complex collars and shifted heat shell filters. -/

import D5.S3.Quantum.Analysis.DiagonalHeat
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic

/-! Complex coefficients extend DiagonalHeat by their real and imaginary parts.
The energy grading may have arbitrary multiplicity on an infinite Hilbert space.
The finite DFT has its native negative selecting sign and positive collar sign. -/

noncomputable section
open scoped lp InnerProductSpace ComplexOrder NNReal ENNReal
namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters
open D5.S3.Quantum.Analysis.DiagonalHeat
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def complexMultiplier (b : HilbertBasis ι ℂ H) (a : ι → ℂ) (M : ℝ≥0)
    (ha : ∀ i, ‖a i‖ ≤ M) : H →L[ℂ] H :=
  multiplier b (fun i => (a i).re) M (fun i => (Complex.abs_re_le_norm _).trans (ha i)) +
    Complex.I • multiplier b (fun i => (a i).im) M
      (fun i => (Complex.abs_im_le_norm _).trans (ha i))

theorem complex_multiplier_coeff (b : HilbertBasis ι ℂ H) (a : ι → ℂ) (M : ℝ≥0)
    (ha : ∀ i, ‖a i‖ ≤ M) (x : H) (i : ι) :
    b.repr (complexMultiplier b a M ha x) i = a i * b.repr x i := by
  simp only [complexMultiplier, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    map_add, map_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    multiplier_coeff, smul_eq_mul]
  calc
    _ = ((a i).re + (a i).im * Complex.I) * b.repr x i := by ring
    _ = _ := by rw [Complex.re_add_im]

private theorem coeff_norm_bound (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (a : ι → ℂ) (M : ℝ≥0) (hc : ∀ x i, b.repr (A x) i = a i * b.repr x i)
    (ha : ∀ i, ‖a i‖ ≤ M) : ‖A‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ M.coe_nonneg
  intro x
  calc
    ‖A x‖ = ‖b.repr (A x)‖ := (b.repr.norm_map _).symm
    _ ≤ ‖(M : ℂ) • b.repr x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      simp only [hc, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg M.coe_nonneg]
      exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
    _ = (M : ℝ) * ‖x‖ := by
      rw [lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
      simp

private theorem heat_coeff_bound {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (energy : ι → ℕ) (J : ℕ) [NeZero J] (j : ZMod J) (i : ι) :
    ‖(q : ℂ) ^ energy i * ZMod.stdAddChar (j * (energy i : ZMod J))‖ ≤ (1 : ℝ≥0) := by
  simp only [norm_mul, norm_pow, AddChar.norm_apply, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hq]
  exact pow_le_one₀ hq hq1

def collar (b : HilbertBasis ι ℂ H) (energy : ι → ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) {J : ℕ} [NeZero J] (j : ZMod J) : H →L[ℂ] H :=
  complexMultiplier b (fun i => (q : ℂ) ^ energy i * ZMod.stdAddChar (j * (energy i : ZMod J)))
    1 (heat_coeff_bound hq hq1 energy J j)

def shell (b : HilbertBasis ι ℂ H) (energy : ι → ℕ) (e : ℕ) : H →L[ℂ] H :=
  multiplier b (fun i => if energy i = e then 1 else 0) 1 (fun i => by split_ifs <;> norm_num)

def shellFilter (b : HilbertBasis ι ℂ H) (energy : ι → ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (J e : ℕ) [NeZero J] : H →L[ℂ] H :=
  ((q : ℂ) ^ (-(e : ℤ)) / (J : ℂ)) •
    ZMod.dft (collar b energy q hq hq1) (e : ZMod J)

private theorem character_sum (J : ℕ) [NeZero J] (k e : ZMod J) :
    ∑ j : ZMod J, ZMod.stdAddChar (-(j * e)) * ZMod.stdAddChar (j * k) =
      if k = e then (J : ℂ) else 0 := by
  classical
  simp_rw [← AddChar.map_add_eq_mul,
    show ∀ j : ZMod J, -(j * e) + j * k = j * (k - e) from fun j => by ring]
  by_cases h : k = e
  · subst k
    simp
  · have hn : k - e ≠ 0 := sub_ne_zero.mpr h
    have hz := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar J hn)
    simpa [h, mul_comm] using hz

theorem shell_filter_coeff (b : HilbertBasis ι ℂ H) (energy : ι → ℕ) (q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (J e : ℕ) [NeZero J] (x : H) (i : ι) :
    b.repr (shellFilter b energy q hq.le hq1 J e x) i =
      (if (energy i : ZMod J) = (e : ZMod J)
       then (q : ℂ) ^ ((energy i : ℤ) - (e : ℤ)) else 0) * b.repr x i := by
  classical
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hJ : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  simp only [shellFilter, ZMod.dft_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, map_smul, map_sum, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_sum, Finset.sum_apply, smul_eq_mul, collar, complex_multiplier_coeff]
  have hs : (∑ j : ZMod J, ZMod.stdAddChar (-(j * (e : ZMod J))) *
      ((q : ℂ) ^ energy i * ZMod.stdAddChar (j * (energy i : ZMod J)) * b.repr x i)) =
      (q : ℂ) ^ energy i * (∑ j : ZMod J,
        ZMod.stdAddChar (-(j * (e : ZMod J))) * ZMod.stdAddChar (j * (energy i : ZMod J))) *
        b.repr x i := by rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  rw [hs, character_sum]
  split_ifs
  · rw [zpow_sub₀ hqC, zpow_natCast, zpow_natCast, zpow_neg]
    simp only [zpow_natCast]
    field_simp
  · simp

private theorem no_lower_alias {J e k : ℕ} (he : e < J)
    (hk : (k : ZMod J) = (e : ZMod J)) : e ≤ k := by
  have hm := (ZMod.natCast_eq_natCast_iff' k e J).mp hk
  rw [Nat.mod_eq_of_lt he] at hm
  exact hm ▸ Nat.mod_le k J

private theorem alias_gap {J e k : ℕ} (he : e < J)
    (hk : (k : ZMod J) = (e : ZMod J)) (hne : k ≠ e) : J ≤ k - e := by
  have hm := (ZMod.natCast_eq_natCast_iff' k e J).mp hk
  rw [Nat.mod_eq_of_lt he] at hm
  have hd := Nat.mod_add_div k J
  have : k / J ≠ 0 := by intro hz; rw [hz, mul_zero, add_zero, hm] at hd; exact hne hd.symm
  have hpos : 1 ≤ k / J := Nat.one_le_iff_ne_zero.mpr this
  have hmul := Nat.mul_le_mul_left J hpos
  omega

theorem shell_filter_certificate (b : HilbertBasis ι ℂ H) (energy : ι → ℕ) (q : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (J e : ℕ) [NeZero J] (he : e < J) :
    (shellFilter b energy q hq.le hq1.le J e).IsPositive ∧
    ‖shellFilter b energy q hq.le hq1.le J e‖ ≤ 1 ∧
    ‖shellFilter b energy q hq.le hq1.le J e - shell b energy e‖ ≤ q ^ J ∧
    IsStarProjection (shell b energy e) := by
  classical
  let a : ι → ℝ := fun i => if (energy i : ZMod J) = (e : ZMod J) then q ^ (energy i - e) else 0
  have ha : ∀ i, |a i| ≤ (1 : ℝ≥0) := by
    intro i; dsimp [a]; split_ifs
    · rw [abs_of_nonneg (pow_nonneg hq.le _)]
      exact pow_le_one₀ hq.le hq1.le
    · norm_num
  have hc (x : H) (i : ι) : b.repr (shellFilter b energy q hq.le hq1.le J e x) i =
      (a i : ℂ) * b.repr x i := by
    rw [shell_filter_coeff b energy q hq hq1.le J e x i]
    dsimp [a]
    split_ifs with hi
    · rw [← Int.natCast_sub (no_lower_alias he hi), zpow_natCast, Complex.ofReal_pow]
    · simp
  have heq : shellFilter b energy q hq.le hq1.le J e = multiplier b a 1 ha := by
    ext x; apply b.repr.injective; ext i; rw [hc, multiplier_coeff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq]; apply multiplier_positive; intro i; dsimp [a]; split_ifs <;> positivity
  · exact coeff_norm_bound b _ (fun i => (a i : ℂ)) 1 hc (fun i => by simpa using ha i)
  · apply coeff_norm_bound b _ (fun i => (a i : ℂ) - if energy i = e then 1 else 0)
      ⟨q ^ J, pow_nonneg hq.le _⟩
    · intro x i
      simp only [ContinuousLinearMap.sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
        hc, shell, multiplier_coeff]
      split_ifs <;> simp_all [sub_mul]
    · intro i
      change ‖(a i : ℂ) - if energy i = e then 1 else 0‖ ≤ q ^ J
      dsimp [a]
      by_cases hk : energy i = e
      · simp [hk, pow_nonneg hq.le]
      · by_cases hm : (energy i : ZMod J) = (e : ZMod J)
        · simp only [hm, hk, ite_true, ite_false, sub_zero, Complex.norm_real,
            Real.norm_eq_abs, Complex.ofReal_pow, norm_pow, abs_of_nonneg hq.le]
          exact pow_le_pow_of_le_one hq.le hq1.le (alias_gap he hm hk)
        · simp [hm, hk, pow_nonneg hq.le]
  · have hp := multiplier_positive b (fun i => if energy i = e then 1 else 0) 1
        (fun i => by split_ifs <;> norm_num) (fun i => by split_ifs <;> norm_num)
    constructor
    · ext x; apply b.repr.injective; ext i
      simp only [ContinuousLinearMap.mul_apply, shell, multiplier_coeff]
      split_ifs <;> simp
    · exact hp.isSelfAdjoint

#print axioms shell_filter_certificate
end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters
