/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp two-radius floor on an arbitrarily multiply graded Hilbert space. -/

import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters

/-!
The same collar character is retained at both radii. The normalized difference
fixes level zero, annihilates level one, and has sharp error `q * a^2` when
`a * (1 + q) ≤ 1`. The grading may have arbitrary multiplicity. These operator
statements do not identify a literal cap or its phase-bearing coefficient.
-/

noncomputable section
open scoped lp InnerProductSpace ComplexOrder NNReal ENNReal
namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.TwoRadiusFloor

open D5.S3.Quantum.Analysis.DiagonalHeat
open D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The normalized difference of two radii with the same collar character. -/
def twoRadius (b : HilbertBasis ι ℂ H) (level : ι → ℕ) (a q : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    {J : ℕ} [NeZero J] (j : ZMod J) : H →L[ℂ] H :=
  ((1 - q : ℝ) : ℂ)⁻¹ •
    (collar b level (a * q) (mul_nonneg ha0 hq.le) (mul_le_one₀ ha1 hq.le hq1.le) j -
      (q : ℂ) • collar b level a ha0 ha1 j)

/-- The real radial coefficient before the fixed collar character. -/
def coefficient (a q : ℝ) (n : ℕ) : ℝ :=
  ((a * q) ^ n - q * a ^ n) / (1 - q)

private lemma coefficient_zero {a q : ℝ} (hq1 : q < 1) : coefficient a q 0 = 1 := by
  simp [coefficient, ne_of_gt (sub_pos.mpr hq1)]

private lemma coefficient_one (a q : ℝ) : coefficient a q 1 = 0 := by
  simp [coefficient, mul_comm]

private lemma coefficient_two {a q : ℝ} (hq1 : q < 1) :
    coefficient a q 2 = -(q * a ^ 2) := by
  unfold coefficient
  apply (div_eq_iff (ne_of_gt (sub_pos.mpr hq1))).mpr
  ring

/-- The full diagonal action retains the collar's complex phase. -/
theorem twoRadius_coeff (b : HilbertBasis ι ℂ H) (level : ι → ℕ) (a q : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    {J : ℕ} [NeZero J] (j : ZMod J) (x : H) (i : ι) :
    b.repr (twoRadius b level a q ha0 ha1 hq hq1 j x) i =
      (coefficient a q (level i) : ℂ) *
        ZMod.stdAddChar (j * (level i : ZMod J)) * b.repr x i := by
  simp only [twoRadius, coefficient, ContinuousLinearMap.smul_apply,
    sub_apply, map_sub, map_smul, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_sub, Pi.sub_apply, smul_eq_mul, collar, complex_multiplier_coeff,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one]
  ring

private def geometric (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => 1 + q * geometric q m

private lemma geometric_nonneg {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    0 ≤ geometric q m := by
  induction m with
  | zero => norm_num [geometric]
  | succ m ih => simp only [geometric]; positivity

private lemma geometric_identity (q : ℝ) (m : ℕ) :
    (1 - q) * geometric q m = 1 - q ^ (m + 1) := by
  induction m with
  | zero => simp [geometric]
  | succ m ih =>
      simp only [geometric, pow_succ]
      linear_combination q * ih

private lemma geometric_floor {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 ≤ q) (hsmall : a * (1 + q) ≤ 1) (m : ℕ) :
    a ^ m * geometric q m ≤ 1 := by
  induction m with
  | zero => simp [geometric]
  | succ m ih =>
      have hp : a ^ (m + 1) ≤ a := by
        rw [pow_succ]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (pow_le_one₀ ha0 ha1 (n := m)) ha0
      calc
        a ^ (m + 1) * geometric q (m + 1) =
            a ^ (m + 1) + a * q * (a ^ m * geometric q m) := by
          simp only [geometric, pow_succ]; ring
        _ ≤ a + a * q * 1 :=
          add_le_add hp (mul_le_mul_of_nonneg_left ih (mul_nonneg ha0 hq))
        _ ≤ 1 := by nlinarith [hsmall]

private lemma coefficient_tail {a q : ℝ} (hq1 : q < 1) (m : ℕ) :
    coefficient a q (m + 2) = -(q * a ^ 2) * (a ^ m * geometric q m) := by
  unfold coefficient
  apply (div_eq_iff (ne_of_gt (sub_pos.mpr hq1))).mpr
  have h := geometric_identity q m
  simp only [mul_pow, pow_add, pow_one] at h ⊢
  linear_combination (q * a ^ 2 * a ^ m) * h

private lemma coefficient_error_bound {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 < q) (hq1 : q < 1) (hsmall : a * (1 + q) ≤ 1) (n : ℕ) :
    |coefficient a q n - if n = 0 then 1 else 0| ≤ q * a ^ 2 := by
  cases n with
  | zero => simp [coefficient_zero hq1]; positivity
  | succ n =>
      cases n with
      | zero => simp [coefficient_one]; positivity
      | succ m =>
          rw [show m + 1 + 1 = m + 2 by omega]
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false, sub_zero]
          rw [coefficient_tail hq1, abs_mul, abs_neg,
            abs_of_nonneg (mul_nonneg hq.le (sq_nonneg a)),
            abs_of_nonneg (mul_nonneg (pow_nonneg ha0 m) (geometric_nonneg hq.le m))]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (geometric_floor ha0 ha1 hq.le hsmall m) (mul_nonneg hq.le (sq_nonneg a))

/-- The two-radius difference reads the level-zero shell exactly. -/
theorem twoRadius_comp_shell_zero
    (b : HilbertBasis ι ℂ H) (level : ι → ℕ) (a q : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    {J : ℕ} [NeZero J] (j : ZMod J) :
    (twoRadius b level a q ha0 ha1 hq hq1 j).comp (shell b level 0) = shell b level 0 := by
  classical
  ext x
  apply b.repr.injective
  ext i
  simp only [ContinuousLinearMap.comp_apply, twoRadius_coeff, shell, multiplier_coeff]
  by_cases hi : level i = 0
  · simp [hi, coefficient_zero hq1]
  · simp [hi]

/-- The two-radius difference kills the level-one shell exactly. -/
theorem twoRadius_comp_shell_one
    (b : HilbertBasis ι ℂ H) (level : ι → ℕ) (a q : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    {J : ℕ} [NeZero J] (j : ZMod J) :
    (twoRadius b level a q ha0 ha1 hq hq1 j).comp (shell b level 1) = 0 := by
  classical
  ext x
  apply b.repr.injective
  ext i
  simp only [ContinuousLinearMap.comp_apply, twoRadius_coeff, shell, multiplier_coeff,
    ContinuousLinearMap.zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  by_cases hi : level i = 1
  · simp [hi, coefficient_one]
  · simp [hi]

/-- The sharp uniform operator error, without any bound on grade multiplicity. -/
theorem twoRadius_floor
    (b : HilbertBasis ι ℂ H) (level : ι → ℕ) (a q : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    (hsmall : a * (1 + q) ≤ 1)
    {J : ℕ} [NeZero J] (j : ZMod J) :
    ‖twoRadius b level a q ha0 ha1 hq hq1 j - shell b level 0‖ ≤ q * a ^ 2 := by
  classical
  let c : ι → ℂ := fun i =>
    ((coefficient a q (level i) - if level i = 0 then 1 else 0 : ℝ) : ℂ) *
      ZMod.stdAddChar (j * (level i : ZMod J))
  apply coeff_norm_bound b _ c ⟨q * a ^ 2, by positivity⟩
  · intro x i
    simp only [sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
      twoRadius_coeff, shell, multiplier_coeff]
    dsimp [c]
    by_cases hi : level i = 0
    · simp [hi]; ring
    · simp [hi]
  · intro i
    dsimp [c]
    rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact coefficient_error_bound ha0 ha1 hq hq1 hsmall (level i)

private lemma twoRadius_basis (b : HilbertBasis ι ℂ H) (level : ι → ℕ) (a q : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    {J : ℕ} [NeZero J] (j : ZMod J) (i : ι) :
    twoRadius b level a q ha0 ha1 hq hq1 j (b i) =
      ((coefficient a q (level i) : ℂ) * ZMod.stdAddChar (j * (level i : ZMod J))) • b i := by
  classical
  apply b.repr.injective
  ext k
  rw [twoRadius_coeff, map_smul]
  simp only [b.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = k
  · subst k; simp
  · simp [lp.single_apply, hi]

/-- A genuine level-two basis vector attains the uniform error. -/
theorem twoRadius_floor_eq_of_level_two
    (b : HilbertBasis ι ℂ H) (level : ι → ℕ) (a q : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    (hsmall : a * (1 + q) ≤ 1)
    {J : ℕ} [NeZero J] (j : ZMod J) (i : ι) (hi : level i = 2) :
    ‖twoRadius b level a q ha0 ha1 hq hq1 j - shell b level 0‖ = q * a ^ 2 := by
  apply le_antisymm (twoRadius_floor b level a q ha0 ha1 hq hq1 hsmall j)
  have hb : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hshell : shell b level 0 (b i) = 0 := by
    rw [shell, multiplier_basis]
    simp [hi]
  have heval : ‖(twoRadius b level a q ha0 ha1 hq hq1 j - shell b level 0) (b i)‖ =
      q * a ^ 2 := by
    rw [sub_apply, hshell, sub_zero, twoRadius_basis, norm_smul,
      norm_mul, AddChar.norm_apply, mul_one, hb, mul_one, hi, coefficient_two hq1,
      Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg hq.le (sq_nonneg a))]
  simpa only [heval, hb, mul_one] using
    (twoRadius b level a q ha0 ha1 hq hq1 j - shell b level 0).le_opNorm (b i)

end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.TwoRadiusFloor
