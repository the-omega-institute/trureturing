/- GID: D5/S3/VertexAlgebra/StateField/C48Character
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Grade dimensions from a weight-24 c=48 character form. -/

import D5.S3.Arith.ModularForms.IntegralDiscriminant
import D5.S3.VertexAlgebra.StateField.C48LowerPairTrace
import D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
import D5.S3.VertexAlgebra.StateField.C48SerreSolution
import D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace
import D5.S3.VertexAlgebra.StateField.SkewSymmetry

/-! For a c=48 character Z, the weight-24 form is Δ²Z. Its first three
coefficients determine it by the level-one Sturm bound. The next three give
the dimensions of grades three through five by coefficient comparison.
The same regularization recognizes ordinary one-point traces through insertion
weight twelve, given modularity and the identification of the q-expansion
with the ordinary grade traces. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48Character

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open BorcherdsPermutations (modesOfStateField)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations)
open C48SerreSolution (numerator)
open C48VacuumWard (descendant descendantLevel descendantLevel_trace_zero)
open D5.S3.Arith.ModularForms
open UpperHalfPlane ModularForm EisensteinSeries PowerSeries
open scoped BigOperators MatrixGroups

noncomputable section

private def eisensteinCoeff (n : ℕ) : ℤ :=
  (if n = 0 then 1 else 0) + 240 * divisorPowerSum 3 n

private def convolutionPow (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun n => if n = 0 then 1 else 0
  | k + 1 => integerConvolution (convolutionPow a k) a

private def candidateCoeff (n : ℕ) : ℤ :=
  convolutionPow eisensteinCoeff 6 n -
    1488 * integerConvolution (convolutionPow eisensteinCoeff 3) discriminantCoefficient n +
    159769 * convolutionPow discriminantCoefficient 2 n

private def shiftedDiscriminantCoeff (n : ℕ) : ℤ := discriminantCoefficient (n + 1)

private def candidateTable : List ℤ := [1, -48, 1081, 42972432, 38428653336, 6606860469920]

private def shiftedSquareTable : List ℤ := [1, -48, 1080, -15040, 143820, -985824]

private theorem coefficient_certificate (n : Fin 6) :
    candidateCoeff n = candidateTable[n.val]?.getD 0 ∧
    convolutionPow shiftedDiscriminantCoeff 2 n = shiftedSquareTable[n.val]?.getD 0 := by
  have h : ∀ i : Fin 6,
      candidateCoeff i = candidateTable[i.val]?.getD 0 ∧
      convolutionPow shiftedDiscriminantCoeff 2 i = shiftedSquareTable[i.val]?.getD 0 := by
    decide +kernel
  exact h n

private theorem coeff_convolution {p q : PowerSeries ℂ} {a b : ℕ → ℤ}
    (hp : ∀ n, p.coeff n = (a n : ℂ)) (hq : ∀ n, q.coeff n = (b n : ℂ)) (n : ℕ) :
    (p * q).coeff n = (integerConvolution a b n : ℂ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [integerConvolution, hp, hq]

private theorem coeff_convolutionPow {p : PowerSeries ℂ} {a : ℕ → ℤ}
    (hp : ∀ n, p.coeff n = (a n : ℂ)) (k : ℕ) (n : ℕ) :
    (p ^ k).coeff n = (convolutionPow a k n : ℂ) := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, convolutionPow, hn]
  | succ k ih =>
    rw [pow_succ, convolutionPow]
    exact coeff_convolution ih hp n

private theorem coeff_eisenstein (n : ℕ) :
    (qExpansion 1 E₄).coeff n = (eisensteinCoeff n : ℂ) := by
  rw [← integralEisensteinFour_map, PowerSeries.coeff_map]
  simp only [integralEisensteinFour, map_add, PowerSeries.coeff_C_mul, divisorSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, eisensteinCoeff, Int.cast_add, Int.cast_mul]
  split <;> norm_num

private theorem coeff_shifted_discriminant (n : ℕ) :
    (qExpansion 1 ModularForm.discriminant).divXPowOrder.coeff n =
      (shiftedDiscriminantCoeff n : ℂ) := by
  rw [PowerSeries.coeff_divXPowOrder, ModularForm.discriminant_qExpansion_order]
  exact discriminantCoefficient_correct (n + 1)

private theorem coeff_numerator (n : ℕ) :
    (qExpansion 1 numerator).coeff n = (candidateCoeff n : ℂ) := by
  have delta_coeff (i : ℕ) :
      (qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff i =
        (discriminantCoefficient i : ℂ) := discriminantCoefficient_correct i
  let expansion := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL 24
  change (expansion numerator).coeff n = _
  rw [numerator, map_add, map_sub]
  simp only [expansion, ModularForm.qExpansionAddHom_apply, FunLike.coe_smul]
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.smul_eq_C_mul, map_add, map_sub,
    PowerSeries.coeff_C_mul, coeff_convolutionPow coeff_eisenstein,
    coeff_convolutionPow delta_coeff,
    coeff_convolution (coeff_convolutionPow coeff_eisenstein 3) delta_coeff,
    candidateCoeff, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {F : StateFieldVertexAlgebra V}

/-- The series of finite ranks indexed by nonnegative grade, representing q²Z. -/
def gradeSeries (G : Grading F) : PowerSeries ℂ :=
  PowerSeries.mk fun n : ℕ => (Module.finrank ℂ (G.grade (n : ℤ)) : ℂ)

/-- The dimensions of grades three through five when the period-one expansion of
a weight-24 form identifies it with Δ² times the c=48 character. -/
theorem grade_finranks_of_character {G : Grading F} {ω : V} {form : LinearMap.BilinForm ℂ V}
    (grades : LowerGrades G ω form) (grade_one : G.grade 1 = ⊥)
    (f : ModularForm 𝒮ℒ 24)
    (character : qExpansion 1 f =
      (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 * gradeSeries G) :
    Module.finrank ℂ (G.grade 3) = 42987520 ∧
      Module.finrank ℂ (G.grade 4) = 40491909396 ∧
      Module.finrank ℂ (G.grade 5) = 8504046600192 := by
  have vacuum_ne : F.vacuum ≠ 0 := by
    intro h
    simpa [h] using grades.vacuum_norm
  have conformal_ne : ω ≠ 0 := by
    intro h
    simpa [h] using grades.conformal_norm
  let dim (n : ℕ) : ℂ := Module.finrank ℂ (G.grade (n : ℤ))
  have dim_zero : dim 0 = 1 := by
    change (↑(Module.finrank ℂ (G.grade 0)) : ℂ) = 1
    rw [grades.vacuum_span, finrank_span_singleton vacuum_ne, Nat.cast_one]
  have dim_one : dim 1 = 0 := by
    change (↑(Module.finrank ℂ (G.grade 1)) : ℂ) = 0
    rw [grade_one, finrank_bot, Nat.cast_zero]
  have dim_two : dim 2 = 1 := by
    change (↑(Module.finrank ℂ (G.grade 2)) : ℂ) = 1
    rw [grades.conformal_span, finrank_span_singleton conformal_ne, Nat.cast_one]
  have character_coeff (n : ℕ) (hn : n < 6) :
      (qExpansion 1 f).coeff n =
        ∑ i ∈ Finset.range (n + 1), (↑(shiftedSquareTable[i]?.getD 0) : ℂ) * dim (n - i) := by
    rw [character, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i < 6 := by have := Finset.mem_range.mp hi; omega
    rw [coeff_convolutionPow coeff_shifted_discriminant,
      (coefficient_certificate ⟨i, hi_lt⟩).2]
    simp only [gradeSeries, PowerSeries.coeff_mk, dim]
  have identify : f = numerator := by
    apply sub_eq_zero.mp
    apply ModularForm.sturm_bound_levelOne
    have order : (↑(3 : ℕ) : ℕ∞) ≤ (qExpansion 1 (f - numerator)).order := by
      apply PowerSeries.nat_le_order_iff.mpr
      intro n hn
      rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        map_sub, character_coeff n (by omega), coeff_numerator,
        (coefficient_certificate ⟨n, by omega⟩).1]
      interval_cases n <;>
        norm_num [Finset.sum_range_succ, shiftedSquareTable, candidateTable,
          dim_zero, dim_one, dim_two]
    exact lt_of_lt_of_le (by decide) order
  have compare (n : ℕ) (hn : n < 6) :
      (∑ i ∈ Finset.range (n + 1), (↑(shiftedSquareTable[i]?.getD 0) : ℂ) * dim (n - i)) =
        (↑(candidateTable[n]?.getD 0) : ℂ) := by
    rw [← character_coeff n hn, identify, coeff_numerator, (coefficient_certificate ⟨n, hn⟩).1]
  have eq_three : dim 3 - 15088 = 42972432 := by
    have h := compare 3 (by decide)
    norm_num [Finset.sum_range_succ, shiftedSquareTable, candidateTable,
      dim_zero, dim_one, dim_two] at h
    linear_combination h
  have eq_four : dim 4 - 48 * dim 3 + 144900 = 38428653336 := by
    have h := compare 4 (by decide)
    norm_num [Finset.sum_range_succ, shiftedSquareTable, candidateTable,
      dim_zero, dim_one, dim_two] at h
    linear_combination h
  have eq_five : dim 5 - 48 * dim 4 + 1080 * dim 3 - 1000864 = 6606860469920 := by
    have h := compare 5 (by decide)
    norm_num [Finset.sum_range_succ, shiftedSquareTable, candidateTable,
      dim_zero, dim_one, dim_two] at h
    linear_combination h
  have three : dim 3 = 42987520 := by linear_combination eq_three
  have four : dim 4 = 40491909396 := by linear_combination eq_four + 48 * three
  have five : dim 5 = 8504046600192 := by linear_combination eq_five + 48 * four - 1080 * three
  change (↑(Module.finrank ℂ (G.grade 3)) : ℂ) = 42987520 at three
  change (↑(Module.finrank ℂ (G.grade 4)) : ℂ) = 40491909396 at four
  change (↑(Module.finrank ℂ (G.grade 5)) : ℂ) = 8504046600192 at five
  exact ⟨by exact_mod_cast three, by exact_mod_cast four, by exact_mod_cast five⟩

/-- A grade-three splitting into a primary space and one vacuum descendant gives
the primary dimension from the character. -/
theorem primary_three_finrank_of_character {G : Grading F} {ω : V}
    {form : LinearMap.BilinForm ℂ V} {P : Type*} [AddCommGroup P] [Module ℂ P]
    [FiniteDimensional ℂ P] (grades : LowerGrades G ω form) (grade_one : G.grade 1 = ⊥)
    (f : ModularForm 𝒮ℒ 24)
    (character : qExpansion 1 f =
      (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 * gradeSeries G)
    (split : (P × ℂ) ≃ₗ[ℂ] G.grade 3) :
    Module.finrank ℂ P = 42987519 := by
  have h := split.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self,
    (grade_finranks_of_character grades grade_one f character).1] at h
  omega

local notation "Δq" => qExpansion 1 ModularForm.discriminant
local notation "normalizedDelta" => PowerSeries.divXPowOrder Δq

private theorem normalizedDelta_constant : constantCoeff normalizedDelta = 1 := by
  rw [PowerSeries.constantCoeff_divXPowOrder, ModularForm.discriminant_qExpansion_order]
  exact ModularForm.discriminant_qExpansion_coeff_one

private theorem normalizedDelta_ne_zero : normalizedDelta ≠ 0 := by
  intro hzero
  simpa [hzero] using normalizedDelta_constant

/-- The level-one weight-32 numerator for the quadratic contact, scaled by
240 before multiplication by the cubic pairing. -/
def quadraticContactNumerator : ModularForm 𝒮ℒ 32 :=
  let delta := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  ModularForm.mcast (by decide) (E₄.pow 8) -
    (1968 : ℂ) • ModularForm.mcast (by decide) ((E₄.pow 5).mul delta) +
    (685354 : ℂ) • ModularForm.mcast (by decide) ((E₄.pow 2).mul (delta.pow 2))

private def quadraticContactNumeratorCoeff (n : ℕ) : ℤ :=
  convolutionPow eisensteinCoeff 8 n -
    1968 * integerConvolution (convolutionPow eisensteinCoeff 5) discriminantCoefficient n +
    685354 * integerConvolution (convolutionPow eisensteinCoeff 2)
      (convolutionPow discriminantCoefficient 2) n

private theorem coeff_quadraticContactNumerator (n : ℕ) :
    (qExpansion 1 quadraticContactNumerator).coeff n = (quadraticContactNumeratorCoeff n : ℂ) := by
  have coeff_delta (i : ℕ) :
      (qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff i =
        (discriminantCoefficient i : ℂ) := discriminantCoefficient_correct i
  let expansion := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL 32
  change (expansion quadraticContactNumerator).coeff n = _
  rw [quadraticContactNumerator, map_add, map_sub]
  simp only [expansion, ModularForm.qExpansionAddHom_apply, FunLike.coe_smul]
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.smul_eq_C_mul, map_add, map_sub, PowerSeries.coeff_C_mul,
    coeff_convolutionPow coeff_eisenstein,
    coeff_convolution (coeff_convolutionPow coeff_eisenstein 5) coeff_delta,
    coeff_convolution (coeff_convolutionPow coeff_eisenstein 2)
      (coeff_convolutionPow coeff_delta 2),
    quadraticContactNumeratorCoeff, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

/-- The three coefficients that determine the weight-32 numerator by Sturm. -/
theorem quadraticContactNumerator_prefix (n : ℕ) (hn : n < 3) :
    (qExpansion 1 quadraticContactNumerator).coeff n =
      (([1, -48, 1066] : List ℤ)[n]?.getD 0 : ℂ) := by
  have certified : ∀ i : Fin 3,
      quadraticContactNumeratorCoeff i = ([1, -48, 1066] : List ℤ)[i.val]?.getD 0 := by
    decide +kernel
  rw [coeff_quadraticContactNumerator, certified ⟨n, hn⟩]

/-- The first coefficients of the square of the discriminant divided by its
leading power of the cusp parameter. -/
theorem normalizedDelta_sq_prefix (n : ℕ) (hn : n < 3) :
    (normalizedDelta ^ 2).coeff n = (([1, -48, 1080] : List ℤ)[n]?.getD 0 : ℂ) := by
  rw [coeff_convolutionPow coeff_shifted_discriminant, (coefficient_certificate ⟨n, by omega⟩).2]
  interval_cases n <;> rfl

private theorem regularized_coeff_of_prefix_zero {Z : PowerSeries ℂ}
    (prefixZero : ∀ n < 3, Z.coeff n = 0) {n : ℕ} (hn : n ≤ 3) :
    (normalizedDelta ^ 2 * Z).coeff n = Z.coeff n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, normalizedDelta_constant]
  · intro i _ hi
    rw [prefixZero (n - i) (by omega), mul_zero]
  · simp

/-- A regularized level-one form of insertion weight at most eleven has zero
ordinary trace in every nonnegative grade if its first three traces vanish.
On a homogeneous state, `zeroModeTraceAt` is the trace of the restricted
ordinary zero mode by `Grading.zeroModeTraceAt_eq`. -/
theorem ordinary_trace_zero_of_modular {G : Grading F} {v : V} {h : ℕ} (hh : h ≤ 11)
    (f : ModularForm 𝒮ℒ ((h : ℤ) + 24))
    (regularized : qExpansion 1 f = normalizedDelta ^ 2 *
      PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) (h : ℤ) v))
    (lower : ∀ n : ℕ, n < 3 → G.zeroModeTraceAt (n : ℤ) (h : ℤ) v = 0) :
    ∀ n : ℕ, G.zeroModeTraceAt (n : ℤ) (h : ℤ) v = 0 := by
  let Z := PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) (h : ℤ) v)
  have prefixZero (n : ℕ) (hn : n < 3) : Z.coeff n = 0 := by
    simpa [Z] using lower n hn
  have order : (↑(3 : ℕ) : ℕ∞) ≤ (qExpansion 1 f).order := by
    apply PowerSeries.nat_le_order_iff.mpr
    intro n hn
    rw [regularized, regularized_coeff_of_prefix_zero prefixZero hn.le, prefixZero n hn]
  have cutoff : (((h : ℤ) + 24).toNat / 12) < 3 := by omega
  have hf : f = 0 :=
    ModularForm.sturm_bound_levelOne (lt_of_lt_of_le (by exact_mod_cast cutoff) order)
  have hZ : Z = 0 := by
    have product : normalizedDelta ^ 2 * Z = 0 := by
      rw [← regularized, hf]
      exact qExpansion_zero 1
    exact (mul_eq_zero.mp product).resolve_left (pow_ne_zero _ normalizedDelta_ne_zero)
  intro n
  simpa [Z] using congrArg (PowerSeries.coeff (R := ℂ) n) hZ

/-- At insertion weight twelve, the first three zero traces and the grade-three
trace determine the entire ordinary trace series. The unshifted series on
nonnegative grades is the grade-three trace times `X² * qExpansion 1 Δ`. -/
theorem ordinary_trace_series_twelve_of_modular {G : Grading F} {v : V}
    (f : ModularForm 𝒮ℒ 36)
    (regularized : qExpansion 1 f = normalizedDelta ^ 2 *
      PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 v))
    (lower : ∀ n : ℕ, n < 3 → G.zeroModeTraceAt (n : ℤ) 12 v = 0) :
    PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 v) =
      G.zeroModeTrace 12 v • (PowerSeries.X ^ 2 * Δq) := by
  let Z := PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 v)
  let c := G.zeroModeTrace 12 v
  let deltaCube : ModularForm 𝒮ℒ 36 :=
    ModularForm.mcast (by decide) ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow 3)
  have cubeExpansion : qExpansion 1 deltaCube = Δq ^ 3 := by
    simp only [deltaCube, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    rfl
  have scaledCubeExpansion : qExpansion 1 (c • deltaCube : ModularForm 𝒮ℒ 36) = c • Δq ^ 3 :=
    (ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c deltaCube).trans
      (congrArg (c • ·) cubeExpansion)
  have deltaFactor : (PowerSeries.X : PowerSeries ℂ) * normalizedDelta = Δq := by
    simpa [ModularForm.discriminant_qExpansion_order] using
      (PowerSeries.X_pow_order_mul_divXPowOrder (f := Δq))
  have cubeFactor : Δq ^ 3 = PowerSeries.X ^ 3 * normalizedDelta ^ 3 := calc
    Δq ^ 3 = (PowerSeries.X * normalizedDelta) ^ 3 := congrArg (· ^ (3 : ℕ)) deltaFactor.symm
    _ = _ := mul_pow _ _ _
  have prefixZero (n : ℕ) (hn : n < 3) : Z.coeff n = 0 := by
    simpa [Z] using lower n hn
  have identify : f = c • deltaCube := by
    apply sub_eq_zero.mp
    apply ModularForm.sturm_bound_levelOne
    have order : (↑(4 : ℕ) : ℕ∞) ≤ (qExpansion 1 (f - c • deltaCube)).order := by
      apply PowerSeries.nat_le_order_iff.mpr
      intro n hn
      let expansion := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL 36
      change (expansion (f - c • deltaCube)).coeff n = 0
      rw [map_sub, map_sub, ModularForm.qExpansionAddHom_apply, regularized,
        regularized_coeff_of_prefix_zero prefixZero (by omega),
        ModularForm.qExpansionAddHom_apply, scaledCubeExpansion, cubeFactor,
        PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul']
      rcases lt_or_eq_of_le (show n ≤ 3 by omega) with hlt | rfl
      · simp [prefixZero n hlt, not_le.mpr hlt]
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, normalizedDelta_constant, Z, c,
          Grading.zeroModeTrace]
    exact lt_of_lt_of_le (by decide) order
  have product : normalizedDelta ^ 2 * Z = c • Δq ^ 3 := by
    rw [← regularized, identify, scaledCubeExpansion]
  apply mul_left_cancel₀ (pow_ne_zero 2 normalizedDelta_ne_zero)
  calc
    normalizedDelta ^ 2 * Z = c • Δq ^ 3 := product
    _ = c • (PowerSeries.X ^ 3 * normalizedDelta ^ 3) := congrArg (c • ·) cubeFactor
    _ = normalizedDelta ^ 2 * (c • (PowerSeries.X ^ 2 * (PowerSeries.X * normalizedDelta))) := by
      simp only [PowerSeries.smul_eq_C_mul]
      ring
    _ = _ := by rw [deltaFactor]

/-- At insertion weight twelve, the grade-four trace plus twenty-four times
the grade-three trace vanishes when the regularized series has zero prefix. -/
theorem ordinary_trace_comparison_twelve_of_modular {G : Grading F} {v : V}
    (f : ModularForm 𝒮ℒ 36)
    (regularized : qExpansion 1 f = normalizedDelta ^ 2 *
      PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 v))
    (lower : ∀ n : ℕ, n < 3 → G.zeroModeTraceAt (n : ℤ) 12 v = 0) :
    G.zeroModeTraceAt 4 12 v + 24 * G.zeroModeTraceAt 3 12 v = 0 := by
  have gradeFour := congrArg (PowerSeries.coeff (R := ℂ) 4)
    (ordinary_trace_series_twelve_of_modular f regularized lower)
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul] at gradeFour
  rw [show (4 : ℕ) = 2 + 2 by decide, PowerSeries.coeff_X_pow_mul,
    discriminantCoefficient_correct 2,
    show discriminantCoefficient 2 = -24 by decide] at gradeFour
  change G.zeroModeTraceAt 4 12 v = G.zeroModeTraceAt 3 12 v * ((-24 : ℤ) : ℂ) at gradeFour
  rw [gradeFour]
  push_cast
  ring

/-- A primary of weight at least three has zero ordinary traces on grades zero,
one and two when those grades are the vacuum line, zero and the conformal line.
Skew symmetry on the conformal vector leaves only positive Virasoro modes. -/
theorem primary_ordinary_trace_zero_below_three {G : Grading F} {ω v : V} {h : ℤ}
    (hv : v ∈ G.grade h) (hh : 3 ≤ h)
    (vacuumSpan : G.grade 0 = Submodule.span ℂ {F.vacuum}) (gradeOne : G.grade 1 = ⊥)
    (conformalSpan : G.grade 2 = Submodule.span ℂ {ω})
    (highest : ∀ m : ℤ, 0 < m → modesOfStateField F.stateField (m + 1) ω v = 0) :
    ∀ n : ℕ, n < 3 → G.zeroModeTraceAt (n : ℤ) h v = 0 := by
  let μ := modesOfStateField F.stateField
  have killsConformal : μ (h - 1) v ω = 0 := by
    have skew := ((SkewSymmetry.skew_symmetry F v ω).1 (h - 1)).2
    change μ (h - 1) v ω =
      ∑ᶠ i : ℕ, (((-1 : ℂ) ^ (h - 1 + (i : ℤ) + 1)) / (i.factorial : ℂ)) •
        (F.translation ^ i) (μ (h - 1 + (i : ℤ)) ω v) at skew
    have modeZero (i : ℕ) : μ (h - 1 + (i : ℤ)) ω v = 0 := by
      have index : h - 2 + (i : ℤ) + 1 = h - 1 + (i : ℤ) := by omega
      rw [← index]
      exact highest _ (by omega)
    rw [skew]
    simp [modeZero]
  intro n hn
  have kills (x : V) (hx : x ∈ G.grade (n : ℤ)) : μ (h - 1) v x = 0 := by
    interval_cases n
    · rw [Nat.cast_zero, vacuumSpan, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [map_smul, show μ (h - 1) v F.vacuum = 0 from F.creativity v _ (by omega),
        smul_zero]
    · rw [Nat.cast_one, gradeOne, Submodule.mem_bot] at hx
      rw [hx, map_zero]
    · change x ∈ G.grade 2 at hx
      rw [conformalSpan, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [map_smul, killsConformal, smul_zero]
  have zeroBlock : G.modeBlock hv (n : ℤ) (n : ℤ) = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change μ (h + (n : ℤ) - (n : ℤ) - 1) v (x : V) = 0
    rw [add_sub_cancel_right]
    exact kills x x.property
  rw [G.zeroModeTraceAt_eq _ hv, zeroBlock, map_zero]

/-- Under regularized modularity of the primaries and descendant spanning through
weight eleven, every homogeneous insertion in the orthogonal complement of the
vacuum descendants has zero ordinary trace in every nonnegative grade. -/
theorem vacuum_complement_ordinary_trace_zero {G : Grading F} {ω : V}
    {form : LinearMap.BilinForm ℂ V} (grades : LowerGrades G ω form)
    (gradeOne : G.grade 1 = ⊥) (vir : VirasoroRelations F ω)
    (translate : F.translation = modesOfStateField F.stateField 0 ω)
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n →
      modesOfStateField F.stateField 1 ω x = (n : ℂ) • x)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (modular : ∀ (k : ℕ), 3 ≤ k → k ≤ 11 → ∀ {b : V}, b ∈ G.grade k →
      (∀ m > (0 : ℤ), modesOfStateField F.stateField (m + 1) ω b = 0) →
      ∃ f : ModularForm 𝒮ℒ ((k : ℤ) + 24), qExpansion 1 f = normalizedDelta ^ 2 *
        PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) (k : ℤ) b))
    (spanning : ∀ (h : ℕ), 3 ≤ h → h ≤ 11 → ∀ {v : V}, v ∈ G.grade h →
      (∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0) →
      v ∈ Submodule.span ℂ {x | ∃ (k d : ℕ) (b : V), 3 ≤ k ∧ k + d = h ∧ b ∈ G.grade k ∧
        (∀ m > (0 : ℤ), modesOfStateField F.stateField (m + 1) ω b = 0) ∧
        x ∈ descendantLevel F ω b d})
    {h : ℕ} (hh : h ≤ 11) {v : V} (hv : v ∈ G.grade h)
    (orthogonal : ∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0) (n : ℕ) :
    LinearMap.trace ℂ (G.grade n) (G.modeBlock hv n n) = 0 := by
  rw [← G.zeroModeTraceAt_eq n hv]
  by_cases hlo : 3 ≤ h
  · have hω : ω ∈ G.grade (2 : ℕ) :=
      grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
    refine LinearMap.mem_ker.mp ((Submodule.span_le.mpr ?_) (spanning h hlo hh hv orthogonal))
    rintro x ⟨k, d, b, hk, hkd, hb, highest, hx⟩
    have hkbound : k ≤ 11 := by omega
    obtain ⟨f, regularized⟩ := modular k hk hkbound hb highest
    have lower := primary_ordinary_trace_zero_below_three hb (by exact_mod_cast hk)
      grades.vacuum_span gradeOne grades.conformal_span highest
    have primaryTrace := ordinary_trace_zero_of_modular hkbound f regularized lower
    have tracePrefix : ∀ t ≤ n, LinearMap.trace ℂ (G.grade t) (G.modeBlock hb t t) = 0 := by
      intro t _
      rw [← G.zeroModeTraceAt_eq t hb]
      exact primaryTrace t
    have zero :=
      descendantLevel_trace_zero hω hb translate energy vir highest tracePrefix d hx n le_rfl
    rw [← Nat.cast_add, hkd] at zero
    exact LinearMap.mem_ker.mpr zero
  · have hvzero : v = 0 := by
      interval_cases h
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (grades.vacuum_span ▸ hv)
        have pair := orthogonal F.vacuum (Submodule.subset_span ⟨[], by simp, by simp, rfl⟩)
        rw [← hc, map_smul, smul_eq_mul, grades.vacuum_norm, mul_one] at pair
        rw [← hc, pair, zero_smul]
      · simpa only [Nat.cast_one, gradeOne, Submodule.mem_bot] using hv
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (grades.conformal_span ▸ hv)
        have word : descendant F ω F.vacuum [2] = ω := by
          change modesOfStateField F.stateField (-1) ω F.vacuum = ω
          exact F.creation ω
        have pair := orthogonal ω (Submodule.subset_span ⟨[2], by simp, by simp, word⟩)
        rw [← hc, map_smul, smul_eq_mul, grades.conformal_norm] at pair
        have hc0 : c = 0 := (mul_eq_zero.mp pair).resolve_right (by norm_num)
        rw [← hc, hc0, zero_smul]
    rw [hvzero, map_zero]

run_cmd do
  for name in [``grade_finranks_of_character, ``primary_three_finrank_of_character,
      ``quadraticContactNumerator_prefix, ``normalizedDelta_sq_prefix,
      ``ordinary_trace_zero_of_modular, ``ordinary_trace_series_twelve_of_modular,
      ``primary_ordinary_trace_zero_below_three, ``vacuum_complement_ordinary_trace_zero] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun axiomName => [``propext, ``Classical.choice, ``Quot.sound].contains axiomName) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48Character
