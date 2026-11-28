/- GID: D5/S3/VertexAlgebra/StateField/C48Character
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Grade dimensions from a weight-24 c=48 character form. -/

import D5.S3.Arith.ModularForms.IntegralDiscriminant
import D5.S3.VertexAlgebra.StateField.C48LowerPairTrace

/-! For a c=48 character Z, the weight-24 form is Δ²Z. Its first three
coefficients determine it by the level-one Sturm bound. The next three give
the dimensions of grades three through five by coefficient comparison. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48Character

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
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

private def candidate : ModularForm 𝒮ℒ 24 :=
  let delta := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  ModularForm.mcast (by decide) (E₄.pow 6) -
    (1488 : ℂ) • ModularForm.mcast (by decide) ((E₄.pow 3).mul delta) +
    (159769 : ℂ) • ModularForm.mcast (by decide) (delta.pow 2)

private theorem coeff_candidate (n : ℕ) :
    (qExpansion 1 candidate).coeff n = (candidateCoeff n : ℂ) := by
  have delta_coeff (i : ℕ) :
      (qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff i =
        (discriminantCoefficient i : ℂ) := discriminantCoefficient_correct i
  let expansion := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL 24
  change (expansion candidate).coeff n = _
  rw [candidate, map_add, map_sub]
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
  have identify : f = candidate := by
    apply sub_eq_zero.mp
    apply ModularForm.sturm_bound_levelOne
    have order : (↑(3 : ℕ) : ℕ∞) ≤ (qExpansion 1 (f - candidate)).order := by
      apply PowerSeries.nat_le_order_iff.mpr
      intro n hn
      rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        map_sub, character_coeff n (by omega), coeff_candidate,
        (coefficient_certificate ⟨n, by omega⟩).1]
      interval_cases n <;>
        norm_num [Finset.sum_range_succ, shiftedSquareTable, candidateTable,
          dim_zero, dim_one, dim_two]
    exact lt_of_lt_of_le (by decide) order
  have compare (n : ℕ) (hn : n < 6) :
      (∑ i ∈ Finset.range (n + 1), (↑(shiftedSquareTable[i]?.getD 0) : ℂ) * dim (n - i)) =
        (↑(candidateTable[n]?.getD 0) : ℂ) := by
    rw [← character_coeff n hn, identify, coeff_candidate, (coefficient_certificate ⟨n, hn⟩).1]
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

run_cmd do
  for name in [``grade_finranks_of_character, ``primary_three_finrank_of_character] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun axiomName => [``propext, ``Classical.choice, ``Quot.sound].contains axiomName) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48Character
