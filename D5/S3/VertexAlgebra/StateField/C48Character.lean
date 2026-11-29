/- GID: D5/S3/VertexAlgebra/StateField/C48Character
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48Character
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The weight-24 form and grade dimensions of a central-charge-48 character. -/

import D5.S3.Arith.ModularForms.IntegralDiscriminant
import D5.S3.VertexAlgebra.StateField.C48SerreSolution

/-! For a central-charge-48 character `Z`, the weight-24 form is `Δ²Z`.
The level-one Sturm bound determines this form from its first three coefficients.
Comparing the next three coefficients gives the dimensions of grades three through five. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48Character

open D5.S3.Arith.ModularForms
open C48SerreSolution (numerator)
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

private theorem coeff_candidate (n : ℕ) :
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

/-- The period-one expansion of the weight-24 form for a central-charge-48 character
with initial dimensions `1, 0, 1` determines the form and the dimensions in grades 3–5. -/
theorem character_formula_and_dimensions (d : ℕ → ℕ)
    (hd0 : d 0 = 1) (hd1 : d 1 = 0) (hd2 : d 2 = 1) (f : ModularForm 𝒮ℒ 24)
    (character : qExpansion 1 f =
      (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
        PowerSeries.mk (fun n => (d n : ℂ))) :
    (let delta := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
     f = ModularForm.mcast (by decide) (E₄.pow 6) -
       (1488 : ℂ) • ModularForm.mcast (by decide) ((E₄.pow 3).mul delta) +
       (159769 : ℂ) • ModularForm.mcast (by decide) (delta.pow 2)) ∧
      d 3 = 42987520 ∧ d 4 = 40491909396 ∧ d 5 = 8504046600192 := by
  let dim (n : ℕ) : ℂ := d n
  have dim_zero : dim 0 = 1 := by simp [dim, hd0]
  have dim_one : dim 1 = 0 := by simp [dim, hd1]
  have dim_two : dim 2 = 1 := by simp [dim, hd2]
  have character_coeff (n : ℕ) (hn : n < 6) :
      (qExpansion 1 f).coeff n =
        ∑ i ∈ Finset.range (n + 1), (↑(shiftedSquareTable[i]?.getD 0) : ℂ) * dim (n - i) := by
    rw [character, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i < 6 := by
      have hi_range := Finset.mem_range.mp hi
      omega
    rw [coeff_convolutionPow coeff_shifted_discriminant,
      (coefficient_certificate ⟨i, hi_lt⟩).2]
    simp only [PowerSeries.coeff_mk, dim]
  have identify : f = numerator := by
    apply sub_eq_zero.mp
    apply ModularForm.sturm_bound_levelOne
    have order : (↑(3 : ℕ) : ℕ∞) ≤ (qExpansion 1 (f - numerator)).order := by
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
  change (d 3 : ℂ) = 42987520 at three
  change (d 4 : ℂ) = 40491909396 at four
  change (d 5 : ℂ) = 8504046600192 at five
  exact ⟨by simpa only [numerator] using identify,
    by exact_mod_cast three, by exact_mod_cast four, by exact_mod_cast five⟩

/-- If the discriminant square times a function is the weight-24 form with the
specified character expansion, that function satisfies the weight-zero MLDE. -/
theorem analytic_character_solves_mlde (d : ℕ → ℕ)
    (hd0 : d 0 = 1) (hd1 : d 1 = 0) (hd2 : d 2 = 1) (f : ModularForm 𝒮ℒ 24)
    (expansion : qExpansion 1 f =
      (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
        PowerSeries.mk (fun n => (d n : ℂ)))
    (F : ℍ → ℂ)
    (regularized : ∀ z, ModularForm.discriminant z ^ 2 * F z = f z) :
    C48SerreSolution.mlde 0 F = 0 := by
  have hf : f = numerator := by
    simpa only [numerator] using
      (character_formula_and_dimensions d hd0 hd1 hd2 f expansion).1
  have hF : F = C48SerreSolution.character := by
    funext z
    change F z = numerator z / ModularForm.discriminant z ^ 2
    apply (eq_div_iff (pow_ne_zero 2 (ModularForm.discriminant_ne_zero z))).2
    simpa only [mul_comm (F z), hf] using regularized z
  rw [hF]
  exact C48SerreSolution.character_solves_mlde

run_cmd do
  let name := ``character_formula_and_dimensions
  let axioms ← Lean.collectAxioms name
  let expected := #[``propext, ``Classical.choice, ``Quot.sound]
  unless axioms == expected.qsort Lean.Name.lt do
    throwError "Unexpected axiom closure for {name}: expected {expected}, got {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48Character
