/- GID: D5/S3/VertexAlgebra/StateField/C48SerreSolution
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48SerreSolution
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: An analytic solution to the c = 48 fourth-order MLDE. -/

module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-!
# The analytic numerator for the central-charge-48 Tuite–Van MLDE

The weight-24 character numerator satisfies
the weight shift of the fourth-order equation in Section 6 (ℓ = 3) of Tuite and Van,
[*On Exceptional Vertex Operator (Super) Algebras*](https://arxiv.org/html/1401.5229v1#S6.EGx37).
The iterated Serre derivatives start at weight 24, and every term of the
resulting differential expression has weight 32. Division by the nonvanishing
discriminant square gives the weight-zero solution on the upper half-plane.
-/

compile_only_with_mathlib

public section

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48SerreSolution

open Derivative ModularForm UpperHalfPlane
open scoped Manifold MatrixGroups

noncomputable section

local notation "Δ" => ModularForm.discriminant

private theorem mdiff_E₄ : MDiff (E₄ : ℍ → ℂ) := E₄.holo'
private theorem mdiff_E₆ : MDiff (E₆ : ℍ → ℂ) := E₆.holo'
private theorem mdiff_discriminant : MDiff Δ := CuspForm.discriminant.holo'

private theorem serreDerivative_pow (k : ℂ) {F : ℍ → ℂ} (hF : MDiff F) (n : ℕ)
    {weight : ℂ} (hw : weight = (n : ℂ) * k) :
    serreDerivative weight (F ^ n) =
      fun z ↦ (n : ℂ) * F z ^ (n - 1) * serreDerivative k F z := by
  subst weight
  funext z
  cases n with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, zero_mul, serreDerivative_apply, sub_zero]
    exact congrFun (normalizedDerivOfComplex_const (1 : ℂ)) z
  | succ n =>
    have hpow (x : ℂ) : x ^ n.succ = x ^ n * x := pow_succ x n
    simp only [serreDerivative_apply, normalizedDerivOfComplex_pow F _ hF,
      Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, Nat.succ_sub_one, hpow]
    ring

private theorem discriminant_relation (z : ℍ) :
    E₄ z ^ 3 - E₆ z ^ 2 - 1728 * Δ z = 0 := by
  linear_combination (-1728 : ℂ) * ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z

private theorem serreDerivative_discriminant : serreDerivative 12 Δ = 0 := by
  have hΔ : (1728 : ℂ) • Δ = (E₄ : ℍ → ℂ) ^ 3 - (E₆ : ℍ → ℂ) ^ 2 := by
    funext z
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.pow_apply]
      using (sub_eq_zero.mp (discriminant_relation z)).symm
  have h : (1728 : ℂ) • serreDerivative 12 Δ =
      serreDerivative 12 ((E₄ : ℍ → ℂ) ^ 3) -
        serreDerivative 12 ((E₆ : ℍ → ℂ) ^ 2) := by
    rw [← serreDerivative_smul 12 1728 mdiff_discriminant, hΔ,
      serreDerivative_sub 12 (mdiff_E₄.pow 3) (mdiff_E₆.pow 2)]
  funext z
  have hz := congrFun h z
  simp only [serreDerivative_pow 4 mdiff_E₄ 3 (weight := 12) (by norm_num),
    serreDerivative_pow 6 mdiff_E₆ 2 (weight := 12) (by norm_num),
    serreDerivative_E₄, serreDerivative_E₆, Pi.smul_apply, Pi.sub_apply,
    Pi.pow_apply, smul_eq_mul] at hz
  simp only [Pi.zero_apply]
  linear_combination (1 / 1728 : ℂ) * hz

private def monomial (a b c : ℕ) : ℍ → ℂ :=
  (E₄ : ℍ → ℂ) ^ a * (E₆ : ℍ → ℂ) ^ b * Δ ^ c

private theorem monomial_apply (a b c : ℕ) (z : ℍ) :
    monomial a b c z = E₄ z ^ a * E₆ z ^ b * Δ z ^ c := rfl

private theorem mdiff_monomial (a b c : ℕ) : MDiff (monomial a b c) :=
  ((mdiff_E₄.pow a).mul (mdiff_E₆.pow b)).mul (mdiff_discriminant.pow c)

private theorem serreDerivative_monomial (a b c : ℕ) {weight : ℂ}
    (hw : weight = (a : ℂ) * 4 + (b : ℂ) * 6 + (c : ℂ) * 12) :
    serreDerivative weight (monomial a b c) =
      fun z ↦ (-(a : ℂ) / 3) * E₄ z ^ (a - 1) * E₆ z ^ (b + 1) * Δ z ^ c +
        (-(b : ℂ) / 2) * E₄ z ^ (a + 2) * E₆ z ^ (b - 1) * Δ z ^ c := by
  subst weight
  unfold monomial
  rw [serreDerivative_mul _ _ ((mdiff_E₄.pow a).mul (mdiff_E₆.pow b))
      (mdiff_discriminant.pow c),
    serreDerivative_mul _ _ (mdiff_E₄.pow a) (mdiff_E₆.pow b),
    serreDerivative_pow 4 mdiff_E₄ a rfl, serreDerivative_pow 6 mdiff_E₆ b rfl,
    serreDerivative_pow 12 mdiff_discriminant c rfl]
  funext z
  simp only [serreDerivative_E₄, serreDerivative_E₆, serreDerivative_discriminant,
    Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, pow_add, pow_one, mul_zero, add_zero]
  ring

/-- The level-one weight-24 form obtained by regularizing the character by `Δ²`. -/
@[expose] def numerator : ModularForm 𝒮ℒ 24 :=
  let delta := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  ModularForm.mcast (by decide) (E₄.pow 6) -
    (1488 : ℂ) • ModularForm.mcast (by decide) ((E₄.pow 3).mul delta) +
    (159769 : ℂ) • ModularForm.mcast (by decide) (delta.pow 2)

private theorem numerator_apply (z : ℍ) :
    numerator z = E₄ z ^ 6 - 1488 * E₄ z ^ 3 * Δ z + 159769 * Δ z ^ 2 := by
  change E₄ z ^ 6 - 1488 * (E₄ z ^ 3 * Δ z) + 159769 * Δ z ^ 2 = _
  ring

private theorem coe_numerator :
    (numerator : ℍ → ℂ) = monomial 6 0 0 - (1488 : ℂ) • monomial 3 0 1 +
      (159769 : ℂ) • monomial 0 0 2 := by
  funext z
  simp only [numerator_apply, monomial_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, pow_zero, pow_one, one_mul, mul_one]
  ring

private def firstDerivative : ℍ → ℂ :=
  (1488 : ℂ) • monomial 2 1 1 - (2 : ℂ) • monomial 5 1 0

private def secondDerivative : ℍ → ℂ :=
  monomial 7 0 0 + (10 / 3 : ℂ) • monomial 4 2 0 -
    (744 : ℂ) • monomial 4 0 1 - (992 : ℂ) • monomial 1 2 1

private def thirdDerivative : ℍ → ℂ :=
  (1984 : ℂ) • monomial 3 1 1 + (992 / 3 : ℂ) • monomial 0 3 1 -
    (17 / 3 : ℂ) • monomial 6 1 0 - (40 / 9 : ℂ) • monomial 3 3 0

private def fourthDerivative : ℍ → ℂ :=
  (17 / 6 : ℂ) • monomial 8 0 0 + (18 : ℂ) • monomial 5 2 0 +
    (40 / 9 : ℂ) • monomial 2 4 0 - (992 : ℂ) • monomial 5 0 1 -
    (2480 : ℂ) • monomial 2 2 1

private theorem serreDerivative_numerator :
    serreDerivative 24 (numerator : ℍ → ℂ) = firstDerivative := by
  rw [coe_numerator, firstDerivative]
  funext z
  simp (disch := first
    | solve_by_elim only [mdiff_monomial, MDifferentiable.sub, MDifferentiable.const_smul]
    | norm_num) only [serreDerivative_add, serreDerivative_sub, serreDerivative_smul,
      serreDerivative_monomial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      monomial_apply]
  norm_num1
  ring

private theorem serreDerivative_first : serreDerivative 26 firstDerivative = secondDerivative := by
  rw [firstDerivative, secondDerivative]
  funext z
  simp (disch := first
    | solve_by_elim only [mdiff_monomial, MDifferentiable.const_smul]
    | norm_num) only [serreDerivative_sub, serreDerivative_smul, serreDerivative_monomial,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, monomial_apply]
  norm_num1
  ring

private theorem serreDerivative_second : serreDerivative 28 secondDerivative = thirdDerivative := by
  rw [secondDerivative, thirdDerivative]
  funext z
  simp (disch := first
    | solve_by_elim (maxDepth := 12) only [mdiff_monomial, MDifferentiable.add, MDifferentiable.sub,
        MDifferentiable.const_smul]
    | norm_num) only [serreDerivative_add, serreDerivative_sub, serreDerivative_smul,
      serreDerivative_monomial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      monomial_apply]
  norm_num1
  ring

private theorem serreDerivative_third : serreDerivative 30 thirdDerivative = fourthDerivative := by
  rw [thirdDerivative, fourthDerivative]
  funext z
  simp (disch := first
    | solve_by_elim (maxDepth := 12) only [mdiff_monomial, MDifferentiable.add, MDifferentiable.sub,
        MDifferentiable.const_smul]
    | norm_num) only [serreDerivative_add, serreDerivative_sub, serreDerivative_smul,
      serreDerivative_monomial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      monomial_apply]
  norm_num1
  ring

/-- Tuite–Van's c = 48 differential expression with initial Serre weight `k`.
Their Eisenstein series of weights 2, 4, and 6 are Mathlib's
normalized series multiplied by `-1/12`, `1/720`, and `-1/30240`, respectively. -/
@[expose] def mlde (k : ℂ) (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  let d₁ := serreDerivative k F
  let d₂ := serreDerivative (k + 2) d₁
  let d₃ := serreDerivative (k + 4) d₂
  let d₄ := serreDerivative (k + 6) d₃
  27737 * d₄ z - (3275071 / 36) * E₄ z * d₂ z +
    (27049703 / 216) * E₆ z * d₁ z - 56448 * E₄ z ^ 2 * F z

private theorem mlde_numerator_factorization (z : ℍ) :
    mlde 24 (numerator : ℍ → ℂ) z =
      -(E₄ z ^ 2) * (E₄ z ^ 3 - E₆ z ^ 2 - 1728 * Δ z) *
        (2478025 * E₄ z ^ 3 + 4437920 * E₆ z ^ 2 - 187888344 * Δ z) / 36 := by
  simp only [mlde, show (24 : ℂ) + 2 = 26 by norm_num,
    show (24 : ℂ) + 4 = 28 by norm_num, show (24 : ℂ) + 6 = 30 by norm_num,
    serreDerivative_numerator, serreDerivative_first, serreDerivative_second,
    serreDerivative_third]
  simp only [numerator_apply, firstDerivative, secondDerivative, fourthDerivative,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, monomial_apply]
  ring

/-- The regularized central-charge-48 character satisfies the weight-24 MLDE on `ℍ`. -/
theorem numerator_solves_mlde : mlde 24 (numerator : ℍ → ℂ) = 0 := by
  funext z
  simp only [mlde_numerator_factorization, discriminant_relation z, mul_zero, zero_mul,
    zero_div, Pi.zero_apply]

/-- The analytic central-charge-48 character candidate on the upper half-plane. -/
@[expose] def character : ℍ → ℂ := (numerator : ℍ → ℂ) / Δ ^ 2

private theorem discriminant_sq_ne_zero (z : ℍ) : Δ z ^ 2 ≠ 0 :=
  pow_ne_zero 2 (discriminant_ne_zero z)

private theorem serreDerivative_mul_discriminant_sq (k : ℂ) {F : ℍ → ℂ} (hF : MDiff F) :
    serreDerivative (k + 24) (F * Δ ^ 2) = serreDerivative k F * Δ ^ 2 := by
  have hd : serreDerivative 24 (Δ ^ 2) = 0 := by
    rw [serreDerivative_pow 12 mdiff_discriminant 2 (by norm_num),
      serreDerivative_discriminant]
    funext z
    simp
  rw [serreDerivative_mul k 24 hF (mdiff_discriminant.pow 2), hd, mul_zero, add_zero]

private theorem mlde_mul_discriminant_sq {F : ℍ → ℂ} (hF : MDiff F) (z : ℍ) :
    mlde 24 (F * Δ ^ 2) z = mlde 0 F z * Δ z ^ 2 := by
  have h₁ := serreDerivative_mul_discriminant_sq 0 hF
  have hF₁ := serreDerivative_mdifferentiable 0 hF
  have h₂ := serreDerivative_mul_discriminant_sq 2 hF₁
  have hF₂ := serreDerivative_mdifferentiable 2 hF₁
  have h₃ := serreDerivative_mul_discriminant_sq 4 hF₂
  have hF₃ := serreDerivative_mdifferentiable 4 hF₂
  have h₄ := serreDerivative_mul_discriminant_sq 6 hF₃
  norm_num1 at h₁ h₂ h₃ h₄
  unfold mlde
  dsimp only
  norm_num1
  rw [h₁, h₂, h₃, h₄]
  simp only [Pi.mul_apply, Pi.pow_apply]
  ring

/-- The analytic quotient by `Δ²` solves the weight-zero Tuite–Van MLDE on `ℍ`. -/
theorem character_solves_mlde : mlde 0 character = 0 := by
  have hdiff : MDiff character :=
    numerator.holo'.div (mdiff_discriminant.pow 2) discriminant_sq_ne_zero
  have hproduct : character * Δ ^ 2 = (numerator : ℍ → ℂ) := by
    funext z
    exact div_mul_cancel₀ (numerator z) (discriminant_sq_ne_zero z)
  funext z
  have hz := mlde_mul_discriminant_sq hdiff z
  rw [hproduct, numerator_solves_mlde, Pi.zero_apply] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_right (discriminant_sq_ne_zero z)

#print axioms numerator_solves_mlde
#print axioms character_solves_mlde

end

end D5.S3.VertexAlgebra.StateField.C48SerreSolution
