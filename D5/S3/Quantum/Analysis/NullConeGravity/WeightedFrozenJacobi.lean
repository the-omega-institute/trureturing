/- GID: D5/S3/Quantum/Analysis/NullConeGravity/WeightedFrozenJacobi
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/WeightedFrozenJacobi
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The doubled Laurent frequency detects the frozen Jacobi defect. -/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi

open LaurentPolynomial

/-- Complex Laurent polynomials, with integer frequencies and finite support. -/
abbrev Laurent := LaurentPolynomial ℂ

/-- The Euler derivative on Laurent polynomials. -/
noncomputable def euler (f : Laurent) : Laurent :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset f.coeff.support
    (fun k => (k : ℂ) * f.coeff k)
    (fun k hk => Finsupp.mem_support_iff.mpr fun hz => hk (by simp [hz]))

/-- Remove the constant prescribed by the material mean. -/
noncomputable def center (A : Laurent →ₗ[ℂ] ℂ) (f : Laurent) : Laurent :=
  f - A f • 1

/-- The Laurent vector-field bracket after centering both of its inputs. -/
noncomputable def frozenBracket (A : Laurent →ₗ[ℂ] ℂ) (f g : Laurent) : Laurent :=
  center A f * euler (center A g) - center A g * euler (center A f)

/-- The cyclic sum with the bracket nested on the left. -/
noncomputable def jacobiator (A : Laurent →ₗ[ℂ] ℂ) (f g h : Laurent) : Laurent :=
  frozenBracket A (frozenBracket A f g) h +
    frozenBracket A (frozenBracket A g h) f +
    frozenBracket A (frozenBracket A h f) g

/-- The observed coefficient at the doubled frequency in the actual cyclic sum. -/
noncomputable def doubledCoefficient (A : Laurent →ₗ[ℂ] ℂ) (n : ℤ) : ℂ :=
  (jacobiator A (T n) (T (-n)) (T (2*n))).coeff (2*n)

private theorem euler_coeff (f : Laurent) (k : ℤ) :
    (euler f).coeff k = (k : ℂ) * f.coeff k := rfl

private theorem one_coeff (k : ℤ) : (1 : Laurent).coeff k = if (0 : ℤ) = k then 1 else 0 := by
  rw [← T_zero, T_apply]

private theorem euler_center (A : Laurent →ₗ[ℂ] ℂ) (f : Laurent) :
    euler (center A f) = euler f := by
  ext k
  by_cases hk : k = 0
  · simp [euler_coeff, hk]
  · have hk' : 0 ≠ k := Ne.symm hk
    simp [euler_coeff, center, AddMonoidAlgebra.coeff_sub, one_coeff, hk']

private theorem euler_T (i : ℤ) : euler (T i) = (i : ℂ) • (T i : Laurent) := by
  ext k
  by_cases hk : i = k
  · subst k
    simp [euler_coeff]
  · simp [euler_coeff, hk]

private theorem mul_T_coeff (f : Laurent) (i k : ℤ) :
    (f * T i).coeff k = f.coeff (k - i) := by
  change (f * AddMonoidAlgebra.single i 1).coeff k = f.coeff (k - i)
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

/-- A monomial on the right reads only the unshifted and frequency-shifted
coefficients of its partner, together with its mean at the monomial frequency. -/
private theorem monomial_right_coeff (A : Laurent →ₗ[ℂ] ℂ) (f : Laurent) (i k : ℤ) :
    (frozenBracket A f (T i)).coeff k =
      ((i : ℂ) - ((k - i : ℤ) : ℂ)) * f.coeff (k - i) +
        A (T i) * (k : ℂ) * f.coeff k -
        A f * (i : ℂ) * (if i = k then 1 else 0) := by
  unfold frozenBracket
  rw [euler_center, euler_center, euler_T]
  unfold center
  simp only [sub_mul, mul_smul_comm, smul_mul_assoc, one_mul,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, mul_T_coeff, mul_comm (T i), euler_coeff, T_apply]
  ring

private theorem monomial_bracket (A : Laurent →ₗ[ℂ] ℂ) (i j : ℤ) :
    frozenBracket A (T i) (T j) =
      ((j : ℂ) - (i : ℂ)) • (T (i+j) : Laurent) -
        ((j : ℂ) * A (T i)) • (T j : Laurent) +
        ((i : ℂ) * A (T j)) • (T i : Laurent) := by
  unfold frozenBracket
  rw [euler_center, euler_center, euler_T, euler_T]
  unfold center
  simp only [mul_smul_comm, smul_sub, sub_mul, smul_mul_assoc, one_mul, smul_smul,
    ← T_add, add_comm j i, sub_smul]
  abel

private theorem cyclic_coefficient (A : Laurent →ₗ[ℂ] ℂ) (hA : A 1 = 1) (n : ℤ)
    (hn : n ≠ 0) :
    doubledCoefficient A n = 4 * (n : ℂ)^2 * (1 - A (T n) * A (T (-n))) := by
  unfold doubledCoefficient jacobiator
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp (disch := omega) only [monomial_right_coeff, monomial_bracket,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_add, map_sub,
    map_smul, T_apply, LaurentPolynomial.T_zero, add_neg_cancel, hA, one_coeff,
    Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ite_eq_left, ite_eq_right, ite_true]
  ring

/-- A conjugate pair of normalized moments of modulus less than one yields a
nonzero frozen Jacobiator at every nonzero tested frequency. -/
theorem weighted_frozen_jacobi :
    let readout := doubledCoefficient
    ∀ (A : Laurent →ₗ[ℂ] ℂ) (n : ℤ), A 1 = 1 → n ≠ 0 →
      readout A n = 4 * (n : ℂ)^2 * (1 - A (T n) * A (T (-n))) ∧
      (A (T (-n)) = star (A (T n)) → ‖A (T n)‖ < 1 →
        jacobiator A (T n) (T (-n)) (T (2*n)) ≠ 0) := by
  dsimp only
  intro A n hA hn
  have hc := cyclic_coefficient A hA n hn
  refine ⟨hc, ?_⟩
  intro ha hnorm hj
  have hz : doubledCoefficient A n = 0 := by simp [doubledCoefficient, hj]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hprod : A (T n) * star (A (T n)) = 1 := by
    rw [ha, hz] at hc
    have h : 1 - A (T n) * star (A (T n)) = 0 :=
      (mul_eq_zero.mp hc.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn'))
    exact (sub_eq_zero.mp h).symm
  change A (T n) * (starRingEnd ℂ) (A (T n)) = 1 at hprod
  rw [Complex.mul_conj] at hprod
  have hr : Complex.normSq (A (T n)) = 1 := by exact_mod_cast hprod
  rw [Complex.normSq_eq_norm_sq] at hr
  nlinarith [norm_nonneg (A (T n))]

end D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi
