/- GID: D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesGenericFiber
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesGenericFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The regular parameter of the degree Rees presentation gives the Laurent generic fiber. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber
public import Mathlib.Algebra.Polynomial.Laurent

/-! Inverting the parameter of the degree Rees presentation. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesGenericFiber

open Polynomial
open PolynomialDegreeReesSpecialFiber

set_option autoImplicit false

variable {S : Type*} [CommRing S]

private lemma parameter_val (I : Ideal S[X]) :
    (parameter I : (S[X] ⧸ I)[X]) = X := by
  change presentation I (MvPolynomial.X 1) = X
  simp [presentation]

/-- Multiplication by the Rees parameter shifts coefficients and is injective. -/
theorem parameter_mul_injective (I : Ideal S[X]) :
    Function.Injective (fun a : degreeRees I => parameter I * a) := by
  intro a b h
  apply Subtype.ext
  apply Polynomial.ext
  intro n
  have hcoeff := congrArg (fun z : degreeRees I => (z : (S[X] ⧸ I)[X]).coeff (n + 1)) h
  simpa only [Subring.coe_mul, parameter_val, coeff_X_mul] using hcoeff

/-- The polynomials that enter the presentation range after multiplication by a power of t. -/
private noncomputable def cleared (I : Ideal S[X]) : Subring ((S[X] ⧸ I)[X]) where
  carrier := {p | ∃ n : ℕ, X ^ n * p ∈ degreeRees I}
  zero_mem' := ⟨0, by rw [mul_zero]; exact (degreeRees I).zero_mem⟩
  one_mem' := ⟨0, by rw [pow_zero, mul_one]; exact (degreeRees I).one_mem⟩
  neg_mem' := by
    rintro p ⟨n, hn⟩
    exact ⟨n, by rw [mul_neg]; exact (degreeRees I).neg_mem hn⟩
  mul_mem' := by
    rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact (degreeRees I).mul_mem hm hn
  add_mem' := by
    rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    have hX : X ∈ degreeRees I := parameter_val I ▸ (parameter I).property
    refine ⟨m + n, ?_⟩
    rw [mul_add]
    apply (degreeRees I).add_mem
    · rw [add_comm, pow_add, mul_assoc]
      exact (degreeRees I).mul_mem ((degreeRees I).pow_mem hX n) hm
    · rw [pow_add, mul_assoc]
      exact (degreeRees I).mul_mem ((degreeRees I).pow_mem hX m) hn

private lemma mem_cleared_of_mem {I : Ideal S[X]} {p : (S[X] ⧸ I)[X]}
    (hp : p ∈ degreeRees I) : p ∈ cleared I :=
  ⟨0, by simpa only [pow_zero, one_mul] using hp⟩

private lemma C_mem_cleared (I : Ideal S[X]) (a : S[X] ⧸ I) : C a ∈ cleared I := by
  have hX : C (Ideal.Quotient.mk I X) ∈ cleared I := by
    refine ⟨1, MvPolynomial.X 0, ?_⟩
    rw [pow_one, mul_comm X]
    simp [presentation]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (cleared I).add_mem hp hq
  | monomial n s =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    apply (cleared I).mul_mem _ ((cleared I).pow_mem hX n)
    exact mem_cleared_of_mem ⟨MvPolynomial.C s, by simp [presentation]⟩

private lemma exists_pow_mul_mem_degreeRees (I : Ideal S[X]) (p : (S[X] ⧸ I)[X]) :
    ∃ n : ℕ, X ^ n * p ∈ degreeRees I := by
  change p ∈ cleared I
  have hX : X ∈ cleared I := mem_cleared_of_mem
    (parameter_val I ▸ (parameter I).property)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (cleared I).add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact (cleared I).mul_mem (C_mem_cleared I a) ((cleared I).pow_mem hX n)

/-- The Laurent ring is a Rees algebra via the presentation range inclusion. -/
noncomputable instance genericFiberAlgebra (I : Ideal S[X]) :
    Algebra (degreeRees I) (LaurentPolynomial (S[X] ⧸ I)) :=
  (Polynomial.toLaurent.comp (degreeRees I).subtype).toAlgebra

private lemma algebraMap_parameter (I : Ideal S[X]) :
    algebraMap (degreeRees I) (LaurentPolynomial (S[X] ⧸ I)) (parameter I) =
      LaurentPolynomial.T 1 := by
  change toLaurent ((parameter I : (degreeRees I)) : (S[X] ⧸ I)[X]) = _
  rw [parameter_val, toLaurent_X]

/-- The Laurent ring localizes the presentation range at powers of its actual parameter. -/
instance genericFiberIsLocalization (I : Ideal S[X]) :
    IsLocalization.Away (parameter I) (LaurentPolynomial (S[X] ⧸ I)) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, algebraMap_parameter]
    exact (LaurentPolynomial.isUnit_T 1).pow n
  surj z := by
    obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hp⟩ :=
      IsLocalization.surj (Submonoid.powers (X : (S[X] ⧸ I)[X])) z
    change z * toLaurent (X ^ m) = toLaurent p at hp
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_degreeRees I p
    refine ⟨(⟨X ^ n * p, hn⟩, ⟨parameter I ^ (m + n), m + n, rfl⟩), ?_⟩
    change z * toLaurent (((parameter I ^ (m + n) : degreeRees I) : (S[X] ⧸ I)[X])) =
      toLaurent (X ^ n * p)
    rw [Subring.coe_pow, parameter_val, pow_add, map_mul, ← mul_assoc, hp, ← map_mul, mul_comm]
  exists_of_eq {p q} hpq := by
    change toLaurent (p : (S[X] ⧸ I)[X]) = toLaurent (q : (S[X] ⧸ I)[X]) at hpq
    have heq : p = q := Subtype.ext (toLaurent_injective hpq)
    exact ⟨1, congrArg _ heq⟩

/-- Localization at the actual Rees parameter gives Laurent polynomials over S[X]/I.
The equivalence commutes with the canonical maps from the degree Rees ring. -/
noncomputable def genericFiberEquiv (I : Ideal S[X]) :
    Localization.Away (parameter I) ≃ₐ[degreeRees I] LaurentPolynomial (S[X] ⧸ I) :=
  Localization.algEquiv (Submonoid.powers (parameter I)) _

end D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesGenericFiber
