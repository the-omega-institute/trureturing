/- GID: D5/S3/VertexAlgebra/GenusFive/WardTwoJetInterpolation
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/GenusFive/WardTwoJetInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The canonical representative of three boundary jets decides the degree cutoff. -/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Ward two-jet interpolation

The value, derivative, and second Hasse derivative modulo a monic polynomial
coprime to its derivative determine a single residue class modulo its cube.
The monic remainder has minimal degree among all polynomials with those jets.
On a pencil with simple nodes, the modulus is the monic discriminant and the
three remainders encode the Taylor coefficients through order two.
-/

public section

namespace D5.S3.VertexAlgebra.GenusFive

open Polynomial

set_option autoImplicit false

variable {K : Type*} [CommRing K]

private theorem hasseDeriv_two_mul (P Q : K[X]) :
    hasseDeriv 2 (P * Q) =
      P * hasseDeriv 2 Q + (P.derivative * Q.derivative + hasseDeriv 2 P * Q) := by
  have h : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hasseDeriv_mul, h]
  simp [Finset.sum_insert]

private theorem dvd_hasseDeriv_two_mul_self_mul_iff (D Q : K[X]) :
    D ∣ hasseDeriv 2 (D * (D * Q)) ↔ D ∣ D.derivative ^ 2 * Q := by
  rw [hasseDeriv_two_mul, derivative_mul, mul_add,
    dvd_add_right (dvd_mul_right D (hasseDeriv 2 (D * Q))),
    dvd_add_left ((dvd_mul_right D Q).mul_left (hasseDeriv 2 D)),
    dvd_add_left ((dvd_mul_right D Q.derivative).mul_left D.derivative),
    pow_two, mul_assoc]

/-- The first three Hasse derivatives vanish modulo `D` exactly when `D ^ 3`
divides the polynomial, provided `D` and its derivative are coprime. -/
private theorem dvd_twoJet_iff_cube_dvd {D P : K[X]} (hcop : IsCoprime D D.derivative) :
    (D ∣ P ∧ D ∣ P.derivative ∧ D ∣ hasseDeriv 2 P) ↔ D ^ 3 ∣ P := by
  have cube_mul (T : K[X]) : D ^ 3 * T = D * (D * (D * T)) := by
    rw [show D ^ 3 = D ^ 2 * D from pow_succ D 2]
    simp only [pow_two, mul_assoc]
  constructor
  · rintro ⟨⟨Q, rfl⟩, hderiv, hhasse⟩
    rw [derivative_mul, dvd_add_left (dvd_mul_right D Q.derivative)] at hderiv
    obtain ⟨S, rfl⟩ := hcop.dvd_of_dvd_mul_left hderiv
    rw [dvd_hasseDeriv_two_mul_self_mul_iff] at hhasse
    have hcopSq : IsCoprime D (D.derivative ^ 2) := hcop.pow_right
    obtain ⟨T, rfl⟩ := hcopSq.dvd_of_dvd_mul_left hhasse
    exact ⟨T, (cube_mul T).symm⟩
  · rintro ⟨T, rfl⟩
    rw [cube_mul]
    refine ⟨dvd_mul_right _ _, ?_, ?_⟩
    · rw [derivative_mul]
      exact dvd_add ((dvd_mul_right D (D * T)).mul_left D.derivative) (dvd_mul_right _ _)
    · rw [dvd_hasseDeriv_two_mul_self_mul_iff]
      exact (dvd_mul_right D T).mul_left (D.derivative ^ 2)

/-- Equality of the order-zero, order-one and order-two jet remainders modulo
`D` is equivalent to equality of the remainders modulo `D ^ 3`. -/
private theorem twoJet_modByMonic_eq_iff {D P Q : K[X]} (hD : D.Monic)
    (hcop : IsCoprime D D.derivative) :
    (P %ₘ D = Q %ₘ D ∧
      P.derivative %ₘ D = Q.derivative %ₘ D ∧
      hasseDeriv 2 P %ₘ D = hasseDeriv 2 Q %ₘ D) ↔
    P %ₘ (D ^ 3) = Q %ₘ (D ^ 3) := by
  calc
    _ ↔ D ^ 3 ∣ P - Q := by
      rw [← dvd_twoJet_iff_cube_dvd hcop, derivative_sub, (hasseDeriv 2).map_sub P Q]
      simp only [← modByMonic_eq_zero_iff_dvd hD, sub_modByMonic, sub_eq_zero]
    _ ↔ _ := by
      rw [← modByMonic_eq_zero_iff_dvd (hD.pow 3), sub_modByMonic, sub_eq_zero]

/-- A polynomial with the prescribed jet remainders exists at or below the given
degree bound if and only if their canonical representative meets that bound. -/
theorem exists_degree_le_with_twoJet_iff
    {D R A₀ A₁ A₂ : K[X]} (hD : D.Monic) (hcop : IsCoprime D D.derivative)
    (hR : R.degree < (D ^ 3).degree)
    (hR₀ : R %ₘ D = A₀) (hR₁ : R.derivative %ₘ D = A₁)
    (hR₂ : hasseDeriv 2 R %ₘ D = A₂) (b : ℕ) :
    (∃ P : K[X], P.degree ≤ (b : WithBot ℕ) ∧
      P %ₘ D = A₀ ∧ P.derivative %ₘ D = A₁ ∧ hasseDeriv 2 P %ₘ D = A₂) ↔
    R.degree ≤ (b : WithBot ℕ) := by
  constructor
  · rintro ⟨P, hP, hP₀, hP₁, hP₂⟩
    have : Nontrivial K :=
      Nontrivial.of_polynomial_ne (fun h => hR.ne (congrArg degree h))
    have hsame : P %ₘ (D ^ 3) = R %ₘ (D ^ 3) :=
      (twoJet_modByMonic_eq_iff hD hcop).mp
        ⟨hP₀.trans hR₀.symm, hP₁.trans hR₁.symm, hP₂.trans hR₂.symm⟩
    have hrem : P %ₘ (D ^ 3) = R :=
      hsame.trans ((modByMonic_eq_self_iff (hD.pow 3)).2 hR)
    calc
      R.degree = (P %ₘ (D ^ 3)).degree := congrArg degree hrem.symm
      _ ≤ P.degree := degree_modByMonic_le_left
      _ ≤ (b : WithBot ℕ) := hP
  · intro h
    exact ⟨R, h, hR₀, hR₁, hR₂⟩

end D5.S3.VertexAlgebra.GenusFive
