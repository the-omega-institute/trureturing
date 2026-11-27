/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/P48qNativeContraction
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The cubic scalar contraction and Fourier coefficients for the native P48q action. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qTwistedChargeAction
import D5.S3.VertexAlgebra.Lattice.Orbifold.ThirdTwistedScalarLocality
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48qNativeContraction

open LatticeGeneratingFieldLocality (Charge bilinear)
open P48qTwistedChargeAction (lattice g g_cube g_isometry)
open ThirdTwistedContraction (binomialUnit clearedContractionTaylorPolynomial)
open PowerSeries
open scoped BigOperators

local notation "ζ" => (ThirdTwistedChargeCocycle.zeta : ℂ)

/-- The series in the scalar exponential in the native cover coordinate. -/
abbrev contractionExponent : Charge lattice → Charge lattice → PowerSeries ℂ :=
  ThirdTwistedContraction.contractionExponent lattice g ζ

/-- The complex scalar extension of the native lattice pairing. -/
abbrev complexPairing : LinearMap.BilinForm ℂ (Fin lattice.rank → ℂ) :=
  ThirdTwistedContraction.complexPairing lattice

/-- Fourier component for eigenvalue `u⁻¹` when `u ^ 3 = 1`. -/
abbrev fourierComponent : ℂ → Charge lattice → (Fin lattice.rank → ℂ) :=
  ThirdTwistedContraction.fourierComponent lattice g

theorem coeff_contractionExponent (a b : Charge lattice) (n : ℕ) :
    coeff n (contractionExponent a b) = if n = 0 then 0 else
      -(∑ j ∈ Finset.range 3,
        (bilinear lattice ((g^[j]) a) b : ℂ) * ζ ^ (j * n)) / (n : ℂ) :=
  coeff_mk _ _

@[simp] theorem constantCoeff_contractionExponent (a b : Charge lattice) :
    constantCoeff (contractionExponent a b) = 0 :=
  ThirdTwistedContraction.constantCoeff_contractionExponent lattice g ζ a b

/-- The scalar contraction for the native P48q action. -/
theorem scalar_contraction (a b : Charge lattice) :
    (exp ℂ).subst (contractionExponent a b) =
      (↑(∏ j ∈ Finset.range 3,
        binomialUnit (ζ ^ j) ^ bilinear lattice ((g^[j]) a) b) : PowerSeries ℂ) :=
  ThirdTwistedContraction.scalar_contraction lattice g ζ a b

/-- At positive frequency `n/3`, the coefficient uses the pairing of complementary
Fourier components. For `u = ζ^(n % 3)`, the second component has eigenvalue `u`. -/
theorem coeff_contractionExponent_opposite (a b : Charge lattice) {n : ℕ} (hn : n ≠ 0) :
    coeff n (contractionExponent a b) =
      -(complexPairing (fourierComponent (ζ ^ (n % 3)) a)
        (fourierComponent ((ζ ^ (n % 3)) ^ 2) b)) / ((n : ℂ) / 3) :=
  ThirdTwistedContraction.coeff_contractionExponent_opposite lattice g ζ g_cube g_isometry
    (IsPrimitiveRoot.coe_units_iff.mpr ThirdTwistedChargeCocycle.zeta_primitive).pow_eq_one a b hn

/-- The native contraction exponential after clearing in the ratio coordinate. -/
theorem scalar_contraction_X_clear (a b : Charge lattice) (N : ℕ)
    (hN : ∀ j ∈ Finset.range 3,
      0 ≤ (N : ℤ) + bilinear lattice ((P48qTwistedChargeAction.g^[j]) a) b) :
    (1 - PowerSeries.X ^ 3) ^ N * (PowerSeries.exp ℂ).subst (contractionExponent a b) =
      (clearedContractionTaylorPolynomial lattice P48qTwistedChargeAction.g ζ a b N : PowerSeries ℂ) :=
  ThirdTwistedContraction.scalar_contraction_X_clear lattice g a b N hN

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48qNativeContraction

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.ThirdTwistedContraction

open LatticeGeneratingFieldLocality (Charge bilinear)
open P48qTwistedChargeAction (lattice g_cube g_isometry)
open scoped BigOperators LaurentSeries RatFunc

open private sum_orbitPairing coe_reciprocityPhase from
  D5.S3.VertexAlgebra.Lattice.Orbifold.ThirdTwistedContractionReciprocity

local notation "ζ" => ThirdTwistedChargeCocycle.zeta

/-- The native power series is the expansion at `X = 0` with root parameter `ζ`. -/
theorem rationalContraction_X_expansion_native (a b : Charge lattice) :
    (rationalContraction lattice P48qTwistedChargeAction.g ζ a b RatFunc.X : LaurentSeries ℂ) =
      ((PowerSeries.exp ℂ).subst (P48qNativeContraction.contractionExponent a b) : LaurentSeries ℂ) := by
  rw [P48qNativeContraction.scalar_contraction]
  simpa only [Units.val_pow_eq_pow_val] using
    rationalContraction_X_expansion lattice P48qTwistedChargeAction.g ζ a b

/-- Reciprocity for the factors `1 - ζ^(-j) X` in the native lattice.
Both products use the negative-index convention and the phase is explicit. -/
theorem rationalContraction_negative_reciprocity (a b : Charge lattice) :
    let g := P48qTwistedChargeAction.g
    rationalContraction lattice g ζ⁻¹ a b RatFunc.X =
      RatFunc.X ^ (∑ j ∈ Finset.range 3, bilinear lattice ((g^[j]) a) b) *
        RatFunc.C (∏ j ∈ Finset.range 3,
          (-((ζ : ℂ) ^ (-(j : ℤ)))) ^ bilinear lattice ((g^[j]) a) b) *
        rationalContraction lattice g ζ⁻¹ b a RatFunc.X⁻¹ := by
  have hζ : (ζ⁻¹ : ℂˣ) ^ (3 : ℕ) = 1 := by
    rw [inv_pow, ThirdTwistedChargeCocycle.zeta_primitive.pow_eq_one, inv_one]
  dsimp only
  have h := rationalContraction_reciprocity lattice P48qTwistedChargeAction.g g_cube g_isometry
    ζ⁻¹ hζ a b RatFunc.X RatFunc.X_ne_zero
  rw [← sum_orbitPairing lattice P48qTwistedChargeAction.g a b, coe_reciprocityPhase] at h
  simpa only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow, zpow_neg,
    zpow_natCast] using h

end D5.S3.VertexAlgebra.Lattice.Orbifold.ThirdTwistedContraction
