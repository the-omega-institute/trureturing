/- GID: D5/S3/VertexAlgebra/HalfFock/LatticeHalfFockOrthogonalChargeAction
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/HalfFock/LatticeHalfFockOrthogonalChargeAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed charge pairs transport the actual ground along charge-orthogonal oscillators. -/

/- proof_shape: correctedField_charge_pair_orthogonal_one_oscillator: content
   proof_shape: groundAction_mem_of_fixedParitySlice_stable: content
   admission_basis: escape-witness
   escape_witness: For a charge-orthogonal polarization, the linear combination of
   annihilation corrections vanishes at the native leading exponent. The two
   charge terms then act by the same nonzero scalar times the actual ground action.
   Literature status: classical twisted lattice construction, with no novelty claim. -/

import D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockParityField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockOrthogonalChargeAction

open LatticeGeneratingFieldLocality
open LatticeFiniteNegativeGeneration (bilinear_neg_left)
open LatticeHalfFockChargedCoefficients
open LatticeHalfFockChargedTensorCoefficients
open LatticeHalfFockChargedMonodromy (ground_neg norm_neg norm_even)
open LatticeHalfFockCorrectedField
open LatticeHalfFockParityField (fixedParitySlice paritySpace)
open LatticeInvolution (FixedCarrier mem_fixedSpace thetaLinear theta_single)
open MvPolynomial (X)
open scoped BigOperators TensorProduct VertexOperator

noncomputable section

/-- The creator correction for a single frequency factors through the Gram pairing. -/
private theorem oscillatorCoefficient_X_sum (D : LatticeData) (charge : Charge D)
    (e : ℤ) (j : ℕ) (c : Fin D.rank → ℂ) :
    oscillatorCoefficient D charge e (∑ i, c i • (X (i, j) : Oscillator D)) =
      (∑ i, c i • (X (i, j) : Oscillator D)) * oscillatorCoefficient D charge e 1 -
        (∑ i, c i * (bilinear D charge (unitCharge D i) : ℂ)) •
          oscillatorCoefficient D charge (e + ((2 * j + 1 : ℕ) : ℤ)) 1 := by
  have on_X (i : Fin D.rank) :
      oscillatorCoefficient D charge e (X (i, j)) =
        X (i, j) * oscillatorCoefficient D charge e 1 -
          (bilinear D charge (unitCharge D i) : ℂ) •
            oscillatorCoefficient D charge (e + ((2 * j + 1 : ℕ) : ℤ)) 1 := by
    simpa only [mul_one, LatticeHalfFockChargedCoefficients.omega] using
      oscillator_coefficient_X_mul D charge e (i, j) (1 : Oscillator D)
  simp only [map_sum, map_smul, on_X, smul_sub, ← smul_mul_assoc, smul_smul,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_smul]

private theorem chargedCoefficient_orthogonal_one_oscillator (D : LatticeData)
    (hu : IsUnit D.G.det) (charge : Charge D) (j : ℕ) (c : Fin D.rank → ℂ)
    (hc : (∑ i, c i * (bilinear D charge (unitCharge D i) : ℂ)) = 0)
    (g : ActualGround D hu) :
    chargedCoefficient D hu charge (-chargeNorm D charge)
        ((∑ i, c i • (X (i, j) : Oscillator D)) ⊗ₜ[ℂ] g) =
      chargeScalar D charge •
        ((∑ i, c i • (X (i, j) : Oscillator D)) ⊗ₜ[ℂ] groundAction D hu charge g) := by
  let P : Oscillator D := ∑ i, c i • (X (i, j) : Oscillator D)
  let multiply : Module.End ℂ (ActualTensor D hu) :=
    TensorProduct.map (LinearMap.mulLeft ℂ P) LinearMap.id
  have on_P : oscillatorCoefficient D charge (-chargeNorm D charge) P =
      P * oscillatorCoefficient D charge (-chargeNorm D charge) 1 := by
    dsimp only [P]
    rw [oscillatorCoefficient_X_sum, hc, zero_smul, sub_zero]
  change chargedCoefficient D hu charge (-chargeNorm D charge) (P ⊗ₜ[ℂ] g) =
    chargeScalar D charge • (P ⊗ₜ[ℂ] groundAction D hu charge g)
  calc
    _ = multiply (chargedCoefficient D hu charge (-chargeNorm D charge)
        ((1 : Oscillator D) ⊗ₜ[ℂ] g)) := by
      simp only [multiply, chargedCoefficient, LinearMap.smul_apply, TensorProduct.map_tmul,
        map_smul, LinearMap.mulLeft_apply, LinearMap.id_apply, on_P]
    _ = _ := by
      rw [charged_vacuum_coefficient, neg_add_cancel, creation_zero]
      simp only [multiply, map_smul, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
        LinearMap.id_apply, mul_one]

/-- The literal corrected charge pair acts by the lifted ground action on a
one-oscillator polarization orthogonal to the charge in the Gram form. -/
theorem correctedField_charge_pair_orthogonal_one_oscillator (D : LatticeData)
    (hu : IsUnit D.G.det) (charge : Charge D) (j : ℕ) (c : Fin D.rank → ℂ)
    (hc : (∑ i, c i * (bilinear D charge (unitCharge D i) : ℂ)) = 0)
    (g : ActualGround D hu) :
    (correctedField D hu (Finsupp.single charge (1 : Oscillator D) +
      Finsupp.single (-charge) 1)).coeff (-chargeNorm D charge)
        ((∑ i, c i • (X (i, j) : Oscillator D)) ⊗ₜ[ℂ] g) =
      (2 * chargeScalar D charge) •
        ((∑ i, c i • (X (i, j) : Oscillator D)) ⊗ₜ[ℂ] groundAction D hu charge g) := by
  have horth_neg : (∑ i, c i * (bilinear D (-charge) (unitCharge D i) : ℂ)) = 0 := by
    simp only [bilinear_neg_left, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, hc, neg_zero]
  have hpos := chargedCoefficient_orthogonal_one_oscillator D hu charge j c hc g
  have hneg := chargedCoefficient_orthogonal_one_oscillator D hu (-charge) j c horth_neg g
  have hscalar_neg : chargeScalar D (-charge) = chargeScalar D charge := by
    simp only [chargeScalar, norm_neg]
  rw [norm_neg, hscalar_neg, ground_neg] at hneg
  -- Additivity also counts both terms when charge = 0.
  simp only [map_add, Pi.add_apply, LinearMap.add_apply, corrected_singleton_coeff_charged,
    chargedField, HVertexOperator.coeff_of_coeff]
  rw [hpos, hneg, two_mul, add_smul]

/-- Stability under the fixed parity modes transports ground vectors along a
charge whenever the chosen one-oscillator polarization is orthogonal to it. -/
theorem groundAction_mem_of_fixedParitySlice_stable (D : LatticeData)
    (hu : IsUnit D.G.det) (S : Submodule ℂ (paritySpace D hu (-1)))
    (stable : ∀ (a : FixedCarrier D) (n : ℤ) (x : paritySpace D hu (-1)),
      x ∈ S → ((fixedParitySlice D hu (-1) a)[[n]]) x ∈ S)
    (charge : Charge D) (j : ℕ) (c : Fin D.rank → ℂ)
    (hc : (∑ i, c i * (bilinear D charge (unitCharge D i) : ℂ)) = 0)
    (g : ActualGround D hu) (x : paritySpace D hu (-1)) (hx : x ∈ S)
    (hval : x.val = (∑ i, c i • (X (i, j) : Oscillator D)) ⊗ₜ[ℂ] g) :
    ((∑ i, c i • (X (i, j) : Oscillator D)) ⊗ₜ[ℂ] groundAction D hu charge g) ∈
      S.map (paritySpace D hu (-1)).subtype := by
  let a : FixedCarrier D := ⟨Finsupp.single charge 1 + Finsupp.single (-charge) 1, by
    rw [mem_fixedSpace, map_add]
    change thetaLinear D (Finsupp.single charge (1 : Oscillator D)) +
      thetaLinear D (Finsupp.single (-charge) 1) = _
    simpa only [theta_single, map_one, neg_neg] using
      (add_comm (Finsupp.single (-charge) (1 : Oscillator D)) (Finsupp.single charge 1))⟩
  obtain ⟨halfNorm, hhalfNorm⟩ := norm_even D charge
  let n : ℤ := halfNorm - 1
  have exponent : 2 * (-n - 1) = -chargeNorm D charge := by
    dsimp only [n]
    omega
  let y := ((fixedParitySlice D hu (-1) a)[[n]]) x
  have hread : y.val = (2 * chargeScalar D charge) •
      ((∑ i, c i • (X (i, j) : Oscillator D)) ⊗ₜ[ℂ] groundAction D hu charge g) := by
    change (correctedField D hu a.val).coeff (2 * (-n - 1)) x.val = _
    rw [exponent, hval]
    exact correctedField_charge_pair_orthogonal_one_oscillator D hu charge j c hc g
  let T := S.map (paritySpace D hu (-1)).subtype
  have hscaled : (2 * chargeScalar D charge) •
      ((∑ i, c i • (X (i, j) : Oscillator D)) ⊗ₜ[ℂ] groundAction D hu charge g) ∈ T :=
    Submodule.mem_map.mpr ⟨y, stable a n x hx, hread⟩
  have hcharge : chargeScalar D charge ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hscalar : (2 : ℂ) * chargeScalar D charge ≠ 0 := mul_ne_zero (by norm_num) hcharge
  simpa only [smul_smul, inv_mul_cancel₀ hscalar, one_smul] using
    T.smul_mem (((2 : ℂ) * chargeScalar D charge)⁻¹) hscaled

end
end D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockOrthogonalChargeAction
