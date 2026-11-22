/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingEnergy
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tensor energy and the grading shift of the actual odd Ising modes. -/

import D5.S3.VertexAlgebra.TwistedGround.Orbifold.FixedSourceIsing
import D5.S3.VertexAlgebra.HalfFock.ActualEnergyCovariance
import D5.S3.VertexAlgebra.Lattice.NormFourCosetVirasoro
import D5.S3.VertexAlgebra.LatticeActualLZeroGrading

/-! Energy of the literal odd norm-four modes and the embedded stress coefficient. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.FixedSourceIsing

open LatticeGeneratingFieldLocality (LatticeData Charge bilinear)
open HalfFock.LatticeHalfFockParityField (paritySpace fixedParitySlice)
open HalfFock.NormFourFirstGradeSpectrum (normFourFixedSource)
open HalfFockSpectralFiberSource (actualInverse actualInverse_left actualInverse_right)
open LatticeHalfFockGradedTrace (actualTensorL0)
open LatticeHalfFockCorrectedField (correctedField)
open LatticeHalfFock (tensorStressField stressCoeff tensorL)
open LatticeHalfFockChargedTensorCoefficients (ActualGround)
open LatticeActualConformalState (omega omega_modes)
open Lattice.NormFourVirasoroVector (vector)
open private forward_products from D5.S3.VertexAlgebra.Lattice.NormFourCosetVirasoro
open private stress from D5.S3.VertexAlgebra.TwistedGround.Orbifold.OriginalOrbifoldTranslation
open scoped VertexOperator

/-- The literal stress coefficient on the odd sector is the physical tensor energy. -/
theorem odd_stress_zero (D : LatticeData) (hu : IsUnit D.G.det)
    (x : paritySpace D hu (-1)) :
    (((fixedParitySlice D hu (-1) (stress D))[[1]]) x).val = actualTensorL0 D hu x.val := by
  change (correctedField D hu (omega D (actualInverse D))).coeff (-4) x.val = _
  rw [LatticeHalfFockCorrectedConformal.correctedField_omega D hu _ (actualInverse_left D hu)]
  simp only [tensorStressField, HVertexOperator.coeff_of_coeff, stressCoeff,
    show (-4 : ℤ) % 2 = 0 by decide, ite_true,
    show (-(-4) - 4 : ℤ) / 2 = 0 by decide]
  rfl

/-- The actual odd mode of index `n` lowers the unshifted energy by `n`. -/
theorem odd_mode_energy (D : LatticeData) (hu : IsUnit D.G.det)
    (a : Charge D) (ha : bilinear D a a = 4) (s : ℂ) (n d : ℤ)
    (x : paritySpace D hu (-1)) (hx : actualTensorL0 D hu x.val = (d : ℂ) • x.val) :
    actualTensorL0 D hu (oddAxisMode D hu a s n x).val =
      ((d - n : ℤ) : ℂ) • (oddAxisMode D hu a s n x).val := by
  have htwo := (forward_products D (actualInverse D)
    (actualInverse_left D hu) (actualInverse_right D hu) a ha s).2.1
  have hω := LinearMap.congr_fun (omega_modes D (actualInverse D) 0) (vector D a s)
  change LatticeAllStateReconstruction.mu D (omega D (actualInverse D)) 1 (vector D a s) =
    LatticeSugawaraCurrents.sugawaraMode D (actualInverse D) 0 (vector D a s) at hω
  have hgrade := (LatticePositiveEnergy.actualL0_eigen_iff_grade D (actualInverse D)
    (actualInverse_left D hu) (actualInverse_right D hu) 2 (vector D a s)).mp
      (hω.symm.trans htwo)
  let k : ℤ := 2 * (-(n+1)-1)
  let B := (correctedField D hu (vector D a s)).coeff k
  have h := LinearMap.congr_fun
    (HalfFock.ActualEnergyCovariance.correctedField_L_zero_commutator D hu 2 _ hgrade k) x.val
  change actualTensorL0 D hu (B x.val) - B (actualTensorL0 D hu x.val) =
    ((k : ℂ) / 2 + (2 : ℂ)) • B x.val at h
  rw [hx, map_smul, sub_eq_iff_eq_add, ← add_smul] at h
  change actualTensorL0 D hu (B x.val) = ((d - n : ℤ) : ℂ) • B x.val
  convert h using 2
  dsimp [k]
  push_cast
  ring


end D5.S3.VertexAlgebra.TwistedGround.Orbifold.FixedSourceIsing
