/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/Depolarization
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/Depolarization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Bell instrument detects every physical channel that preserves a traceless component. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.Depolarization

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.TwoUseReturns D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalReturnFormulas D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns

/-- In physical matrix-unit coordinates this map sends an input to its trace
times the maximally mixed four-level state. -/
noncomputable def depolarizingChannel : Matrix Coordinate Coordinate ℝ :=
  fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1/4 else 0

private theorem scalar_basis_entry (i : Coordinate) :
    fourLevelBasis i (0,0) = if i.1 = i.2 then 1/2 else 0 := by
  have computed : ∀ j : Coordinate,
      D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates.basis (0,0) j =
        if j.1 = j.2 then (1/2 : ℚ) else 0 := by
    decide +kernel
  change (D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates.basis (0,0) i : ℝ) = _
  rw [computed]
  split <;> norm_num

private theorem scalar_projection_in_physical_basis :
    fourLevelBasis * scalarProjection * fourLevelBasisᵀ = depolarizingChannel := by
  have left (i j : Coordinate) : (fourLevelBasis * scalarProjection) i j =
      if j = (0,0) then fourLevelBasis i (0,0) else 0 := by
    by_cases h : j = (0,0)
    · simp [h, Matrix.mul_apply, scalarProjection, mul_ite]
    · simp [h, Matrix.mul_apply, scalarProjection]
  ext i j
  rw [Matrix.mul_apply]
  simp only [left, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.transpose_apply, scalar_basis_entry, depolarizingChannel]
  by_cases a : i.1 = i.2 <;> by_cases b : j.1 = j.2 <;> norm_num [a,b]

private theorem physical_depolarization_iff (weight : GateLabel → ℝ)
    (normalized : (∑ label, weight label) = 1) :
    physicalPairedChannel weight = depolarizingChannel ↔
      leftBlock weight = 0 ∧ rightBlock weight = 0 ∧ joinedBlock weight = 0 := by
  let B := fourLevelBasis
  have inverse : Bᵀ * B = 1 := mul_eq_one_comm.mp fourLevelBasis_orthogonal
  have C : physicalPairedChannel weight = B * pairedAction weight * Bᵀ := by
    rw [← physical_paired_channel_basis, Matrix.mul_assoc, fourLevelBasis_orthogonal, Matrix.mul_one]
  have cancel {A D : Matrix Coordinate Coordinate ℝ}
      (h : B * A * Bᵀ = B * D * Bᵀ) : A = D := by
    have paired := congrArg (fun T => Bᵀ * T * B) h
    have leftCancelled : A * Bᵀ * B = D * Bᵀ * B := by
      simpa only [← Matrix.mul_assoc, inverse, Matrix.one_mul, Matrix.mul_one] using paired
    simpa only [Matrix.mul_assoc, inverse, Matrix.mul_one] using leftCancelled
  have relation := paired_action_scalar_iff weight normalized
  constructor
  · intro depolarized
    have plain : pairedAction weight = scalarProjection := cancel
      (C.symm.trans (depolarized.trans scalar_projection_in_physical_basis.symm))
    obtain ⟨l,r,k⟩ := relation.mp plain
    exact ⟨Matrix.ext l, Matrix.ext r, Matrix.ext k⟩
  · rintro ⟨l,r,k⟩
    have left (i j : Fin 3) : leftBlock weight i j = 0 := by simp [l]
    have right (i j : Fin 3) : rightBlock weight i j = 0 := by simp [r]
    have join (i j : Correlation) : joinedBlock weight i j = 0 := by simp [k]
    rw [C, relation.mpr ⟨left, right, join⟩]
    exact scalar_projection_in_physical_basis

/-- The independent second step gives a strictly greater Bell return exactly
when the weighted physical channel is not completely depolarizing. -/
theorem physical_bell_detects_nondepolarization (weight : GateLabel → ℝ)
    (normalized : (∑ label, weight label) = 1) :
    let C := physicalPairedChannel weight
    ((C*C).trace - C.trace) / 16 > 0 ↔ C ≠ depolarizingChannel := by
  exact (physical_bell_detects_blocks weight normalized).trans
    (not_congr (physical_depolarization_iff weight normalized).symm)

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.Depolarization
