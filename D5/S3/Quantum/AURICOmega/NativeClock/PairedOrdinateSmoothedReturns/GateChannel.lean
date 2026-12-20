/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/GateChannel
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Physical common-reflection channel and independent composition on two uses. -/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.GateCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BellMeasurement

open Matrix

abbrev Signal := Fin 4
abbrev Operator := Signal × Signal

private noncomputable def bellVector (p : Operator) : ℝ := if p.1 = p.2 then 1/2 else 0

/-- The matrix of a real gate acting on the signal in a signal-reference pair. -/
def withReference (U : Matrix Signal Signal ℝ) : Matrix Operator Operator ℝ :=
  fun p q => if p.2 = q.2 then U p.1 q.1 else 0

/-- The Hilbert–Schmidt action of conjugation by a real gate. -/
def conjugation (U : Matrix Signal Signal ℝ) : Matrix Operator Operator ℝ :=
  fun p q => U p.1 q.1 * U p.2 q.2

/-- The normalized four-level Bell vector gives trace divided by four as amplitude. -/
theorem bell_overlap (U : Matrix Signal Signal ℝ) :
    (∑ p, ∑ q, bellVector p * withReference U p q * bellVector q) = U.trace/4 := by
  unfold bellVector withReference
  simp only [Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Matrix.trace, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply]
  ring

/-- The Bell return of a gate equals the trace of its conjugation map divided by sixteen. -/
theorem bell_probability (U : Matrix Signal Signal ℝ) :
    (∑ p, ∑ q, bellVector p * withReference U p q * bellVector q)^2 =
      (conjugation U).trace/16 := by
  rw [bell_overlap]
  have h : (conjugation U).trace = U.trace * U.trace := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, conjugation, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [h]
  ring

/-- Taking an expectation of the gate retains the normalized superoperator trace. -/
theorem mean_bell_probability {J : Type} [Fintype J] (law : J → ℝ)
    (gate : J → Matrix Signal Signal ℝ) :
    (∑ j, law j * (∑ p, ∑ q, bellVector p * withReference (gate j) p q * bellVector q)^2) =
      (∑ j, law j • conjugation (gate j)).trace / 16 := by
  simp only [bell_probability, ← mul_div_assoc, ← Finset.sum_div, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BellMeasurement

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel

abbrev GateLabel := Label × Label
abbrev Coordinate := Axis × Axis

/-- The action on quaternion operator coordinates for one physical sampled gate. -/
def addressedAction (key : GateLabel) : Matrix Coordinate Coordinate ℝ :=
  fun a b => (rotorEntry key.1 a.1 b.1 : ℝ) * (rotorEntry key.2 a.2 b.2 : ℝ)

private theorem rotor_trace (s : Label) : (∑ i : Axis, rotorEntry s i i) = 1 := by
  revert s
  decide +kernel

theorem addressedAction_trace (key : GateLabel) : (addressedAction key).trace = 1 := by
  unfold trace
  simp only [diag_apply, Fintype.sum_prod_type]
  change (∑ i : Axis, ∑ j : Axis,
    (rotorEntry key.1 i i : ℝ) * (rotorEntry key.2 j j : ℝ)) = 1
  have move (i : Axis) :
      (∑ j : Axis, (rotorEntry key.1 i i : ℝ) * (rotorEntry key.2 j j : ℝ)) =
      (rotorEntry key.1 i i : ℝ) * (∑ j : Axis, (rotorEntry key.2 j j : ℝ)) := by
    rw [Finset.mul_sum]
  rw [show (∑ i : Axis, ∑ j : Axis,
    (rotorEntry key.1 i i : ℝ) * (rotorEntry key.2 j j : ℝ)) =
      (∑ i : Axis, (rotorEntry key.1 i i : ℝ)) * (∑ j : Axis, (rotorEntry key.2 j j : ℝ)) by
    simp_rw [move]
    exact (Finset.sum_mul _ _ _).symm]
  have l : (∑ i : Axis, (rotorEntry key.1 i i : ℝ)) = 1 := by exact_mod_cast rotor_trace key.1
  have r : (∑ i : Axis, (rotorEntry key.2 i i : ℝ)) = 1 := by exact_mod_cast rotor_trace key.2
  rw [l, r, one_mul]

private theorem rotor_reflection (j : Label) (a b : Axis) :
    rotorEntry j.rev a b = rotorEntry j b a := by
  have check : ∀ x : Label × Axis × Axis,
      rotorEntry x.1.rev x.2.1 x.2.2 = rotorEntry x.1 x.2.2 x.2.1 := by decide +kernel
  exact check (j,a,b)

def reflected (key : GateLabel) : GateLabel := (key.1.rev, key.2.rev)

theorem addressedAction_reflection (key : GateLabel) :
    addressedAction (reflected key) = (addressedAction key)ᵀ := by
  ext a b
  simp only [addressedAction, reflected, transpose_apply, rotor_reflection]

/-- Uniform common reflection averages the forward action and its adjoint. -/
noncomputable def pairedAction (weight : GateLabel → ℝ) : Matrix Coordinate Coordinate ℝ :=
  ∑ key, weight key • ((1/2 : ℝ) • (addressedAction key + addressedAction (reflected key)))

theorem pairedAction_symmetric (weight : GateLabel → ℝ) :
    (pairedAction weight)ᵀ = pairedAction weight := by
  unfold pairedAction
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_add,
    addressedAction_reflection, Matrix.transpose_transpose]
  simp [add_comm]

theorem pairedAction_trace (weight : GateLabel → ℝ) :
    (pairedAction weight).trace = ∑ key, weight key := by
  simp only [pairedAction, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_add,
    addressedAction_trace, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralGate D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BellMeasurement

private def rationalBasis : Matrix Coordinate Coordinate ℚ :=
  fun io uv => basis uv io

private theorem rationalBasis_orthogonal : rationalBasis * rationalBasisᵀ = 1 := by
  apply mul_eq_one_comm.mp
  apply Matrix.ext
  intro a b
  rw [Matrix.mul_apply]
  simpa [rationalBasis, Matrix.one_apply, D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates.inner] using basis_orthonormal a b

/-- Its columns are the sixteen Hilbert–Schmidt-normalized quaternion actions,
expressed in the ordinary matrix-unit coordinates. -/
noncomputable def fourLevelBasis : Matrix Coordinate Coordinate ℝ :=
  rationalBasis.map (Rat.castHom ℝ)

theorem fourLevelBasis_orthogonal : fourLevelBasis * fourLevelBasisᵀ = 1 := by
  have h := congrArg (fun A : Matrix Coordinate Coordinate ℚ => A.map (Rat.castHom ℝ))
    rationalBasis_orthogonal
  change (rationalBasis * rationalBasisᵀ).map (Rat.castHom ℝ) =
    (1 : Matrix Coordinate Coordinate ℚ).map (Rat.castHom ℝ) at h
  rw [Matrix.map_mul (f := Rat.castHom ℝ), Matrix.transpose_map,
    Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)] at h
  exact h

/-- The rational expression for the physical gate, viewed as a real matrix. -/
noncomputable def physicalGate (key : GateLabel) : Matrix Signal Signal ℝ :=
  (gate key.1 key.2).map (Rat.castHom ℝ)

private def rationalConjugation (key : GateLabel) : Matrix Coordinate Coordinate ℚ :=
  fun io jk => gate key.1 key.2 io.1 jk.1 * gate key.1 key.2 io.2 jk.2

private def rationalAddressedAction (key : GateLabel) : Matrix Coordinate Coordinate ℚ :=
  fun a b => rotorEntry key.1 a.1 b.1 * rotorEntry key.2 a.2 b.2

private theorem rational_conjugation_sorted (key : GateLabel) :
    rationalConjugation key * rationalBasis = rationalBasis * rationalAddressedAction key := by
  apply Matrix.ext
  intro io u
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have ex := congrFun (congrFun (conjugation_expansion key.1 key.2 u.1 u.2) io.1) io.2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul] at ex
  simp only [rationalConjugation, rationalBasis, rationalAddressedAction, basis]
  change (∑ i, ∑ j, gate key.1 key.2 io.1 i * gate key.1 key.2 io.2 j *
      (actionBasis u.1 u.2 i j * (2 : ℚ)⁻¹)) =
    ∑ i, ∑ j, (actionBasis i j io.1 io.2 * (2 : ℚ)⁻¹) *
      (rotorEntry key.1 i u.1 * rotorEntry key.2 j u.2)
  have rearrange : (∑ i, ∑ j, gate key.1 key.2 io.1 i * gate key.1 key.2 io.2 j *
      (actionBasis u.1 u.2 i j * (2 : ℚ)⁻¹)) =
      (∑ j, (∑ i, gate key.1 key.2 io.1 i * actionBasis u.1 u.2 i j) *
        gate key.1 key.2 io.2 j) * (2 : ℚ)⁻¹ := by
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [rearrange, ex, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Each physical gate acts in the normalized basis by its two quaternion rotations. -/
theorem physical_conjugation_entries (key : GateLabel) :
    conjugation (physicalGate key) * fourLevelBasis = fourLevelBasis * addressedAction key := by
  have h := congrArg (fun A : Matrix Coordinate Coordinate ℚ => A.map (Rat.castHom ℝ))
    (rational_conjugation_sorted key)
  have hc : (rationalConjugation key).map (Rat.castHom ℝ) = conjugation (physicalGate key) := by
    ext i j
    simp [rationalConjugation, conjugation, physicalGate]
  have ha : (rationalAddressedAction key).map (Rat.castHom ℝ) = addressedAction key := by
    ext i j
    simp [rationalAddressedAction, addressedAction]
  change (rationalConjugation key * rationalBasis).map (Rat.castHom ℝ) =
    (rationalBasis * rationalAddressedAction key).map (Rat.castHom ℝ) at h
  rw [Matrix.map_mul (f := Rat.castHom ℝ), Matrix.map_mul (f := Rat.castHom ℝ), hc, ha] at h
  exact h

private noncomputable def pairAverage (key : GateLabel) : Matrix Coordinate Coordinate ℝ :=
  (1/2 : ℝ) • (conjugation (physicalGate key) + conjugation (physicalGate (reflected key)))

/-- In standard matrix-unit coordinates, independently reflect each sampled
gate by the fair common sign, then average the conjugation operation. -/
noncomputable def physicalPairedChannel (weight : GateLabel → ℝ) :
    Matrix Coordinate Coordinate ℝ :=
  ∑ key, weight key • pairAverage key

/-- The same channel in the orthonormal quaternion basis is the weighted pair action. -/
theorem physical_paired_channel_basis (weight : GateLabel → ℝ) :
    physicalPairedChannel weight * fourLevelBasis = fourLevelBasis * pairedAction weight := by
  unfold physicalPairedChannel pairedAction
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun key _ => ?_
  simp only [pairAverage, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    physical_conjugation_entries]

private theorem trace_of_intertwined (C T : Matrix Coordinate Coordinate ℝ)
    (h : C * fourLevelBasis = fourLevelBasis * T) : C.trace = T.trace := by
  rw [← Matrix.mul_one C, ← fourLevelBasis_orthogonal, ← Matrix.mul_assoc, h,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have inverse : fourLevelBasisᵀ * fourLevelBasis = 1 :=
    mul_eq_one_comm.mp fourLevelBasis_orthogonal
  rw [inverse, Matrix.mul_one]

/-- Both independent-word Bell measurements are traces in the same
quaternion basis, including the actual two-step matrix square. -/
theorem paired_channel_bell_traces (weight : GateLabel → ℝ) :
    let C := physicalPairedChannel weight
    let T := pairedAction weight
    C.trace = T.trace ∧ (C*C).trace = (T*T).trace := by
  dsimp only
  have basis_change := physical_paired_channel_basis weight
  refine ⟨trace_of_intertwined _ _ basis_change, trace_of_intertwined _ _ ?_⟩
  rw [Matrix.mul_assoc, basis_change, ← Matrix.mul_assoc, basis_change, Matrix.mul_assoc]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.IndependentGateComposition

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BellMeasurement

private theorem conjugation_product (second first : Matrix Signal Signal ℝ) :
    conjugation (second * first) = conjugation second * conjugation first := by
  ext i j
  simp only [conjugation, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- With replacement the two addressed gates have product weights. Their expected
composite channel is the square of the expected one-use channel. -/
theorem independent_channel_square {J : Type*} [Fintype J] (weight : J → ℝ)
    (gate : J → Matrix Signal Signal ℝ) :
    (∑ i, ∑ j, (weight i * weight j) • conjugation (gate i * gate j)) =
      (∑ i, weight i • conjugation (gate i)) * (∑ j, weight j • conjugation (gate j)) := by
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, conjugation_product, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.IndependentGateComposition
