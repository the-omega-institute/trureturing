/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native signed-axis rotations give the exact residual ranks, and quarter turns optimize conditioning. -/

import D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Conditioning
import D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame

open Matrix Unitary Polynomial
open scoped Matrix

set_option autoImplicit false

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.NativeRotations

open Kernel Conditioning

open D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame
  (Reference rotation column rowSign signed_axis_references)

/-- The fixed integer representatives of the five native rotation classes. -/
def integerRepresentative (k : Fin 5) : Matrix Axis Axis ℤ :=
  ![1, !![1,0,0;0,-1,0;0,0,-1], !![0,1,0;1,0,0;0,0,-1],
    !![1,0,0;0,0,-1;0,1,0], !![0,0,1;1,0,0;0,1,0]] k

-- Choose a conjugator from the unsigned cycle and the row signs. A transposition
-- is determined up to conjugacy by the sign on its fixed axis. Sign changes on
-- that axis and one transposed axis correct the remaining paired signs.
private def classWitness (r : Reference) : Fin 5 × Reference :=
  let (odd, shift, a, b) := r
  if odd then
    let fixed := -shift
    let half := rowSign true (a, b) fixed = -1
    let sourceFixed : Axis := if half then 2 else 0
    let move := shift + sourceFixed
    let first := fixed + 1
    let second := fixed + 2
    let targetNegative := rowSign true (a, b) first = -1
    let sourceNegative := ¬ half ∧ first + move = 1
    let flip := ¬ (targetNegative ↔ sourceNegative)
    (if half then 2 else 3,
      (false, move, decide (flip ∧ (0 : Axis) ≠ second), decide (flip ∧ (1 : Axis) ≠ second)))
  else if shift = 0 then
    if a = false ∧ b = false then (0, false, 0, false, false)
    else
      let positiveAxis : Axis := if a then if b then 2 else 1 else 0
      (1, false, -positiveAxis, false, false)
  else
    -- The sign on each conjugating axis is the sign of the opposite row of
    -- the target cycle, multiplied by the sign of the conjugating permutation.
    if shift = 1 then (4, true, 0, !b, !(Bool.xor a b)) else (4, false, 0, Bool.xor a b, a)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem every_cube_rotation_has_representative :
    ∀ r : Reference, ∃ k : Fin 5, ∃ u : Reference,
      rotation r = rotation u * integerRepresentative k * (rotation u)ᵀ := by
  intro r
  refine ⟨(classWitness r).1, (classWitness r).2, ?_⟩
  rcases r with ⟨odd, shift, a, b⟩
  ext i j
  cases odd <;> fin_cases shift <;> cases a <;> cases b <;>
    fin_cases i <;> fin_cases j <;> decide +kernel

def realRotation (r : Reference) : Frame := (rotation r).map (Int.castRingHom ℝ)

private theorem real_rotation_orthogonal (r : Reference) :
    (realRotation r)ᵀ * realRotation r = 1 ∧ realRotation r * (realRotation r)ᵀ = 1 := by
  have h := (signed_axis_references.1 r).1
  let cast : Matrix Axis Axis ℤ →+* Frame := (Int.castRingHom ℝ).mapMatrix
  have h' : cast ((rotation r)ᵀ * rotation r) = cast 1 := congrArg cast h
  rw [map_mul, map_one] at h'
  have left : (realRotation r)ᵀ * realRotation r = 1 := h'
  exact ⟨left, mul_eq_one_comm.mp left⟩

private theorem signed_row_conjugation (r : Reference) (D : Frame) (i j : Axis) :
    (realRotation r * D * (realRotation r)ᵀ) i j =
      (rowSign r.1 r.2.2 i : ℝ) *
        D (column r.1 r.2.1 i) (column r.1 r.2.1 j) * (rowSign r.1 r.2.2 j : ℝ) := by
  have row (i j : Axis) :
      realRotation r i j = if j = column r.1 r.2.1 i then (rowSign r.1 r.2.2 i : ℝ) else 0 := by
    simp [realRotation, rotation,
      D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame.coefficient]
  simp [Matrix.mul_apply, Matrix.transpose_apply, row, Finset.sum_ite_eq',
    mul_ite, ite_mul, mul_zero, zero_mul]

private theorem kernel_conjugation (r : Reference) (D : Frame) (hD : InKernel D) :
    InKernel (realRotation r * D * (realRotation r)ᵀ) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [signed_row_conjugation, hD.1, mul_zero, zero_mul]
  · ext i j
    rw [Matrix.transpose_apply, signed_row_conjugation, signed_row_conjugation]
    have hs (i j : Axis) : D j i = D i j := congrFun (congrFun hD.2 i) j
    rw [hs (column r.1 r.2.1 i) (column r.1 r.2.1 j)]
    ring

private theorem kernel_conjugation_reflects (r : Reference) (D : Frame) :
    InKernel (realRotation r * D * (realRotation r)ᵀ) ↔ InKernel D := by
  refine ⟨?_, kernel_conjugation r D⟩
  intro h
  have eq : (realRotation r)ᵀ * (realRotation r * D * (realRotation r)ᵀ) * realRotation r = D := by
    simp only [mul_assoc]
    rw [(real_rotation_orthogonal r).1, mul_one, ← mul_assoc,
      (real_rotation_orthogonal r).1, one_mul]
  have hkernel (S : Frame) (hS : InKernel S) :
      InKernel ((realRotation r)ᵀ * S * realRotation r) := by
    have transRef : ∃ v : Reference, rotation v = (rotation r)ᵀ := by
      rcases r with ⟨o, s, a, b⟩
      cases o <;> fin_cases s <;> cases a <;> cases b <;> decide +kernel
    obtain ⟨v,H⟩ := transRef
    have realV : realRotation v = (realRotation r)ᵀ := by
      unfold realRotation
      rw [H]
      rfl
    simpa only [realV, Matrix.transpose_transpose] using kernel_conjugation v S hS
  exact eq ▸ hkernel _ h

private def conjugation (r : Reference) : Frame ≃ₗ[ℝ] Frame where
  toFun D := realRotation r * D * (realRotation r)ᵀ
  invFun D := (realRotation r)ᵀ * D * realRotation r
  left_inv D := by
    simp only [mul_assoc]
    rw [(real_rotation_orthogonal r).1, mul_one, ← mul_assoc,
      (real_rotation_orthogonal r).1, one_mul]
  right_inv D := by
    simp only [mul_assoc]
    rw [(real_rotation_orthogonal r).2, mul_one, ← mul_assoc,
      (real_rotation_orthogonal r).2, one_mul]
  map_add' A B := by simp [mul_add, add_mul]
  map_smul' s A := by simp

private theorem residual_conjugate (u : Reference) (R D : Frame) :
    conjugation u D ∈ residual (conjugation u R) ↔ D ∈ residual R := by
  rw [residual_iff, residual_iff]
  have product : conjugation u R * conjugation u D = conjugation u (R * D) := by
    change (realRotation u * R * (realRotation u)ᵀ) *
      (realRotation u * D * (realRotation u)ᵀ) = realRotation u * (R * D) * (realRotation u)ᵀ
    simp only [mul_assoc]
    congr 2
    rw [← mul_assoc (realRotation u)ᵀ _ (D * (realRotation u)ᵀ),
      (real_rotation_orthogonal u).1, one_mul]
  rw [product]
  exact and_congr (kernel_conjugation_reflects u D) (kernel_conjugation_reflects u (R * D))

theorem residual_conjugation_dimension (u : Reference) (R : Frame) :
    Module.finrank ℝ (residual (conjugation u R)) = Module.finrank ℝ (residual R) := by
  have maps : (residual R).map (conjugation u).toLinearMap = residual (conjugation u R) := by
    ext Y
    constructor
    · rintro ⟨D, hD, rfl⟩
      exact (residual_conjugate u R D).2 hD
    · intro hY
      let D := (conjugation u).symm Y
      have e : conjugation u D = Y := (conjugation u).apply_symm_apply Y
      exact ⟨D, (residual_conjugate u R D).1 (e.symm ▸ hY), e⟩
  exact ((conjugation u).ofSubmodules _ _ maps).finrank_eq.symm

def representative (k : Fin 5) : Frame :=
  ![1, diagonalHalfTurn, edgeHalfTurn, quarterTurn, thirdTurn] k

def kernelDimension (k : Fin 5) : ℕ := ![3,1,1,0,0] k

private theorem representative_map (k : Fin 5) :
    (integerRepresentative k).map (Int.castRingHom ℝ) = representative k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [integerRepresentative, representative, diagonalHalfTurn, edgeHalfTurn, quarterTurn, thirdTurn]

theorem all_native_residual_dimensions (r : Reference) :
    ∃ (k : Fin 5) (u : Reference), realRotation r = conjugation u (representative k) ∧
      Module.finrank ℝ (residual (realRotation r)) = kernelDimension k := by
  obtain ⟨k,u,eq⟩ := every_cube_rotation_has_representative r
  let cast : Matrix Axis Axis ℤ →+* Frame := (Int.castRingHom ℝ).mapMatrix
  have hcast : cast (rotation r) = cast (rotation u * integerRepresentative k * (rotation u)ᵀ) := congrArg cast eq
  rw [map_mul, map_mul] at hcast
  change realRotation r = realRotation u * (integerRepresentative k).map (Int.castRingHom ℝ) * (realRotation u)ᵀ at hcast
  rw [representative_map] at hcast
  refine ⟨k,u,hcast,?_⟩
  change realRotation r = conjugation u (representative k) at hcast
  rw [hcast, residual_conjugation_dimension]
  obtain ⟨id, diag, edge, qu, th⟩ := residual_dimensions
  fin_cases k <;> assumption

private theorem reading_conjugate (r : Reference) (A : Frame) :
    singularRead (conjugation r A) = conjugation r (singularRead A) := by
  let U := realRotation r
  let p : Axis → Axis := column r.1 r.2.1
  let t (i : Axis) : ℝ := rowSign r.1 r.2.2 i
  have tr : (conjugation r A).trace = A.trace := by
    change (U * A * Uᵀ).trace = A.trace
    rw [Matrix.trace_mul_cycle, (real_rotation_orthogonal r).1, one_mul]
  have square (i : Axis) : t i ^ 2 = 1 := by
    obtain ⟨o,k,a,b⟩ := r
    cases o <;> cases a <;> cases b <;> fin_cases i <;>
      norm_num [t, rowSign, D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame.sign]
  have pinj : Function.Injective p := by
    intro i j eq
    dsimp only [p] at eq
    cases odd : r.1
    · simpa [column, odd] using eq
    · simpa [column, odd] using eq
  have entries (D : Frame) (i j : Axis) :
      conjugation r D i j = t i * D (p i) (p j) * t j :=
    signed_row_conjugation r D i j
  ext i j
  by_cases eq : i = j
  · subst j
    have mul : t i * t i = 1 := by simpa only [sq] using square i
    simp only [singularRead, eq_self, ite_true, entries, tr]
    linear_combination -(A.trace / 4) * mul
  · have separate : p i ≠ p j := fun h => eq (pinj h)
    simp only [singularRead, ite_eq_right eq, ite_eq_right separate, entries]
    ring

private theorem frame_energy_as_trace (A : Frame) : frameEnergy A = (Aᵀ * A).trace := by
  unfold frameEnergy Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

private theorem conjugation_energy (r : Reference) (A : Frame) :
    frameEnergy (conjugation r A) = frameEnergy A := by
  rw [frame_energy_as_trace, frame_energy_as_trace]
  let U := realRotation r
  change ((U * A * Uᵀ)ᵀ * (U * A * Uᵀ)).trace = _
  have h := (real_rotation_orthogonal r).1
  have e : (U * A * Uᵀ)ᵀ * (U * A * Uᵀ) = U * (Aᵀ * A) * Uᵀ := by
    simp only [transpose_mul, transpose_transpose, mul_assoc]
    rw [← mul_assoc Uᵀ U (A * Uᵀ), h, one_mul]
  rw [e, Matrix.trace_mul_cycle, h, one_mul]

theorem energy_range_conjugation (r : Reference) (R : Frame) :
    normalizedEnergies (conjugation r R) = normalizedEnergies R := by
  have mul_conj (A B : Frame) : conjugation r A * conjugation r B =
      conjugation r (A * B) := by
    change (realRotation r * A * (realRotation r)ᵀ) *
      (realRotation r * B * (realRotation r)ᵀ) = realRotation r * (A * B) * (realRotation r)ᵀ
    simp only [mul_assoc]
    congr 2
    rw [← mul_assoc (realRotation r)ᵀ _ (B * (realRotation r)ᵀ),
      (real_rotation_orthogonal r).1, one_mul]
  have energies (A : Frame) : jointEnergy (conjugation r R) (conjugation r A) =
      jointEnergy R A := by
    rw [jointEnergy, jointEnergy, mul_conj, reading_conjugate, reading_conjugate,
      conjugation_energy, conjugation_energy]
  ext x
  constructor
  · rintro ⟨A,norm,eq⟩
    obtain ⟨B,rfl⟩ := (conjugation r).surjective A
    rw [conjugation_energy] at norm
    rw [energies] at eq
    exact ⟨B,norm,eq⟩
  · rintro ⟨A,norm,eq⟩
    exact ⟨conjugation r A, (conjugation_energy r A).trans norm,
      eq.trans (congrArg (fun z : ℝ => 16 * z) (energies A)).symm⟩

theorem native_frobenius_optimum (r : Reference)
    (hinj : Module.finrank ℝ (residual (realRotation r)) = 0) :
    frobeniusConditionSquared quarterTurn ≤ frobeniusConditionSquared (realRotation r) := by
  obtain ⟨k,u,e,hk⟩ := all_native_residual_dimensions r
  rw [hinj] at hk
  have energy : normalizedEnergies (realRotation r) = normalizedEnergies (representative k) := by
    rw [e, energy_range_conjugation]
  unfold frobeniusConditionSquared
  rw [energy]
  fin_cases k
  · contradiction
  · contradiction
  · contradiction
  · exact le_rfl
  · exact quarter_strictly_better.le

/-- The squared Frobenius condition number, with singular joint maps assigned infinity. -/
def extendedConditionSquared (R : Frame) : WithTop ℝ :=
  if Module.finrank ℝ (residual R) = 0 then (frobeniusConditionSquared R : WithTop ℝ) else ⊤

theorem native_condition_by_class (r : Reference) :
    ∃ (k : Fin 5) (u : Reference), realRotation r = conjugation u (representative k) ∧
      extendedConditionSquared (realRotation r) =
        if k = 3 then (((27 + Real.sqrt 409) / 2 : ℝ) : WithTop ℝ)
        else if k = 4 then ((8 * (11 + Real.sqrt 57) / (28 - 4 * Real.sqrt 33) : ℝ) : WithTop ℝ)
        else ⊤ := by
  obtain ⟨k,u,e,hk⟩ := all_native_residual_dimensions r
  have energy : normalizedEnergies (realRotation r) = normalizedEnergies (representative k) := by
    rw [e, energy_range_conjugation]
  have cond : frobeniusConditionSquared (realRotation r) =
      frobeniusConditionSquared (representative k) := by
    simp only [frobeniusConditionSquared, energy]
  refine ⟨k,u,e,?_⟩
  unfold extendedConditionSquared
  rw [hk, cond]
  fin_cases k <;> norm_num [kernelDimension, representative, quarter_condition_squared,
    third_condition_squared]

theorem quarter_turn_optimal (r : Reference) :
    extendedConditionSquared quarterTurn ≤ extendedConditionSquared (realRotation r) := by
  by_cases h : Module.finrank ℝ (residual (realRotation r)) = 0
  · simp only [extendedConditionSquared, residual_dimensions.2.2.2.1, h, ite_true]
    exact WithTop.coe_le_coe.mpr (native_frobenius_optimum r h)
  · rw [extendedConditionSquared, extendedConditionSquared, ite_eq_right h]
    exact le_top

end D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.NativeRotations
