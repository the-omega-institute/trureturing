/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RayInstruments
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bell and uniform twelve-ray measurements of two independent gate uses. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.GateCoordinates
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.GateChannel

namespace PairedFourthMoment

open scoped BigOperators

private def signed (n k : ℕ) : ℚ := if n / k % 2 = 0 then -1 else 1

def ray (i : Fin 12) : Fin 4 → ℚ :=
  if i.val < 4 then fun j => if i.val = j.val then 1 else 0
  else ![1, signed (i.val - 4) 4, signed (i.val - 4) 2, signed (i.val - 4) 1]

def radiusSquared (i : Fin 12) : ℚ := ∑ j, ray i j ^ 2

theorem radius_squared_positive (i : Fin 12) : 0 < radiusSquared i := by
  fin_cases i <;> decide +kernel

private def fourthMoment (j k l m : Fin 4) : ℚ :=
  (∑ i, (ray i j * ray i k * ray i l * ray i m) / radiusSquared i ^ 2) / 12

private def delta (j k : Fin 4) : ℚ := if j = k then 1 else 0

/-- The twelve preparation rays reproduce every coordinate of the fourth sphere moment. -/
theorem fourth_moment (j k l m : Fin 4) :
    fourthMoment j k l m =
      (delta j k * delta l m + delta j l * delta k m + delta j m * delta k l) / 24 := by
  have checked :
      ∀ a b c d : Fin 4, fourthMoment a b c d =
        (delta a b * delta c d + delta a c * delta b d + delta a d * delta b c) / 24 := by
    decide +kernel
  exact checked j k l m

open Matrix

noncomputable def rayQuadratic (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 12) : ℝ :=
  (∑ j, ∑ k, A j k * (ray i j : ℝ) * (ray i k : ℝ)) / (radiusSquared i : ℝ)

private theorem fourth_moment_cast (j k l m : Fin 4) :
    (∑ i, ((ray i j : ℝ) * (ray i k : ℝ) * (ray i l : ℝ) * (ray i m : ℝ)) /
      (radiusSquared i : ℝ)^2) / 12 =
      ((if j = k then 1 else 0) * (if l = m then 1 else 0) +
       (if j = l then 1 else 0) * (if k = m then 1 else 0) +
       (if j = m then 1 else 0) * (if k = l then 1 else 0)) / 24 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (fourth_moment j k l m)
  push_cast [fourthMoment, delta] at h
  simpa only [apply_ite, Rat.cast_one, Rat.cast_zero] using h

/-- The exact ray measure integrates the product of two quadratic forms. -/
theorem mean_ray_quadratic_product (A B : Matrix (Fin 4) (Fin 4) ℝ) (symm : Bᵀ = B) :
    (∑ i, rayQuadratic A i * rayQuadratic B i) / 12 =
      (A.trace * B.trace + 2 * (A * B).trace) / 24 := by
  let term (i : Fin 12) (j k l m : Fin 4) : ℝ :=
    ((ray i j : ℝ) * (ray i k : ℝ) * (ray i l : ℝ) * (ray i m : ℝ)) /
      (radiusSquared i : ℝ)^2
  have expansion (i : Fin 12) :
      rayQuadratic A i * rayQuadratic B i =
        ∑ l, ∑ m, ∑ j, ∑ k, (A j k * B l m) * term i j k l m := by
    unfold rayQuadratic
    rw [div_mul_div_comm, ← pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp [term]
    ring
  simp only [expansion]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 12)))]
  simp only [Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  simp_rw [← Finset.sum_div (s := (Finset.univ : Finset (Fin 12)))]
  change
    (∑ l, ∑ m, ∑ j, ∑ k, A j k * B l m *
      ((∑ i, term i j k l m) / 12)) = _
  simp only [term, fourth_moment_cast]
  let δ (i j : Fin 4) : ℝ := if i = j then 1 else 0
  change
    (∑ l, ∑ m, ∑ j, ∑ k, A j k * B l m *
      ((δ j k * δ l m + δ j l * δ k m + δ j m * δ k l) / 24)) = _
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
  have entrySymm (j k : Fin 4) : B j k = B k j :=
    congrFun (congrFun symm k) j
  have cross₁ : (∑ l : Fin 4, ∑ m : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      A j k * B l m * (δ j l * δ k m)) = ∑ l, ∑ m, A l m * B m l := by
    simp only [δ, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, entrySymm]
  have cross₂ : (∑ l : Fin 4, ∑ m : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      A j k * B l m * (δ j m * δ k l)) = ∑ l, ∑ m, A l m * B m l := by
    simp only [δ, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_comm
  have traces : (∑ l : Fin 4, ∑ m : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      A j k * B l m * (δ j k * δ l m)) = A.trace * B.trace := by
    simp only [δ, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
    have inner (l m : Fin 4) :
        (∑ j : Fin 4, ∑ k : Fin 4, if l = m then
          if j = k then A j k * B l m else 0 else 0) =
            if l = m then A.trace * B l m else 0 := by
      by_cases e : l = m
      · simp [e, Finset.sum_ite_eq', Matrix.trace, ← Finset.sum_mul]
      · simp [e]
    simp only [inner, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace,
      Matrix.diag_apply, ← Finset.mul_sum]
  rw [traces, cross₁, cross₂]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  ring

end PairedFourthMoment

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns

open Matrix PairedFourthMoment D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates

abbrev Signal := Fin 4
abbrev Correlation := Fin 3 × Fin 3

private def rationalCorrelation (u : Correlation) : Matrix Signal Signal ℚ :=
  fun j k => basis (u.1.succ, u.2.succ) (j,k)

noncomputable def correlation (u : Correlation) : Matrix Signal Signal ℝ :=
  fun j k => rationalCorrelation u j k

theorem correlation_symm (u : Correlation) : (correlation u)ᵀ = correlation u := by
  have h : ∀ v : Correlation × Signal × Signal,
      rationalCorrelation v.1 v.2.2 v.2.1 = rationalCorrelation v.1 v.2.1 v.2.2 := by
    decide +kernel
  ext j k
  change (rationalCorrelation u k j : ℝ) = (rationalCorrelation u j k : ℝ)
  exact_mod_cast h (u,j,k)

theorem correlation_trace (u : Correlation) : (correlation u).trace = 0 := by
  have h : ∀ v : Correlation, (∑ j, rationalCorrelation v j j) = 0 := by decide +kernel
  change (∑ j, (rationalCorrelation u j j : ℝ)) = 0
  exact_mod_cast h u

theorem correlation_pair (u v : Correlation) :
    (correlation u * correlation v).trace = if u = v then 1 else 0 := by
  have q (u v : Correlation) :
      (∑ j, ∑ k, rationalCorrelation u j k * rationalCorrelation v k j) =
        if u = v then 1 else 0 := by
    revert u v
    decide +kernel
  by_cases eq : u = v
  · have h := q u v
    rw [ite_eq_left eq] at h ⊢
    simp only [trace, diag_apply, mul_apply, correlation]
    exact_mod_cast h
  · have h := q u v
    rw [ite_eq_right eq] at h ⊢
    simp only [trace, diag_apply, mul_apply, correlation]
    exact_mod_cast h

/-- Matrix coefficients of a prepared pure real ray in the traceless quaternion basis. -/
noncomputable def rayCoordinate (i : Fin 12) (u : Correlation) : ℝ :=
  rayQuadratic (correlation u) i

theorem mean_ray_coordinates (u v : Correlation) :
    (∑ i, rayCoordinate i u * rayCoordinate i v) / 12 = if u = v then 1/12 else 0 := by
  unfold rayCoordinate
  rw [mean_ray_quadratic_product _ _ (correlation_symm v), correlation_trace, zero_mul,
    zero_add, correlation_pair]
  split_ifs <;> norm_num

/-- Terminal same-ray return of a trace-preserving channel in the scalar and
traceless real signal blocks. -/
noncomputable def terminalRayReturn (K : Matrix Correlation Correlation ℝ) (q : Fin 12) : ℝ :=
  1/4 + ∑ u, ∑ v, K u v * rayCoordinate q u * rayCoordinate q v

/-- Equal weight on the twelve physical rays reads only the trace of the correlation block. -/
theorem mean_terminalRayReturn (K : Matrix Correlation Correlation ℝ) :
    (∑ q, terminalRayReturn K q) / 12 = 1/4 + K.trace/12 := by
  unfold terminalRayReturn
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fin, Nat.cast_ofNat, add_div]
  rw [show (12 : ℝ) * (1/4) / 12 = 1/4 by norm_num, add_right_inj]
  let f (q : Fin 12) (u v : Correlation) :=
    K u v * (rayCoordinate q u * rayCoordinate q v)
  have transpose : (∑ q, ∑ u, ∑ v, f q u v) = ∑ u, ∑ v, ∑ q, f q u v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have sum_coeff (u v : Correlation) :
      (∑ q, f q u v) / 12 = if u = v then K u v/12 else 0 := by
    dsimp [f]
    rw [← Finset.mul_sum, mul_div_assoc, mean_ray_coordinates]
    split_ifs <;> ring
  rw [show (∑ x, ∑ x_1, ∑ x_2,
    K x_1 x_2 * rayCoordinate x x_1 * rayCoordinate x x_2) = ∑ q, ∑ u, ∑ v, f q u v by
      simp only [f, mul_assoc], transpose]
  have distributed : (∑ u, ∑ v, ∑ q, f q u v) / 12 =
      ∑ u, ∑ v, (∑ q, f q u v) / 12 := by simp only [Finset.sum_div]
  rw [distributed]
  simp [sum_coeff, Matrix.trace, Finset.sum_div]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayMeasurements

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates
open PairedFourthMoment D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns

private def rayStateQ (q : Fin 12) (io : Coordinate) : ℚ :=
  ray q io.1 * ray q io.2 / radiusSquared q

/-- Flatten the trace-one projector for the physical real ray into matrix-unit coordinates. -/
noncomputable def rayState (q : Fin 12) : Coordinate → ℝ :=
  fun io => rayStateQ q io

private def quatRayCoordQ (q : Fin 12) (uv : Coordinate) : ℚ :=
  inner (basis uv) (rayStateQ q)

private theorem scalar_component (q : Fin 12) : quatRayCoordQ q (0,0) = 1/2 := by
  revert q
  decide +kernel

private theorem skew_component (q : Fin 12) (a : Fin 3) :
    quatRayCoordQ q (a.succ,0) = 0 ∧ quatRayCoordQ q (0,a.succ) = 0 := by
  revert q a
  decide +kernel

private theorem coord_change (q : Fin 12) (uv : Coordinate) :
    (fourLevelBasisᵀ *ᵥ rayState q) uv = (quatRayCoordQ q uv : ℝ) := by
  change (∑ io, (basis uv io : ℝ) * (rayStateQ q io : ℝ)) = _
  unfold quatRayCoordQ D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates.inner
  exact_mod_cast (rfl : (∑ io, basis uv io * rayStateQ q io) = _)

private theorem joint_component (q : Fin 12) (u : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns.Correlation) :
    (quatRayCoordQ q (u.1.succ,u.2.succ) : ℝ) = rayCoordinate q u := by
  unfold rayCoordinate rayQuadratic quatRayCoordQ D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates.inner
  change ((∑ io, basis (u.1.succ,u.2.succ) io *
      (ray q io.1 * ray q io.2 / radiusSquared q) : ℚ) : ℝ) = _
  push_cast
  rw [Fintype.sum_prod_type, Finset.sum_div]
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have same : correlation u j k = (basis (u.1.succ,u.2.succ) (j,k) : ℝ) := rfl
  rw [same]
  ring

/-- In the orthonormal quaternion basis a real preparation has only
the constant and nine joint coordinates. -/
theorem real_projector_coordinates (q : Fin 12) :
    let vector : Coordinate → ℝ := fourLevelBasisᵀ *ᵥ rayState q
    vector (0,0) = 1/2 ∧
    (∀ a : Fin 3, vector (a.succ,0) = 0 ∧ vector (0,a.succ) = 0) ∧
    (∀ u : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns.Correlation, vector (u.1.succ,u.2.succ) = rayCoordinate q u) := by
  dsimp only
  refine ⟨?_, fun a => ⟨?_, ?_⟩, fun u => ?_⟩
  · rw [coord_change, scalar_component]
    norm_num
  · rw [coord_change, (skew_component q a).1]
    norm_num
  · rw [coord_change, (skew_component q a).2]
    norm_num
  · rw [coord_change, joint_component]

noncomputable def physicalRayReturn (C : Matrix Coordinate Coordinate ℝ) (q : Fin 12) : ℝ :=
  dotProduct (rayState q) (C *ᵥ rayState q)

/-- The quadratic return computed in matrix-unit coordinates equals the
same return computed after the checked orthonormal change of coordinates. -/
theorem real_return_basis (C T : Matrix Coordinate Coordinate ℝ) (q : Fin 12)
    (h : C * fourLevelBasis = fourLevelBasis * T) :
    physicalRayReturn C q = let v : Coordinate → ℝ := fourLevelBasisᵀ *ᵥ rayState q
      dotProduct v (T *ᵥ v) := by
  let v : Coordinate → ℝ := fourLevelBasisᵀ *ᵥ rayState q
  have restore : fourLevelBasis *ᵥ v = rayState q := by
    dsimp only [v]
    rw [mulVec_mulVec, fourLevelBasis_orthogonal, one_mulVec]
  have act : C *ᵥ rayState q = fourLevelBasis *ᵥ (T *ᵥ v) := by
    rw [← restore, mulVec_mulVec, h, ← mulVec_mulVec]
  change dotProduct (rayState q) (C *ᵥ rayState q) = dotProduct v (T *ᵥ v)
  rw [act, ← Matrix.dotProduct_transpose_mulVec,
    show fourLevelBasisᵀ *ᵥ rayState q = v by rfl, dotProduct_comm]

abbrev JointAxis := D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns.Correlation

private def jointIndex (a : JointAxis) : Coordinate := (a.1.succ,a.2.succ)

private theorem split_ray_sum (f : Coordinate → ℝ) :
    (∑ a, f a) = f (0,0) + (∑ a : Fin 3, f (0,a.succ)) +
      ∑ a : Fin 3, (f (a.succ,0) + ∑ b : Fin 3, f (a.succ,b.succ)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ]

/-- A block-diagonal physical channel is read by the joint coordinates
of a real preparation and its constant component. -/
theorem real_return_reads_joint (C T : Matrix Coordinate Coordinate ℝ) (q : Fin 12)
    (h : C * fourLevelBasis = fourLevelBasis * T) (scalar : T (0,0) (0,0) = 1)
    (outward : ∀ a : JointAxis, T (0,0) (jointIndex a) = 0)
    (inward : ∀ a : JointAxis, T (jointIndex a) (0,0) = 0) :
    physicalRayReturn C q = terminalRayReturn (fun a b => T (jointIndex a) (jointIndex b)) q := by
  rw [real_return_basis C T q h]
  dsimp only
  let v : Coordinate → ℝ := fourLevelBasisᵀ *ᵥ rayState q
  change dotProduct v (T *ᵥ v) = _
  obtain ⟨constant, skew, joint⟩ := real_projector_coordinates q
  change v (0,0) = 1/2 at constant
  change ∀ a : Fin 3, v (a.succ,0) = 0 ∧ v (0,a.succ) = 0 at skew
  change ∀ a : JointAxis, v (jointIndex a) = rayCoordinate q a at joint
  have marginalLeft (a : Fin 3) : v (a.succ,0) = 0 := (skew a).1
  have marginalRight (a : Fin 3) : v (0,a.succ) = 0 := (skew a).2
  have jointEntry (a b : Fin 3) : v (a.succ,b.succ) = rayCoordinate q (a,b) := joint (a,b)
  have out (a b : Fin 3) : T (0,0) (a.succ,b.succ) = 0 := outward (a,b)
  have into (a : JointAxis) : T (a.1.succ,a.2.succ) (0,0) = 0 := inward a
  have baseAction : (T *ᵥ v) (0,0) = 1/2 := by
    rw [Matrix.mulVec, dotProduct, split_ray_sum]
    simp [constant, marginalLeft, marginalRight, jointEntry, scalar, out]
  have jointAction (a : JointAxis) : (T *ᵥ v) (jointIndex a) =
      ∑ b : JointAxis, T (jointIndex a) (jointIndex b) * rayCoordinate q b := by
    rw [Matrix.mulVec, dotProduct, split_ray_sum, Fintype.sum_prod_type]
    simp [constant, marginalLeft, marginalRight, jointEntry, into, jointIndex]
  rw [dotProduct, split_ray_sum]
  simp only [marginalLeft, marginalRight, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    constant, baseAction, jointEntry, terminalRayReturn]
  simp only [Fintype.sum_prod_type]
  norm_num
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change rayCoordinate q (i,j) * (T *ᵥ v) (jointIndex (i,j)) = _
  rw [jointAction, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold jointIndex
  ring

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayMeasurements

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.OneUseRayReturns

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayMeasurements

private def jointIndex (u : JointAxis) : Coordinate := (u.1.succ,u.2.succ)

private theorem scalar_rotor (s : Label) : rotorEntry s 0 0 = 1 := by
  simp [rotor_block]

private theorem scalar_is_preserved (s : Label) (i : Fin 3) :
    rotorEntry s 0 i.succ = 0 ∧ rotorEntry s i.succ 0 = 0 := by
  simp [rotor_block]

private theorem pair_scalar (weight : GateLabel → ℝ) :
    pairedAction weight (0,0) (0,0) = ∑ key, weight key := by
  simp only [pairedAction, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, addressedAction, scalar_rotor, Rat.cast_one, one_mul]
  apply Finset.sum_congr rfl
  intro key _
  ring

private theorem pair_cross (weight : GateLabel → ℝ) (u : JointAxis) :
    pairedAction weight (0,0) (jointIndex u) = 0 ∧ pairedAction weight (jointIndex u) (0,0) = 0 := by
  simp only [pairedAction, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, addressedAction, jointIndex, scalar_is_preserved,
    Rat.cast_zero, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, and_self]

/-- A positive paired law of unit mass has a physical same-ray return
whose uniform average sees exactly the trace of the joined rotations. -/
theorem physical_mean_same_ray (weight : GateLabel → ℝ) (normalized : (∑ key, weight key) = 1) :
    let C := physicalPairedChannel weight
    let K : Matrix JointAxis JointAxis ℝ :=
      fun i j => pairedAction weight (jointIndex i) (jointIndex j)
    (∑ q : Fin 12, physicalRayReturn C q)/12 = 1/4 + K.trace/12 := by
  dsimp only
  have measured (q : Fin 12) :=
    real_return_reads_joint (physicalPairedChannel weight) (pairedAction weight) q
      (physical_paired_channel_basis weight) ((pair_scalar weight).trans normalized)
      (fun u => (pair_cross weight u).1) (fun u => (pair_cross weight u).2)
  simp_rw [measured]
  exact mean_terminalRayReturn (fun i j => pairedAction weight (jointIndex i) (jointIndex j))

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.OneUseRayReturns

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.TwoUseReturns

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayMeasurements

private def leftIndex (i : Fin 3) : Coordinate := (i.succ,0)
private def rightIndex (i : Fin 3) : Coordinate := (0,i.succ)
private def jointIndex (i : JointAxis) : Coordinate := (i.1.succ,i.2.succ)

private theorem scalar_rotor (s : Label) : rotorEntry s 0 0 = 1 := by
  simp [rotor_block]

private theorem pair_scalar (weight : GateLabel → ℝ) :
    pairedAction weight (0,0) (0,0) = ∑ key, weight key := by
  simp only [pairedAction, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, addressedAction, scalar_rotor, Rat.cast_one, one_mul]
  apply Finset.sum_congr rfl
  intro key _
  ring

private theorem rotor_disjoint (s : Label) {i j : Axis} (h : (i = 0) ≠ (j = 0)) :
    rotorEntry s i j = 0 := by
  by_cases hi : i = 0
  · have hj : j ≠ 0 := fun hj => h (propext ⟨fun _ => hj, fun _ => hi⟩)
    simp [rotor_block, hi, hj]
  · have hj : j = 0 := by
      by_contra hj
      exact h (propext ⟨fun hv => (hi hv).elim, fun hv => (hj hv).elim⟩)
    simp [rotor_block, hi, hj]

private theorem paired_disjoint (weight : GateLabel → ℝ) (u v : Coordinate)
    (cross : (u.1 = 0) ≠ (v.1 = 0) ∨ (u.2 = 0) ≠ (v.2 = 0)) :
    pairedAction weight u v = 0 := by
  simp only [pairedAction, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, addressedAction]
  rcases cross with h | h
  · simp [rotor_disjoint _ h]
  · simp [rotor_disjoint _ h]

private theorem split_coordinates (f : Coordinate → ℝ) :
    (∑ i, f i) = f (0,0) + (∑ i, f (leftIndex i)) + (∑ i, f (rightIndex i)) +
      ∑ i, f (jointIndex i) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n := 3)]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
  simp only [leftIndex, rightIndex, jointIndex]
  abel

private theorem left_cross (weight : GateLabel → ℝ) (i : Fin 3) :
    pairedAction weight (leftIndex i) (0,0) = 0 ∧
    (∀ j, pairedAction weight (leftIndex i) (rightIndex j) = 0) ∧
    (∀ j, pairedAction weight (leftIndex i) (jointIndex j) = 0) := by
  refine ⟨paired_disjoint _ _ _ (Or.inl ?_), fun j => paired_disjoint _ _ _ (Or.inl ?_),
    fun j => paired_disjoint _ _ _ (Or.inr ?_)⟩ <;> simp [leftIndex,rightIndex,jointIndex]

private theorem right_cross (weight : GateLabel → ℝ) (i : Fin 3) :
    pairedAction weight (rightIndex i) (0,0) = 0 ∧
    (∀ j, pairedAction weight (rightIndex i) (leftIndex j) = 0) ∧
    (∀ j, pairedAction weight (rightIndex i) (jointIndex j) = 0) := by
  refine ⟨paired_disjoint _ _ _ (Or.inr ?_), fun j => paired_disjoint _ _ _ (Or.inr ?_),
    fun j => paired_disjoint _ _ _ (Or.inl ?_)⟩ <;> simp [leftIndex,rightIndex,jointIndex]

private theorem joint_cross (weight : GateLabel → ℝ) (i : JointAxis) :
    pairedAction weight (jointIndex i) (0,0) = 0 ∧
    (∀ j, pairedAction weight (jointIndex i) (leftIndex j) = 0) ∧
    (∀ j, pairedAction weight (jointIndex i) (rightIndex j) = 0) := by
  refine ⟨paired_disjoint _ _ _ (Or.inl ?_), fun j => paired_disjoint _ _ _ (Or.inr ?_),
    fun j => paired_disjoint _ _ _ (Or.inl ?_)⟩ <;> simp [leftIndex,rightIndex,jointIndex]

private theorem scalar_cross (weight : GateLabel → ℝ) :
    (∀ i, pairedAction weight (0,0) (leftIndex i) = 0) ∧
    (∀ i, pairedAction weight (0,0) (rightIndex i) = 0) ∧
    (∀ i, pairedAction weight (0,0) (jointIndex i) = 0) := by
  refine ⟨fun i => paired_disjoint _ _ _ (Or.inl ?_), fun i => paired_disjoint _ _ _ (Or.inr ?_),
    fun i => paired_disjoint _ _ _ (Or.inl ?_)⟩ <;> simp [leftIndex,rightIndex,jointIndex]

/-- The scalar component in the normalized quaternion operator basis. -/
def scalarProjection : Matrix Coordinate Coordinate ℝ :=
  fun i j => if i = (0, 0) ∧ j = (0, 0) then 1 else 0

/-- The paired action is the scalar projection exactly when all traceless
diagonal blocks vanish. -/
theorem paired_action_scalar_iff (weight : GateLabel → ℝ)
    (normalized : (∑ key, weight key) = 1) :
    pairedAction weight = scalarProjection ↔
      (∀ i j, pairedAction weight (leftIndex i) (leftIndex j) = 0) ∧
      (∀ i j, pairedAction weight (rightIndex i) (rightIndex j) = 0) ∧
      (∀ i j, pairedAction weight (jointIndex i) (jointIndex j) = 0) := by
  constructor
  · intro equal
    rw [equal]
    exact ⟨fun i j => by simp [scalarProjection, leftIndex],
      fun i j => by simp [scalarProjection, rightIndex],
      fun i j => by simp [scalarProjection, jointIndex]⟩
  · rintro ⟨left, right, joint⟩
    ext u v
    rcases u with ⟨a,b⟩
    rcases v with ⟨c,d⟩
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      cases c using Fin.cases <;> cases d using Fin.cases
    all_goals
      simp only [scalarProjection, Prod.mk.injEq, Fin.succ_ne_zero,
        and_false, and_self, and_true, ite_true, ite_false]
    · exact (pair_scalar weight).trans normalized
    · exact paired_disjoint _ _ _ (Or.inr (by simp))
    · exact paired_disjoint _ _ _ (Or.inl (by simp))
    · exact paired_disjoint _ _ _ (Or.inl (by simp))
    · exact paired_disjoint _ _ _ (Or.inr (by simp))
    · exact right _ _
    · exact paired_disjoint _ _ _ (Or.inl (by simp))
    · exact paired_disjoint _ _ _ (Or.inl (by simp))
    · exact paired_disjoint _ _ _ (Or.inl (by simp))
    · exact paired_disjoint _ _ _ (Or.inl (by simp))
    · exact left _ _
    · exact paired_disjoint _ _ _ (Or.inr (by simp))
    · exact paired_disjoint _ _ _ (Or.inl (by simp))
    · exact paired_disjoint _ _ _ (Or.inl (by simp))
    · exact paired_disjoint _ _ _ (Or.inr (by simp))
    · exact joint (_, _) (_, _)

/-- Two independent uses square the full channel and the three rotation blocks
in the same coordinates. -/
theorem paired_two_step_returns (weight : GateLabel → ℝ) (normalized : (∑ key, weight key) = 1) :
    let C := physicalPairedChannel weight
    let T := pairedAction weight
    let L : Matrix (Fin 3) (Fin 3) ℝ := fun i j => T (leftIndex i) (leftIndex j)
    let R : Matrix (Fin 3) (Fin 3) ℝ := fun i j => T (rightIndex i) (rightIndex j)
    let K : Matrix JointAxis JointAxis ℝ := fun i j => T (jointIndex i) (jointIndex j)
    C.trace / 16 = 1/16 ∧
      (C*C).trace / 16 = (1 + (L*L).trace + (R*R).trace + (K*K).trace)/16 ∧
      (∑ q : Fin 12, physicalRayReturn (C*C) q)/12 = 1/4 + (K*K).trace/12 := by
  dsimp only
  let T := pairedAction weight
  let C := physicalPairedChannel weight
  let L : Matrix (Fin 3) (Fin 3) ℝ := fun i j => T (leftIndex i) (leftIndex j)
  let R : Matrix (Fin 3) (Fin 3) ℝ := fun i j => T (rightIndex i) (rightIndex j)
  let K : Matrix JointAxis JointAxis ℝ := fun i j => T (jointIndex i) (jointIndex j)
  have c0 : T (0,0) (0,0) = 1 := (pair_scalar weight).trans normalized
  have scalar_mul (v : Coordinate) : (T*T) (0,0) v = T (0,0) v := by
    rw [Matrix.mul_apply, split_coordinates]
    simp [T, c0, scalar_cross weight |>.1, scalar_cross weight |>.2.1, scalar_cross weight |>.2.2]
  have joint_mul (i j : JointAxis) : (T*T) (jointIndex i) (jointIndex j) = (K*K) i j := by
    rw [Matrix.mul_apply, split_coordinates, Matrix.mul_apply]
    simp [T, K, (joint_cross weight i).1, (joint_cross weight i).2.1, (joint_cross weight i).2.2]
  have left_mul (i j : Fin 3) : (T*T) (leftIndex i) (leftIndex j) = (L*L) i j := by
    rw [Matrix.mul_apply, split_coordinates, Matrix.mul_apply]
    simp [T, L, (left_cross weight i).1, (left_cross weight i).2.1, (left_cross weight i).2.2]
  have right_mul (i j : Fin 3) : (T*T) (rightIndex i) (rightIndex j) = (R*R) i j := by
    rw [Matrix.mul_apply, split_coordinates, Matrix.mul_apply]
    simp [T, R, (right_cross weight i).1, (right_cross weight i).2.1, (right_cross weight i).2.2]
  have tr : (T*T).trace = 1 + (L*L).trace + (R*R).trace + (K*K).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, split_coordinates (fun i => (T*T) i i),
      scalar_mul, c0, left_mul, right_mul, joint_mul]
  have basis_change : (C*C) * fourLevelBasis = fourLevelBasis * (T*T) := by
    have step : C * fourLevelBasis = fourLevelBasis * T := physical_paired_channel_basis weight
    rw [Matrix.mul_assoc, step, ← Matrix.mul_assoc, step, Matrix.mul_assoc]
  have back (i : JointAxis) : (T*T) (jointIndex i) (0,0) = 0 := by
    rw [Matrix.mul_apply, split_coordinates]
    simp [T, (joint_cross weight i).1, (joint_cross weight i).2.1, (joint_cross weight i).2.2,
      fun j => (joint_cross weight j).1]
  have obs (q : Fin 12) : physicalRayReturn (C*C) q = terminalRayReturn (K*K) q := by
    have h := real_return_reads_joint (C*C) (T*T) q basis_change
      ((scalar_mul _).trans c0) (fun i => (scalar_mul _).trans ((scalar_cross weight).2.2 i)) back
    exact h.trans (congrArg (fun B => terminalRayReturn B q) (Matrix.ext joint_mul))
  have hbell := paired_channel_bell_traces weight
  change C.trace / 16 = _ ∧ (C*C).trace / 16 = _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hbell.1, pairedAction_trace, normalized]
  · rw [hbell.2, tr]
  · change (∑ q : Fin 12, physicalRayReturn (C*C) q)/12 = 1/4 + (K*K).trace/12
    simp_rw [obs]
    exact mean_terminalRayReturn (K*K)

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.TwoUseReturns
