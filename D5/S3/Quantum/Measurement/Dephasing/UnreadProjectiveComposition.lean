/- GID: D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Single-cut realizability and the eight-mode coordinate and Walsh composition. -/

import D5.S3.Observer.Conditioning.UnreadStateOrthogonalProjection
import D5.S3.Quantum.Foundation.FiniteKrausChannel
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.Foundation.FiniteStateChannel
import D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! Two unread projective cuts form one unread projective cut on all density states
exactly when their port projections commute. A flat-basis composition illustrates
the different behavior of noncommuting ports. -/

open Matrix
open scoped BigOperators ComplexOrder CStarAlgebra MatrixOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.Dephasing.UnreadProjectiveComposition

open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)

section

variable {n : Type*} [Fintype n]

/-- The unnormalized density matrix of a pure ray. -/
def ray (v : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec v (star v)

private theorem ray_multiplication (P : Matrix n n ℂ) (v : n → ℂ) (selfAdjoint : Pᴴ=P) :
    P * ray v * P = ray (P *ᵥ v) := by
  unfold ray
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  rw [← Matrix.mulVec_transpose]
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.transpose_apply, star_sum, star_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hP : star (P i j) = P j i := by
    have e := congrFun (congrFun selfAdjoint j) i
    exact e
  rw [hP, mul_comm]

/-- A matrix commuting with a pure-state projector preserves the ray line. -/
private theorem ray_eigen (P : Matrix n n ℂ) (v : n → ℂ) (commute : P * ray v = ray v * P) :
    ∃ c : ℂ, P *ᵥ v = c • v := by
  classical
  by_cases zero : v = 0
  · exact ⟨0, by simp [zero]⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp zero
  have nonzero : star (v j) ≠ 0 := by simpa using hj
  refine ⟨((star v) ᵥ* P) j / star (v j), ?_⟩
  funext i
  have eq := congrFun (congrFun commute i) j
  rw [ray, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at eq
  change (P *ᵥ v) i * star (v j) = v i * ((star v) ᵥ* P) j at eq
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, mul_comm (((star v) ᵥ* P) j)]
  exact (eq_div_iff nonzero).mpr eq

end

section

open D5.S3.Observer.Conditioning
open D5.S3.Observer.Conditioning.UnreadStateOrthogonalProjection
open D5.S3.Quantum.Tomography.RankOneContextCommutator

variable {n ip iq : Type*} [Fintype n] [DecidableEq n] [Fintype ip] [Fintype iq]
  {P : ip → Matrix n n ℂ} {Q : iq → Matrix n n ℂ}

omit [DecidableEq n] in
private theorem square_trace_nonnegative (A : Matrix n n ℂ) : 0 ≤ (Aᴴ * A).trace :=
  (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg

omit [DecidableEq n] in
private theorem square_nonnegative (A : Matrix n n ℂ) : 0 ≤ hilbertSchmidtSquare A :=
  (Complex.nonneg_iff.mp (square_trace_nonnegative A)).1

omit [DecidableEq n] in
private theorem square_vanishes (A : Matrix n n ℂ)
    (h : hilbertSchmidtSquare A = 0) : A = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have hImag := (Complex.nonneg_iff.mp (square_trace_nonnegative A)).2
  apply Complex.ext
  · exact h
  · exact hImag.symm

set_option maxHeartbeats 600000 in
/-- At any fixed matrix of the composite, each cut fixes the matrix separately. -/
private theorem fixed_composite (hP : IsRecordMeasurement P) (hQ : IsRecordMeasurement Q)
    (X : Matrix n n ℂ) (fixed : unreadState Q (unreadState P X) = X) :
    unreadState P X = X ∧ unreadState Q X = X := by
  have first := (unread_state_orthogonal_projection hP).2.2.2.2 X
  have next := (unread_state_orthogonal_projection hQ).2.2.2.2 (unreadState P X)
  rw [fixed] at next
  have h₀ := square_nonnegative (X - unreadState P X)
  have h₁ := square_nonnegative (unreadState P X - X)
  have eq₀ : hilbertSchmidtSquare (X - unreadState P X) = 0 := by
    linarith only [first, next, h₀, h₁]
  have first_fixed := (sub_eq_zero.mp (square_vanishes _ eq₀)).symm
  exact ⟨first_fixed, by simpa only [first_fixed] using fixed⟩

/-- The fixed matrices commute with each port projector. -/
private theorem fixed_commutes (hP : IsRecordMeasurement P) (X : Matrix n n ℂ)
    (fixed : unreadState P X = X) (i : ip) : P i * X = X * P i := by
  classical
  have blocks := (unreadState_fixed_iff hP X).mp fixed
  apply Eq.trans (b := P i * X * P i)
  · calc
      P i * X = P i * X * ∑ j, P j := by rw [hP.complete, mul_one]
      _ = ∑ j, P i * X * P j := by rw [Matrix.mul_sum]
      _ = P i * X * P i := by
        apply Finset.sum_eq_single i
        · intro j _ different
          exact blocks i j different.symm
        · simp
  · symm
    calc
      X * P i = (∑ j, P j) * (X * P i) := by rw [hP.complete, one_mul]
      _ = ∑ j, P j * X * P i := by simp [Matrix.sum_mul, Matrix.mul_assoc]
      _ = P i * X * P i := by
        apply Finset.sum_eq_single i
        · intro j _ different
          exact blocks j i different
        · simp

end

section

open D5.S3.Observer.Conditioning

variable {n ip iq ir : Type*} [Fintype n] [DecidableEq n]
  [Fintype ip] [Fintype iq] [Fintype ir]
  {P : ip → Matrix n n ℂ} {Q : iq → Matrix n n ℂ} {R : ir → Matrix n n ℂ}

omit [DecidableEq n] in
private theorem unread_smul {j : Type*} [Fintype j]
    (S : j → Matrix n n ℂ) (c : ℂ) (X : Matrix n n ℂ) :
    unreadState S (c • X) = c • unreadState S X := by
  simp only [unreadState, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [DecidableEq n] in
private theorem ray_trace (v : n → ℂ) : (ray v).trace = ↑(∑ i, Complex.normSq (v i)) := by
  simp [ray, Matrix.trace, Matrix.vecMulVec, Pi.star_apply, Complex.mul_conj]

omit [DecidableEq n] in
private theorem positive_ray_trace (v : n → ℂ) (nonzero : v ≠ 0) :
    0 < ∑ i, Complex.normSq (v i) := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nonzero
  exact (Complex.normSq_pos.mpr hi).trans_le
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i))

set_option maxHeartbeats 600000 in
private theorem agrees_on_ray
    (equal : ∀ X : DensityState n, unreadState Q (unreadState P (CStarMatrix.ofMatrix.symm X.1)) = unreadState R (CStarMatrix.ofMatrix.symm X.1))
    (v : n → ℂ) : unreadState Q (unreadState P (ray v)) = unreadState R (ray v) := by
  by_cases zero : v = 0
  · have zeroRay : ray v = 0 := by rw [zero]; ext i j; simp [ray, Matrix.vecMulVec]
    simp [zeroRay, unreadState]
  let traceReal := ∑ i, Complex.normSq (v i)
  let scale : ℂ := (traceReal : ℂ)⁻¹
  have positive : 0 < traceReal := positive_ray_trace v zero
  have scale_nonnegative : 0 ≤ scale := by
    change 0 ≤ (traceReal : ℂ)⁻¹
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr positive.le)
  have psd : (scale • ray v).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star v).smul scale_nonnegative
  have trace_one : (scale • ray v).trace = 1 := by
    have hne : (traceReal : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
    rw [Matrix.trace_smul, ray_trace]
    exact inv_mul_cancel₀ hne
  let scaled : DensityState n :=
    ⟨CStarMatrix.ofMatrix (scale • ray v),
      map_nonneg CStarMatrix.ofMatrixStarAlgEquiv psd.nonneg, trace_one⟩
  have eq := equal scaled
  change unreadState Q (unreadState P (scale • ray v)) = unreadState R (scale • ray v) at eq
  simp only [unread_smul] at eq
  have hne : scale ≠ 0 := inv_ne_zero (by exact_mod_cast positive.ne')
  exact (smul_right_injective (Matrix n n ℂ) hne) eq

/-- The unread sum fixes a ray in a self-adjoint idempotent port when
the remaining ports annihilate its range on the left. -/
theorem ray_of_port (r : ir) (w : n → ℂ) (selfAdjoint : (R r)ᴴ = R r)
    (idempotent : R r * R r = R r) (orthogonal : ∀ j, j ≠ r → R j * R r = 0) :
    unreadState R (ray (R r *ᵥ w)) = ray (R r *ᵥ w) := by
  classical
  unfold unreadState
  trans R r * ray (R r *ᵥ w) * R r
  · apply Finset.sum_eq_single_of_mem r (Finset.mem_univ r)
    intro j _ different
    rw [ray, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec, orthogonal j different, Matrix.zero_mulVec]
    simp
  · rw [ray_multiplication (R r) _ selfAdjoint, Matrix.mulVec_mulVec, idempotent]

private theorem cut_fixes_eigen (hP : IsRecordMeasurement P) (X : Matrix n n ℂ)
    (v : n → ℂ) (rayEq : X = ray v) (fixed : unreadState P X = X) (i : ip) :
    ∃ c : ℂ, P i *ᵥ v = c • v := by
  subst X
  exact ray_eigen (P i) v (fixed_commutes hP _ fixed i)

private theorem individual_vectors_commute
    (hP : IsRecordMeasurement P) (hQ : IsRecordMeasurement Q)
    (v : n → ℂ) (fixed : unreadState Q (unreadState P (ray v)) = ray v)
    (i : ip) (j : iq) : (P i * Q j) *ᵥ v = (Q j * P i) *ᵥ v := by
  obtain ⟨p,q⟩ := fixed_composite hP hQ (ray v) fixed
  obtain ⟨c,hc⟩ := cut_fixes_eigen hP _ v rfl p i
  obtain ⟨d,hd⟩ := cut_fixes_eigen hQ _ v rfl q j
  simp only [← Matrix.mulVec_mulVec, hc, hd, Matrix.mulVec_smul, smul_smul, mul_comm c d]

/-- It suffices for the composition to fix the normalized rays in
each member range of a family of ports that sums to the identity. -/
theorem commute_if_normalized_port_rays_fixed (hP : IsRecordMeasurement P)
    (hQ : IsRecordMeasurement Q) (complete : (∑ r, R r) = 1)
    (fixed : ∀ (r : ir) (w : n → ℂ), (ray (R r *ᵥ w)).trace = 1 →
      unreadState Q (unreadState P (ray (R r *ᵥ w))) = ray (R r *ᵥ w)) :
    ∀ i j, P i * Q j = Q j * P i := by
  classical
  intro i j
  apply Matrix.mulVec_injective
  funext w
  have column (r : ir) : (P i * Q j) *ᵥ (R r *ᵥ w) = (Q j * P i) *ᵥ (R r *ᵥ w) := by
    let v := R r *ᵥ w
    by_cases hv : v = 0
    · change (P i * Q j) *ᵥ v = (Q j * P i) *ᵥ v
      simp [hv]
    let t : ℝ := ∑ k, Complex.normSq (v k)
    let c : ℝ := (Real.sqrt t)⁻¹
    have ht : 0 < t := positive_ray_trace v hv
    have hc : c ≠ 0 := inv_ne_zero ((Real.sqrt_pos.mpr ht).ne')
    have scale : ray ((c : ℂ) • v) = ((c*c : ℝ) : ℂ) • ray v := by
      ext a b
      simp [ray,Matrix.vecMulVec_apply,Matrix.smul_apply,Complex.ofReal_mul,Pi.smul_apply]
      ring
    have normalized : (ray ((c : ℂ) • v)).trace = 1 := by
      rw [scale,Matrix.trace_smul,ray_trace]
      change ((c*c : ℝ) : ℂ) * (t : ℂ) = 1
      norm_cast
      change (√t)⁻¹ * (√t)⁻¹ * t = 1
      have h : (√t)⁻¹ * (√t)⁻¹ * (√t)^2 = 1 := by field_simp
      rwa [Real.sq_sqrt ht.le] at h
    have same := fixed r ((c : ℂ) • w) (by rw [Matrix.mulVec_smul]; exact normalized)
    rw [Matrix.mulVec_smul,scale,unread_smul,unread_smul] at same
    have scalar_ne : ((c*c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hc hc
    exact individual_vectors_commute hP hQ v
      ((smul_right_injective (Matrix n n ℂ) scalar_ne) same) i j
  have sumColumns : (∑ r, (P i * Q j) *ᵥ (R r *ᵥ w)) =
    (∑ r, (Q j * P i) *ᵥ (R r *ᵥ w)) := by
    exact Finset.sum_congr rfl fun r _ => column r
  simp only [Matrix.mulVec_mulVec] at sumColumns
  rw [← Matrix.sum_mulVec, ← Matrix.sum_mulVec,
    ← Matrix.mul_sum, ← Matrix.mul_sum, complete, mul_one, mul_one] at sumColumns
  exact sumColumns

/-- A composition equal to one unread PVM on every density matrix
has pairwise commuting port projections. -/
private theorem single_cut_necessary (hP : IsRecordMeasurement P) (hQ : IsRecordMeasurement Q)
    (hR : IsRecordMeasurement R)
    (equal : ∀ X : DensityState n, unreadState Q (unreadState P (CStarMatrix.ofMatrix.symm X.1)) =
      unreadState R (CStarMatrix.ofMatrix.symm X.1)) : ∀ i j, P i * Q j = Q j * P i := by
  apply commute_if_normalized_port_rays_fixed hP hQ hR.complete
  intro r w _
  have eq := agrees_on_ray equal (R r *ᵥ w)
  rw [ray_of_port r w (hR.selfAdjoint r) (hR.idempotent r) (fun j => hR.orthogonal j r)] at eq
  exact eq

end

section

open D5.S3.Observer.Conditioning

variable {n ip iq : Type*} [Fintype n] [DecidableEq n] [Fintype ip] [Fintype iq]
  {P : ip → Matrix n n ℂ} {Q : iq → Matrix n n ℂ}

private def jointPorts (P : ip → Matrix n n ℂ) (Q : iq → Matrix n n ℂ) :
    ip × iq → Matrix n n ℂ := fun a => P a.1 * Q a.2

omit [DecidableEq n] [Fintype ip] [Fintype iq] in
private theorem product_multiplication
    (comm : ∀ i j, P i * Q j = Q j * P i) (x y : ip × iq) :
    jointPorts P Q x * jointPorts P Q y = (P x.1 * P y.1) * (Q x.2 * Q y.2) := by
  unfold jointPorts
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q x.2), ← comm y.1 x.2, Matrix.mul_assoc]

private theorem joint_is_measurement (p : IsRecordMeasurement P) (q : IsRecordMeasurement Q)
    (comm : ∀ i j, P i * Q j = Q j * P i) :
    IsRecordMeasurement (jointPorts P Q) := by
  classical
  constructor
  · intro i
    simp only [jointPorts, star_mul, p.selfAdjoint, q.selfAdjoint]
    exact (comm i.1 i.2).symm
  · intro i
    rw [product_multiplication comm, p.idempotent, q.idempotent]
    rfl
  · intro x y different
    rw [product_multiplication comm]
    by_cases first : x.1 = y.1
    · have second : x.2 ≠ y.2 := fun h => different (Prod.ext first h)
      rw [q.orthogonal _ _ second, mul_zero]
    · rw [p.orthogonal _ _ first, zero_mul]
  · simp only [jointPorts, Fintype.sum_prod_type, ← Matrix.mul_sum, q.complete, mul_one, p.complete]

omit [DecidableEq n] in
private theorem joint_unread_eq (comm : ∀ i j, P i * Q j = Q j * P i) (X : Matrix n n ℂ) :
    unreadState Q (unreadState P X) = unreadState (jointPorts P Q) X := by
  classical
  unfold unreadState
  simp only [jointPorts, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (Q j * P i) * X * (P i * Q j) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← comm i j]

/-- A single unread projective measurement realizes the composition on density matrices
exactly when every projector of the first cut commutes with every projector of the second.
In that case the products give a realizing complete measurement, including any zero ports. -/
theorem single_cut_iff (p : IsRecordMeasurement P) (q : IsRecordMeasurement Q) :
    (∃ k : ℕ, ∃ R : Fin k → Matrix n n ℂ, IsRecordMeasurement R ∧
      ∀ X : DensityState n, unreadState Q (unreadState P (CStarMatrix.ofMatrix.symm X.1)) = unreadState R (CStarMatrix.ofMatrix.symm X.1)) ↔
      ∀ i j, P i * Q j = Q j * P i := by
  classical
  constructor
  · rintro ⟨k,R,hR,eq⟩
    exact single_cut_necessary p q hR eq
  · intro comm
    let index := Fintype.equivFin (ip × iq)
    let R (i : Fin (Fintype.card (ip × iq))) := jointPorts P Q (index.symm i)
    have joint := joint_is_measurement p q comm
    have exact_sum (f : (ip × iq) → Matrix n n ℂ) :
        (∑ i, f (index.symm i)) = ∑ a, f a := Equiv.sum_comp index.symm f
    refine ⟨_, R, ?_, ?_⟩
    · constructor
      · intro i
        exact joint.selfAdjoint (index.symm i)
      · intro i
        exact joint.idempotent (index.symm i)
      · intro i j ij
        exact joint.orthogonal _ _ (fun eq => ij (index.symm.injective eq))
      · change (∑ i, jointPorts P Q (index.symm i)) = 1
        rw [exact_sum, joint.complete]
    · intro state
      let X := CStarMatrix.ofMatrix.symm state.1
      change unreadState Q (unreadState P X) = unreadState R X
      rw [joint_unread_eq comm X]
      unfold unreadState R
      exact (exact_sum (fun a => jointPorts P Q a * X * jointPorts P Q a)).symm


section

open D5.S3.Observer.Conditioning

variable {n ip iq : Type*} [Fintype n] [DecidableEq n] [Fintype ip] [Fintype iq]
  {P : ip → Matrix n n ℂ} {Q : iq → Matrix n n ℂ}

/-- A joint port is present exactly when the product of the two projections is nonzero. -/
def NonzeroPort (P : ip → Matrix n n ℂ) (Q : iq → Matrix n n ℂ) :=
  {p : ip × iq // P p.1 * Q p.2 ≠ 0}

noncomputable instance (P : ip → Matrix n n ℂ) (Q : iq → Matrix n n ℂ) :
    Fintype (NonzeroPort P Q) := by
  classical
  unfold NonzeroPort
  infer_instance

def jointNonzero (P : ip → Matrix n n ℂ) (Q : iq → Matrix n n ℂ) :
    NonzeroPort P Q → Matrix n n ℂ := fun p => P p.val.1 * Q p.val.2

omit [DecidableEq n] in
private theorem sum_nonzero_eq (f : (ip × iq) → Matrix n n ℂ)
    (vanishes : ∀ r : ip × iq, P r.1 * Q r.2 = 0 → f r = 0) :
    (∑ r : NonzeroPort P Q, f r.val) = ∑ r, f r := by
  classical
  let present (r : ip × iq) : Prop := P r.1 * Q r.2 ≠ 0
  change (∑ r : {p : ip × iq // present p}, f r.val) = _
  have zeros : (∑ r : {p : ip × iq // ¬present p}, f r.val) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    exact vanishes r.val (not_not.mp r.property)
  have split := Fintype.sum_subtype_add_sum_subtype present f
  rwa [zeros, add_zero] at split

/-- For commuting cuts, dropping the zero product ports gives a complete
measurement that realizes the composite on every input matrix. -/
theorem nonzero_joint_realizes (p : IsRecordMeasurement P) (q : IsRecordMeasurement Q)
    (commute : ∀ i j, P i * Q j = Q j * P i) :
    IsRecordMeasurement (jointNonzero P Q) ∧
      ∀ X, unreadState Q (unreadState P X) = unreadState (jointNonzero P Q) X := by
  classical
  have joint := joint_is_measurement p q commute
  constructor
  · constructor
    · intro r
      exact joint.selfAdjoint r.val
    · intro r
      exact joint.idempotent r.val
    · intro r s different
      exact joint.orthogonal _ _ (fun eq => different (Subtype.ext eq))
    · have sum := sum_nonzero_eq (P := P) (Q := Q) (fun r => P r.1 * Q r.2) (fun _ eq => eq)
      change (∑ r : NonzeroPort P Q, P r.val.1 * Q r.val.2) = 1
      rw [sum]
      exact joint.complete
  · intro X
    rw [joint_unread_eq commute X]
    exact (sum_nonzero_eq (P := P) (Q := Q)
      (fun r => P r.1 * Q r.2 * X * (P r.1 * Q r.2))
      (fun r zero => by simp [zero])).symm


end

end

section

open D5.S3.Observer.Conditioning

variable {n : Type*} [Fintype n] [DecidableEq n]

def coordinatePort (i : n) : Matrix n n ℂ := Matrix.single i i 1

def basisPort (W : Matrix n n ℂ) (j : n) : Matrix n n ℂ := ray fun k => W k j

/-- The computational projectors keep exactly the coordinate diagonal. -/
theorem coordinate_cut (X : Matrix n n ℂ) :
    unreadState (coordinatePort (n := n)) X = Matrix.diagonal (fun i => X i i) := by
  classical
  ext i j
  simp only [unreadState, Matrix.sum_apply]
  simp only [coordinatePort, Matrix.single_mul_mul_single, one_mul, mul_one]
  by_cases h : i = j
  · subst j
    simp [Matrix.single]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases ki : k=i
    · subst k
      have ij : i≠j := h
      simp [Matrix.single, ij]
    · simp [Matrix.single, ki]

omit [DecidableEq n] in
private theorem compression (v : n → ℂ) (X : Matrix n n ℂ) :
    ray v * X * ray v = ((star v) ⬝ᵥ (X *ᵥ v)) • ray v := by
  unfold ray
  rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp [Matrix.vecMulVec]
  ring

private theorem inner_diagonal (W : Matrix n n ℂ) (j : n)
    (flat : ∀ i : n, W i j * star (W i j) = (Fintype.card n : ℂ)⁻¹)
    (X : Matrix n n ℂ) :
    star (fun i => W i j) ⬝ᵥ (Matrix.diagonal (fun i => X i i) *ᵥ (fun i => W i j)) =
      (Fintype.card n : ℂ)⁻¹ * X.trace := by
  unfold dotProduct Matrix.trace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply, Matrix.mulVec_diagonal]
  calc
    star (W i j) * (X i i * W i j) = (W i j * star (W i j)) * X i i := by ring
    _ = _ := by rw [flat]; rfl

/-- A flat orthonormal basis read after computational dephasing is completely depolarizing. -/
private theorem flat_composition (W : Matrix n n ℂ)
    (unitary : W * Wᴴ = 1)
    (flat : ∀ i j : n, W i j * star (W i j) = (Fintype.card n : ℂ)⁻¹)
    (X : Matrix n n ℂ) :
    unreadState (basisPort W) (unreadState (coordinatePort (n := n)) X) =
      (((Fintype.card n : ℂ)⁻¹) * X.trace) • (1 : Matrix n n ℂ) := by
  classical
  rw [coordinate_cut, unreadState]
  simp only [basisPort, compression, fun j => inner_diagonal W j (fun i => flat i j) X,
    ← Finset.smul_sum]
  have completes : (∑ j, ray fun i => W i j) = 1 := by
    rw [← unitary]
    ext i k
    simp [ray, Matrix.mul_apply, Matrix.vecMulVec, Matrix.conjTranspose_apply, Matrix.sum_apply]
  rw [completes]

/-- The Choi matrix is the matrix of images of the coordinate matrix units. -/
def choi (F : Matrix n n ℂ → Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  fun i j => F (Matrix.single i.1 j.1 1) i.2 j.2

private theorem identity_choi (α : ℂ) :
    choi (fun X : Matrix n n ℂ => (α * X.trace) • (1 : Matrix n n ℂ)) =
      α • (1 : Matrix (n × n) (n × n) ℂ) := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;>
    simp [choi, Matrix.trace_single_eq_of_ne, Matrix.trace_single_eq_same, Prod.ext_iff, h₁, h₂]

/-- The Choi matrix of the equal-weight flat-basis composition is full rank. -/
private theorem flat_choi_rank [Nonempty n] (W : Matrix n n ℂ)
    (unitary : W * Wᴴ = 1)
    (flat : ∀ i j : n, W i j * star (W i j) = (Fintype.card n : ℂ)⁻¹) :
    (choi (fun X => unreadState (basisPort W) (unreadState (coordinatePort (n := n)) X))).rank =
      (Fintype.card n)^2 := by
  simp only [fun X => flat_composition W unitary flat X, identity_choi]
  have dimension : 0 < Fintype.card n := Fintype.card_pos
  have nonzero : ((Fintype.card n : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast dimension.ne')
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_iff_ne_zero.mpr nonzero), Matrix.rank_one, Fintype.card_prod, pow_two]

end

section

variable {n : Type*} [Fintype n] [DecidableEq n]

def branch (W : Matrix n n ℂ) (i j : n) : Matrix n n ℂ :=
  basisPort W j * coordinatePort i

private theorem branch_entry (W : Matrix n n ℂ) (i j a b : n) :
    branch W i j a b = if b=i then W a j * star (W i j) else 0 := by
  unfold branch coordinatePort
  by_cases h : b=i
  · subst b
    rw [Matrix.mul_single_apply_same, mul_one, ite_eq_left rfl]
    rfl
  · simp [h]

private theorem same_column_sum (W : Matrix n n ℂ) (unitary : Wᴴ * W = 1)
    (i j l : n) :
    (∑ a : n, star (W a j * star (W i j)) * (W a l * star (W i l))) =
      (W i j * star (W i l)) * (if j=l then 1 else 0) := by
  rw [← Matrix.one_apply, ← unitary, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [star_mul, star_star, Matrix.conjTranspose_apply]
  ring

/-- Kraus branches from coordinate and flat-basis measurements form a pairwise orthogonal
family for the Hilbert–Schmidt inner product, with squared norm the inverse dimension. -/
private theorem branch_hilbert_schmidt (W : Matrix n n ℂ)
    (unitary : W * Wᴴ = 1)
    (flat : ∀ i j : n, W i j * star (W i j) = (Fintype.card n : ℂ)⁻¹)
    (i j k l : n) :
    ((branch W i j)ᴴ * branch W k l).trace =
      if (i,j) = (k,l) then (Fintype.card n : ℂ)⁻¹ else 0 := by
  classical
  have adjoint : Wᴴ * W = 1 := mul_eq_one_comm.mp unitary
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, branch_entry]
  by_cases old : i=k
  · subst k
    have reduce :
        (∑ b, ∑ a, star (if b=i then W a j * star (W i j) else 0) *
          (if b=i then W a l * star (W i l) else 0)) =
        ∑ a, star (W a j * star (W i j)) * (W a l * star (W i l)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ other
        simp [other]
      · simp
    rw [reduce, same_column_sum W adjoint]
    by_cases next : j=l
    · subst l
      simpa using flat i j
    · simp [next]
  · rw [ite_eq_right (fun h => old (congrArg Prod.fst h))]
    apply Finset.sum_eq_zero
    intro b _
    by_cases here : b=i
    · have notThere : b≠k := fun eq => old (here.symm.trans eq)
      simp [notThere]
    · simp [here]

/-- Every branch is nonzero whenever the dimension is positive. -/
private theorem branch_nonzero [Nonempty n] (W : Matrix n n ℂ)
    (unitary : W * Wᴴ = 1)
    (flat : ∀ i j : n, W i j * star (W i j) = (Fintype.card n : ℂ)⁻¹)
    (i j : n) : branch W i j ≠ 0 := by
  intro h
  have eq := branch_hilbert_schmidt W unitary flat i j i j
  rw [h] at eq
  simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero] at eq
  have positive : 0 < Fintype.card n := Fintype.card_pos
  exact (inv_ne_zero (by exact_mod_cast positive.ne')) eq.symm

end

section

open D5.S3.Observer.Conditioning
open D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination

private theorem same_basis_port (j : Fin 8) :
    basisProjector walshBasis j = basisPort walshBasis j := by
  ext i k
  unfold basisProjector basisPort ray
  rw [Matrix.mul_apply]
  simp only [basisMeasurement, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp [mul_ite, ite_mul, Matrix.vecMulVec, Pi.star_apply]

private theorem is_unitary : walshBasis * walshBasisᴴ = 1 := by
  have ports := (walsh_eight_optimal_success 1 le_rfl).2.2.1
  simp_rw [same_basis_port] at ports
  rw [← ports]
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, basisPort, ray,
    Matrix.vecMulVec, Pi.star_apply]

private theorem exact_flat (i j : Fin 8) :
    walshBasis i j * star (walshBasis i j) = (Fintype.card (Fin 8) : ℂ)⁻¹ := by
  have full := (walsh_eight_optimal_success 1 le_rfl).2.2.2.2 j
  have entry := congrFun (congrFun full i) i
  simp only [dephase, same_basis_port, basisPort, ray, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq, sub_self, Complex.ofReal_zero, zero_smul,
    Matrix.zero_apply, zero_add, Complex.ofReal_one, one_smul, smul_eq_mul, mul_one, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.ofReal_ofNat, Fintype.card_fin, Nat.cast_ofNat]
    at entry ⊢
  exact entry

/-- The actual eight-mode experiment first dephases in the computational basis
and then discards the outcome of the Walsh measurement. -/
noncomputable def walshChannel (X : Matrix (Fin 8) (Fin 8) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  unreadState (basisPort walshBasis) (unreadState (coordinatePort (n := Fin 8)) X)

/-- The eight-mode coordinate/Walsh experiment returns a scalar identity
on every input matrix and has scalar identity Choi matrix of rank 64. -/
theorem walsh_eight_channel_and_choi :
    (∀ X : Matrix (Fin 8) (Fin 8) ℂ, walshChannel X = ((8 : ℂ)⁻¹ * X.trace) • 1) ∧
    choi walshChannel = (8 : ℂ)⁻¹ • 1 ∧
    (choi walshChannel).rank = 64 ∧
    (∀ i j k l : Fin 8, ((branch walshBasis i j)ᴴ * branch walshBasis k l).trace =
      if (i,j) = (k,l) then (8 : ℂ)⁻¹ else 0) ∧
    ∀ i j : Fin 8, branch walshBasis i j ≠ 0 := by
  have action (X : Matrix (Fin 8) (Fin 8) ℂ) :
      walshChannel X = ((8 : ℂ)⁻¹ * X.trace) • 1 := by
    simpa [walshChannel] using flat_composition walshBasis is_unitary exact_flat X
  have choiExact : choi walshChannel = (8 : ℂ)⁻¹ • 1 := by
    have law : walshChannel = fun X => ((8 : ℂ)⁻¹ * X.trace) • 1 := funext action
    rw [law, identity_choi]
  refine ⟨action, choiExact, ?_, ?_, branch_nonzero walshBasis is_unitary exact_flat⟩
  · exact flat_choi_rank walshBasis is_unitary exact_flat
  · intro i j k l
    simpa using branch_hilbert_schmidt walshBasis is_unitary exact_flat i j k l

end

section

open D5.S3.Observer.Conditioning

variable {n a b : Type*} [Fintype n] [DecidableEq n] [Fintype a] [Fintype b]
  {R : a → Matrix n n ℂ} {S : b → Matrix n n ℂ}

private theorem scalar_on_port (hR : IsRecordMeasurement R) (hS : IsRecordMeasurement S)
    (same : ∀ v, unreadState R (ray v) = unreadState S (ray v)) (i : a) (j : b) :
    ∃ c : ℂ, S j * R i = c • R i := by
  classical
  let V := LinearMap.range (R i).mulVecLin
  have eigen (v : n → ℂ) (hv : v ∈ V) : ∃ c : ℂ, S j *ᵥ v = c • v := by
    obtain ⟨w,rfl⟩ := hv
    apply ray_eigen
    apply fixed_commutes hS (ray (R i *ᵥ w)) _ j
    rw [← same, ray_of_port i w (hR.selfAdjoint i) (hR.idempotent i) (fun q => hR.orthogonal q i)]
  let T : V →ₗ[ℂ] V := (S j).mulVecLin.restrict fun v hv => by
    obtain ⟨c,hc⟩ := eigen v hv
    change S j *ᵥ v ∈ V
    rw [hc]
    exact V.smul_mem c hv
  have dependent (v : V) : ¬ LinearIndependent ℂ ![v,T v] := by
    obtain ⟨c,hc⟩ := eigen v.1 v.2
    have sameVector : T v = c • v := Subtype.ext hc
    rw [sameVector]
    intro independent
    have relation : (-c) • v + (1 : ℂ) • (c • v) = 0 := by
      rw [one_smul, ← add_smul, neg_add_cancel, zero_smul]
    exact one_ne_zero ((LinearIndependent.pair_iff.mp independent) (-c) 1 relation).2
  obtain ⟨c,hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent dependent
  refine ⟨c,Matrix.ext_of_mulVec_single fun k => ?_⟩
  let v : V := ⟨R i *ᵥ Pi.single k 1, ⟨Pi.single k 1,rfl⟩⟩
  have eq := congrArg (fun f : V →ₗ[ℂ] V => (f v).1) hc
  change (S j *ᵥ (R i *ᵥ Pi.single k 1)) = c • (R i *ᵥ Pi.single k 1) at eq
  simpa only [Matrix.mulVec_mulVec, Matrix.smul_mulVec] using eq

private theorem return_port_or_zero (hR : IsRecordMeasurement R) (hS : IsRecordMeasurement S)
    (same : ∀ v, unreadState R (ray v) = unreadState S (ray v)) (i : a) (j : b) :
    S j * R i = 0 ∨ S j * R i = R i := by
  obtain ⟨c,hc⟩ := scalar_on_port hR hS same i j
  by_cases zero : R i = 0
  · exact Or.inl (by rw [zero,mul_zero])
  have square : (c*c) • R i = c • R i := calc
    _ = S j * (S j * R i) := by rw [hc, Matrix.mul_smul, hc, smul_smul]
    _ = _ := by rw [← mul_assoc, hS.idempotent, hc]
  have scalar : c*c - c = 0 := by
    have vanish : (c*c-c) • R i = 0 := by rw [sub_smul,square,sub_self]
    exact (smul_eq_zero.mp vanish).resolve_right zero
  have roots : c = 0 ∨ c = 1 := by
    have factor : c * (c-1) = 0 := by rw [mul_sub, mul_one, scalar]
    exact (mul_eq_zero.mp factor).imp id sub_eq_zero.mp
  rcases roots with rfl | rfl
  · exact Or.inl (by simpa using hc)
  · exact Or.inr (by simpa using hc)

private theorem port_is_present (hR : IsRecordMeasurement R) (hS : IsRecordMeasurement S)
    (same : ∀ v, unreadState R (ray v) = unreadState S (ray v))
    (i : a) (nonzero : R i ≠ 0) :
    ∃ j, S j = R i := by
  classical
  have present : ∃ j, S j * R i ≠ 0 := by
    by_contra! all_zero
    apply nonzero
    calc
      R i = (∑ j, S j) * R i := by rw [hS.complete,one_mul]
      _ = 0 := by rw [Matrix.sum_mul]; simp [all_zero]
  obtain ⟨j,hj⟩ := present
  have product := (return_port_or_zero hR hS same i j).resolve_left hj
  have reverse : R i * S j = R i := by
    have transposed := congrArg Matrix.conjTranspose product
    have left : (R i)ᴴ = R i := hR.selfAdjoint i
    have right : (S j)ᴴ = S j := hS.selfAdjoint j
    simpa only [Matrix.conjTranspose_mul, left, right] using transposed
  have nonzero' : R i * S j ≠ 0 := reverse.symm ▸ nonzero
  have other := (return_port_or_zero hS hR (fun v => (same v).symm) j i).resolve_left nonzero'
  exact ⟨j, other.symm.trans reverse⟩

private theorem nonzero_ports_injective (hR : IsRecordMeasurement R)
    {i j : a} (hi : R i ≠ 0) (same : R i = R j) : i = j := by
  by_contra different
  have disjoint := hR.orthogonal i j different
  rw [← same,hR.idempotent] at disjoint
  exact hi disjoint

/-- Equality on all pure rays determines every nonzero port, up to relabeling. -/
private theorem match_nonzero_ports (hR : IsRecordMeasurement R) (hS : IsRecordMeasurement S)
    (same : ∀ v, unreadState R (ray v) = unreadState S (ray v)) :
    ∃ e : {i : a // R i ≠ 0} ≃ {j : b // S j ≠ 0}, ∀ i, S (e i).1 = R i.1 := by
  classical
  let toPort (i : {i : a // R i ≠ 0}) : {j : b // S j ≠ 0} :=
    ⟨(port_is_present hR hS same i.1 i.2).choose,
      (port_is_present hR hS same i.1 i.2).choose_spec.symm ▸ i.2⟩
  let fromPort (j : {j : b // S j ≠ 0}) : {i : a // R i ≠ 0} :=
    ⟨(port_is_present hS hR (fun v => (same v).symm) j.1 j.2).choose,
      (port_is_present hS hR (fun v => (same v).symm) j.1 j.2).choose_spec.symm ▸ j.2⟩
  have fwd (i : {i : a // R i ≠ 0}) : S (toPort i).1 = R i.1 :=
    (port_is_present hR hS same i.1 i.2).choose_spec
  have bwd (j : {j : b // S j ≠ 0}) : R (fromPort j).1 = S j.1 :=
    (port_is_present hS hR (fun v => (same v).symm) j.1 j.2).choose_spec
  refine ⟨⟨toPort,fromPort,?_,?_⟩, fwd⟩
  · intro i
    exact Subtype.ext (nonzero_ports_injective hR (fromPort (toPort i)).2
      ((bwd (toPort i)).trans (fwd i)))
  · intro j
    exact Subtype.ext (nonzero_ports_injective hS (toPort (fromPort j)).2
      ((fwd (fromPort j)).trans (bwd j)))

end

section

open D5.S3.Observer.Conditioning
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open D5.S3.Quantum.Foundation.FiniteKrausChannel (finite_kraus_quantum_channel)

variable {n ip iq ir : Type*} [Fintype n] [DecidableEq n]
  [Fintype ip] [Fintype iq] [Fintype ir]
  {P : ip → Matrix n n ℂ} {Q : iq → Matrix n n ℂ} {R : ir → Matrix n n ℂ}

private theorem exists_unreadChannel (p : IsRecordMeasurement P) :
    ∃ C : QuantumChannel n n, ∀ X : CStarMatrix n n ℂ,
      CStarMatrix.ofMatrix.symm (C.toCompletelyPositiveMap X) =
        unreadState P (CStarMatrix.ofMatrix.symm X) := by
  classical
  have total : (∑ i, (P i)ᴴ * P i) = 1 := by
    simp only [fun i => show (P i)ᴴ = P i from p.selfAdjoint i, p.idempotent]
    exact p.complete
  obtain ⟨C, action⟩ := finite_kraus_quantum_channel P total
  refine ⟨C, fun X => ?_⟩
  simpa [unreadState, fun i => show (P i)ᴴ = P i from p.selfAdjoint i] using
    action (CStarMatrix.ofMatrix.symm X)

/-- The Lüders pinching in the canonical completely positive trace-preserving interface. -/
noncomputable def unreadChannel (p : IsRecordMeasurement P) : QuantumChannel n n :=
  (exists_unreadChannel p).choose

theorem unreadChannel_apply (p : IsRecordMeasurement P) (X : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm ((unreadChannel p).toCompletelyPositiveMap X) =
      unreadState P (CStarMatrix.ofMatrix.symm X) :=
  (exists_unreadChannel p).choose_spec X

private theorem channel_of_equal_action (C D : QuantumChannel n n)
    (eq : ∀ X, C.toCompletelyPositiveMap X = D.toCompletelyPositiveMap X) : C = D := by
  cases C with
  | mk F traceF =>
    cases D with
    | mk G traceG =>
      have maps : F = G := DFunLike.ext _ _ eq
      cases maps
      rfl

/-- A single canonical Lüders channel equals the composition precisely when
every pair of port projectors commutes. -/
theorem single_quantum_channel_iff (p : IsRecordMeasurement P) (q : IsRecordMeasurement Q) :
    (∃ k : ℕ, ∃ R : Fin k → Matrix n n ℂ, ∃ r : IsRecordMeasurement R,
      (unreadChannel q).comp (unreadChannel p) = unreadChannel r) ↔
      ∀ i j, P i * Q j = Q j * P i := by
  classical
  constructor
  · rintro ⟨k,R,r,same⟩
    apply (single_cut_iff p q).mp
    refine ⟨k,R,r,fun X => ?_⟩
    have action := congrArg (fun C : QuantumChannel n n =>
      CStarMatrix.ofMatrix.symm (C.toCompletelyPositiveMap X.1)) same
    simpa only [QuantumChannel.comp_apply, unreadChannel_apply] using action
  · intro comm
    let numbering := Fintype.equivFin (NonzeroPort P Q)
    let R (i : Fin (Fintype.card (NonzeroPort P Q))) := jointNonzero P Q (numbering.symm i)
    obtain ⟨products, action⟩ := nonzero_joint_realizes p q comm
    have r : IsRecordMeasurement R := by
      refine ⟨fun i => products.selfAdjoint _, fun i => products.idempotent _,
        fun i j ne => products.orthogonal _ _ (fun eq => ne (numbering.symm.injective eq)), ?_⟩
      change (∑ i, jointNonzero P Q (numbering.symm i)) = 1
      rw [Equiv.sum_comp, products.complete]
    refine ⟨_,R,r,channel_of_equal_action _ _ fun X => ?_⟩
    apply CStarMatrix.ofMatrix.symm.injective
    simp only [QuantumChannel.comp_apply, unreadChannel_apply, action]
    unfold unreadState R
    exact (Equiv.sum_comp numbering.symm _).symm

/-- A fixed projective measurement realizes the composition exactly
when the original cuts commute and its nonzero ports are the nonzero products. -/
theorem every_realizing_port (p : IsRecordMeasurement P) (q : IsRecordMeasurement Q)
    (r : IsRecordMeasurement R) :
    (∀ X : DensityState n, unreadState Q (unreadState P (CStarMatrix.ofMatrix.symm X.1)) =
      unreadState R (CStarMatrix.ofMatrix.symm X.1)) ↔
      (∀ i j, P i * Q j = Q j * P i) ∧
      ∃ e : {i : ir // R i ≠ 0} ≃ NonzeroPort P Q, ∀ i, jointNonzero P Q (e i) = R i.1 := by
  classical
  constructor
  · intro equal
    have comm := single_cut_necessary p q r equal
    obtain ⟨s, action⟩ := nonzero_joint_realizes p q comm
    have pure_eq (v : n → ℂ) : unreadState R (ray v) = unreadState (jointNonzero P Q) (ray v) :=
      (agrees_on_ray equal v).symm.trans (action (ray v))
    obtain ⟨e, emits⟩ := match_nonzero_ports r s pure_eq
    let forget : {j : NonzeroPort P Q // jointNonzero P Q j ≠ 0} ≃ NonzeroPort P Q :=
      ⟨Subtype.val, fun j => ⟨j,j.2⟩, fun j => Subtype.ext rfl, fun _ => rfl⟩
    exact ⟨comm,e.trans forget,emits⟩
  · rintro ⟨comm,e,emits⟩ X
    let A := CStarMatrix.ofMatrix.symm X.1
    rw [(nonzero_joint_realizes p q comm).2 A]
    unfold unreadState
    have zeroTerms : (∑ i : {j : ir // ¬R j ≠ 0}, R i.1*A*R i.1) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [not_not.mp i.property]
    have joined := Fintype.sum_subtype_add_sum_subtype (fun i : ir => R i ≠ 0)
      (fun i : ir => R i*A*R i)
    rw [zeroTerms,add_zero] at joined
    rw [← joined]
    simpa only [emits] using (Equiv.sum_comp e (fun i => jointNonzero P Q i * A * jointNonzero P Q i)).symm

end

section

open D5.S3.Observer.Conditioning
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem flat_branch_sum (W X : Matrix n n ℂ) :
    unreadState (basisPort W) (unreadState (coordinatePort (n := n)) X) =
      ∑ ij : n × n, branch W ij.1 ij.2 * X * (branch W ij.1 ij.2)ᴴ := by
  classical
  simp only [unreadState, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have C : (coordinatePort (n := n) i)ᴴ = coordinatePort i := by
    simp [coordinatePort,Matrix.conjTranspose_single]
  have Wj : (basisPort W j)ᴴ = basisPort W j := by
    exact (Matrix.posSemidef_vecMulVec_self_star (fun k => W k j)).isHermitian.eq
  simp only [branch, Matrix.conjTranspose_mul, C, Wj, mul_assoc]

private theorem choi_rank_kraus_le {κ : Type*} [Fintype κ]
    (F : Matrix n n ℂ → Matrix n n ℂ) (K : κ → Matrix n n ℂ)
    (action : ∀ X, F X = ∑ k, K k * X * (K k)ᴴ) :
    (choi F).rank ≤ Fintype.card κ := by
  classical
  let columns : Matrix (n × n) κ ℂ := fun i k => K k i.2 i.1
  have factor : choi F = columns * columnsᴴ := by
    ext i j
    have h := congrFun (congrFun (MatrixMap.choi_of_kraus K) i.swap) j.swap
    change (MatrixMap.of_kraus K K (Matrix.single i.1 j.1 1)) i.2 j.2 =
      (∑ k, Matrix.vecMulVec (fun x : n × n => K k x.1 x.2)
        (fun x : n × n => star (K k x.1 x.2))) i.swap j.swap at h
    change F (Matrix.single i.1 j.1 1) i.2 j.2 = _
    rw [action]
    simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [h,Matrix.sum_apply,Matrix.mul_apply]
    rfl
  rw [factor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- A flat orthonormal basis following coordinate dephasing gives the
scalar identity action, its full Choi matrix and an optimal Kraus family. -/
theorem flat_channel_and_kraus [Nonempty n] (W : Matrix n n ℂ)
    (unitary : W * Wᴴ = 1)
    (flat : ∀ i j : n, W i j * star (W i j) = (Fintype.card n : ℂ)⁻¹) :
    let F := fun X => unreadState (basisPort W) (unreadState (coordinatePort (n := n)) X)
    (∀ X, F X = ((Fintype.card n : ℂ)⁻¹ * X.trace) • (1 : Matrix n n ℂ)) ∧
    choi F = (Fintype.card n : ℂ)⁻¹ • 1 ∧
    (choi F).rank = (Fintype.card n)^2 ∧
    (∀ X, F X = ∑ ij : n × n, branch W ij.1 ij.2 * X * (branch W ij.1 ij.2)ᴴ) ∧
    ∀ {κ : Type*} [Fintype κ] (K : κ → Matrix n n ℂ),
      (∀ X, F X = ∑ k, K k * X * (K k)ᴴ) → (Fintype.card n)^2 ≤ Fintype.card κ := by
  let F := fun X => unreadState (basisPort W) (unreadState (coordinatePort (n := n)) X)
  have f : ∀ X, F X = ((Fintype.card n : ℂ)⁻¹ * X.trace) • (1 : Matrix n n ℂ) :=
    flat_composition W unitary flat
  have choiExact : choi F = (Fintype.card n : ℂ)⁻¹ • 1 := by
    have law : F = fun X => ((Fintype.card n : ℂ)⁻¹ * X.trace) • 1 := funext f
    rw [law,identity_choi]
  have rank : (choi F).rank = (Fintype.card n)^2 := flat_choi_rank W unitary flat
  refine ⟨f,choiExact,rank,flat_branch_sum W,?_⟩
  intro κ _ K h
  exact rank ▸ choi_rank_kraus_le F K h

/-- In dimension greater than one, the flat-basis composite cannot be
an unread projective measurement on all density states. -/
theorem flat_not_single_cut (W : Matrix n n ℂ) (dimension : 1 < Fintype.card n)
    (unitary : W * Wᴴ = 1)
    (flat : ∀ i j : n, W i j * star (W i j) = (Fintype.card n : ℂ)⁻¹)
    {ir : Type*} [Fintype ir] {R : ir → Matrix n n ℂ} (r : IsRecordMeasurement R) :
    ¬ (∀ X : DensityState n,
      unreadState (basisPort W) (unreadState (coordinatePort (n := n)) (CStarMatrix.ofMatrix.symm X.1)) =
        unreadState R (CStarMatrix.ofMatrix.symm X.1)) := by
  classical
  let _ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  intro equal
  have port : ∃ k, R k ≠ 0 := by
    by_contra! all_zero
    have h : (1 : Matrix n n ℂ) = 0 := by rw [← r.complete]; simp [all_zero]
    exact one_ne_zero h
  obtain ⟨k,hk⟩ := port
  have a : ∃ w : n → ℂ, R k *ᵥ w ≠ 0 := by
    by_contra! h
    apply hk
    ext i j
    have eq := congrFun (h (Pi.single j 1)) i
    simpa using eq
  obtain ⟨w,hw⟩ := a
  have e := agrees_on_ray equal (R k *ᵥ w)
  rw [ray_of_port k w (r.selfAdjoint k) (r.idempotent k) (fun j => r.orthogonal j k),
    flat_composition W unitary flat] at e
  have inv : ((Fintype.card n : ℂ)⁻¹) ≠ 0 := by
    exact inv_ne_zero (by exact_mod_cast (show Fintype.card n ≠ 0 by omega))
  have trace : (ray (R k *ᵥ w)).trace ≠ 0 := by
    rw [ray_trace]
    exact_mod_cast (positive_ray_trace (R k *ᵥ w) hw).ne'
  have coeff := mul_ne_zero inv trace
  have matrixRanks := congrArg Matrix.rank e
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr coeff),
    Matrix.rank_one] at matrixRanks
  have rankOne := Matrix.rank_vecMulVec_le (R k *ᵥ w) (star (R k *ᵥ w))
  change (ray (R k *ᵥ w)).rank ≤ 1 at rankOne
  exact (not_le_of_gt dimension) (matrixRanks.trans_le rankOne)

end

end D5.S3.Quantum.Measurement.Dephasing.UnreadProjectiveComposition
