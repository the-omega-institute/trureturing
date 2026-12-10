/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Swap measurements attain the collective copy complexity of testing the six readouts. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassCategoricalTesting
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassLocalStability
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
import D5.S3.Quantum.Measurement.AdvantageQuantumNonSimulability
import D5.S3.Weil.ZetaLinear.RankTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The copy-access model uses joint swap readouts on pairs. A tensor-power order
bound witnesses a mixed alternative against arbitrary collective effects. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassCopyTesting

open Matrix
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassLocalStability
  (local_trace_distance_bound)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
  (six_readings_sharpness_witness)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassCategoricalTesting (reference)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_nonneg)
open D5.S3.Quantum.Measurement.AdvantageQuantumNonSimulability (copyState)
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address)
open scoped ComplexOrder Kronecker MatrixOrder InnerProductSpace

open Matrix
open scoped ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I]

private def swap : Matrix (I × I) (I × I) ℂ :=
  Equiv.Perm.permMatrix ℂ (Equiv.prodComm I I)

omit [Fintype I] [DecidableEq I] in
private theorem swap_inv : (Equiv.prodComm I I : Equiv.Perm (I × I))⁻¹ = Equiv.prodComm I I := rfl

omit [Fintype I] in
private theorem swap_star : (swap (I:=I))ᴴ = swap := by
  unfold swap
  rw [Matrix.conjTranspose_permMatrix,swap_inv]

private theorem swap_sq : swap (I:=I) * swap = 1 := by
  unfold swap
  rw [← Matrix.permMatrix_mul]
  have square : (Equiv.prodComm I I : Equiv.Perm (I × I)) * Equiv.prodComm I I = 1 := by
    apply Equiv.ext
    intro c
    rfl
  rw [square,Matrix.permMatrix_one]

noncomputable def rejectEffect : Matrix (I × I) (I × I) ℂ :=
  (1/2:ℂ) • (1 - swap)

omit [Fintype I] in
private theorem reject_star : (rejectEffect (I:=I))ᴴ = rejectEffect := by
  simp [rejectEffect,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,swap_star]

private theorem reject_sq : rejectEffect (I:=I) * rejectEffect = rejectEffect := by
  unfold rejectEffect
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : (1 - swap (I:=I)) * (1 - swap) = (2:ℂ) • (1 - swap) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,swap_sq]
    module
  rw [h,smul_smul]
  norm_num

theorem reject_pos : (rejectEffect (I:=I)).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (rejectEffect (I:=I))
  rwa [reject_star,reject_sq] at h

theorem accept_pos : ((1 : Matrix (I × I) (I × I) ℂ) - rejectEffect).PosSemidef := by
  let E := rejectEffect (I:=I)
  have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : Matrix (I × I) (I × I) ℂ) - E)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    show Eᴴ = E from reject_star,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,
    Matrix.mul_one,show E * E = E from reject_sq,sub_self,sub_zero,Matrix.one_mul] at h
  exact h

private theorem swap_trace (X Y : Matrix I I ℂ) :
    (swap * (X ⊗ₖ Y)).trace = (X*Y).trace := by
  unfold swap
  classical
  let R := X ⊗ₖ Y
  have applySwap (a b : I × I) :
      (Equiv.Perm.permMatrix ℂ (Equiv.prodComm I I) * R) a b = R a.swap b := by
    change (((Equiv.prodComm I I).toPEquiv.toMatrix : Matrix (I × I) (I × I) ℂ) * R) a b = _
    rw [PEquiv.toMatrix_mul_apply,Equiv.toPEquiv_apply]
    rfl
  change (∑ c, (Equiv.Perm.permMatrix ℂ (Equiv.prodComm I I) * R) c c) = _
  simp only [applySwap,Fintype.sum_prod_type]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  change (∑ i, ∑ j, X j i * Y i j) = ∑ i, ∑ j, X i j * Y j i
  exact Finset.sum_comm

/-- The antisymmetric outcome on two identical copies has the exact
probability one half of one minus purity. -/
theorem reject_probability (ρ : Matrix I I ℂ) (traceOne : ρ.trace = 1) :
    (rejectEffect * (ρ ⊗ₖ ρ)).trace.re = (1 - (ρ*ρ).trace.re)/2 := by
  unfold rejectEffect
  rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,
    Matrix.trace_kronecker,traceOne,mul_one,swap_trace,smul_eq_mul]
  simp [Complex.mul_re,Complex.sub_re]
  ring

/-- In a density, the sum of squared eigenvalues is bounded by any
upper bound on its individual eigenvalues. -/
private theorem purity_le_eigenvalue_cap (ρ : Matrix I I ℂ) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1) (c : ℝ) (cap : ∀ i, pos.isHermitian.eigenvalues i ≤ c) :
    (ρ*ρ).trace.re ≤ c := by
  let eigs := pos.isHermitian.eigenvalues
  let U := pos.isHermitian.eigenvectorUnitary
  let Ψ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
  let D := diagonal (fun i => (eigs i : ℂ))
  have equation : ρ = Ψ D := pos.isHermitian.spectral_theorem
  have squared : ρ*ρ = Ψ (D*D) := by simpa only [← map_mul] using congrArg (fun A => A*A) equation
  have trace_conj (A : Matrix I I ℂ) : (Ψ A).trace = A.trace := by
    change (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  have summation : ∑ i, eigs i = 1 := by
    have h := congrArg Complex.re (pos.isHermitian.trace_eq_sum_eigenvalues)
    simpa [traceOne,eigs] using h.symm
  rw [squared,trace_conj]
  have purity : (D*D).trace.re = ∑ i, (eigs i)^2 := by
    simp [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,← Complex.ofReal_mul,pow_two]
  rw [purity]
  calc
    _ ≤ ∑ i, c * eigs i := Finset.sum_le_sum fun i _ => by
      simpa [pow_two] using mul_le_mul_of_nonneg_right (cap i) (pos.eigenvalues_nonneg i)
    _ = c := by rw [← Finset.mul_sum,summation,mul_one]

/-- Independent two-copy swap measurements accept a mixed alternative
with spectral gap at least eta with probability at most exp(-n*eta/2). -/
private theorem pair_test_acceptance (ρ : Matrix I I ℂ) (pos : ρ.PosSemidef) (traceOne : ρ.trace = 1)
    (η : ℝ) (cap : ∀ i, pos.isHermitian.eigenvalues i ≤ 1-η) (n : ℕ) :
    (1-(rejectEffect*(ρ ⊗ₖ ρ)).trace.re)^n ≤ Real.exp (-(n:ℝ)*η/2) := by
  have mass0 : 0 ≤ (ρ*ρ).trace.re := by
    have h := Matrix.posSemidef_conjTranspose_mul_self ρ
    rw [pos.isHermitian.eq] at h
    exact (Complex.nonneg_iff.mp h.trace_nonneg).1
  have massCap := purity_le_eigenvalue_cap ρ pos traceOne (1-η) cap
  rw [reject_probability ρ traceOne]
  have bound : 1-(1-(ρ*ρ).trace.re)/2 ≤ Real.exp (-(η/2)) := by
    exact (by linarith : 1-(1-(ρ*ρ).trace.re)/2 ≤ 1-η/2).trans (Real.one_sub_le_exp_neg _)
  calc
    _ ≤ Real.exp (-(η/2)) ^ n := pow_le_pow_left₀ (by linarith) bound _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

private def classProjector (k : Slot) : Matrix Cell Cell ℂ :=
  diagonal fun c => if slot c = k then 1 else 0

private theorem swapped_slot (c : Cell) : slot c.swap = slot c := by
  rcases c with ⟨⟨i,x⟩,⟨j,y⟩⟩
  by_cases h : i=j
  · subst j
    simp [slot,eq_comm]
  · simp [slot,h,Ne.symm h,eq_comm]

/-- Compression of the positive or negative swap projector to one cell class. -/
noncomputable def signedClassEffect (k : Slot) (plus : Bool) : Matrix Cell Cell ℂ :=
  (classProjector k)ᴴ *
    (if plus then 1 - rejectEffect (I:=Address) else rejectEffect) *
    classProjector k

theorem signed_class_effect_positive (k : Slot) (plus : Bool) :
    (signedClassEffect k plus).PosSemidef := by
  unfold signedClassEffect
  cases plus
  · exact reject_pos.conjTranspose_mul_mul_same _
  · exact accept_pos.conjTranspose_mul_mul_same _

private theorem slot_projector_self_adjoint (k : Slot) :
    (classProjector k)ᴴ = classProjector k := by
  unfold classProjector
  rw [Matrix.diagonal_conjTranspose]
  congr
  ext c
  by_cases h : slot c = k <;> simp [h]

private theorem slot_projector_idempotent (k : Slot) :
    classProjector k * classProjector k = classProjector k := by
  unfold classProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr
  ext c
  by_cases h : slot c = k <;> simp [h]

/-- The twelve positive effects for class and sign form one measurement. -/
theorem signed_class_effects_sum_one :
    (∑ k, (signedClassEffect k true + signedClassEffect k false)) = 1 := by
  have pairSum (k : Slot) :
      signedClassEffect k true + signedClassEffect k false = classProjector k := by
    unfold signedClassEffect
    simp only [ite_true, Bool.false_eq_true, ite_false, ← Matrix.add_mul, ← Matrix.mul_add,
      sub_add_cancel, Matrix.mul_one, slot_projector_self_adjoint, slot_projector_idempotent]
  simp only [pairSum]
  ext a b
  simp only [Matrix.sum_apply, classProjector]
  by_cases eq : a = b
  · subst b
    simp
  · simp [Matrix.diagonal_apply_ne _ eq, Matrix.one_apply_ne eq]

private theorem signs_subtract :
    (1 : Matrix Cell Cell ℂ) - rejectEffect - rejectEffect = swap (I:=Address) := by
  unfold rejectEffect
  module

/-- The difference of the two probabilities in a class is its unnormalized
sum of squared matrix entries. Summing the differences gives the
denominator in the six-readout normalization. -/
private theorem signed_class_probability_difference (ρ : StateMatrix) (hermitian : ρ.IsHermitian)
    (k : Slot) :
    (signedClassEffect k true * (ρ ⊗ₖ ρ)).trace.re -
      (signedClassEffect k false * (ρ ⊗ₖ ρ)).trace.re =
      combine (rawWeight ρ) k := by
  let R := ρ ⊗ₖ ρ
  let C := classProjector k
  have effectDifference : signedClassEffect k true - signedClassEffect k false =
      C * swap (I:=Address) * C := by
    unfold signedClassEffect
    simp only [ite_true, Bool.false_eq_true, ite_false, ← Matrix.sub_mul, ← Matrix.mul_sub,
      signs_subtract, slot_projector_self_adjoint, C]
  change (signedClassEffect k true * R).trace.re - (signedClassEffect k false * R).trace.re = _
  rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul, effectDifference]
  have cRow (X : Matrix Cell Cell ℂ) (a b : Cell) :
      (C*X) a b = (if slot a = k then 1 else 0) * X a b := by
    exact Matrix.diagonal_mul _ _ a b
  have sRow (X : Matrix Cell Cell ℂ) (a b : Cell) :
      (swap (I:=Address) * X) a b = X a.swap b := by
    change (((Equiv.prodComm Address Address).toPEquiv.toMatrix : Matrix Cell Cell ℂ) * X) a b = _
    rw [PEquiv.toMatrix_mul_apply, Equiv.toPEquiv_apply]
    rfl
  simp only [Matrix.mul_assoc, Matrix.trace, Matrix.diag_apply, Complex.re_sum, cRow, sRow,
    swapped_slot, combine]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : slot c = k
  · simp only [h, ite_true, one_mul]
    have entry : R c.swap c = ρ c.2 c.1 * ρ c.1 c.2 := rfl
    rw [entry, ← hermitian.apply c.2 c.1]
    simp [rawWeight, Complex.mul_re, Complex.normSq_apply]
  · simp [h]


/-- The class contrasts are squared-entry weights and sum to the purity.
Normalizing them recovers the six address readouts. -/
theorem signed_class_recovers_readout (ρ : StateMatrix) (herm : ρ.IsHermitian)
    (nonzero : ρ ≠ 0) :
    let contrast : Slot → ℝ := fun k =>
      (signedClassEffect k true * (ρ ⊗ₖ ρ)).trace.re -
        (signedClassEffect k false * (ρ ⊗ₖ ρ)).trace.re
    (∀ k, contrast k = combine (rawWeight ρ) k) ∧
    (∑ k, contrast k) = (ρ*ρ).trace.re ∧
    0 < (∑ k, contrast k) ∧
    ∀ k, addressMass ρ k = contrast k / (∑ j, contrast j) := by
  dsimp only
  have tracePurity : denominator ρ = (ρ*ρ).trace.re := by
    change (∑ c : Address × Address, rawWeight ρ c) = (ρ*ρ).trace.re
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [← herm.apply j i]
    simp [rawWeight, Complex.mul_re, Complex.normSq_apply]
  simp only [signed_class_probability_difference ρ herm, combine_total]
  exact ⟨fun _ => trivial, tracePurity, denominator_positive ρ nonzero, fun _ => rfl⟩

omit [Fintype I] in
private theorem tensor_zero (ρ : Matrix I I ℂ) : copyState 0 ρ = 1 := by
  ext x y
  simp [copyState,Matrix.one_apply,Subsingleton.elim x y]

omit [Fintype I] [DecidableEq I] in
private theorem tensor_succ (n : ℕ) (ρ : Matrix I I ℂ) :
    copyState (n+1) ρ =
      (copyState n ρ ⊗ₖ ρ).submatrix (Fin.succFunEquiv I n) (Fin.succFunEquiv I n) := by
  ext x y
  change (∏ k : Fin (n+1), ρ (x k) (y k)) =
    (∏ k : Fin n, ρ (x k.castSucc) (y k.castSucc)) * ρ (x (Fin.last n)) (y (Fin.last n))
  exact Fin.prod_univ_castSucc _

private theorem tensor_pos (ρ : Matrix I I ℂ) (positive : ρ.PosSemidef) (n : ℕ) :
    (copyState n ρ).PosSemidef := by
  induction n with
  | zero =>
      rw [tensor_zero]
      exact Matrix.PosSemidef.one
  | succ n ih =>
      rw [tensor_succ]
      exact (ih.kronecker positive).submatrix _

private def pairSlots (n : ℕ) : Fin n × Fin 2 ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

private def pairCoordinates (n : ℕ) : (Fin (2*n) → I) ≃ (Fin n → I × I) :=
  ((Equiv.arrowCongr (pairSlots n).symm (Equiv.refl I)).trans
    (Equiv.curry (Fin n) (Fin 2) I)).trans (Equiv.piCongrRight fun _ => finTwoArrowEquiv I)

omit [Fintype I] [DecidableEq I] in
private theorem grouped_copy_state (ρ : Matrix I I ℂ) (n : ℕ) :
    (copyState n (ρ ⊗ₖ ρ)).submatrix (pairCoordinates n) (pairCoordinates n) =
      copyState (2*n) ρ := by
  ext x y
  change (∏ k : Fin n, ρ (x (pairSlots n (k, 0))) (y (pairSlots n (k, 0))) *
    ρ (x (pairSlots n (k, 1))) (y (pairSlots n (k, 1)))) =
      ∏ k : Fin (2*n), ρ (x k) (y k)
  rw [← (pairSlots n).prod_comp (fun k => ρ (x k) (y k)), Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]

private theorem trace_submatrix_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace :=
  e.sum_comp (fun i => M i i)

private theorem tensor_pairing (A B : Matrix I I ℂ) (n : ℕ) :
    (copyState n A * copyState n B).trace = (A*B).trace ^ n := by
  induction n with
  | zero => simp [tensor_zero, Matrix.trace]
  | succ n ih =>
    rw [tensor_succ, tensor_succ, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
    rw [trace_submatrix_equiv, Matrix.trace_kronecker, ih, pow_succ]

private theorem tensor_projector (A : Matrix I I ℂ) (hA : A*A=A) (n : ℕ) :
    copyState n A * copyState n A = copyState n A := by
  induction n with
  | zero => simp [tensor_zero]
  | succ n ih =>
    rw [tensor_succ, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ih, hA]

private theorem accept_projector :
    ((1 : Matrix (I × I) (I × I) ℂ) - rejectEffect) * (1 - rejectEffect) =
      1 - rejectEffect := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp [reject_sq]

/-- Accept exactly when all disjoint swap tests return their symmetric outcome. -/
noncomputable def allPairsAccept (n : ℕ) :
    Matrix (Fin (2*n) → I) (Fin (2*n) → I) ℂ :=
  (copyState n (1 - rejectEffect)).submatrix (pairCoordinates n) (pairCoordinates n)

private theorem allPairsAccept_projector (n : ℕ) :
    allPairsAccept (I:=I) n * allPairsAccept n = allPairsAccept n := by
  simp only [allPairsAccept, Matrix.submatrix_mul_equiv, tensor_projector _ accept_projector]

private theorem allPairsAccept_positive (n : ℕ) : (allPairsAccept (I:=I) n).PosSemidef :=
  (tensor_pos _ accept_pos n).submatrix _

private theorem allPairsReject_positive (n : ℕ) : (1 - allPairsAccept (I:=I) n).PosSemidef := by
  let E := allPairsAccept (I:=I) n
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-E)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    show Eᴴ = E from (allPairsAccept_positive n).isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, show E*E=E from allPairsAccept_projector n,
    sub_self, sub_zero, Matrix.one_mul] at h
  exact h

private theorem allPairsAccept_probability (ρ : Matrix I I ℂ) (hermitian : ρ.IsHermitian) (tr : ρ.trace = 1) (n : ℕ) :
    (allPairsAccept n * copyState (2*n) ρ).trace.re =
      (1 - (rejectEffect * (ρ ⊗ₖ ρ)).trace.re)^n := by
  rw [← grouped_copy_state ρ n, allPairsAccept, Matrix.submatrix_mul_equiv]
  rw [trace_submatrix_equiv, tensor_pairing, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_kronecker, tr, one_mul]
  let z := (rejectEffect * (ρ ⊗ₖ ρ)).trace
  change (((1 : ℂ) - z)^n).re = (1 - z.re)^n
  have fixed : star z = z := by
    unfold z
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, reject_star,
      Matrix.conjTranspose_kronecker, hermitian.eq, Matrix.trace_mul_comm]
  have imagZero : z.im = 0 := by
    have h := congrArg Complex.im fixed
    change -z.im = z.im at h
    linarith
  have exactReal : (z.re : ℂ) = z := by
    apply Complex.ext
    · rfl
    · simp [imagZero]
  conv_lhs => rw [← exactReal]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem tensor_mono (ρ σ : Matrix I I ℂ) (rpos : ρ.PosSemidef) (spos : σ.PosSemidef)
    (order : (ρ-σ).PosSemidef) (n : ℕ) :
    (copyState n ρ - copyState n σ).PosSemidef := by
  induction n with
  | zero => simp [tensor_zero,Matrix.PosSemidef.zero]
  | succ n ih =>
      let e := Fin.succFunEquiv I n
      let A := copyState n ρ
      let B := copyState n σ
      have eq : copyState (n+1) ρ-copyState (n+1) σ =
          (((A-B) ⊗ₖ ρ) + (B ⊗ₖ (ρ-σ))).submatrix e e := by
        rw [tensor_succ,tensor_succ]
        ext x y
        simp only [e,A,B,Matrix.sub_apply,Matrix.add_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
        ring
      rw [eq]
      exact ((ih.kronecker rpos).add ((tensor_pos σ spos n).kronecker order)).submatrix _

omit [Fintype I] [DecidableEq I] in
private theorem tensor_smul (ρ : Matrix I I ℂ) (a : ℝ) (n : ℕ) :
    copyState n (a • ρ) = a^n • copyState n ρ := by
  ext x y
  simp only [copyState,Matrix.smul_apply,Complex.real_smul,Finset.prod_mul_distrib]
  simp

/-- Against a mixture with weight eta on another state, every positive
collective acceptance effect retains at least the all-null contribution. -/
private theorem collective_acceptance_lower (ρ σ : Matrix I I ℂ) (rpos : ρ.PosSemidef)
    (spos : σ.PosSemidef) (η : ℝ) (hη : η ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (E : Matrix (Fin n → I) (Fin n → I) ℂ) (positive : E.PosSemidef) :
    (1-η)^n * (E*copyState n ρ).trace.re ≤
      (E*copyState n ((1-η) • ρ + η • σ)).trace.re := by
  let P := (1-η) • ρ
  let Q := η • σ
  have ppos : P.PosSemidef := rpos.smul (sub_nonneg.mpr hη.2)
  have qpos : Q.PosSemidef := spos.smul hη.1
  have difference : (P+Q-P).PosSemidef := by simpa using qpos
  have comparison := tensor_mono (P+Q) P (ppos.add qpos) ppos difference n
  have bound := RHLinalg.trace_mul_nonneg_of_posSemidef positive comparison
  rw [Matrix.mul_sub,Matrix.trace_sub] at bound
  change 0 ≤ (E*copyState n (P+Q)).trace.re - (E*copyState n P).trace.re at bound
  rw [show copyState n P = (1-η)^n • copyState n ρ from tensor_smul _ _ _,
    Matrix.mul_smul,Matrix.trace_smul] at bound
  simpa only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    using sub_nonneg.mp bound

/-- The contribution of the all-null tensor term forces a logarithmic
copy lower bound for a test with both errors at most xi. -/
private theorem logarithmic_copy_lower (η ξ : ℝ) (η0 : 0 ≤ η) (ηmax : η ≤ 1/2)
    (ξ0 : 0 < ξ) (ξmax : ξ < 1) (n : ℕ)
    (error : (1-η)^n*(1-ξ) ≤ ξ) :
    Real.log ((1-ξ)/ξ) ≤ 2*(n:ℝ)*η := by
  have retain : 0 < 1-η := by linarith
  have accept : 0 < 1-ξ := by linarith
  have logError := Real.log_le_log (mul_pos (pow_pos retain _) accept) error
  rw [Real.log_mul (pow_ne_zero _ retain.ne') accept.ne',Real.log_pow] at logError
  have logInv := Real.log_le_sub_one_of_pos (inv_pos.mpr retain)
  rw [Real.log_inv] at logInv
  have bound : (1-η)⁻¹ - 1 ≤ 2*η := by
    have denom := (div_le_iff₀ retain).mpr
      (show (1:ℝ) ≤ (2*η + 1)*(1-η) by nlinarith [mul_nonneg η0 (sub_nonneg.mpr ηmax)])
    rw [one_div] at denom
    linarith
  have logBound : -Real.log (1-η) ≤ 2*η := logInv.trans bound
  rw [Real.log_div accept.ne' ξ0.ne']
  have scaled := mul_le_mul_of_nonneg_left logBound (show 0 ≤ (n:ℝ) by positivity)
  linarith

private theorem cap_of_positive_difference (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (c : ℝ) (upper : (c • (1 : Matrix I I ℂ) - A).PosSemidef) (i : I) :
    hA.isHermitian.eigenvalues i ≤ c := by
  let v : I → ℂ := hA.isHermitian.eigenvectorBasis i
  have normalized : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm]
    exact hA.isHermitian.eigenvectorBasis.inner_eq_one i
  have h := upper.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  rw [show A *ᵥ v = (hA.isHermitian.eigenvalues i : ℂ) • v from
    hA.isHermitian.mulVec_eigenvectorBasis i] at h
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,normalized,
    Complex.real_smul,smul_eq_mul,mul_one,mul_one] at h
  have realNonnegative := (Complex.nonneg_iff.mp h).1
  simpa only [Complex.sub_re,Complex.ofReal_re,sub_nonneg] using realNonnegative

/-- Mixing a trace-one pure projector with an orthogonal trace-one
projector gives a physical alternative with spectral deficit at least eta. -/
private theorem orthogonal_mixture_alternative (P Q : Matrix I I ℂ)
    (posP : P.PosSemidef) (posQ : Q.PosSemidef)
    (traceP : P.trace = 1) (traceQ : Q.trace = 1) (idemP : P*P=P) (idemQ : Q*Q=Q)
    (orthogonal : P*Q=0) (η : ℝ) (η0 : 0 ≤ η) (ηhalf : η ≤ 1/2) :
    let A := (1-η) • P + η • Q
    ∃ pos : A.PosSemidef, A.trace = 1 ∧
      ∀ i, pos.isHermitian.eigenvalues i ≤ 1-η := by
  let A := (1-η) • P + η • Q
  have pos : A.PosSemidef := (posP.smul (by linarith)).add (posQ.smul η0)
  have orthogonal' : Q*P=0 := by
    have h := congrArg Matrix.conjTranspose orthogonal
    simpa only [Matrix.conjTranspose_mul,posP.isHermitian.eq,posQ.isHermitian.eq,Matrix.conjTranspose_zero] using h
  let S := P+Q
  have herm : Sᴴ=S := by simp [S,posP.isHermitian.eq,posQ.isHermitian.eq]
  have idem : S*S=S := by simp [S,Matrix.add_mul,Matrix.mul_add,idemP,idemQ,orthogonal,orthogonal']
  have complement : (1-S).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1-S)
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,herm,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,idem,sub_self,sub_zero,Matrix.one_mul] at h
    exact h
  have gap : ((1-η) • (1:Matrix I I ℂ) - A).PosSemidef := by
    have eq : (1-η) • (1:Matrix I I ℂ) - A = (1-η) • (1-S) + (1-2*η) • Q := by
      dsimp only [A,S]
      module
    rw [eq]
    exact (complement.smul (by linarith)).add (posQ.smul (by linarith))
  refine ⟨pos,?_,cap_of_positive_difference A pos (1-η) gap⟩
  simp [Matrix.trace_add, Matrix.trace_smul, traceP, traceQ, Complex.real_smul]

private theorem matrix_zero_of_trace_norm_zero (X : StateMatrix) (h : traceNorm X = 0) :
    X = 0 := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))
  have hi := (Complex.nonneg_iff.mp hp.trace_nonneg).2
  have hz : (CFC.sqrt (Xᴴ * X)).trace = 0 := Complex.ext h hi.symm
  have hs := hp.trace_eq_zero_iff.mp hz
  have hg : Xᴴ * X = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg,
      hs, Matrix.zero_mul]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hg

/-- Every density at the six reference readings is an orthogonal pure projector. -/
private theorem exact_readings_pure (ρ : StateMatrix) (pos : ρ.PosSemidef) (tr : ρ.trace = 1)
    (same : ∀ k, addressMass ρ k = reference k) : ρ * ρ = ρ := by
  have close : ∀ k, |addressMass ρ k - reference k| ≤ 0 := by simp [same]
  obtain ⟨P, _, _, idem, bound, _⟩ :=
    local_trace_distance_bound ρ pos tr 0 (by norm_num) close
  have zero : traceNorm (ρ-P) = 0 := by
    rw [Real.sqrt_zero, mul_zero] at bound
    have nonnegative := traceNorm_nonneg (ρ-P)
    linarith
  have equal := sub_eq_zero.mp (matrix_zero_of_trace_norm_zero _ zero)
  simpa only [equal] using idem

/-- The reference readings are realized by a positive trace-one pure state. -/
private theorem exact_readings_null_exists :
    ∃ ρ : StateMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ*ρ=ρ ∧
      ∀ k, addressMass ρ k = reference k := by
  obtain ⟨ρ, pos, tr, near, _⟩ := six_readings_sharpness_witness 0 (by norm_num) (by norm_num)
  have same (k : Slot) : addressMass ρ k = reference k := by
    have d : |addressMass ρ k - reference k| ≤ (0:ℝ)^2 := near k
    rw [zero_pow (by norm_num)] at d
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm d (abs_nonneg _)))
  exact ⟨ρ, pos, tr, exact_readings_pure ρ pos tr same, same⟩

/-- A pairwise swap test makes no false rejection on the exact null. -/
private theorem exact_readings_zero_rejection (ρ : StateMatrix) (pos : ρ.PosSemidef) (tr : ρ.trace = 1)
    (same : ∀ k, addressMass ρ k = reference k) :
    (rejectEffect * (ρ ⊗ₖ ρ)).trace.re = 0 := by
  rw [reject_probability ρ tr, exact_readings_pure ρ pos tr same, tr]
  norm_num

/-- With both errors at most xi, the physical mixture argument forces a
constant multiple of log(1/xi) divided by eta copies. -/
private theorem copy_count_from_all_null (η ξ : ℝ) (etaPositive : 0 < η) (etaSmall : η ≤ 1/2)
    (errorPositive : 0 < ξ) (errorSmall : ξ ≤ 1/4) (n : ℕ)
    (error : (1-η)^n*(1-ξ) ≤ ξ) : Real.log (1/ξ)/(4*η) ≤ n := by
  have ratio : 0 < (1-ξ)/ξ := div_pos (by linarith) errorPositive
  have square : 1/ξ ≤ ((1-ξ)/ξ)^2 := by
    rw [div_pow]
    apply (div_le_div_iff₀ errorPositive (pow_pos errorPositive 2)).2
    have gap : ξ ≤ (1-ξ)^2 := by nlinarith [sq_nonneg ξ]
    simpa [pow_two, mul_comm] using mul_le_mul_of_nonneg_right gap errorPositive.le
  have logs := Real.log_le_log (one_div_pos.mpr errorPositive) square
  rw [Real.log_pow] at logs
  have lower := logarithmic_copy_lower η ξ etaPositive.le etaSmall errorPositive (by linarith) n error
  apply (div_le_iff₀ (by positivity : 0 < 4*η)).2
  push_cast at logs
  linarith

private theorem orthogonal_pure_state (P : StateMatrix) (pos : P.PosSemidef)
    (tr : P.trace = 1) (projector : P*P=P) :
    ∃ Q : StateMatrix, Q.PosSemidef ∧ Q.trace = 1 ∧ Q*Q=Q ∧ P*Q=0 := by
  let eigen := pos.isHermitian.eigenvalues
  let basis := pos.isHermitian.eigenvectorBasis
  have eigenLaw (i : Address) : P *ᵥ basis i = (eigen i : ℂ) • basis i :=
    pos.isHermitian.mulVec_eigenvectorBasis i
  have normalized (i : Address) : star (basis i : Address → ℂ) ⬝ᵥ basis i = 1 := by
    rw [dotProduct_comm]
    exact basis.inner_eq_one i
  have idem (i : Address) : eigen i = 0 ∨ eigen i = 1 := by
    have eigenSquared := congrArg (fun M : StateMatrix => M *ᵥ basis i) projector
    rw [← Matrix.mulVec_mulVec, eigenLaw, Matrix.mulVec_smul, eigenLaw, smul_smul] at eigenSquared
    have scale : ((eigen i : ℂ) * (eigen i : ℂ)) = (eigen i : ℂ) := by
      have test := congrArg (fun x : Address → ℂ => star (basis i : Address → ℂ) ⬝ᵥ x)
        eigenSquared
      simpa only [dotProduct_smul, normalized, smul_eq_mul, mul_one] using test
    have real := congrArg Complex.re scale
    simp [Complex.mul_re] at real
    rcases mul_eq_zero.mp (show eigen i * (eigen i - 1) = 0 by nlinarith) with z | z
    · exact Or.inl z
    · exact Or.inr (sub_eq_zero.mp z)
  obtain ⟨i,zero⟩ : ∃ i : Address, eigen i = 0 := by
    by_contra! none
    have ht := congrArg Complex.re tr
    rw [pos.isHermitian.trace_eq_sum_eigenvalues] at ht
    have all (i : Address) : eigen i = 1 := (idem i).resolve_left (none i)
    have counts : (Fintype.card Address : ℝ) = 1 := by
      change Complex.re (∑ i : Address, (eigen i : ℂ)) = (1:ℂ).re at ht
      simp [all] at ht
    norm_num [Address, D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants.Corner] at counts
  let v : Address → ℂ := basis i
  let Q := vecMulVec v (star v)
  have unit : star v ⬝ᵥ v = 1 := normalized i
  refine ⟨Q,posSemidef_vecMulVec_self_star v,?_,?_,?_⟩
  · unfold Q
    rw [Matrix.trace_vecMulVec, dotProduct_comm, unit]
  · unfold Q
    rw [Matrix.vecMulVec_mul_vecMulVec, unit, one_smul]
  · unfold Q
    rw [Matrix.mul_vecMulVec, eigenLaw i, zero, Complex.ofReal_zero, zero_smul]
    simp

/-- The same physical alternative works against every collective acceptance effect.
The all-null component gives the exact finite-copy lower bound on acceptance. -/
theorem six_readings_collective_copy_lower (η : ℝ) (etaPositive : 0 < η)
    (etaSmall : η ≤ 1/2) :
    ∃ P Q : StateMatrix, P.PosSemidef ∧ Q.PosSemidef ∧
      P.trace = 1 ∧ Q.trace = 1 ∧ P*P=P ∧ Q*Q=Q ∧ P*Q=0 ∧
      (∀ k, addressMass P k = reference k) ∧
      let A := (1-η) • P + η • Q
      ∃ pos : A.PosSemidef, A.trace = 1 ∧
        (∀ i, pos.isHermitian.eigenvalues i ≤ 1-η) ∧
        ∀ (n : ℕ) (accept : Matrix (Fin n → Address) (Fin n → Address) ℂ),
          accept.PosSemidef →
          ((1-η)^n * (accept*copyState n P).trace.re ≤ (accept*copyState n A).trace.re) ∧
          ∀ ξ : ℝ, 0 < ξ → ξ < 1/2 →
            1-ξ ≤ (accept*copyState n P).trace.re →
            (accept*copyState n A).trace.re ≤ ξ →
            (1-η)^n*(1-ξ) ≤ ξ ∧ Real.log ((1-ξ)/ξ) / (-Real.log (1-η)) ≤ n ∧
            (ξ ≤ 1/4 → Real.log (1/ξ)/(4*η) ≤ n) := by
  obtain ⟨P,ppos,ptr,pidem,target⟩ := exact_readings_null_exists
  obtain ⟨Q,qpos,qtr,qidem,orthogonal⟩ := orthogonal_pure_state P ppos ptr pidem
  let A := (1-η) • P + η • Q
  obtain ⟨pos,tr,cap⟩ := orthogonal_mixture_alternative P Q ppos qpos ptr qtr
    pidem qidem orthogonal η etaPositive.le etaSmall
  refine ⟨P,Q,ppos,qpos,ptr,qtr,pidem,qidem,orthogonal,target,pos,tr,cap,?_⟩
  intro n accept positive
  have retain : 0 < 1-η := by linarith
  have etaUnit : η ∈ Set.Icc (0:ℝ) 1 := ⟨etaPositive.le,by linarith⟩
  have test := collective_acceptance_lower P Q ppos qpos η etaUnit n accept positive
  refine ⟨test,?_⟩
  intro ξ errorPositive errorSmall trueAccept falseAccept
  have errors := (mul_le_mul_of_nonneg_left trueAccept (pow_nonneg retain.le n)).trans
    (test.trans falseAccept)
  refine ⟨errors, ?_, fun h => copy_count_from_all_null η ξ etaPositive etaSmall errorPositive h n errors⟩
  have acceptBound : 0 < 1-ξ := by linarith
  have logError := Real.log_le_log (mul_pos (pow_pos retain _) acceptBound) errors
  rw [Real.log_mul (pow_ne_zero _ retain.ne') acceptBound.ne', Real.log_pow] at logError
  have den : 0 < -Real.log (1-η) := neg_pos.mpr (Real.log_neg retain (by linarith))
  apply (div_le_iff₀ den).2
  rw [Real.log_div acceptBound.ne' errorPositive.ne']
  linarith

/-- A physical test on (2n) copies accepts the exact null and controls both
the finite mixed-state acceptance and its exponential bound. -/
theorem six_readings_copy_upper (n : ℕ) :
    let E := allPairsAccept (I:=Address) n
    E.PosSemidef ∧ (1-E).PosSemidef ∧
    (∀ ρ : StateMatrix, ∀ pos : ρ.PosSemidef, ρ.trace = 1 →
      (E*copyState (2*n) ρ).trace.re = (1-(rejectEffect*(ρ ⊗ₖ ρ)).trace.re)^n ∧
      ((∀ k, addressMass ρ k = reference k) → (E*copyState (2*n) ρ).trace.re = 1) ∧
      ∀ η : ℝ, (∀ i, pos.isHermitian.eigenvalues i ≤ 1-η) →
        (E*copyState (2*n) ρ).trace.re ≤ (1-η/2)^n ∧
        (E*copyState (2*n) ρ).trace.re ≤ Real.exp (-(n:ℝ)*η/2) ∧
        ∀ ξ : ℝ, 0 < η → 0 < ξ → 2*Real.log (1/ξ)/η ≤ n →
          (E*copyState (2*n) ρ).trace.re ≤ ξ) := by
  refine ⟨allPairsAccept_positive n, allPairsReject_positive n, ?_⟩
  intro ρ pos tr
  have prob := allPairsAccept_probability ρ pos.isHermitian tr n
  refine ⟨prob, ?_, ?_⟩
  · intro canonical
    rw [prob, exact_readings_zero_rejection ρ pos tr canonical, sub_zero, one_pow]
  · intro η cap
    have expBound := pair_test_acceptance ρ pos tr η cap n
    rw [prob]
    refine ⟨?_, expBound, ?_⟩
    · have purityNonnegative : 0 ≤ (ρ*ρ).trace.re := by
        have h := Matrix.posSemidef_conjTranspose_mul_self ρ
        rw [pos.isHermitian.eq] at h
        exact (Complex.nonneg_iff.mp h.trace_nonneg).1
      have purityCap := purity_le_eigenvalue_cap ρ pos tr (1-η) cap
      rw [reject_probability ρ tr]
      exact pow_le_pow_left₀ (by linarith) (by linarith) n
    · intro ξ etaPositive errorPositive enough
      have large : 2 * Real.log (1 / ξ) ≤ (n : ℝ) * η := (div_le_iff₀ etaPositive).1 enough
      calc
        _ ≤ Real.exp (-(n:ℝ)*η/2) := expBound
        _ ≤ Real.exp (Real.log ξ) := by
          rw [Real.exp_le_exp, one_div, Real.log_inv] at *
          linarith
        _ = ξ := Real.exp_log errorPositive

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassCopyTesting
