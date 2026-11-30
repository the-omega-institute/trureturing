/- GID: D5/S3/Quantum/QuantumChannels/FiniteRecordVisibility
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FiniteRecordVisibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unitary Heisenberg eigenmodes bound complete instrument visibility with a reference. -/

import D5.S3.Quantum.QuantumChannels.KrausWordStrictPositivity
import D5.S3.Quantum.QuantumChannels.ConcealmentKernelNecessityRefutation
import D5.S3.Quantum.Recovery.QubitActualResidualGeometry
import D5.S3.Quantum.ProcessReconstruction.PureDistance
import D5.S3.Quantum.Divergence.FaithfulConditionalGap
import D5.S3.Quantum.Information.PartialTrace.Isometries

/-! The finite-record bound in the theory packet for trureturing #36653,
extending the exact invisibility setting of Wang, arXiv:2611.23809v3, Theorem VI.9. -/

noncomputable section

open Matrix
open scoped BigOperators Kronecker MatrixOrder ComplexOrder InnerProductSpace
open scoped Matrix.Norms.L2Operator
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open D5.S3.Quantum.QuantumChannels.ConcealmentKernelNecessityRefutation (dual_kraus)
open D5.S3.Quantum.Recovery.QubitResidualRounding (partialTraceRight_contract tensorRight)
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Divergence.FaithfulConditionalGap (positive_trace_contraction)
open D5.S3.Quantum.Measurement.AnticoherenceSpinCovariance (partialTrace_isometries)

namespace D5.S3.Quantum.QuantumChannels.FiniteRecordVisibility

local notation "traceNorm" => D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm

variable {a b r k o : Type*}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
variable [Fintype o] [DecidableEq o]

private def lift (r : Type*) [DecidableEq r] (A : Matrix a b ℂ) :
    Matrix (r × a) (r × b) ℂ := (1 : Matrix r r ℂ) ⊗ₖ A

private theorem norm_lift_le (A : Matrix a a ℂ) :
    ‖lift r A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le ((tensorRight (A := r) (B := a)).toNonUnitalStarAlgHom) A

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r] in
private theorem lift_adjoint (A : Matrix a b ℂ) :
    (lift r A)ᴴ = lift r Aᴴ := by
  simp [lift, Matrix.conjTranspose_kronecker]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem lift_mul {c : Type*} [Fintype c] (A : Matrix a c ℂ) (B : Matrix c b ℂ) :
    lift r A * lift r B = lift r (A * B) := by
  simp [lift, ← Matrix.mul_kronecker_mul]

omit [Fintype a] [Fintype r] in
private theorem lift_one : lift r (1 : Matrix a a ℂ) = 1 :=
  Matrix.one_kronecker_one

omit [DecidableEq b] in
private theorem isometry_norm_le (W : Matrix b a ℂ) (hW : Wᴴ * W = 1) :
    ‖W‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self W
  rw [hW, ← Matrix.diagonal_one', Matrix.l2_opNorm_diagonal] at h
  have h1 : ‖(1 : a → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simp)
  nlinarith [norm_nonneg W]

private def stack (K : k → Matrix a b ℂ) : Matrix (k × a) b ℂ :=
  Matrix.of fun i j => K i.1 i.2 j

omit [DecidableEq a] [Fintype b] [DecidableEq b] [DecidableEq k] in
private theorem stack_pair (K L : k → Matrix a b ℂ) :
    (stack K)ᴴ * stack L = ∑ i, (K i)ᴴ * L i := by
  ext i j
  simp [stack, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

omit [Fintype a] [DecidableEq a] [DecidableEq b] [Fintype k] [DecidableEq k] in
private theorem stack_block (K : k → Matrix a b ℂ) (X : Matrix b b ℂ) (i : k) :
    (stack K * X * (stack K)ᴴ).submatrix (Prod.mk i) (Prod.mk i) =
      K i * X * (K i)ᴴ := by
  ext p q
  simp [stack, Matrix.mul_apply]

private def recordRead (label : k → o) :
    Matrix (k × (r × a)) (k × (r × a)) ℂ →ₗ[ℂ] Matrix (o × r) (o × r) ℂ where
  toFun X := ∑ i, Matrix.single (label i) (label i) (1 : ℂ) ⊗ₖ
    partialTraceRight (X.submatrix (Prod.mk i) (Prod.mk i))
  map_add' X Y := by
    simp [Matrix.submatrix_add, partialTraceRight_add, Matrix.kronecker_add, Finset.sum_add_distrib]
  map_smul' z X := by
    simp only [← Matrix.kronecker_smul, Finset.smul_sum]
    congr 1
    ext i u v
    simp [partialTraceRight, Finset.mul_sum]

omit [DecidableEq a] [Fintype r] [DecidableEq r] [DecidableEq k] [Fintype o] in
private theorem recordRead_pos [Finite r] [Finite o] (label : k → o)
    (X : Matrix (k × (r × a)) (k × (r × a)) ℂ) (hX : 0 ≤ X) :
    0 ≤ (recordRead label X : Matrix (o × r) (o × r) ℂ) := by
  apply Matrix.PosSemidef.nonneg
  apply Matrix.posSemidef_sum
  intro i _
  apply Matrix.PosSemidef.kronecker _ (partialTraceRight_posSemidef (hX.posSemidef.submatrix _))
  rw [← Matrix.diagonal_single]
  apply Matrix.PosSemidef.diagonal
  intro j
  by_cases hj : j = label i <;> simp [hj]

omit [DecidableEq a] [DecidableEq r] [DecidableEq k] in
private theorem recordRead_trace (label : k → o)
    (X : Matrix (k × (r × a)) (k × (r × a)) ℂ) :
    (recordRead label X : Matrix (o × r) (o × r) ℂ).trace = X.trace := by
  change (∑ i, Matrix.single (label i) (label i) (1 : ℂ) ⊗ₖ
    partialTraceRight (X.submatrix (Prod.mk i) (Prod.mk i))).trace = _
  simp only [Matrix.trace_sum, Matrix.trace_kronecker, Matrix.trace_single_eq_same,
    one_mul, trace_partialTraceRight]
  simp [Matrix.trace, Fintype.sum_prod_type]

private def vec₂ (A : Matrix b a ℂ) : EuclideanSpace ℂ (a × b) :=
  WithLp.toLp 2 A.vec

omit [DecidableEq a] [DecidableEq b] in
private theorem vec₂_inner (A B : Matrix b a ℂ) :
    ⟪vec₂ A, vec₂ B⟫_ℂ = (Aᴴ * B).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact Matrix.star_vec_dotProduct_vec A B

omit [DecidableEq a] [DecidableEq b] in
private theorem vec₂_norm_one (A : Matrix b a ℂ) (hA : (Aᴴ * A).trace = 1) :
    ‖vec₂ A‖ = 1 :=
  UnitaryReconstruction.euclidean_norm_one_of_dot _ ((Matrix.star_vec_dotProduct_vec A A).trans hA)

omit [DecidableEq a] [DecidableEq b] in
private theorem vec₂_transpose_inner (A B : Matrix b a ℂ) :
    ⟪vec₂ Aᵀ, vec₂ Bᵀ⟫_ℂ = (Aᴴ * B).trace := by
  rw [vec₂_inner]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

omit [DecidableEq a] [DecidableEq b] in
private theorem vec₂_transpose_norm_one (A : Matrix b a ℂ) (hA : (Aᴴ * A).trace = 1) :
    ‖vec₂ Aᵀ‖ = 1 := by
  apply vec₂_norm_one
  rwa [← vec₂_inner, vec₂_transpose_inner]

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem vec₂_outer_marginal (A : Matrix b a ℂ) :
    partialTraceRight (vecMulVec Aᵀ.vec (star Aᵀ.vec)) = A * Aᴴ := by
  ext i j
  rfl

private theorem trace_pair_bound (S D : Matrix a a ℂ) (hS : (Sᴴ * S).trace = 1) :
    ‖(Sᴴ * D * S).trace‖ ≤ ‖D‖ := by
  have hv := vec₂_norm_one S hS
  have hnorm := Matrix.l2_opNorm_mulVec (lift a D) (vec₂ S)
  have he : (EuclideanSpace.equiv (a × a) ℂ).symm (lift a D *ᵥ vec₂ S) = vec₂ (D * S) := by
    change WithLp.toLp 2 (lift a D *ᵥ S.vec) = WithLp.toLp 2 (D * S).vec
    rw [Matrix.vec_mul_eq_mulVec D S]
    rfl
  rw [he, hv, mul_one] at hnorm
  calc
    ‖(Sᴴ * D * S).trace‖ = ‖⟪vec₂ S, vec₂ (D * S)⟫_ℂ‖ := by
      rw [vec₂_inner, Matrix.mul_assoc]
    _ ≤ ‖vec₂ S‖ * ‖vec₂ (D * S)‖ := norm_inner_le_norm _ _
    _ ≤ ‖D‖ := by rw [hv, one_mul]; exact hnorm.trans (norm_lift_le D)

omit [DecidableEq b] in
private theorem purified_isometry_bound (A B : Matrix b a ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (ρ : Matrix a a ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (c : ℂ) (e : ℝ) (herr : ‖Aᴴ * B - c • (1 : Matrix a a ℂ)‖ ≤ e) :
    traceNorm (A * ρ * Aᴴ - B * ρ * Bᴴ) ≤
      2 * Real.sqrt (1 - max 0 (‖c‖ - e) ^ 2) := by
  classical
  let S := CFC.sqrt ρ
  have hs : Sᴴ = S := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
  have hss : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hsTr : (Sᴴ * S).trace = 1 := by rw [hs, hss, htr]
  have hnorm (C : Matrix b a ℂ) (hC : Cᴴ * C = 1) : ‖vec₂ (C * S)ᵀ‖ = 1 := by
    apply vec₂_transpose_norm_one
    rwa [Matrix.conjTranspose_mul, Matrix.mul_assoc Sᴴ, ← Matrix.mul_assoc Cᴴ C S,
      hC, Matrix.one_mul]
  have hcross : ⟪vec₂ (A * S)ᵀ, vec₂ (B * S)ᵀ⟫_ℂ =
      (Sᴴ * (Aᴴ * B) * S).trace := by
    rw [vec₂_transpose_inner, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsub : Sᴴ * (Aᴴ * B - c • 1) * S =
      Sᴴ * (Aᴴ * B) * S - c • (Sᴴ * S) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hclose : ‖⟪vec₂ (A * S)ᵀ, vec₂ (B * S)ᵀ⟫_ℂ - c‖ ≤ e := by
    have hh := (trace_pair_bound S (Aᴴ * B - c • 1) hsTr).trans herr
    rwa [hsub, Matrix.trace_sub, Matrix.trace_smul, hsTr, smul_eq_mul, mul_one, ← hcross] at hh
  have hlow : max 0 (‖c‖ - e) ≤ ‖⟪vec₂ (A * S)ᵀ, vec₂ (B * S)ᵀ⟫_ℂ‖ := by
    apply max_le (norm_nonneg _)
    have h := norm_sub_le ⟪vec₂ (A * S)ᵀ, vec₂ (B * S)ᵀ⟫_ℂ
      (⟪vec₂ (A * S)ᵀ, vec₂ (B * S)ᵀ⟫_ℂ - c)
    rw [sub_sub_cancel] at h
    linarith
  let outer (C : Matrix b a ℂ) := vecMulVec Cᵀ.vec (star Cᵀ.vec)
  have houter (C : Matrix b a ℂ) : partialTraceRight (outer (C * S)) = C * ρ * Cᴴ := by
    rw [vec₂_outer_marginal, Matrix.conjTranspose_mul, hs,
      ← Matrix.mul_assoc, Matrix.mul_assoc C S S, hss]
  have hdiff : partialTraceRight (outer (A * S) - outer (B * S)) =
      A * ρ * Aᴴ - B * ρ * Bᴴ := by
    have hp (X Y : Matrix (b × a) (b × a) ℂ) :
        partialTraceRight (X - Y) = partialTraceRight X - partialTraceRight Y := by
      ext i j
      simp [partialTraceRight, Finset.sum_sub_distrib]
    rw [hp, houter, houter]
  rw [← hdiff]
  have hherm : (outer (A * S) - outer (B * S)).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.sub
      (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  refine (partialTraceRight_contract _ hherm).trans ?_
  have hp := UnitaryReconstruction.traceNorm_pure_sub_le
    (vec₂ (A * S)ᵀ) (vec₂ (B * S)ᵀ) (hnorm A hA) (hnorm B hB)
  have hsame : ‖⟪vec₂ (B * S)ᵀ, vec₂ (A * S)ᵀ⟫_ℂ‖ =
      ‖⟪vec₂ (A * S)ᵀ, vec₂ (B * S)ᵀ⟫_ℂ‖ := norm_inner_symm _ _
  rw [hsame] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  have hsq := (sq_le_sq₀ (le_max_left _ _) (norm_nonneg _)).mpr hlow
  linarith

omit [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype k] [DecidableEq k] in
private theorem stack_mul (K : k → Matrix b a ℂ) (U : Matrix a a ℂ) :
    stack K * U = stack (fun i => K i * U) := by
  ext i j
  rfl

omit [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq k] in
private theorem lift_sum (K : k → Matrix a a ℂ) :
    lift r (∑ i, K i) = ∑ i, lift r (K i) := by
  classical
  change (1 : Matrix r r ℂ) ⊗ₖ (∑ i, K i) = ∑ i, (1 : Matrix r r ℂ) ⊗ₖ K i
  induction (Finset.univ : Finset k) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Matrix.kronecker_add, ih]

omit [DecidableEq a] [DecidableEq r] [DecidableEq k] [Fintype o] in
private theorem recordRead_stack (label : k → o) (K : k → Matrix (r × a) (r × a) ℂ)
    (X : Matrix (r × a) (r × a) ℂ) :
    recordRead label (stack K * X * (stack K)ᴴ) =
      ∑ i, Matrix.single (label i) (label i) (1 : ℂ) ⊗ₖ
        partialTraceRight (K i * X * (K i)ᴴ) := by
  change (∑ i, Matrix.single (label i) (label i) (1 : ℂ) ⊗ₖ
    partialTraceRight ((stack K * X * (stack K)ᴴ).submatrix (Prod.mk i) (Prod.mk i))) = _
  simp only [stack_block]

omit [DecidableEq k] in
private theorem record_stack_bound
    (label : k → o) (K : k → Matrix a a ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (U : unitaryGroup a ℂ)
    (ρ : DensityState (r × a)) (c : ℂ) (e : ℝ)
    (herr : ‖(∑ i, (K i)ᴴ * U.val * K i) - c • U.val‖ ≤ e) :
    let X := CStarMatrix.ofMatrix.symm ρ.1
    let W := stack (fun i => lift r (K i))
    let V := lift r U.val
    traceNorm
      (recordRead label (W * (V * X * Vᴴ) * Wᴴ) -
        recordRead label (W * X * Wᴴ) : Matrix (o × r) (o × r) ℂ) / 2 ≤
      Real.sqrt (1 - max 0 (‖c‖ - e) ^ 2) := by
  classical
  dsimp only
  let X := CStarMatrix.ofMatrix.symm ρ.1
  let W := stack (fun i => lift r (K i))
  let V := lift r U.val
  let A := W * V
  let B := stack (fun i => V * lift r (K i))
  have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have hV : Vᴴ * V = 1 := by
    change (lift r U.val)ᴴ * lift r U.val = 1
    rw [lift_adjoint, lift_mul, hU, lift_one]
  have hW : Wᴴ * W = 1 := by
    dsimp only [W]
    simp only [stack_pair, lift_adjoint, lift_mul, ← lift_sum, hK, lift_one]
  have ha : Aᴴ * A = 1 := by
    dsimp only [A]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc _ Wᴴ, ← Matrix.mul_assoc Wᴴ W,
      hW, Matrix.one_mul, hV]
  have hb : Bᴴ * B = 1 := by
    have h (i : k) : (V * lift r (K i))ᴴ * (V * lift r (K i)) =
        (lift r (K i))ᴴ * lift r (K i) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc _ Vᴴ, ← Matrix.mul_assoc Vᴴ V,
        hV, Matrix.one_mul]
    simpa only [B, W, stack_pair, h] using hW
  have hcross : Aᴴ * B = Vᴴ * lift r (∑ i, (K i)ᴴ * U.val * K i) := by
    dsimp only [A, W, B]
    rw [stack_mul, stack_pair, lift_sum, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.conjTranspose_mul, V, lift_adjoint, lift_mul, Matrix.mul_assoc]
  have hc : ‖Aᴴ * B - c • (1 : Matrix (r × a) (r × a) ℂ)‖ ≤ e := by
    have hrewrite : Aᴴ * B - c • 1 =
        Vᴴ * lift r ((∑ i, (K i)ᴴ * U.val * K i) - c • U.val) := by
      rw [hcross, show lift r ((∑ i, (K i)ᴴ * U.val * K i) - c • U.val) =
          lift r (∑ i, (K i)ᴴ * U.val * K i) - c • V by
        exact (map_sub (tensorRight (A := r) (B := a)) _ _).trans
          (congrArg (lift r (∑ i, (K i)ᴴ * U.val * K i) - ·)
            (map_smul (tensorRight (A := r) (B := a)) _ _))]
      rw [Matrix.mul_sub, Matrix.mul_smul, hV]
    have hn : ‖Vᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      exact isometry_norm_le V hV
    rw [hrewrite]
    refine (l2_opNorm_mul _ _).trans
      ((mul_le_mul hn (norm_lift_le _) (norm_nonneg _) zero_le_one).trans ?_)
    simpa only [one_mul] using herr
  have hρ : X.PosSemidef := (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.2.1).posSemidef
  have hAX : A * X * Aᴴ = W * (V * X * Vᴴ) * Wᴴ := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hBX : (recordRead label (B * X * Bᴴ) : Matrix (o × r) (o × r) ℂ) =
      recordRead label (W * X * Wᴴ) := by
    dsimp only [B, W]
    rw [recordRead_stack, recordRead_stack]
    apply Finset.sum_congr rfl
    intro i _
    have he : (V * lift r (K i)) * X * (V * lift r (K i))ᴴ =
        V * (lift r (K i) * X * (lift r (K i))ᴴ) * Vᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [he]
    have h := partialTrace_isometries (1 : Matrix r r ℂ) U.val hU
      (lift r (K i) * X * (lift r (K i))ᴴ)
    simpa only [lift, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, V,
      Matrix.kronecker] using congrArg (fun M => single (label i) (label i) (1 : ℂ) ⊗ₖ M) h
  have hherm : (A * X * Aᴴ - B * X * Bᴴ).IsHermitian :=
    (hρ.mul_mul_conjTranspose_same A).isHermitian.sub
      (hρ.mul_mul_conjTranspose_same B).isHermitian
  have h := (positive_trace_contraction (recordRead label) (recordRead_pos label)
    (recordRead_trace label) _ hherm).trans (purified_isometry_bound A B ha hb X hρ ρ.2.2 c e hc)
  rw [map_sub, hAX, hBX] at h
  linarith

section Instrument

open KrausWordStrictPositivity (word)

variable {d g : ℕ}

local notation "T[" K "]" => MatrixMap.dual (MatrixMap.of_kraus K K)

private theorem heisenberg_apply (K : Fin g → Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    T[K] X = ∑ i, (K i)ᴴ * X * K i :=
  dual_kraus K X

private theorem iterate_heisenberg (K : Fin g → Matrix (Fin d) (Fin d) ℂ)
    (n : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (T[K])^[n] X = ∑ w : Fin n → Fin g, (word K n w)ᴴ * X * word K n w := by
  induction n generalizing X with
  | zero => simp [word]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, heisenberg_apply,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin g)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, word,
      Fin.cons_zero, Fin.tail_cons, Matrix.conjTranspose_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    rw [Finset.sum_comm]

/-- The entire classical word, jointly with the retained reference. Fine Kraus words with the
same record label contribute to the same diagonal block. In a fine Kraus word, coordinate zero
is the latest outcome. -/
def wordRecord (K : Fin g → Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (label : (Fin n → Fin g) → o) (X : Matrix (r × Fin d) (r × Fin d) ℂ) :
    Matrix (o × r) (o × r) ℂ :=
  ∑ w : Fin n → Fin g,
    Matrix.single (label w) (label w) (1 : ℂ) ⊗ₖ
      partialTraceRight (lift r (word K n w) * X * (lift r (word K n w))ᴴ)

private theorem norm_heisenberg_le (K : Fin g → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (X : Matrix (Fin d) (Fin d) ℂ) :
    ‖T[K] X‖ ≤ ‖X‖ := by
  let W := stack K
  have hW : Wᴴ * W = 1 := (stack_pair K K).trans hK
  have hn := isometry_norm_le W hW
  have hstack : lift (Fin g) X * W = stack (fun i => X * K i) := by
    ext ⟨i, x⟩ y
    simp [W, lift, stack, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  have he : T[K] X = Wᴴ * (lift (Fin g) X * W) := by
    change T[K] X = (stack K)ᴴ * (lift (Fin g) X * W)
    rw [hstack, stack_pair, heisenberg_apply]
    simp only [Matrix.mul_assoc]
  rw [he]
  calc
    _ ≤ ‖Wᴴ‖ * (‖lift (Fin g) X‖ * ‖W‖) := by
      exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
        (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ‖X‖ := by
      rw [l2_opNorm_conjTranspose]
      simpa only [one_mul, mul_one] using
        mul_le_mul hn (mul_le_mul (norm_lift_le X) hn (norm_nonneg _) (norm_nonneg _))
          (by positivity) zero_le_one

private theorem iterate_residual (K : Fin g → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (U : Matrix (Fin d) (Fin d) ℂ) (lam : ℂ) (ε : ℝ)
    (hε : ‖T[K] U - lam • U‖ ≤ ε) (n : ℕ) :
    ‖(T[K])^[n] U - lam ^ n • U‖ ≤ ε * ∑ j ∈ Finset.range n, ‖lam‖ ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (T[K])^[n + 1] U - lam ^ (n + 1) • U =
        T[K] ((T[K])^[n] U - lam ^ n • U) +
          lam ^ n • (T[K] U - lam • U) := by
      rw [Function.iterate_succ_apply', map_sub, map_smul, smul_sub, smul_smul, pow_succ]
      abel
    rw [hstep, Finset.sum_range_succ, mul_add]
    apply (norm_add_le _ _).trans
    apply add_le_add ((norm_heisenberg_le K hK _).trans ih)
    rw [norm_smul, norm_pow, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hε (by positivity)

/-- A one-step eigenoperator residual propagates to a geometric bound on the trace distance
of the complete length-`n` record coupled to any finite untouched reference. -/
theorem word_record_residual_visibility
    (K : Fin g → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (U : unitaryGroup (Fin d) ℂ)
    (lam : ℂ) (ε : ℝ) (hε : ‖T[K] U.val - lam • U.val‖ ≤ ε)
    (n : ℕ) (label : (Fin n → Fin g) → o) (ρ : DensityState (r × Fin d)) :
    let X := CStarMatrix.ofMatrix.symm ρ.1
    let V := (1 : Matrix r r ℂ) ⊗ₖ U.val
    traceNorm (wordRecord K n label (V * X * Vᴴ) - wordRecord K n label X) / 2 ≤
      Real.sqrt (1 - max 0 (‖lam‖ ^ n - ε * ∑ j ∈ Finset.range n, ‖lam‖ ^ j) ^ 2) := by
  have hn : ∑ w : Fin n → Fin g, (word K n w)ᴴ * word K n w = 1 := by
    have h1 : T[K] 1 = 1 := by simpa [heisenberg_apply] using hK
    have hi : (T[K])^[n] 1 = 1 := Function.iterate_fixed h1 n
    simpa only [iterate_heisenberg, Matrix.mul_one] using hi
  have hres := iterate_residual K hK U.val lam ε hε n
  rw [iterate_heisenberg] at hres
  have h := record_stack_bound (r := r) label
    (word K n) hn U ρ (lam ^ n) (ε * ∑ j ∈ Finset.range n, ‖lam‖ ^ j) hres
  dsimp only at h ⊢
  rw [recordRead_stack, recordRead_stack, norm_pow] at h
  exact h

-- The identity instrument satisfies the normalization and exact residual hypotheses.
example : ∃ (K : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ) (U : unitaryGroup (Fin 1) ℂ)
    (_ : DensityState (Unit × Fin 1)), (∑ i, (K i)ᴴ * K i) = 1 ∧ T[K] U.val = U.val := by
  refine ⟨fun _ => 1, 1, ⟨1, zero_le_one, ?_⟩, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, Matrix.one_apply]
  · simp
  · simp [heisenberg_apply]

/- The exact-mode formula is the zero-residual case. -/
example
    (K : Fin g → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (U : unitaryGroup (Fin d) ℂ)
    (lam : ℂ) (hlam : T[K] U.val = lam • U.val)
    (n : ℕ) (label : (Fin n → Fin g) → o) (ρ : DensityState (r × Fin d)) :
    let X := CStarMatrix.ofMatrix.symm ρ.1
    let V := (1 : Matrix r r ℂ) ⊗ₖ U.val
    traceNorm (wordRecord K n label (V * X * Vᴴ) - wordRecord K n label X) / 2 ≤
      Real.sqrt (1 - ‖lam‖ ^ (2 * n)) := by
  have h := word_record_residual_visibility K hK U lam 0 (by simp [hlam]) n label ρ
  simpa [max_eq_right (pow_nonneg (norm_nonneg lam) n),
    ← pow_mul, Nat.mul_comm n 2] using h

#print axioms word_record_residual_visibility

end Instrument

end D5.S3.Quantum.QuantumChannels.FiniteRecordVisibility
