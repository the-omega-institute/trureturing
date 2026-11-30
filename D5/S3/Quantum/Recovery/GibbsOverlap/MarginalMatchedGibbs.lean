/- GID: D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact marginal-matched Gibbs minimum and ordinary Petz for two flags. -/

import D5.S3.Quantum.Divergence.SpectralCeilingRelativeEntropy
import D5.S3.Quantum.Divergence.LegacyRelativeEntropyBoundary
import D5.S3.Quantum.Recovery.BKMFlagRefinementPetz
import D5.S3.Quantum.CommutingMidpoint.Fidelity
import D5.S3.Quantum.Decoherence.ExactQubitBathErasure
import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.HermitianMat.Order
import D5.S3.Quantum.Schatten.Partition

/-! The classical flags are on the traced-out system. All retained matrices
may fail to commute. The matching equation is the sole nonlinear existence
premise of the finite-dimensional Gibbs certificate below. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix NormedSpace
open scoped BigOperators CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator

namespace D5.S3.Quantum.Recovery.GibbsOverlap.MarginalMatchedGibbs

open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)
open D5.S3.Quantum.Divergence.SupportAwareRelativeEntropy
open D5.S3.Quantum.Divergence.LegacyRelativeEntropyBoundary
open D5.S3.Quantum.Divergence.SpectralCeilingRelativeEntropy
  (actual_matrix_spectral_ceiling_strong_klein)
open D5.S3.Quantum.Information.PartialTraceMutualInformation
  (partialTraceRight partialTraceLeft trace_partialTraceRight marginalRight density_posSemidef)
open D5.S3.Quantum.Recovery.BKMFlagRefinement
  (joint marginal lift marginal_eq_sum lift_eq_joint joint_posDef cfc_joint
    partialTracePetz partialTracePetz_joint relativeEntropyOfMatrices)
open D5.S3.Quantum.Recovery.BKMRelativeDensity (mpow_smul_of_nonneg)
open D5.S3.Quantum.Matrix.SpectralPower (mpow)
open D5.S3.Quantum.CommutingMidpoint (rootFidelity)

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "mat" => CStarMatrix.ofMatrix.symm

/-- The two physical reference blocks, rare flag first. -/
def referenceBlocks (Q S : Matrix n n ℂ) (t : ℝ) : Fin 2 → Matrix n n ℂ :=
  fun i => if i = 0 then t • S else Q - t • S

/-- The unnormalized Gibbs blocks at a common Hermitian marginal multiplier.
The rare factor is separated to retain its exact first-order coefficient. -/
def gibbsBlocks (Q S H : Matrix n n ℂ) (t : ℝ) : Fin 2 → Matrix n n ℂ :=
  fun i => if i = 0 then t • exp (CFC.log S + H)
    else exp (CFC.log (Q - t • S) + H)

/-- Finite-dimensional data at a solution of the actual matching equation.
No commutativity hypotheses are imposed. -/
structure MatchingData (n : Type*) [Fintype n] [DecidableEq n] where
  P : DensityState n
  Q : DensityState n
  S : Matrix n n ℂ
  H : Matrix n n ℂ
  t : ℝ
  P_pos : (mat P.1).PosDef
  Q_pos : (mat Q.1).PosDef
  S_pos : S.PosDef
  t_pos : 0 < t
  common_pos : (mat Q.1 - t • S).PosDef
  H_hermitian : H.IsHermitian
  matching : t • exp (CFC.log S + H) + exp (CFC.log (mat Q.1 - t • S) + H) = mat P.1

omit [Fintype n] [DecidableEq n] in
private theorem referenceBlocks_posDef (Q S : Matrix n n ℂ) (t : ℝ)
    (hS : S.PosDef) (ht : 0 < t) (hcommon : (Q - t • S).PosDef) :
    ∀ i, (referenceBlocks Q S t i).PosDef := by
  intro i
  fin_cases i
  · simpa [referenceBlocks] using hS.smul ht
  · simpa [referenceBlocks] using hcommon

omit [Fintype n] [DecidableEq n] in
private theorem reference_marginal (Q S : Matrix n n ℂ) (t : ℝ) :
    partialTraceRight (joint (referenceBlocks Q S t)) = Q := by
  change marginal (referenceBlocks Q S t) = Q
  rw [marginal_eq_sum, Fin.sum_univ_two]
  simp [referenceBlocks]

private theorem exp_posDef (A : Matrix n n ℂ) (hA : IsSelfAdjoint A) :
    (exp A).PosDef :=
  (Matrix.nonneg_iff_posSemidef.mp hA.exp_nonneg).posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

private theorem log_add_selfAdjoint (A H : Matrix n n ℂ) (hH : H.IsHermitian) :
    IsSelfAdjoint (CFC.log A + H) :=
  IsSelfAdjoint.log.add hH.isSelfAdjoint

private theorem gibbsBlocks_posDef (d : MatchingData n) :
    ∀ i, (gibbsBlocks (mat d.Q.1) d.S d.H d.t i).PosDef := by
  intro i
  fin_cases i
  · simpa [gibbsBlocks] using
      (exp_posDef _ (log_add_selfAdjoint d.S d.H d.H_hermitian)).smul d.t_pos
  · simpa [gibbsBlocks] using
      exp_posDef _ (log_add_selfAdjoint (mat d.Q.1 - d.t • d.S) d.H d.H_hermitian)

private theorem gibbs_marginal (d : MatchingData n) :
    partialTraceRight (joint (gibbsBlocks (mat d.Q.1) d.S d.H d.t)) = mat d.P.1 := by
  change marginal (gibbsBlocks (mat d.Q.1) d.S d.H d.t) = _
  rw [marginal_eq_sum, Fin.sum_univ_two]
  simpa [gibbsBlocks] using d.matching

private def densityOfMatrix {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℂ) (hA : A.PosSemidef) (htr : A.trace = 1) : DensityState k :=
  ⟨CStarMatrix.ofMatrix A, map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hA.nonneg, htr⟩

/-- The faithful joint reference has actual environment partial trace Q. -/
def referenceState (d : MatchingData n) : DensityState (n × Fin 2) :=
  densityOfMatrix (joint (referenceBlocks (mat d.Q.1) d.S d.t))
    (joint_posDef _ (referenceBlocks_posDef _ _ _ d.S_pos d.t_pos d.common_pos)).posSemidef
    (by rw [← trace_partialTraceRight, reference_marginal]; exact d.Q.2.2)

/-- The faithful joint state formed from the matched Gibbs blocks. -/
def gibbsState (d : MatchingData n) : DensityState (n × Fin 2) :=
  densityOfMatrix (joint (gibbsBlocks (mat d.Q.1) d.S d.H d.t))
    (joint_posDef _ (gibbsBlocks_posDef d)).posSemidef
    (by rw [← trace_partialTraceRight, gibbs_marginal]; exact d.P.2.2)

private theorem reference_posDef (d : MatchingData n) : (mat (referenceState d).1).PosDef :=
  joint_posDef _ (referenceBlocks_posDef _ _ _ d.S_pos d.t_pos d.common_pos)

private theorem gibbs_posDef (d : MatchingData n) : (mat (gibbsState d).1).PosDef :=
  joint_posDef _ (gibbsBlocks_posDef d)

/-- The marginal of each joint density uses the frozen physical partial trace. -/
def retainedState (ρ : DensityState (n × Fin 2)) : DensityState n :=
  fromLegacyDensityState (marginalRight (toLegacyDensityState ρ))

/-- The actual conditional Umegaki loss, on its finite support branch. -/
def entropyLoss (ρ σ : DensityState (n × Fin 2)) : ℝ :=
  finiteTraceLogRelativeEntropy ρ σ -
    finiteTraceLogRelativeEntropy (retainedState ρ) (retainedState σ)

private theorem retained_eq_of_matrix (ρ : DensityState (n × Fin 2)) (P : DensityState n)
    (h : partialTraceRight (mat ρ.1) = mat P.1) :
    retainedState ρ = P := by
  apply Subtype.ext
  exact congrArg CStarMatrix.ofMatrix h

private theorem reference_retained (d : MatchingData n) : retainedState (referenceState d) = d.Q :=
  retained_eq_of_matrix _ _ (reference_marginal _ _ _)

/-- Both trace-one states are faithful and have their prescribed physical marginals. -/
theorem faithful_matched_states (d : MatchingData n) :
    (mat (referenceState d).1).PosDef ∧ (mat (gibbsState d).1).PosDef ∧
      partialTraceRight (mat (referenceState d).1) = mat d.Q.1 ∧
      partialTraceRight (mat (gibbsState d).1) = mat d.P.1 :=
  ⟨reference_posDef d, gibbs_posDef d, reference_marginal _ _ _, gibbs_marginal d⟩

private theorem raw_psd {k : Type*} [Fintype k] [DecidableEq k] (ρ : DensityState k) :
    (mat ρ.1).PosSemidef := density_posSemidef (toLegacyDensityState ρ)

-- Transport CFC along the existing star algebra equivalence between the two matrix carriers.
private theorem finite_entropy_matrix {k : Type*} [Fintype k] [DecidableEq k]
    (ρ σ : DensityState k) :
    finiteTraceLogRelativeEntropy ρ σ = relativeEntropyOfMatrices (mat ρ.1) (mat σ.1) := by
  have transport (τ : DensityState k) :
      CStarMatrix.ofMatrix (CFC.log (mat τ.1)) = CFC.log τ.1 := by
    have hτ := (raw_psd τ).isHermitian.isSelfAdjoint
    exact StarAlgHomClass.map_cfc CStarMatrix.ofMatrixStarAlgEquiv Real.log _
      ((mat τ.1).finite_real_spectrum.continuousOn _) CStarMatrix.ofMatrixL.continuous hτ hτ
  unfold finiteTraceLogRelativeEntropy
  rw [← transport ρ, ← transport σ]
  rfl

/-- For every trial, all joint and retained entropy terms against the two
faithful states really belong to the finite branch of support-aware entropy.
The trial itself may have a kernel. -/
private theorem faithful_entropy_branches (d : MatchingData n) (ρ : DensityState (n × Fin 2)) :
    extendedQuantumRelativeEntropy ρ (referenceState d) =
        (finiteTraceLogRelativeEntropy ρ (referenceState d) : WithTop ℝ) ∧
    extendedQuantumRelativeEntropy ρ (gibbsState d) =
        (finiteTraceLogRelativeEntropy ρ (gibbsState d) : WithTop ℝ) ∧
    extendedQuantumRelativeEntropy (retainedState ρ) d.Q =
        (finiteTraceLogRelativeEntropy (retainedState ρ) d.Q : WithTop ℝ) := by
  obtain ⟨hσ, hΩ, _, _⟩ := faithful_matched_states d
  exact ⟨extendedQuantumRelativeEntropy_eq_coe_of_support
      (support_of_posDef ρ _ hσ),
    extendedQuantumRelativeEntropy_eq_coe_of_support
      (support_of_posDef ρ _ hΩ),
    extendedQuantumRelativeEntropy_eq_coe_of_support
      (support_of_posDef (retainedState ρ) d.Q d.Q_pos)⟩

private theorem log_block_stationarity (d : MatchingData n) (i : Fin 2) :
    CFC.log (gibbsBlocks (mat d.Q.1) d.S d.H d.t i) =
      CFC.log (referenceBlocks (mat d.Q.1) d.S d.t i) + d.H := by
  fin_cases i
  · change CFC.log (d.t • exp (CFC.log d.S + d.H)) =
      CFC.log (d.t • d.S) + d.H
    rw [CFC.log_smul' _ d.t_pos
      (exp_posDef _ (log_add_selfAdjoint d.S d.H d.H_hermitian)).isStrictlyPositive,
      CFC.log_smul' _ d.t_pos d.S_pos.isStrictlyPositive,
      CFC.log_exp _ (log_add_selfAdjoint d.S d.H d.H_hermitian)]
    abel
  · simpa [gibbsBlocks, referenceBlocks] using
      CFC.log_exp (CFC.log (mat d.Q.1 - d.t • d.S) + d.H)
        (log_add_selfAdjoint _ d.H d.H_hermitian)

/-- Logarithmic stationarity on the full joint space, with the same field on
both environment flags. -/
theorem log_stationarity (d : MatchingData n) :
    CFC.log (mat (gibbsState d).1) = CFC.log (mat (referenceState d).1) + lift d.H := by
  let U := gibbsBlocks (mat d.Q.1) d.S d.H d.t
  let T := referenceBlocks (mat d.Q.1) d.S d.t
  change cfc Real.log (joint U) = cfc Real.log (joint T) + lift d.H
  rw [cfc_joint _ U (fun i => (gibbsBlocks_posDef d i).isHermitian),
    cfc_joint _ T (fun i =>
      (referenceBlocks_posDef _ _ _ d.S_pos d.t_pos d.common_pos i).isHermitian),
    lift_eq_joint, ← Matrix.blockDiagonal_add]
  apply congrArg Matrix.blockDiagonal
  funext i
  exact log_block_stationarity d i

omit [DecidableEq n] in
private theorem trace_field (X : Matrix (n × Fin 2) (n × Fin 2) ℂ) (H : Matrix n n ℂ) :
    (X * lift H).trace = (partialTraceRight X * H).trace := by
  change (X * (H ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace = _
  rw [← trace_partialTraceRight (X * _), ExactQubitBathErasure.record_trace_mul_embed]

/-- The loss of every density with the prescribed marginal is the exact
relative entropy to the matched Gibbs state plus the marginal pressure.
The proof applies to states with coherent flags as well as singular states. -/
theorem entropy_loss_identity (d : MatchingData n) (ρ : DensityState (n × Fin 2))
    (hρ : partialTraceRight (mat ρ.1) = mat d.P.1) :
    let pressure :=
      (mat d.P.1 * (d.H - (CFC.log (mat d.P.1) - CFC.log (mat d.Q.1)))).trace.re
    entropyLoss ρ (referenceState d) =
      finiteTraceLogRelativeEntropy ρ (gibbsState d) + pressure ∧
    extendedQuantumRelativeEntropy ρ (referenceState d) =
      extendedQuantumRelativeEntropy ρ (gibbsState d) +
        extendedQuantumRelativeEntropy d.P d.Q + (pressure : WithTop ℝ) := by
  dsimp only
  have hlog := log_stationarity d
  have hcross : relativeEntropyOfMatrices (mat ρ.1) (mat (referenceState d).1) =
      relativeEntropyOfMatrices (mat ρ.1) (mat (gibbsState d).1) +
        (mat d.P.1 * d.H).trace.re := by
    have heq : CFC.log (mat ρ.1) - CFC.log (mat (referenceState d).1) =
        (CFC.log (mat ρ.1) - CFC.log (mat (gibbsState d).1)) + lift d.H := by
      rw [hlog]
      abel
    unfold relativeEntropyOfMatrices
    rw [heq, Matrix.mul_add, Matrix.trace_add, Complex.add_re, trace_field, hρ]
  have hP := retained_eq_of_matrix ρ d.P hρ
  have hfinite : entropyLoss ρ (referenceState d) =
      finiteTraceLogRelativeEntropy ρ (gibbsState d) +
        (mat d.P.1 * (d.H - (CFC.log (mat d.P.1) - CFC.log (mat d.Q.1)))).trace.re := by
    unfold entropyLoss
    rw [hP, reference_retained, finite_entropy_matrix ρ (referenceState d), hcross,
      ← finite_entropy_matrix ρ (gibbsState d), finite_entropy_matrix d.P d.Q]
    simp only [relativeEntropyOfMatrices, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    ring
  refine ⟨hfinite, ?_⟩
  obtain ⟨hσ, hΩ, hQ⟩ := faithful_entropy_branches d ρ
  rw [hP] at hQ
  rw [hσ, hΩ, hQ, ← WithTop.coe_add, ← WithTop.coe_add]
  congr 1
  unfold entropyLoss at hfinite
  rw [hP, reference_retained] at hfinite
  linarith

/-- The pressure at the matched field gives the exact value attained by Ω. -/
theorem minimum_value (d : MatchingData n) :
    entropyLoss (gibbsState d) (referenceState d) =
      (mat d.P.1 * (d.H - (CFC.log (mat d.P.1) - CFC.log (mat d.Q.1)))).trace.re := by
  simpa using (entropy_loss_identity d (gibbsState d) (gibbs_marginal d)).1

private theorem density_le_one {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosSemidef) (htr : A.trace = 1) : A ≤ 1 := by
  let M : HermitianMat k ℂ := ⟨A, hA.isHermitian⟩
  have h := HermitianMat.le_trace_smul_one (HermitianMat.zero_le_iff.mpr hA : 0 ≤ M)
  change A ≤ A.trace.re • (1 : Matrix k k ℂ) at h
  simpa [htr] using h

/-- Strong Klein at the unit spectral ceiling gives a strictly separating
quadratic gap for every other feasible density. -/
theorem exact_marginal_minimum (d : MatchingData n) (ρ : DensityState (n × Fin 2))
    (hρ : partialTraceRight (mat ρ.1) = mat d.P.1) :
    entropyLoss ρ (referenceState d) - entropyLoss (gibbsState d) (referenceState d) =
        finiteTraceLogRelativeEntropy ρ (gibbsState d) ∧
    (((mat ρ.1 - mat (gibbsState d).1)ᴴ * (mat ρ.1 - mat (gibbsState d).1)).trace.re / 2) ≤
        entropyLoss ρ (referenceState d) - entropyLoss (gibbsState d) (referenceState d) ∧
    entropyLoss (gibbsState d) (referenceState d) ≤ entropyLoss ρ (referenceState d) ∧
    (entropyLoss ρ (referenceState d) = entropyLoss (gibbsState d) (referenceState d) ↔
      ρ = gibbsState d) := by
  have hρid := (entropy_loss_identity d ρ hρ).1
  have hΩid := minimum_value d
  have hgap : entropyLoss ρ (referenceState d) - entropyLoss (gibbsState d) (referenceState d) =
      finiteTraceLogRelativeEntropy ρ (gibbsState d) := by linarith
  let A := mat ρ.1
  let B := mat (gibbsState d).1
  have hA : A.PosSemidef := raw_psd ρ
  have hB : B.PosDef := gibbs_posDef d
  have htrA : A.trace = 1 := ρ.2.2
  have htrB : B.trace = 1 := (gibbsState d).2.2
  have hceilingA : A ≤ (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ) :=
    density_le_one hA htrA
  have hceilingB : B ≤ (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ) :=
    density_le_one hB.posSemidef htrB
  have hsupp : ∀ v, B *ᵥ v = 0 → A *ᵥ v = 0 :=
    fun _ hv => support_of_posDef ρ (gibbsState d) hB hv
  have hklein := actual_matrix_spectral_ceiling_strong_klein A B hA hB.posSemidef
    1 (by norm_num) (by simpa using hceilingA) (by simpa using hceilingB) hsupp
  have hstrong : ((A - B)ᴴ * (A - B)).trace.re / 2 ≤
      finiteTraceLogRelativeEntropy ρ (gibbsState d) := by
    rw [finite_entropy_matrix]
    simpa [relativeEntropyOfMatrices, CFC.log, htrA, htrB] using hklein
  rw [← hgap] at hstrong
  have hn := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (A - B)).trace_nonneg
  have hmin : entropyLoss (gibbsState d) (referenceState d) ≤ entropyLoss ρ (referenceState d) := by
    linarith [hn.1, hstrong]
  refine ⟨hgap, hstrong, hmin, ?_⟩
  constructor
  · intro he
    have hz : ((A - B)ᴴ * (A - B)).trace.re = 0 := by linarith [hn.1, hstrong]
    have ht : ((A - B)ᴴ * (A - B)).trace = 0 := Complex.ext hz hn.2.symm
    have hAB : A = B := sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht)
    exact Subtype.ext (congrArg CStarMatrix.ofMatrix hAB)
  · rintro rfl
    rfl

/-- The exact coefficient of the recovered rare block. -/
def rareRecovery (P Q S : Matrix n n ℂ) : Matrix n n ℂ :=
  let K := mpow Q (-(1 / 2 : ℝ))
  CFC.sqrt S * (K * P * K) * CFC.sqrt S

/-- Both blocks of the ordinary Petz return at the actual marginal of Ω. -/
def recoveryBlocks (P Q S : Matrix n n ℂ) (t : ℝ) : Fin 2 → Matrix n n ℂ :=
  fun i => if i = 0 then t • rareRecovery P Q S
    else rareRecovery P Q (Q - t • S)

private theorem petz_blocks (P Q S : Matrix n n ℂ) (t : ℝ)
    (hS : S.PosDef) (ht : 0 < t) (hcommon : (Q - t • S).PosDef) :
    partialTracePetz (joint (referenceBlocks Q S t)) P =
      joint (recoveryBlocks P Q S t) := by
  rw [partialTracePetz_joint _ (referenceBlocks_posDef Q S t hS ht hcommon)]
  have hm : marginal (referenceBlocks Q S t) = Q := reference_marginal Q S t
  apply congrArg Matrix.blockDiagonal
  funext i
  fin_cases i
  · change mpow (t • S) (1 / 2) *
      (mpow (marginal (referenceBlocks Q S t)) (-(1 / 2)) * P *
        mpow (marginal (referenceBlocks Q S t)) (-(1 / 2))) *
      mpow (t • S) (1 / 2) = t • rareRecovery P Q S
    rw [hm, mpow_smul_of_nonneg hS.posSemidef.nonneg ht.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [rareRecovery, mpow, CFC.sqrt_eq_rpow,
      CFC.rpow_eq_cfc_real hS.posSemidef.nonneg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Real.rpow_add ht, show (1 / 2 : ℝ) + (1 / 2) = 1 by norm_num,
      Real.rpow_one]
  · change mpow (Q - t • S) (1 / 2) *
      (mpow (marginal (referenceBlocks Q S t)) (-(1 / 2)) * P *
        mpow (marginal (referenceBlocks Q S t)) (-(1 / 2))) *
      mpow (Q - t • S) (1 / 2) = rareRecovery P Q (Q - t • S)
    rw [hm]
    simp only [rareRecovery, mpow, CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hcommon.posSemidef.nonneg]

/-- Ordinary Petz on the same physical state and the reference appearing in the
exact entropy minimum. -/
theorem ordinary_petz_eq_blocks (d : MatchingData n) :
    partialTracePetz (mat (referenceState d).1) (partialTraceRight (mat (gibbsState d).1)) =
      joint (recoveryBlocks (mat d.P.1) (mat d.Q.1) d.S d.t) := by
  change partialTracePetz (joint (referenceBlocks (mat d.Q.1) d.S d.t))
    (partialTraceRight (joint (gibbsBlocks (mat d.Q.1) d.S d.H d.t))) = _
  rw [gibbs_marginal d]
  exact petz_blocks _ _ _ _ d.S_pos d.t_pos d.common_pos

private theorem trace_rare_recovery (P Q S : Matrix n n ℂ) (hS : S.PosSemidef) :
    (rareRecovery P Q S).trace =
      (P * (mpow Q (-(1 / 2 : ℝ)) * S * mpow Q (-(1 / 2 : ℝ)))).trace := by
  let K := mpow Q (-(1 / 2 : ℝ))
  change (CFC.sqrt S * (K * P * K) * CFC.sqrt S).trace = (P * (K * S * K)).trace
  rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.trace_mul_comm S]
  calc
    (K * P * K * S).trace = (K * (P * K * S)).trace := by simp only [Matrix.mul_assoc]
    _ = (P * K * S * K).trace := Matrix.trace_mul_comm _ _
    _ = (P * (K * S * K)).trace := by simp only [Matrix.mul_assoc]

private theorem petz_rare_flag_weight (P Q S : Matrix n n ℂ) (t : ℝ)
    (hS : S.PosDef) (ht : 0 < t) (hcommon : (Q - t • S).PosDef) :
    (partialTraceLeft (partialTracePetz (joint (referenceBlocks Q S t)) P) 0 0).re =
      t * (P * (mpow Q (-(1 / 2 : ℝ)) * S * mpow Q (-(1 / 2 : ℝ)))).trace.re := by
  rw [petz_blocks P Q S t hS ht hcommon]
  change (∑ i : n, joint (recoveryBlocks P Q S t) (i, 0) (i, 0)).re = _
  simp only [joint, Matrix.blockDiagonal_apply_eq, recoveryBlocks]
  change (t • rareRecovery P Q S).trace.re = _
  rw [Matrix.trace_smul, Complex.smul_re, trace_rare_recovery _ _ _ hS.posSemidef]
  rfl

private theorem gibbs_rare_flag_weight (d : MatchingData n) :
    (partialTraceLeft (mat (gibbsState d).1) 0 0).re =
      d.t * (exp (CFC.log d.S + d.H)).trace.re := by
  change (∑ i : n, joint (gibbsBlocks (mat d.Q.1) d.S d.H d.t) (i, 0) (i, 0)).re = _
  simp only [joint, Matrix.blockDiagonal_apply_eq, gibbsBlocks]
  change (d.t • exp (CFC.log d.S + d.H)).trace.re = _
  rw [Matrix.trace_smul, Complex.smul_re]
  rfl

private theorem inverse_half_conjugation (Q : Matrix n n ℂ) (hQ : Q.PosDef) :
    mpow Q (-(1 / 2 : ℝ)) * Q * mpow Q (-(1 / 2 : ℝ)) = 1 := by
  have hK : mpow Q (-(1 / 2 : ℝ)) = Q ^ (-(1 / 2 : ℝ)) :=
    (CFC.rpow_eq_cfc_real hQ.posSemidef.nonneg).symm
  rw [hK]
  calc
    _ = Q ^ (-(1 / 2 : ℝ)) * Q ^ (1 : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by
      rw [CFC.rpow_one Q hQ.posSemidef.nonneg]
    _ = Q ^ (1 / 2 : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by
      rw [← CFC.rpow_add hQ.isUnit]
      norm_num
    _ = 1 := CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hQ.isStrictlyPositive

private theorem rare_recovery_posDef (P Q S : Matrix n n ℂ)
    (hP : P.PosDef) (hQ : Q.PosDef) (hS : S.PosDef) : (rareRecovery P Q S).PosDef := by
  let K := mpow Q (-(1 / 2 : ℝ))
  have hK : K.PosDef := by
    change (mpow Q (-(1 / 2 : ℝ))).PosDef
    rw [mpow, ← CFC.rpow_eq_cfc_real hQ.posSemidef.nonneg]
    exact (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).posDef_iff_isUnit.mpr
      (hQ.isUnit.cfcRpow _ hQ.posSemidef.nonneg)
  have hmiddle : (K * P * K).PosDef := by
    simpa only [hK.isHermitian.star_eq] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hK.isUnit).mpr hP
  have hrootStrict := IsStrictlyPositive.sqrt S hS.isStrictlyPositive
  have hroot := (Matrix.nonneg_iff_posSemidef.mp hrootStrict.1).posDef_iff_isUnit.mpr hrootStrict.2
  change (CFC.sqrt S * (K * P * K) * CFC.sqrt S).PosDef
  simpa only [hroot.isHermitian.star_eq] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hroot.isUnit).mpr hmiddle

private theorem recovery_blocks_posDef (d : MatchingData n) :
    ∀ i, (recoveryBlocks (mat d.P.1) (mat d.Q.1) d.S d.t i).PosDef := by
  intro i
  fin_cases i
  · simpa [recoveryBlocks] using
      (rare_recovery_posDef _ _ _ d.P_pos d.Q_pos d.S_pos).smul d.t_pos
  · simpa [recoveryBlocks] using
      rare_recovery_posDef _ _ _ d.P_pos d.Q_pos d.common_pos

/-- The same ordinary Petz return is faithful and trace one. Its marginal need
not be P. -/
theorem ordinary_petz_faithful_density (d : MatchingData n) :
    let R := partialTracePetz (mat (referenceState d).1)
      (partialTraceRight (mat (gibbsState d).1))
    R.PosDef ∧ R.trace = 1 := by
  dsimp only
  rw [ordinary_petz_eq_blocks]
  refine ⟨joint_posDef _ (recovery_blocks_posDef d), ?_⟩
  let P := mat d.P.1
  let Q := mat d.Q.1
  let K := mpow Q (-(1 / 2 : ℝ))
  rw [Matrix.trace_blockDiagonal, Fin.sum_univ_two]
  change (d.t • rareRecovery P Q d.S).trace +
    (rareRecovery P Q (Q - d.t • d.S)).trace = 1
  rw [Matrix.trace_smul, trace_rare_recovery _ _ _ d.S_pos.posSemidef,
    trace_rare_recovery _ _ _ d.common_pos.posSemidef]
  change d.t • (P * (K * d.S * K)).trace +
    (P * (K * (Q - d.t • d.S) * K)).trace = 1
  have hsum : d.t • (P * (K * d.S * K)) +
      P * (K * (Q - d.t • d.S) * K) = P * (K * Q * K) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  rw [← Matrix.trace_smul, ← Matrix.trace_add, hsum, inverse_half_conjugation Q d.Q_pos,
    Matrix.mul_one]
  exact d.P.2.2

/-- Both physical rare-flag probabilities and their difference, at the same
matched field and with the exact order of the noncommuting Petz factors. -/
theorem physical_rare_flag_weights (d : MatchingData n) :
    let r := (mat d.P.1 * (mpow (mat d.Q.1) (-(1 / 2 : ℝ)) * d.S *
      mpow (mat d.Q.1) (-(1 / 2 : ℝ)))).trace.re
    let g := (exp (CFC.log d.S + d.H)).trace.re
    let u := (partialTraceLeft (partialTracePetz (mat (referenceState d).1)
      (partialTraceRight (mat (gibbsState d).1))) 0 0).re
    let w := (partialTraceLeft (mat (gibbsState d).1) 0 0).re
    u = d.t * r ∧ w = d.t * g ∧ u - w = d.t * (r - g) := by
  dsimp only
  let K := mpow (mat d.Q.1) (-(1 / 2 : ℝ))
  have hr := petz_rare_flag_weight (mat d.P.1) (mat d.Q.1) d.S d.t
    d.S_pos d.t_pos d.common_pos
  have hu : (partialTraceLeft (partialTracePetz (mat (referenceState d).1)
      (partialTraceRight (mat (gibbsState d).1))) 0 0).re =
      d.t * (mat d.P.1 * (K * d.S * K)).trace.re := by
    rw [(faithful_matched_states d).2.2.2]
    exact hr
  exact ⟨hu, gibbs_rare_flag_weight d, by rw [hu, gibbs_rare_flag_weight d, mul_sub]⟩

/-- Root fidelity for the physical matched pair splits over its actual two
flag blocks. The common block is retained in the expression. -/
theorem physical_fidelity_blocks (d : MatchingData n) :
    rootFidelity (mat (gibbsState d).1)
      (partialTracePetz (mat (referenceState d).1) (partialTraceRight (mat (gibbsState d).1))) =
        ∑ i : Fin 2, rootFidelity (gibbsBlocks (mat d.Q.1) d.S d.H d.t i)
          (recoveryBlocks (mat d.P.1) (mat d.Q.1) d.S d.t i) := by
  let U := gibbsBlocks (mat d.Q.1) d.S d.H d.t
  let R := recoveryBlocks (mat d.P.1) (mat d.Q.1) d.S d.t
  have hU : ∀ i, (U i).PosSemidef := fun i => (gibbsBlocks_posDef d i).posSemidef
  have hR : ∀ i, (R i).PosSemidef := fun i => (recovery_blocks_posDef d i).posSemidef
  have hUJ : (joint U).PosSemidef := (gibbs_posDef d).posSemidef
  have hRJ : (joint R).PosSemidef := (joint_posDef _ (recovery_blocks_posDef d)).posSemidef
  have sqrt_blocks (T : Fin 2 → Matrix n n ℂ) (hT : ∀ i, (T i).PosSemidef)
      (hJ : (joint T).PosSemidef) :
      CFC.sqrt (joint T) = joint (fun i => CFC.sqrt (T i)) := by
    rw [CFC.sqrt_eq_real_sqrt _ hJ.nonneg,
      cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero),
      cfc_joint _ T (fun i => (hT i).isHermitian)]
    apply congrArg Matrix.blockDiagonal
    funext i
    rw [CFC.sqrt_eq_real_sqrt _ (hT i).nonneg,
      cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero)]
  let G := fun i : Fin 2 => CFC.sqrt (U i) * R i * CFC.sqrt (U i)
  have hG : ∀ i, (G i).PosSemidef := by
    intro i
    simpa only [G, (CFC.sqrt_nonneg (U i)).posSemidef.isHermitian.eq] using
      (hR i).mul_mul_conjTranspose_same (CFC.sqrt (U i))
  have hgram : CFC.sqrt (joint U) * joint R * CFC.sqrt (joint U) = joint G := by
    rw [sqrt_blocks U hU hUJ]
    simp only [joint, ← Matrix.blockDiagonal_mul]
    rfl
  have hGJ : (joint G).PosSemidef := by
    rw [← hgram]
    simpa only [(CFC.sqrt_nonneg (joint U)).posSemidef.isHermitian.eq] using
      hRJ.mul_mul_conjTranspose_same (CFC.sqrt (joint U))
  rw [ordinary_petz_eq_blocks]
  change (CFC.sqrt (CFC.sqrt (joint U) * joint R * CFC.sqrt (joint U))).trace.re =
    ∑ i, rootFidelity (U i) (R i)
  rw [hgram, sqrt_blocks G hG hGJ, Matrix.trace_blockDiagonal, Complex.re_sum]
  rfl

/-- A finite deficit criterion for the exact matched optimizer and ordinary
Petz. In particular this uses the true constrained minimum b, and each term
is the actual fidelity of one aligned physical flag. -/
theorem finite_fidelity_deficit_iff (d : MatchingData n) (c : ℝ) :
    let b := entropyLoss (gibbsState d) (referenceState d)
    let U := gibbsBlocks (mat d.Q.1) d.S d.H d.t
    let R := recoveryBlocks (mat d.P.1) (mat d.Q.1) d.S d.t
    rootFidelity (mat (gibbsState d).1)
        (partialTracePetz (mat (referenceState d).1) (partialTraceRight (mat (gibbsState d).1))) <
        Real.exp (-(c * b) / 2) ↔
      2 * (1 - Real.exp (-(c * b) / 2)) <
        ∑ i : Fin 2, ((U i).trace.re + (R i).trace.re - 2 * rootFidelity (U i) (R i)) := by
  dsimp only
  rw [physical_fidelity_blocks]
  have hU : (∑ i : Fin 2, (gibbsBlocks (mat d.Q.1) d.S d.H d.t i).trace.re) = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_blockDiagonal]
    change (mat (gibbsState d).1).trace.re = 1
    rw [show (mat (gibbsState d).1).trace = 1 from (gibbsState d).2.2]
    rfl
  have hR : (∑ i : Fin 2, (recoveryBlocks (mat d.P.1) (mat d.Q.1) d.S d.t i).trace.re) = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_blockDiagonal]
    change (joint (recoveryBlocks (mat d.P.1) (mat d.Q.1) d.S d.t)).trace.re = 1
    rw [← ordinary_petz_eq_blocks d, (ordinary_petz_faithful_density d).2]
    rfl
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hU, hR]
  constructor <;> intro h <;> linarith

private theorem fidelity_scale (X Y : Matrix n n ℂ) (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    rootFidelity (t • X) (t • Y) = t * rootFidelity X Y := by
  let K := CFC.sqrt X
  have hK := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hG : (K * Y * K).PosSemidef := by
    simpa only [K, hK] using hY.mul_mul_conjTranspose_same K
  have sqrtScaled {A : Matrix n n ℂ} (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
      CFC.sqrt (s • A) = Real.sqrt s • CFC.sqrt A := by
    simpa only [CFC.sqrt_eq_rpow, Real.sqrt_eq_rpow] using
      (show (s • A) ^ (1 / 2 : ℝ) = s ^ (1 / 2 : ℝ) • A ^ (1 / 2 : ℝ) from
        Schatten.Partition.rpow_smul hA s hs (1 / 2))
  unfold rootFidelity
  rw [sqrtScaled hX ht]
  change (CFC.sqrt ((Real.sqrt t • K) * (t • Y) * (Real.sqrt t • K))).trace.re = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show Real.sqrt t * (t * Real.sqrt t) = t * t by
    calc
      _ = t * (Real.sqrt t * Real.sqrt t) := by ring
      _ = t * t := by rw [Real.mul_self_sqrt ht],
    sqrtScaled hG (mul_nonneg ht ht), ← sq, Real.sqrt_sq ht,
    Matrix.trace_smul, Complex.smul_re]
  rfl

/-- The finite separation criterion isolates the exact rare coefficient and
keeps the full common-block deficit at the same positive weight. -/
theorem finite_fidelity_coefficient_iff (d : MatchingData n) (c : ℝ) :
    let b := entropyLoss (gibbsState d) (referenceState d)
    let W := exp (CFC.log d.S + d.H)
    let Y := rareRecovery (mat d.P.1) (mat d.Q.1) d.S
    let U := gibbsBlocks (mat d.Q.1) d.S d.H d.t 1
    let R := recoveryBlocks (mat d.P.1) (mat d.Q.1) d.S d.t 1
    rootFidelity (mat (gibbsState d).1)
        (partialTracePetz (mat (referenceState d).1) (partialTraceRight (mat (gibbsState d).1))) <
        Real.exp (-(c * b) / 2) ↔
      2 * (1 - Real.exp (-(c * b) / 2)) <
        d.t * (W.trace.re + Y.trace.re - 2 * rootFidelity W Y) +
          (U.trace.re + R.trace.re - 2 * rootFidelity U R) := by
  let W := exp (CFC.log d.S + d.H)
  let Y := rareRecovery (mat d.P.1) (mat d.Q.1) d.S
  have hW : W.PosSemidef := (exp_posDef _ (log_add_selfAdjoint _ _ d.H_hermitian)).posSemidef
  have hY : Y.PosSemidef := (rare_recovery_posDef _ _ _ d.P_pos d.Q_pos d.S_pos).posSemidef
  apply (finite_fidelity_deficit_iff d c).trans
  rw [Fin.sum_univ_two]
  have hrare : ((d.t • W).trace.re + (d.t • Y).trace.re -
      2 * rootFidelity (d.t • W) (d.t • Y)) =
      d.t * (W.trace.re + Y.trace.re - 2 * rootFidelity W Y) := by
    rw [fidelity_scale _ _ hW hY d.t d.t_pos.le]
    simp only [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    ring
  let U := gibbsBlocks (mat d.Q.1) d.S d.H d.t 1
  let R := recoveryBlocks (mat d.P.1) (mat d.Q.1) d.S d.t 1
  let b := entropyLoss (gibbsState d) (referenceState d)
  change (2 * (1 - Real.exp (-(c * b) / 2)) <
    ((d.t • W).trace.re + (d.t • Y).trace.re -
      2 * rootFidelity (d.t • W) (d.t • Y)) +
      (U.trace.re + R.trace.re - 2 * rootFidelity U R)) ↔
    (2 * (1 - Real.exp (-(c * b) / 2)) <
      d.t * (W.trace.re + Y.trace.re - 2 * rootFidelity W Y) +
        (U.trace.re + R.trace.re - 2 * rootFidelity U R))
  rw [← hrare]

end D5.S3.Quantum.Recovery.GibbsOverlap.MarginalMatchedGibbs
