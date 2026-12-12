/- GID: D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation
   mirror-E: none(waiver:fixed-calibrated-counterexample)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.claim; result=D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.result; claim=D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.claim
   digest: A binary phase-sensitive measurement on a balanced product input separates the noisy Ising channel from every separability-preserving simulator beyond the signalling bound. -/
import D5.S3.Quantum.ProcessReconstruction.ReconstructionChannels
import D5.S3.Quantum.Measurement.Auric.DiamondBounds
import D5.S3.Quantum.Information.Pauli.PauliMatrix
import D5.S3.Quantum.Information.ActualPureQubitGeometry
import D5.S3.Quantum.QuantumChannels.IptPptSquaredEquivalence

noncomputable section
open Matrix Complex
open scoped BigOperators Kronecker ComplexOrder MatrixOrder CStarAlgebra
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteKrausChannel (finite_kraus_quantum_channel)
open D5.S3.Quantum.Foundation.FiniteDiamondDistance
open D5.S3.Quantum.QuantumChannels.IptPptSquaredEquivalence (IsSeparable)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum
  (bloch blochMatrix bloch_geometry_of_isHermitian norm_bloch_le_trace_of_posSemidef)
open D5.S3.Quantum.Measurement.Auric.DiamondBounds (twice_effect_trace_le_traceNorm)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (pauliMatrix)
open D5.S3.Quantum.FiniteDimensional (qubitX qubitZ)
open D5.S3.Quantum.Entanglement.PermutationCriteria.NormInvariance (traceNorm_submatrix_equiv)
open UnitaryReconstruction (referenceError_le_diamond)

namespace D5.S3.Quantum.QuantumChannels.DirectedIsingVisibilityRefutation

abbrev Path := Fin 2 × Fin 2
abbrev Joint := Matrix Path Path ℂ

/-- Density of two independent balanced paths. -/
def balanced : Joint := fun _ _ => 1 / 4

/-- Fixed relative Ising phase (4+3i)/5 on even parity, up to a common phase. -/
def phase (active : Bool) (i : Path) : ℂ :=
  if active && decide (i.1 = i.2) then (4 + 3 * I) / 5 else 1

private def branch (active : Bool) (k : Fin 4) (i : Path) : ℂ :=
  (if k = 3 ∧ i.1 = 1 then -(1/2 : ℂ) else 1/2) * phase active i

private theorem branch_complete (active : Bool) :
    (∑ k : Fin 4, (diagonal (branch active k))ᴴ * diagonal (branch active k)) = 1 := by
  classical
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> cases active <;>
    norm_num [Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.one_apply, branch, phase,
      Complex.ext_iff, map_ofNat, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]

/-- A rational Kraus realization. Three branches apply identity noise and one applies
Alice's phase flip, giving retentions (1/2,1). The optional Ising gate precedes the noise. -/
def calibrated (active : Bool) : QuantumChannel Path Path :=
  (finite_kraus_quantum_channel (fun k => diagonal (branch active k))
    (branch_complete active)).choose

/-- Matrix output of the registered completely positive channel. -/
def output (C : QuantumChannel Path Path) (X : Joint) : Joint :=
  CStarMatrix.ofMatrix.symm (C.toCompletelyPositiveMap (CStarMatrix.ofMatrix X))

private def damp (X : Joint) : Joint := fun i j => (if i.1 = j.1 then 1 else 1/2) * X i j

private theorem channel_action (a : Bool) (X : Joint) :
    output (calibrated a) X = damp (fun i j => phase a i * X i j * star (phase a j)) := by
  rw [output, calibrated, (finite_kraus_quantum_channel (fun k => diagonal (branch a k))
    (branch_complete a)).choose_spec X]
  ext ⟨i,b⟩ ⟨j,c⟩
  fin_cases i <;> fin_cases j <;>
    simp [damp, branch, Fin.sum_univ_succ, Matrix.diagonal_mul, Matrix.mul_diagonal,
      map_ofNat, Matrix.diagonal_conjTranspose, Matrix.sum_apply] <;> ring

private def probe (i : Path) : ℂ :=
  if i.1 = i.2 then 1 / 2 else (5 - 12 * I) / 26

/-- The rank-one binary effect, with phase-sensitive amplitudes on odd parity. -/
def effect : Joint := vecMulVec probe (star probe)

/-- Three local measurement settings reconstruct the projector's probability;
the XX setting also provides the two single-qubit X means. -/
theorem three_settings :
    effect = (1/4 : ℂ) •
      (1 + (pauliMatrix .X ⊗ₖ pauliMatrix .X) +
       (5/13 : ℂ) • ((pauliMatrix .X ⊗ₖ pauliMatrix .I) + (pauliMatrix .I ⊗ₖ pauliMatrix .X)) -
       (12/13 : ℂ) • ((pauliMatrix .Y ⊗ₖ pauliMatrix .Z) + (pauliMatrix .Z ⊗ₖ pauliMatrix .Y))) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [effect, probe, pauliMatrix, qubitX, qubitZ, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, map_ofNat, Complex.ext_iff, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]

private def score (X : Joint) : ℝ := (effect * X).trace.re

private theorem target_score : score (output (calibrated true) balanced) = 363/520 := by
  rw [channel_action]
  norm_num [score, Matrix.trace, Matrix.mul_apply, effect, Matrix.vecMulVec_apply,
    probe, damp, phase, balanced, Fintype.sum_prod_type, Fin.sum_univ_two,
    map_ofNat, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]

private theorem product_score (u v : EuclideanSpace ℝ (Fin 3)) :
    4 * score (damp (blochMatrix 1 u ⊗ₖ blochMatrix 1 v)) =
    1 + 5/26 * u 0 + (5/13 + u 0/2) * v 0 - 12/13 * u 2 * v 1 - 6/13 * u 1 * v 2 := by
  rw [score, three_settings]
  norm_num [Matrix.trace, Matrix.mul_apply, pauliMatrix, qubitX, qubitZ, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, damp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, blochMatrix, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem bloch_bound (u v : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    score (damp (blochMatrix 1 u ⊗ₖ blochMatrix 1 v)) ≤ 216/407 := by
  let q := (5/13 + u 0/2) * v 0 - 12/13 * u 2 * v 1 - 6/13 * u 1 * v 2
  let T := 457/407 - (5/26) * u 0
  have U := (sq_le_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have V := (sq_le_sq₀ (norm_nonneg v) (by norm_num : (0:ℝ) ≤ 1)).mpr hv
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at U V
  have hux : u 0 ≤ 1 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 0-1)]
  have hT : 0 ≤ T := by dsimp [T]; linarith
  let a := 5/13 + u 0/2
  let b := -(12/13) * u 2
  let c := -(6/13) * u 1
  have h1 : a^2+b^2+c^2 ≤ T^2 := by
    dsimp [a,b,c,T]
    nlinarith [U, sq_nonneg (u 1), sq_nonneg (u 0-260/407)]
  have h2 : q^2 ≤ (a^2+b^2+c^2) * ((v 0)^2+(v 1)^2+(v 2)^2) := by
    have he : q = a*v 0+b*v 1+c*v 2 := by dsimp [q,a,b,c]; ring
    rw [he]
    nlinarith [sq_nonneg (a*v 1-b*v 0), sq_nonneg (a*v 2-c*v 0), sq_nonneg (b*v 2-c*v 1)]
  have h3 : q^2 ≤ T^2 := h2.trans ((mul_le_of_le_one_right (by positivity) (by linarith)).trans h1)
  have hq : q ≤ T := by
    by_cases h : 0 ≤ q
    · exact (sq_le_sq₀ h hT).mp h3
    · linarith
  have h := product_score u v
  dsimp [q,T] at hq
  linarith

private theorem separable_score (X : Joint) (hs : IsSeparable X) : score (damp X) ≤ 216/407 := by
  obtain ⟨n,p,A,B,hp,hp1,hAB,rfl⟩ := hs
  have hs (t : Fin n) : score (damp (A t ⊗ₖ B t)) ≤ 216/407 := by
    obtain ⟨⟨ha,hta⟩,hb,htb⟩ := hAB t
    have hau := norm_bloch_le_trace_of_posSemidef _ ha
    have hbv := norm_bloch_le_trace_of_posSemidef _ hb
    rw [hta, Complex.one_re] at hau
    rw [htb, Complex.one_re] at hbv
    have hA := (bloch_geometry_of_isHermitian _ ha.isHermitian).1
    have hB := (bloch_geometry_of_isHermitian _ hb.isHermitian).1
    rw [hta, Complex.one_re] at hA
    rw [htb, Complex.one_re] at hB
    exact hA ▸ hB ▸ bloch_bound _ _ hau hbv
  have hd : damp (∑ t, (p t : ℂ) • (A t ⊗ₖ B t)) = ∑ t, (p t : ℂ) • damp (A t ⊗ₖ B t) := by
    ext i j
    simp [damp, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum, mul_left_comm]
  rw [hd]
  simp only [score, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact (Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hs t) (hp t))).trans_eq
    (by rw [← Finset.sum_mul, hp1, one_mul])

/-- The signalling floor is arbitrarily approachable by simulators with a separable
pre-noise output on the balanced product input. -/
def claim : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : QuantumChannel Path Path,
  IsSeparable (output C balanced) ∧
  diamondDistance (calibrated true) ((calibrated false).comp C) / 2 ≤ 3 / 20 + ε

private theorem effect_error (C D : QuantumChannel Path Path) :
    2 * (score (output C balanced) - score (output D balanced)) ≤ diamondDistance C D := by
  let e : Fin 1 × Path ≃ Path := Equiv.uniqueProd _ _
  let ρ := pureState (fun _ : Fin 1 × Path => (1/2 : ℂ)) (by
    norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two])
  let M := output C balanced - output D balanced
  have hb : balanced.PosSemidef := by
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : Path => (1/2 : ℂ)) using 1
    ext i j
    norm_num [balanced, Matrix.vecMulVec_apply]
  have pos (F : QuantumChannel Path Path) : (output F balanced).PosSemidef :=
    (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm
      (map_nonneg F.toCompletelyPositiveMap
        (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hb.nonneg))).posSemidef
  have ht : M.trace = 0 := by
    change (output C balanced - output D balanced).trace = 0
    rw [Matrix.trace_sub]
    exact sub_eq_zero.mpr ((C.trace_preserving (CStarMatrix.ofMatrix balanced)).trans
      (D.trace_preserving (CStarMatrix.ofMatrix balanced)).symm)
  have hE := Matrix.posSemidef_vecMulVec_self_star probe
  have hz : (1-effect)ᴴ * (1-effect) = 1-effect := by
    have he : effect * effect = effect := by
      ext ⟨a,b⟩ ⟨c,d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        norm_num [effect, Matrix.mul_apply, Matrix.vecMulVec_apply, probe,
          Fintype.sum_prod_type, Fin.sum_univ_two, Complex.ext_iff,
          map_ofNat, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      show effectᴴ=effect from hE.isHermitian.eq,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, he]
    abel
  have h := twice_effect_trace_le_traceNorm M effect ((pos C).isHermitian.sub (pos D).isHermitian)
    ht hE (hz ▸ Matrix.posSemidef_conjTranspose_mul_self (1-effect))
  have href : referenceError C D ρ =
      D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm (M.submatrix e e) := by
    apply congrArg D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm
    ext ⟨i,u⟩ ⟨j,v⟩
    change C.toCompletelyPositiveMap (CStarMatrix.ofMatrix (fun a b => (1/2:ℂ)*star (1/2:ℂ))) u v -
        D.toCompletelyPositiveMap (CStarMatrix.ofMatrix (fun a b => (1/2:ℂ)*star (1/2:ℂ))) u v = _
    have hb0 : (fun _ _ : Path => (1/2:ℂ)*star (1/2:ℂ)) = balanced := by
      ext a b
      norm_num [balanced]
    rw [hb0]
    rfl
  rw [traceNorm_submatrix_equiv] at href
  have hh := referenceError_le_diamond C D ρ
  rw [href] at hh
  apply le_trans _ hh
  simpa [M, score, Matrix.mul_sub, Matrix.trace_sub] using h

/-- A single binary measurement uniformly exceeds the fixed-direction signalling floor. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨C, hs, hdist⟩ := h (1/100) (by norm_num)
  have hsim : output ((calibrated false).comp C) balanced = damp (output C balanced) := by
    change output (calibrated false) (output C balanced) = _
    rw [channel_action]
    simp [phase]
  have hobs := effect_error (calibrated true) ((calibrated false).comp C)
  rw [target_score, hsim] at hobs
  linarith [separable_score _ hs]

end D5.S3.Quantum.QuantumChannels.DirectedIsingVisibilityRefutation

