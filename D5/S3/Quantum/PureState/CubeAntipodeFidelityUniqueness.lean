/- GID: D5/S3/Quantum/PureState/CubeAntipodeFidelityUniqueness
   generality: I
   mirror-B: D5/B/S3/Quantum/PureState/CubeAntipodeFidelityUniqueness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A trace-preserving five-copy cube antipode channel is unique on symmetric inputs. -/

import D5.S3.Quantum.PureState.CubeAntipodeFidelityTrace

open Matrix
open scoped ComplexConjugate Matrix

noncomputable section

namespace D5.S3.Quantum.PureState.CubeAntipodeFidelity

open D5.S3.Quantum.PureState.CubeAntipodeOptimality
open D5.S3.Quantum.PureState.CubeAntipodeInstruments.Five (dicke)
open D5.S3.Quantum.PureState.CubeAntipodeInstruments

private def W : Matrix (Fin 6) (Fin 6) ℂ := diagonal Five.weight

private theorem trace_effect {a b κ : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype κ]
    (K : κ → Matrix b a ℂ)
    (h : ∀ X : Matrix a a ℂ, (∑ r, K r * X * (K r).conjTranspose).trace = X.trace) :
    (∑ r, (K r).conjTranspose * K r) = 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.one_mul]
  have hx := h X
  rw [Matrix.trace_sum] at hx
  refine (Finset.sum_congr rfl fun r _ => ?_).trans hx
  exact (Matrix.trace_mul_cycle (K r) X (K r).conjTranspose).symm

private theorem trace_effect_weighted {κ : Type*} [Fintype κ]
    (K : κ → Matrix (Fin 2) (Fin 6) ℂ) (h : (∑ r, (K r).conjTranspose * K r) = 1) :
    (∑ r, (K r * W).conjTranspose * (K r * W)) = W.conjTranspose * W := by
  simp_rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_sum]
  congr 1
  simp_rw [← Matrix.mul_assoc]
  rw [← Matrix.sum_mul, h, Matrix.one_mul]

private theorem eval_weighted (K : Matrix (Fin 2) (Fin 6) ℂ) (i : Fin 2) (z : ℂ) :
    quintic ((K * W) i) z = (K.mulVec (dicke z)) i := by
  have he : (∑ j : Fin 6, (K * W) i j * z ^ j.val) = quintic ((K * W) i) z := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (K * W) i 0 * z^0 + ((K * W) i 1 * z^1 + ((K * W) i 2 * z^2 +
      ((K * W) i 3 * z^3 + ((K * W) i 4 * z^4 + ((K * W) i 5 * z^5 + 0))))) = _
    unfold quintic
    ring
  rw [← he, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [W, Matrix.mul_diagonal, dicke]
    ring

private theorem weighted_row_promise {κ : Type} [Fintype κ]
    (K : κ → Matrix (Fin 2) (Fin 6) ℂ)
    (hex : ∀ z u, CubePromise z u →
      (∑ r, K r * spinorProjector (dicke z) * (K r).conjTranspose).mulVec ![1,z] = 0)
    (r : κ) (z : ℂ) (u : ℝ) (hu : CubePromise z u) :
    (u : ℂ) * quintic ((K r * W) 1) z + z * quintic ((K r * W) 0) z = 0 := by
  have h := hex z u hu
  simp_rw [pure_kraus] at h
  let output (r : κ) : Fin 2 → ℂ := (K r).mulVec (dicke z)
  change (∑ r, spinorProjector (output r)).mulVec ![1,z] = 0 at h
  have hz : output r 0 + conj z * output r 1 = 0 := @no_cancellation κ _ z output h r
  simp only [eval_weighted]
  change (u : ℂ) * output r 1 + z * output r 0 = 0
  linear_combination z * hz - (output r 1) * hu.2.1

private theorem W_right_inverse :
    W * diagonal (fun i => (Five.weight i)⁻¹) = 1 := by
  rw [W, Matrix.diagonal_mul_diagonal]
  simp [Five.wne, Matrix.diagonal_one]

open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.PureState.CubeAntipodeInstruments.Five (kraus action)

private def V : Matrix (Fin 6) (Fin 6) ℂ := diagonal fun i => (Five.weight i)⁻¹

private theorem cancel_weighted (K : Matrix (Fin 2) (Fin 6) ℂ) (X : Matrix (Fin 6) (Fin 6) ℂ) :
    (K * W) * (V * X * V.conjTranspose) * (K * W).conjTranspose = K * X * K.conjTranspose := by
  have hw : W * V = 1 := W_right_inverse
  have sh : V.conjTranspose * W.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hw, Matrix.conjTranspose_one]
  rw [Matrix.conjTranspose_mul]
  calc
    _ = K * (W * V) * X * (V.conjTranspose * W.conjTranspose) * K.conjTranspose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hw, sh, Matrix.mul_one, Matrix.mul_one]

private theorem normalized_actions_eq {κ τ : Type} [Fintype κ] [Fintype τ]
    (K : κ → Matrix (Fin 2) (Fin 6) ℂ) (L : τ → Matrix (Fin 2) (Fin 6) ℂ)
    (hK : (∑ r, (K r).conjTranspose * K r) = 1) (hL : (∑ r, (L r).conjTranspose * L r) = 1)
    (exK : ∀ z u, CubePromise z u →
      (∑ r, K r * spinorProjector (dicke z) * (K r).conjTranspose).mulVec ![1,z] = 0)
    (exL : ∀ z u, CubePromise z u →
      (∑ r, L r * spinorProjector (dicke z) * (L r).conjTranspose).mulVec ![1,z] = 0)
    (X : Matrix (Fin 6) (Fin 6) ℂ) :
    (∑ r, K r * X * (K r).conjTranspose) = ∑ r, L r * X * (L r).conjTranspose := by
  have he := cubeKraus_actions_eq (fun r => K r * W) (fun r => L r * W)
    (weighted_row_promise K exK) (weighted_row_promise L exL)
    ((trace_effect_weighted K hK).trans (trace_effect_weighted L hL).symm)
    (V * X * V.conjTranspose)
  simpa only [cancel_weighted] using he


/-- Every trace-preserving five-qubit channel satisfying the eight cube promises
has the same action on all matrices supported in the symmetric Dicke subspace. -/
theorem full_cube_channel_unique
    (C : QuantumChannel (BitWords 5) (Fin 2))
    (promise : ∀ z u, CubePromise z u →
      (fullAction C.toCompletelyPositiveMap (spinorProjector (tensorSpinor 5 z))).mulVec ![1,z] = 0)
    (X : Matrix (Fin 6) (Fin 6) ℂ) :
    fullAction C.toCompletelyPositiveMap (embedDicke 5 * X * (embedDicke 5).conjTranspose) =
      action X := by
  obtain ⟨L,hL⟩ := krausRepresentation C.toCompletelyPositiveMap
  let E := embedDicke 5
  let K (r : Fin 2 × BitWords 5) := L r * E
  have hK (X : Matrix (Fin 6) (Fin 6) ℂ) :
      fullAction C.toCompletelyPositiveMap (E * X * E.conjTranspose) =
        ∑ r, K r * X * (K r).conjTranspose := by
    rw [fullAction,hL]
    apply Finset.sum_congr rfl
    intro r _
    simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htr : (∑ r, (K r).conjTranspose * K r) = 1 := by
    apply trace_effect
    intro Y
    rw [← hK]
    change Matrix.trace (C.toCompletelyPositiveMap (CStarMatrix.ofMatrix (E * Y * E.conjTranspose))) =
      Y.trace
    rw [C.trace_preserving]
    change (E * Y * E.conjTranspose).trace = Y.trace
    rw [Matrix.trace_mul_cycle, show E.conjTranspose * E = 1 from embedDicke_isometry 5,
      Matrix.one_mul]
  have hc (z : ℂ) : E.mulVec (dicke z) = tensorSpinor 5 z := embedDicke_input 5 z
  have heK : ∀ z u, CubePromise z u →
      (∑ r, K r * spinorProjector (dicke z) * (K r).conjTranspose).mulVec ![1,z] = 0 := by
    intro z u hu
    rw [← hK, pure_kraus, hc]
    exact promise z u hu
  obtain ⟨C₀,hC₀,hprom⟩ := D5.S3.Quantum.PureState.CubeAntipodeInstruments.Five.five_copy_channel
  have heL : ∀ z u, CubePromise z u →
      (∑ r, kraus r * spinorProjector (dicke z) * (kraus r).conjTranspose).mulVec ![1,z] = 0 := by
    intro z u h
    have out := hprom z u h.1 h.2.1 h.2.2.1 h.2.2.2 1
    simpa only [one_smul, hC₀, spinorProjector, action] using out
  rw [hK, action]
  exact normalized_actions_eq K kraus htr Five.complete heK heL X

end D5.S3.Quantum.PureState.CubeAntipodeFidelity
