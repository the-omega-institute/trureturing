/- GID: D5/S3/Quantum/AURICOmega/FiniteCopyReadout/ProbeTensorCompatibility
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteCopyReadout/ProbeTensorCompatibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized phase probe is a tensor power of one flat ray. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.TensorProbe
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.PhysicalLower
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.CyclicProbeReadouts
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.FiniteUpper
noncomputable section
namespace FiniteCopyProbeTensorCompatibility
open scoped Matrix BigOperators ComplexConjugate ComplexOrder CStarAlgebra
open FiniteCopyTensorProbe (packet_is_tensor)
open FiniteCopyTensorProbe (packet rawDensity)
open FiniteCopyPhysicalLower (normalize probe report weight)
open FiniteCopyCyclicProbeReadouts (rayMatrix flatRay)
open FiniteCopyUpperBound (copies copies_trace)
variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]

/-- Normalizing the flat tensor probe gives the tensor product of the same
normalized single-copy ray on each factor. -/
theorem probe_eq_identical_copies (N : ℕ) (base : I) (z : ℂ) :
    probe (N := N) base z = copies N (normalize (rayMatrix base z)) := by
  have raw : rawDensity (packet (N := N) base z) = copies N (rayMatrix base z) := by
    ext a b
    rw [rawDensity, Matrix.vecMulVec_apply, Pi.star_apply, packet_is_tensor, packet_is_tensor]
    change (∏ k, flatRay base z (a k)) * conj (∏ k, flatRay base z (b k)) = _
    rw [map_prod, ← Finset.prod_mul_distrib]
    rfl
  let T := rawDensity (packet (N := N) base z)
  let R := rayMatrix base z
  change T.trace⁻¹ • T = copies N (R.trace⁻¹ • R)
  dsimp [T,R]
  rw [raw, copies_trace]
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, copies, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow]

/-- On a Hermitian output, the sum of all squared-block weights equals the
trace of its square. -/
theorem readout_total_eq_trace_square (Y : Matrix (I × H) (I × H) ℂ) (h : Y.IsHermitian) :
    ((∑ i, ∑ j, weight Y i j : ℝ) : ℂ) = (Y * Y).trace := by
  unfold weight
  simp only [Complex.ofReal_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  have adj := congrArg (fun X : Matrix (I × H) (I × H) ℂ => X (j,b) (i,a)) h
  change conj (Y (i,a) (j,b)) = Y (j,b) (i,a) at adj
  rw [← adj, Complex.mul_conj]

end FiniteCopyProbeTensorCompatibility
