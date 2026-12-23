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

end FiniteCopyProbeTensorCompatibility
