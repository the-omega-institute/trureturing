/- GID: D5/S3/Quantum/Foundation/Channels/KrausEffectTrace
   generality: G
   mirror-B: none(waiver:shared-proof-dependency)
   mirror-E: none(waiver:shared-proof-dependency)
   anchors: []
   utility: none
   digest: The trace of a finite Kraus image is the input trace against the Kraus effect. -/

import D5.S3.Quantum.Foundation.FiniteKrausChannel

open scoped BigOperators

namespace D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap

variable {A B R κ : Type*} [Fintype A] [DecidableEq A]
  [Star R] [CommSemiring R] [Fintype κ]

/-- The trace of a Kraus image pairs the input with the Kraus effect. -/
theorem trace_of_kraus [Fintype B] (M N : κ → Matrix B A R) (X : Matrix A A R) :
    (of_kraus M N X).trace = ((∑ k, (N k).conjTranspose * M k) * X).trace := by
  simp only [of_kraus, LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Matrix.trace_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ =>
    Matrix.trace_mul_cycle (M k) X (N k).conjTranspose

end D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap
