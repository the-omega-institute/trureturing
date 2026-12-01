/- GID: D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.result]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.claim; result=D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.result; claim=D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.claim
   digest: The same row-stochastic factors refute the converse for general endpoint partitions. -/

module

public import D5.S3.LinearAlgebra.Matrix.PaunFixedEndpointConverseRefutation

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

open Finset Matrix

namespace D5.S3.LinearAlgebra.Matrix.PaunPartitionConverseRefutation

open PaunFixedEndpointConverseRefutation in
/-- The proposed row-allowable necessity of the factor conditions in Theorem 1.20. -/
def claim : Prop :=
  ∀ (t : ℕ), 2 ≤ t → ∀ (d : Fin (t + 1) → ℕ), (∀ i, 0 < d i) →
    ∀ (M : Factors d) (first : Partition (d 0)) (last : Partition (d (Fin.last t))),
      (∀ i, RowAllowable (M i)) →
      BracketedPositive (product d M) first last →
      HasPartitionChain M first last

open PaunFixedEndpointConverseRefutation hiding claim result

private theorem bracketed_of_positive {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hm : 0 < m) (hM : ∀ i j, 0 < M i j) :
    BracketedPositive M (oneBlock hm) ⊥ := by
  intro V hV
  obtain ⟨j, _, rfl⟩ := Finpartition.mem_bot_iff.mp hV
  refine ⟨univ, by simp [oneBlock], fun i _ => ?_⟩
  simpa only [Finset.sum_singleton] using hM i j

/-- The fixed-endpoint counterexample also defeats the proposed necessity at arbitrary endpoints. -/
theorem result : ¬ claim := by
  intro h
  apply PaunFixedEndpointConverseRefutation.result
  intro t ht d hd M hallow hpos
  exact h t ht d hd M (oneBlock (hd 0)) ⊥ hallow (bracketed_of_positive (hd 0) hpos)

end D5.S3.LinearAlgebra.Matrix.PaunPartitionConverseRefutation
