/- GID: D5/S3/Combinatorics/Partitions/UnitMultiplicitySquareSum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/UnitMultiplicitySquareSum
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Positive integer multiplicities are all one exactly when the sum of their squares is less than their total plus two, and this bound is sharp. -/

module
prelude
public import OmegaMath.Combinatorics.SquareMultiplicity

/-! The sum of the squares of positive multiplicities.

An entry `k` of a list of natural numbers stands for the multiplicity `k+1`, and `positive l` is the
list of these multiplicities. `total` adds the entries of a list and `squares` adds their squares.

The theorem applies proofs from `Omega.SquareMultiplicity` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Combinatorics.Partitions.UnitMultiplicitySquareSum

open Omega
open Omega.SquareMultiplicity

/-- Positive multiplicities `m₁, …, m_r` are all one exactly when `∑ m_i² < ∑ m_i + 2`. The bound
two is sharp: one multiplicity two and any number of multiplicities one give the equality
`∑ m_i² = ∑ m_i + 2`. The empty list counts as a list of ones. -/
theorem multiplicities_one_iff_square_sum_lt :
    Omega.And
      (∀ l : Omega.List Omega.Nat, Omega.Iff (AllZero l)
        (Omega.Nat.lt (squares (positive l)) (total (positive l)).succ.succ))
      (∀ l : Omega.List Omega.Nat, AllZero l →
        Omega.Eq (squares (positive (.cons 1 l))) (total (positive (.cons 1 l))).succ.succ) :=
  Omega.And.intro all_one_iff_squares_lt squares_of_one_double

end D5.S3.Combinatorics.Partitions.UnitMultiplicitySquareSum
