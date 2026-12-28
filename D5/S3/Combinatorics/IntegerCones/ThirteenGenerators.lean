/- GID: D5/S3/Combinatorics/IntegerCones/ThirteenGenerators
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerCones/ThirteenGenerators
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Seventeen linear inequalities on five integers follow from seven independent ones, and the integer solutions are the sums of exactly thirteen indecomposable vectors. -/

module
prelude
public import OmegaMath.Combinatorics.SevenInequalities.Basic
public import OmegaMath.Combinatorics.SevenInequalities.Atoms
public import OmegaMath.Combinatorics.SevenInequalities.LowOrder

/-! The integer solutions of a system of seventeen linear inequalities in five unknowns.

`row i` for the seventeen indices `i` is a fixed list of coefficient vectors, and `(row i).dot v`
is the reading `r.a v.a + r.b v.b + r.c v.c + r.d v.d + r.e v.e` of the integer vector `v`. The
rows are

`(1,3,3,4,5)`, `(1,1,1,2,3)`, `(0,2,2,2,2)`, `(1,1,1,2,1)`, `(0,1,1,1,2)`, `(1,1,1,0,1)`,
`(0,1,0,1,1)`, `(0,0,1,1,1)`, `(1,0,0,1,2)`, `(0,1,1,1,1)`, `(1,0,0,1,1)`, `(0,1,1,1,0)`,
`(1,0,0,0,1)`, `(0,1,1,0,0)`, `(1,0,0,1,0)`, `(0,0,0,0,1)`, `(1,0,0,0,0)`.

`Admissible v` says that the seven readings `a`, `e`, `a+d`, `b+c`, `b+c+d`, `b+d+e`, `c+d+e` of
`v = (a,b,c,d,e)` are nonnegative. `atom i` is one of the thirteen vectors

`e1 = (1,0,0,0,0)`, `e3 = (0,1,0,0,0)`, `e3b = (0,0,1,0,0)`, `e4 = (0,0,0,1,0)`,
`e5 = (0,0,0,0,1)`, `t = (1,1,1,-1,0)`, `u = (0,-1,1,1,0)`, `ub = (0,1,-1,1,0)`,
`v = (0,-1,1,0,1)`, `vb = (0,1,-1,0,1)`, `w = (1,1,0,-1,1)`, `wb = (1,0,1,-1,1)`,
`z = (2,1,1,-2,1)`,

and `combination n` is their sum with the multiplicities `n`. The order of `v` is its first reading
`a+3b+3c+4d+5e`. Where the seventeen rows come from plays no part in the statements.

The theorems apply proofs from `Omega.SevenInequalities` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Combinatorics.IntegerCones.ThirteenGenerators

open Omega
open Omega.SevenInequalities

/-- All seventeen tabulated readings of an integer vector are nonnegative exactly when the seven
readings `a`, `e`, `a+d`, `b+c`, `b+c+d`, `b+d+e` and `c+d+e` are. -/
theorem seventeen_readings_iff_seven (v : Vec5) :
    Omega.Iff (∀ i : Index, Omega.Int.NonNeg ((row i).dot v)) (Admissible v) :=
  readings_nonneg_iff v

/-- None of the seven conditions can be dropped. For each of the seven readings some integer vector
has this reading equal to minus one and the six other readings nonnegative. -/
theorem seven_conditions_independent (j : Basic) :
    Omega.Exists (fun v : Vec5 =>
      Omega.And (Omega.Eq (j.reading v) (Omega.Int.negSucc 0))
        (∀ k : Basic, Omega.Not (Omega.Eq k j) → Omega.Int.NonNeg (k.reading v))) :=
  basic_irredundant j

/-- An integer vector satisfies the seven conditions exactly when it is a sum of the thirteen
vectors with natural multiplicities. The multiplicities are computed from the coordinates by an
explicit formula. They are not determined by the vector: two decompositions of one vector exist
that use `e4` a different number of times. -/
theorem admissible_iff_sum_of_thirteen :
    Omega.And
      (∀ v : Vec5, Omega.Iff (Admissible v)
        (Omega.Exists (fun n : Atom → Omega.Nat => Omega.Eq v (combination n))))
      (Omega.And
        (∀ v : Vec5, Admissible v → Omega.Eq (combination (multiplicity v)) v)
        (Omega.Exists (fun n : Atom → Omega.Nat => Omega.Exists (fun m : Atom → Omega.Nat =>
          Omega.And (Omega.Eq (combination n) (combination m))
            (Omega.Not (Omega.Eq (n .e4) (m .e4))))))) :=
  Omega.And.intro admissible_iff_combination
    (Omega.And.intro combination_multiplicity combination_not_injective)

/-- The thirteen vectors are exactly the indecomposable solutions, the nonzero solutions that are
not a sum of two nonzero solutions. Every set of solutions whose finite sums give all solutions
contains them. Together with `admissible_iff_sum_of_thirteen` this makes them the unique smallest
generating set. -/
theorem thirteen_are_the_indecomposables :
    Omega.And
      (∀ v : Vec5, Omega.Iff (Indecomposable v)
        (Omega.Exists (fun i : Atom => Omega.Eq v (atom i))))
      (∀ S : Vec5 → Prop, (∀ v, S v → Admissible v) →
        (∀ v, Admissible v → Omega.Exists (fun l : Omega.List Vec5 =>
          Omega.And (∀ x, Omega.List.Mem x l → S x) (Omega.Eq v (sumList l)))) →
        ∀ i : Atom, S (atom i)) :=
  Omega.And.intro indecomposable_iff_atom atom_mem_generating_set

/-- The solutions of low order. A solution of order at most two is a multiple of `(1,0,0,0,0)`. The
solutions of order three are `(3,0,0,0,0)`, `(0,1,0,0,0)`, `(0,0,1,0,0)` and `(1,1,1,-1,0)`. The
solutions of order at most four with a negative coordinate are `(1,1,1,-1,0)`, `(2,1,1,-1,0)`,
`(0,-1,1,1,0)` and `(0,1,-1,1,0)`. -/
theorem solutions_of_low_order (v : Vec5) :
    Omega.And
      (Admissible v → v.order.le (.ofNat 2) →
        Omega.Eq v ⟨v.order, Omega.Int.zero, Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩)
      (Omega.And
        (Omega.Iff (Omega.And (Admissible v) (Omega.Eq v.order (.ofNat 3)))
          (Omega.Or (Omega.Eq v ⟨.ofNat 3, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0⟩)
            (Omega.Or (Omega.Eq v ⟨.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0⟩)
              (Omega.Or (Omega.Eq v ⟨.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0⟩)
                (Omega.Eq v ⟨.ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0⟩)))))
        (Omega.Iff
          (Omega.And (Admissible v) (Omega.And (HasNegative v) (v.order.le (.ofNat 4))))
          (Omega.Or (Omega.Eq v ⟨.ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0⟩)
            (Omega.Or (Omega.Eq v ⟨.ofNat 2, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0⟩)
              (Omega.Or (Omega.Eq v ⟨.ofNat 0, .negSucc 0, .ofNat 1, .ofNat 1, .ofNat 0⟩)
                (Omega.Eq v ⟨.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0⟩)))))) :=
  Omega.And.intro (eq_of_order_le_two v)
    (Omega.And.intro (order_three_iff v) (negative_of_order_le_four_iff v))

/-- The solutions with first coordinate zero are exactly the sums of the eight vectors `e3`, `e3b`,
`e4`, `e5`, `u`, `ub`, `v` and `vb`. If such a solution has a negative coordinate, its order is at
least four, and it is four exactly for `u = (0,-1,1,1,0)` and `ub = (0,1,-1,1,0)`. -/
theorem solutions_with_first_coordinate_zero (v : Vec5) :
    Omega.And
      (Omega.Iff (Omega.And (Admissible v) (Omega.Eq v.a Omega.Int.zero))
        (Omega.Exists (fun n : Atom → Omega.Nat => Omega.And (Omega.Eq v (combination n))
          (Omega.And (Omega.Eq (n .e1) 0) (Omega.And (Omega.Eq (n .t) 0)
            (Omega.And (Omega.Eq (n .w) 0) (Omega.And (Omega.Eq (n .wb) 0)
              (Omega.Eq (n .z) 0))))))))
      (Admissible v → Omega.Eq v.a Omega.Int.zero → HasNegative v →
        Omega.And ((Omega.Int.ofNat 4).le v.order)
          (Omega.Iff (Omega.Eq v.order (.ofNat 4))
            (Omega.Or (Omega.Eq v (atom .u)) (Omega.Eq v (atom .ub))))) :=
  Omega.And.intro (first_zero_iff v) (order_of_negative_of_first_zero v)

/-- The solutions with last coordinate zero are exactly the sums of the seven vectors `e1`, `e3`,
`e3b`, `e4`, `t`, `u` and `ub`. -/
theorem solutions_with_last_coordinate_zero (v : Vec5) :
    Omega.Iff (Omega.And (Admissible v) (Omega.Eq v.e Omega.Int.zero))
      (Omega.Exists (fun n : Atom → Omega.Nat => Omega.And (Omega.Eq v (combination n))
        (Omega.And (Omega.Eq (n .e5) 0) (Omega.And (Omega.Eq (n .v) 0)
          (Omega.And (Omega.Eq (n .vb) 0) (Omega.And (Omega.Eq (n .w) 0)
            (Omega.And (Omega.Eq (n .wb) 0) (Omega.Eq (n .z) 0)))))))) :=
  last_zero_iff v

end D5.S3.Combinatorics.IntegerCones.ThirteenGenerators
