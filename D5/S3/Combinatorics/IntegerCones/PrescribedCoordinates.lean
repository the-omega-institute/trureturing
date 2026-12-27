/- GID: D5/S3/Combinatorics/IntegerCones/PrescribedCoordinates
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerCones/PrescribedCoordinates
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact conditions for each negative value of a coordinate among the integer solutions of seven linear inequalities with two prescribed numbers. -/

module
prelude
public import OmegaMath.Combinatorics.SevenInequalities.Depth
public import OmegaMath.Combinatorics.SevenInequalities.Feasible

/-! Integer solutions of seven linear inequalities with a given first coordinate and a given excess.

`Admissible v` says that `a`, `e`, `a+d`, `b+c`, `b+c+d`, `b+d+e` and `c+d+e` are nonnegative for
the integer vector `v = (a,b,c,d,e)`. The excess of `v` is `3(b+c) + 4d + 5e`. `Occurs a x P` says
that some solution with first coordinate `a` and excess `x` has the property `P`, and `Feasible a
x` that some solution with these two numbers exists at all.

The theorems apply proofs from `Omega.SevenInequalities` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Combinatorics.IntegerCones.PrescribedCoordinates

open Omega
open Omega.SevenInequalities

/-- Let `p ≥ 1`. A solution with first coordinate `a`, excess `x` and second coordinate `-p` exists
exactly when `a ≥ 0`, `x ≥ 4p` and not both `p = 1` and `x = 6`. The same condition holds for the
third coordinate. -/
theorem second_or_third_coordinate_negative_iff (a p x : Omega.Int)
    (positive : Omega.Int.one.le p) :
    Omega.And
      (Omega.Iff (Occurs a x (fun v => Omega.Eq v.b p.neg))
        (Omega.And (Omega.Int.zero.le a) (Omega.And (((Omega.Int.ofNat 4).mul p).le x)
          (Omega.Not (Omega.And (Omega.Eq p Omega.Int.one) (Omega.Eq x (.ofNat 6)))))))
      (Omega.Iff (Occurs a x (fun v => Omega.Eq v.c p.neg))
        (Omega.And (Omega.Int.zero.le a) (Omega.And (((Omega.Int.ofNat 4).mul p).le x)
          (Omega.Not (Omega.And (Omega.Eq p Omega.Int.one) (Omega.Eq x (.ofNat 6))))))) :=
  Omega.And.intro (second_eq_neg_iff a p x positive) (third_eq_neg_iff a p x positive)

/-- Let `k ≥ 1`. A solution with first coordinate `a`, excess `x` and fourth coordinate `-k` exists
exactly when `a ≥ k` and `2x ≥ 3k`, with the exceptions `x = 3` and `x = 6` for `k = 1` and
`x = 5` for `k = 2`. -/
theorem fourth_coordinate_negative_iff (a k x : Omega.Int) (positive : Omega.Int.one.le k) :
    Omega.Iff (Occurs a x (fun v => Omega.Eq v.d k.neg))
      (Omega.And (k.le a)
        (Omega.And (((Omega.Int.ofNat 3).mul k).le ((Omega.Int.ofNat 2).mul x))
          (Omega.And
            (Omega.Not (Omega.And (Omega.Eq k Omega.Int.one)
              (Omega.Or (Omega.Eq x (.ofNat 3)) (Omega.Eq x (.ofNat 6)))))
            (Omega.Not (Omega.And (Omega.Eq k (.ofNat 2)) (Omega.Eq x (.ofNat 5))))))) :=
  fourth_eq_neg_iff a k x positive

/-- A solution with first coordinate `a` and excess `x` exists exactly when `a ≥ 0` and either
`x = 0`, or `x = 2` and `a ≥ 1`, or `x ≥ 3`. -/
theorem solution_exists_iff (a x : Omega.Int) :
    Omega.Iff (Feasible a x)
      (Omega.And (Omega.Int.zero.le a) (Omega.Or (Omega.Eq x (.ofNat 0))
        (Omega.Or (Omega.And (Omega.Eq x (.ofNat 2)) (Omega.Int.one.le a))
          ((Omega.Int.ofNat 3).le x)))) :=
  feasible_iff a x

/-- Some solution has first coordinate `a` and excess `x`, and every such solution has only
nonnegative coordinates, exactly when `a ≥ 0` and either `x = 0`, or `a` is zero or one and `x` is
three or six. -/
theorem nonnegative_coordinates_forced_iff (a x : Omega.Int) :
    Omega.Iff
      (Omega.And (Feasible a x) (∀ v : Vec5, Admissible v → Omega.Eq v.a a →
        Omega.Eq v.excess x → Omega.Not (HasNegative v)))
      (Omega.And (Omega.Int.zero.le a) (Omega.Or (Omega.Eq x (.ofNat 0))
        (Omega.And (Omega.Or (Omega.Eq a (.ofNat 0)) (Omega.Eq a (.ofNat 1)))
          (Omega.Or (Omega.Eq x (.ofNat 3)) (Omega.Eq x (.ofNat 6)))))) :=
  forces_nonnegative_iff a x

/-- The solutions of excess three and six whose first coordinate is at most one. Their last four
coordinates are `(1,0,0,0)` or `(0,1,0,0)` for the excess three, and `(2,0,0,0)`, `(1,1,0,0)` or
`(0,2,0,0)` for the excess six. Conversely, each of these vectors with first coordinate zero or one
is a solution. -/
theorem solutions_of_excess_three_and_six (v : Vec5) (small : v.a.le Omega.Int.one) :
    Omega.And
      (Omega.Iff (Omega.And (Admissible v) (Omega.Eq v.excess (.ofNat 3)))
        (Omega.And (Omega.Int.zero.le v.a)
          (Omega.Or (Omega.Eq v ⟨v.a, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0⟩)
            (Omega.Eq v ⟨v.a, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0⟩))))
      (Omega.Iff (Omega.And (Admissible v) (Omega.Eq v.excess (.ofNat 6)))
        (Omega.And (Omega.Int.zero.le v.a)
          (Omega.Or (Omega.Eq v ⟨v.a, .ofNat 2, .ofNat 0, .ofNat 0, .ofNat 0⟩)
            (Omega.Or (Omega.Eq v ⟨v.a, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 0⟩)
              (Omega.Eq v ⟨v.a, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0⟩))))) :=
  Omega.And.intro (excess_three_iff v small) (excess_six_iff v small)

end D5.S3.Combinatorics.IntegerCones.PrescribedCoordinates
