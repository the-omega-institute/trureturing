/- GID: D5/S3/Algebra/InclusionReversingInvolutions
   generality: G
   mirror-B: D5/B/S3/Algebra/InclusionReversingInvolutions
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Operators on subsets that reverse inclusion and undo themselves: each is the complement of the preimage under an involution of the points, and the number of subsets it fixes. -/

module
prelude
public import OmegaMath.Algebra.DeMorgan.FixedSets

/-! Operators on subsets that reverse inclusion and undo themselves.

A subset of `X` is a Boolean membership function, and two subsets are equal when they have the same
members. The operator `k` on subsets is `Antitone` when `S ⊆ T` implies `k T ⊆ k S`, and
`Involutive` when `k (k S) = S`. `HasShape k s` says that `k S` consists of the points `x` with
`s x` not in `S`. `NoSingletonToCompl k` says that `k` sends no one-point subset to its complement.

`HasNumbering E n` says that the elements modulo `E` can be numbered by the indices below `n`, so
the type is finite with a Boolean equality test. `HasCount E P n` says that exactly `n` elements
modulo `E` satisfy `P`.

The theorems apply proofs from `Omega.DeMorgan` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.InclusionReversingInvolutions

open Omega Omega.FiniteCount Omega.DeMorgan

universe u

variable {X : Type u} {k : (X → Omega.Bool) → X → Omega.Bool}

/-- On a finite type, an operator on subsets reverses inclusion and is its own inverse exactly when
there is an involution `s` of the points such that `k S` is the complement of the preimage of `S`
under `s` for every `S`. This `s` is unique. -/
theorem shape_iff {n : Omega.Nat} (points : HasNumbering (Omega.Eq (α := X)) n)
    (k : (X → Omega.Bool) → X → Omega.Bool) :
    Omega.Iff (Omega.And (Antitone k) (Involutive k))
      (Omega.Exists fun s : X → X => Omega.And (∀ x, Omega.Eq (s (s x)) x)
        (Omega.And (HasShape k s) (∀ t : X → X, HasShape k t → ∀ x, Omega.Eq (t x) (s x)))) :=
  antitone_involutive_iff points k

/-- On a finite type, an operator that reverses inclusion and is its own inverse fixes some subset
exactly when it sends no one-point subset to its complement. -/
theorem fixed_iff {n : Omega.Nat} (points : HasNumbering (Omega.Eq (α := X)) n)
    (reversing : Antitone k) (involutive : Involutive k) :
    Omega.Iff (Omega.Exists fun S => SameSet (k S) S) (NoSingletonToCompl k) :=
  exists_fixed_iff points reversing involutive

/-- The same two equivalences for a type that may be infinite. It needs a Boolean equality test, a
Boolean function `less` that puts any two different points in exactly one order, and functions that
pick a true entry in every row of a Boolean table without an empty row. With excluded middle and
the axiom of choice every type has all three. -/
theorem shape_and_fixed_iff_of_selection {test less : X → X → Omega.Bool}
    (equality : IsTest (Omega.Eq (α := X)) test) (order : IsTournament less)
    (select : Selects X X) :
    Omega.And
      (∀ k : (X → Omega.Bool) → X → Omega.Bool,
        Omega.Iff (Omega.And (Antitone k) (Involutive k))
          (Omega.Exists fun s : X → X => Omega.And (∀ x, Omega.Eq (s (s x)) x)
            (Omega.And (HasShape k s)
              (∀ t : X → X, HasShape k t → ∀ x, Omega.Eq (t x) (s x)))))
      (∀ k : (X → Omega.Bool) → X → Omega.Bool, Antitone k → Involutive k →
        Omega.Iff (Omega.Exists fun S => SameSet (k S) S) (NoSingletonToCompl k)) :=
  Omega.And.intro (antitone_involutive_iff_of_selects equality select)
    (fun _ reversing involutive =>
      exists_fixed_iff_of_selects equality order select reversing involutive)

/-- Let an operator on the subsets of a type with `n` points reverse inclusion and be its own
inverse. If it sends no one-point subset to its complement, then `n = h + h` for some `h` and the
operator fixes exactly `2 ^ h` subsets. Otherwise it fixes none. -/
theorem fixed_count {n : Omega.Nat} (points : HasNumbering (Omega.Eq (α := X)) n)
    (reversing : Antitone k) (involutive : Involutive k) :
    Omega.Or
      (Omega.And (NoSingletonToCompl k)
        (Omega.Exists fun h => Omega.And (Omega.Eq n (Omega.Nat.add h h))
          (HasCount SameSet (fun S => SameSet (k S) S) (Omega.Nat.pow 2 h))))
      (Omega.And (Omega.Not (NoSingletonToCompl k))
        (HasCount SameSet (fun S => SameSet (k S) S) 0)) :=
  card_fixed points reversing involutive

/-- Let an operator on the subsets of a type with `n` points reverse inclusion, be its own inverse
and fix exactly `f` subsets. Then `f ^ 2 = 2 ^ n` exactly when it sends no one-point subset to its
complement. -/
theorem fixed_count_sq_iff {n f : Omega.Nat} (points : HasNumbering (Omega.Eq (α := X)) n)
    (reversing : Antitone k) (involutive : Involutive k)
    (fixed : HasCount SameSet (fun S => SameSet (k S) S) f) :
    Omega.Iff (Omega.Eq (Omega.Nat.pow f 2) (Omega.Nat.pow 2 n)) (NoSingletonToCompl k) :=
  card_fixed_sq_iff points reversing involutive fixed

end D5.S3.Algebra.InclusionReversingInvolutions
