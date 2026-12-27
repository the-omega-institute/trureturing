/- GID: D5/S3/FiniteGroups/Cyclic/StrippedExactOrder
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/Cyclic/StrippedExactOrder
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Stripping prime factors from an exponent m with x^m = 1 computes the exact order of x. -/

module
prelude
public import OmegaMath.Algebra.Monoid.ExactOrder

/-! The exact order of an element of a monoid, computed from one exponent `m > 0` with `x^m = 1`.

The monoid need not be commutative, its elements are compared by an equivalence relation that
products respect, and only the question whether an element is one has to be decidable.
`orderBy G isOne x factors m` takes the numbers of the list `factors` one after another and divides
the exponent by each of them as long as the quotient is exact and the power stays one. The theorems
apply proofs from `Omega.ExactOrder` of OmegaMath.
-/

@[expose] public section

namespace D5.S3.FiniteGroups.Cyclic.StrippedExactOrder

open Omega Omega.ExactOrder

universe u

variable {A : Type u} {relation : A → A → Prop} {G : MonoidOps A relation}

/-- Let `x^m = 1` with `m > 0`, and let the list contain every prime divisor of `m`. Repetitions and
other numbers in the list do no harm. Then the computed `M` is positive, divides `m`, satisfies
`x^M = 1`, and `x^k = 1` holds exactly for the multiples `k` of `M`. -/
theorem stripped_exponent_is_order (laws : G.Laws) {isOne : A → Omega.Bool}
    (decides : ∀ a, Omega.Iff (Omega.Eq (isOne a) Omega.Bool.true) (G.eqv a G.one)) (x : A)
    (factors : Omega.List Omega.Nat) {m : Omega.Nat} (hm : Omega.Nat.lt Omega.Nat.zero m)
    (h : G.eqv (G.pow x m) G.one)
    (cover : ∀ p, Omega.Arithmetic.IsPrime p → Omega.Arithmetic.Dvd p m →
      Omega.List.Mem p factors) :
    let order := orderBy G isOne x factors m
    Omega.And (Omega.Nat.lt Omega.Nat.zero order)
      (Omega.And (Omega.Arithmetic.Dvd order m)
        (Omega.And (G.eqv (G.pow x order) G.one)
          (∀ k, Omega.Iff (G.eqv (G.pow x k) G.one) (Omega.Arithmetic.Dvd order k)))) :=
  orderBy_exact laws decides x factors hm h cover

/-- For a list of primes the covering condition can be weakened to an exact one: the computed number
is the order of `x` if and only if the list contains every prime `p` with `m = p k` and
`x^k = 1` for some `k`. -/
theorem stripped_exponent_is_order_iff (laws : G.Laws) {isOne : A → Omega.Bool}
    (decides : ∀ a, Omega.Iff (Omega.Eq (isOne a) Omega.Bool.true) (G.eqv a G.one)) (x : A)
    {factors : Omega.List Omega.Nat}
    (primes : ∀ p, Omega.List.Mem p factors → Omega.Arithmetic.IsPrime p) {m : Omega.Nat}
    (hm : Omega.Nat.lt Omega.Nat.zero m) (h : G.eqv (G.pow x m) G.one) :
    Omega.Iff
      (∀ k, Omega.Iff (G.eqv (G.pow x k) G.one)
        (Omega.Arithmetic.Dvd (orderBy G isOne x factors m) k))
      (∀ p, Omega.Arithmetic.IsPrime p →
        Omega.Exists (fun k : Omega.Nat =>
          Omega.And (Omega.Eq m (p.mul k)) (G.eqv (G.pow x k) G.one)) →
        Omega.List.Mem p factors) :=
  orderBy_exact_iff laws decides x primes hm h

end D5.S3.FiniteGroups.Cyclic.StrippedExactOrder
