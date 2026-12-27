/- GID: D5/S3/Arith/EuclideanDivision/EscapeAndDepth
   generality: G
   mirror-B: D5/B/S3/Arith/EuclideanDivision/EscapeAndDepth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact conditions for a prime divisor outside a list and for a quarter depth to meet a bound. -/

module
prelude
public import OmegaMath.Arithmetic.Euclidean.Prime
public import OmegaMath.Arithmetic.DepthBudget

/-! The successor of a list product and the least quarter depth of an integer budget.

The theorems apply proofs from `Omega.Arithmetic` of OmegaMath. The one-way forms are
`euclid_prime_escape` and `quarterDepth_integer_sound` in
`D5/S3/Quantum/AURICOmega/OmegaArithmeticHorizon`. Each is one half of an equivalence below.
-/

namespace D5.S3.Arith.EuclideanDivision.EscapeAndDepth

open Omega Omega.Arithmetic

/-- The successor of the product of a finite list has a prime divisor outside the list exactly when
the product is positive. The entries of the list may be any natural numbers. -/
public theorem prime_escape_iff_prod_pos (s : NatList) :
    Omega.Iff (Omega.Exists (fun p => Omega.And (IsPrime p)
      (Omega.And (Omega.Arithmetic.Dvd p s.prod.succ) (Omega.Not (NatList.Mem p s)))))
      (Omega.Nat.lt Omega.Nat.zero s.prod) :=
  Omega.Arithmetic.prime_escape_iff_prod_pos s

/-- Every member greater than one of a finite list leaves remainder one when it divides the
successor of the product of the list. The product may be zero. -/
public theorem remainder_succ_prod_eq_one (s : NatList) {p : Omega.Nat}
    (hp : Omega.Nat.lt Omega.Nat.one p) (hm : NatList.Mem p s) :
    Omega.Eq (divMod s.prod.succ p).remainder Omega.Nat.one :=
  NatList.remainder_succ_prod_eq_one s hp hm

/-- The quarter depth `quarterDepth c d p q` starts from the threshold `d * p * 4` and counts the
multiplications by `4` made until the threshold exceeds `c * q`. For positive `d` and `p` it is at
most `N` exactly when `c * q < d * p * 4 ^ (N + 1)`, so it is the least such `N`. -/
public theorem quarter_depth_le_iff (c d p q N : Omega.Nat)
    (hd : Omega.Nat.lt Omega.Nat.zero d) (hp : Omega.Nat.lt Omega.Nat.zero p) :
    Omega.Iff (Omega.Nat.le (quarterDepth c d p q) N)
      (Omega.Nat.lt (c.mul q) ((d.mul p).mul (pow4 N.succ))) :=
  quarterDepth_integer_iff c d p q N hd hp

end D5.S3.Arith.EuclideanDivision.EscapeAndDepth
