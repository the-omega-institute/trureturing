/- GID: D5/S3/Arith/EuclideanDivision/ResidueWindows
   generality: G
   mirror-B: D5/B/S3/Arith/EuclideanDivision/ResidueWindows
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: How many numbers from zero on the remainders for a finite list of moduli tell apart: up to the least common multiple, and up to the product exactly for pairwise coprime moduli. -/

module
prelude
public import OmegaMath.Arithmetic.Euclidean.ResidueWindow

/-! The numbers that finitely many remainders tell apart.

The moduli are the entries of a finite list `s` of natural numbers. `Separates s N` says that two
numbers among `0, …, N - 1` with the same remainder for every modulus in `s` are equal. The product
`s.prod` and the least common multiple `s.lcm` of the empty list are one.

The theorems apply proofs from `Omega.Arithmetic.NatList` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.EuclideanDivision.ResidueWindows

open Omega Omega.Arithmetic

/-- For any list of moduli, the remainders tell the numbers `0, …, N - 1` apart exactly when the
least common multiple is at least `N`, or is zero because zero is a modulus. -/
theorem separates_iff_lcm (s : NatList) (N : Omega.Nat) :
    Omega.Iff (NatList.Separates s N)
      (Omega.Or (Omega.Eq s.lcm Omega.Nat.zero) (Omega.Nat.le N s.lcm)) :=
  NatList.separates_iff_lcm s N

/-- For positive moduli the following are equivalent. The moduli are pairwise coprime. For every
`N`, the remainders tell the numbers `0, …, N - 1` apart exactly when `N` is at most the product.
-/
theorem coprime_iff_window_is_product {s : NatList}
    (positive : ∀ m, NatList.Mem m s → Omega.Nat.lt Omega.Nat.zero m) :
    Omega.Iff (NatList.PairwiseCoprime s)
      (∀ N : Omega.Nat, Omega.Iff (NatList.Separates s N) (Omega.Nat.le N s.prod)) :=
  Omega.Iff.intro (fun coprime => NatList.separates_iff_le_prod coprime positive)
    (fun window => (NatList.separates_prod_iff positive).mp
      ((window s.prod).mpr (Omega.Nat.le_refl s.prod)))

/-- For different primes `p` with exponents `k p`, zero included, the remainders modulo the powers
`p ^ k p` tell the numbers `0, …, N - 1` apart exactly when `N` is at most the product of these
powers. -/
theorem prime_power_window_iff (N : Omega.Nat) (s : NatList) (k : Omega.Nat → Omega.Nat)
    (prime : ∀ p, NatList.Mem p s → IsPrime p) (distinct : NatList.Distinct s) :
    Omega.Iff
      (∀ x y, Omega.Nat.lt x N → Omega.Nat.lt y N →
        (∀ p, NatList.Mem p s → Omega.Eq (divMod x (Omega.Nat.pow p (k p))).remainder
          (divMod y (Omega.Nat.pow p (k p))).remainder) → Omega.Eq x y)
      (Omega.Nat.le N (NatList.powers s k).prod) :=
  NatList.bounded_integer_crt_complete_iff N s k prime distinct

end D5.S3.Arith.EuclideanDivision.ResidueWindows
