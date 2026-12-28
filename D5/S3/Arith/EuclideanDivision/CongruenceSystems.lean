/- GID: D5/S3/Arith/EuclideanDivision/CongruenceSystems
   generality: G
   mirror-B: D5/B/S3/Arith/EuclideanDivision/CongruenceSystems
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Finitely many congruences for integers: when they have a solution, which congruence class the solutions form, and the one solution below the least common multiple. -/

module
prelude
public import OmegaMath.Arithmetic.Euclidean.ChineseRemainder

/-! Systems of finitely many congruences for integers.

The moduli are the entries of a finite list `s` of natural numbers, which may repeat an entry and
may contain zero. `s.prod` and `s.lcm` are the product and the least common multiple of the
entries; both are one for the empty list. The integer `x` solves the system with residues `a` when
`x` is congruent to `a i` for the modulus at every position `i`. Congruence modulo `m` means that
`m` divides the difference, so congruence modulo zero is equality. The residues are compatible
when, for any two positions, they are congruent modulo the greatest common divisor of the two
moduli.

The theorems apply proofs from `Omega.Arithmetic` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.EuclideanDivision.CongruenceSystems

open Omega Omega.Arithmetic

/-- Gluing of finitely many congruences. If the moduli are pairwise coprime, the solutions form
exactly one congruence class modulo the product, whatever the residues are. In general the residues
are compatible exactly when the solutions form one congruence class modulo the least common
multiple. No modulus is zero exactly when every integer shares all its residues with a different
integer. -/
theorem finite_gluing (s : NatList) (a : Omega.Nat → Omega.Int) :
    Omega.And
      (NatList.PairwiseCoprime s → Omega.Exists fun x : Omega.Int => ∀ y : Omega.Int,
        Omega.Iff (NatList.Solves s a y) (IntCong (Omega.Int.ofNat s.prod) y x))
      (Omega.And
        (Omega.Iff (NatList.Compatible s a) (Omega.Exists fun x : Omega.Int => ∀ y : Omega.Int,
          Omega.Iff (NatList.Solves s a y) (IntCong (Omega.Int.ofNat s.lcm) y x)))
        (Omega.Iff (∀ m, NatList.Mem m s → Omega.Not (Omega.Eq m Omega.Nat.zero))
          (∀ x : Omega.Int, Omega.Exists fun y : Omega.Int => Omega.And (Omega.Not (Omega.Eq y x))
            (∀ m, NatList.Mem m s → IntCong (Omega.Int.ofNat m) y x)))) :=
  NatList.finite_crt_gluing s a

/-- Every choice of residues has a solution exactly when the moduli are pairwise coprime. -/
theorem every_choice_solvable_iff (s : NatList) :
    Omega.Iff (∀ a : Omega.Nat → Omega.Int, Omega.Exists fun x : Omega.Int => NatList.Solves s a x)
      (NatList.PairwiseCoprime s) :=
  Omega.Iff.symm (NatList.pairwiseCoprime_iff_all_solvable s)

/-- If no modulus is zero, that is, if the least common multiple is positive, compatible residues
have exactly one solution among the natural numbers below the least common multiple. -/
theorem unique_solution_below_lcm {s : NatList} (positive : Omega.Nat.lt Omega.Nat.zero s.lcm)
    {a : Omega.Nat → Omega.Int} (compatible : NatList.Compatible s a) :
    Omega.Exists fun x : Omega.Nat => Omega.And (Omega.Nat.lt x s.lcm)
      (Omega.And (NatList.Solves s a (Omega.Int.ofNat x))
        (∀ y : Omega.Nat, Omega.Nat.lt y s.lcm → NatList.Solves s a (Omega.Int.ofNat y) →
          Omega.Eq y x)) :=
  NatList.crt_unique_below_lcm positive compatible

/-- If the moduli are pairwise coprime and their product is positive, all residues have exactly one
solution among the natural numbers below the product. -/
theorem unique_solution_below_product {s : NatList} (coprime : NatList.PairwiseCoprime s)
    (positive : Omega.Nat.lt Omega.Nat.zero s.prod) (a : Omega.Nat → Omega.Int) :
    Omega.Exists fun x : Omega.Nat => Omega.And (Omega.Nat.lt x s.prod)
      (Omega.And (NatList.Solves s a (Omega.Int.ofNat x))
        (∀ y : Omega.Nat, Omega.Nat.lt y s.prod → NatList.Solves s a (Omega.Int.ofNat y) →
          Omega.Eq y x)) :=
  NatList.crt_unique_below_prod coprime positive a

end D5.S3.Arith.EuclideanDivision.CongruenceSystems
