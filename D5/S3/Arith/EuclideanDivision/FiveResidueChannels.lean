/- GID: D5/S3/Arith/EuclideanDivision/FiveResidueChannels
   generality: I
   mirror-B: D5/B/S3/Arith/EuclideanDivision/FiveResidueChannels
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The integers modulo 2730 are the product of the residue rings modulo 2, 3, 5, 7 and 13, with the inverse 1365 a + 910 b + 546 c + 1170 d + 1470 e. -/

module
prelude
public import OmegaMath.Arithmetic.FiveChannels

/-! The integers modulo `2730 = 2 * 3 * 5 * 7 * 13` in five residues.

`FiveChannels.moduli` is the list of the moduli 2, 3, 5, 7 and 13, and `PowerThirteen.modulus` is
their product 2730. `FiveChannels.switches` lists the integers 1365, 910, 546, 1170 and 1470 at the
positions 0 to 4. The ring `residueRing m` has the integers as elements and congruence modulo `m`
as equality. The ring `NatList.channelRing moduli` has families of integers as elements, with
operations at every position, and compares two families modulo the modulus at each of the five
positions.

The theorems apply proofs from `Omega.Arithmetic.FiveChannels` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.EuclideanDivision.FiveResidueChannels

open Omega Omega.Arithmetic Omega.Arithmetic.FiveChannels Omega.Arithmetic.PowerThirteen

/-- Reduction modulo 2, 3, 5, 7 and 13 is a ring isomorphism from the integers modulo 2730 to the
product of the five residue rings. Two integers are congruent modulo 2730 exactly when their five
residues agree, every five residues are reached, and the map preserves zero, one, sums, products
and negatives. -/
theorem five_channel_ring_isomorphism :
    Omega.And
      (∀ x y : Omega.Int, Omega.Iff ((residueRing modulus).eqv x y)
        ((NatList.channelRing moduli).eqv (NatList.channels x) (NatList.channels y)))
      (Omega.And
        (∀ a : Omega.Nat → Omega.Int, Omega.Exists fun x : Omega.Int =>
          (NatList.channelRing moduli).eqv (NatList.channels x) a)
        (Omega.And
          (∀ k, (NatList.channelRing moduli).eqv
            (NatList.channels ((residueRing modulus).constant k))
            ((NatList.channelRing moduli).constant k))
          (Omega.And
            (∀ x y, (NatList.channelRing moduli).eqv
              (NatList.channels ((residueRing modulus).add x y))
              ((NatList.channelRing moduli).add (NatList.channels x) (NatList.channels y)))
            (Omega.And
              (∀ x y, (NatList.channelRing moduli).eqv
                (NatList.channels ((residueRing modulus).mul x y))
                ((NatList.channelRing moduli).mul (NatList.channels x) (NatList.channels y)))
              (∀ x, (NatList.channelRing moduli).eqv
                (NatList.channels ((residueRing modulus).neg x))
                ((NatList.channelRing moduli).neg (NatList.channels x))))))) :=
  FiveChannels.ring_isomorphism

/-- An integer has the residues `a 0`, `a 1`, `a 2`, `a 3` and `a 4` modulo 2, 3, 5, 7 and 13
exactly when it is congruent to `1365 a 0 + 910 a 1 + 546 a 2 + 1170 a 3 + 1470 a 4` modulo 2730.
-/
theorem residues_iff_combination (a : Omega.Nat → Omega.Int) (x : Omega.Int) :
    Omega.Iff (NatList.Solves moduli a x)
      (IntCong (Omega.Int.ofNat modulus) x
        (combine (a Omega.Nat.zero) (a Omega.Nat.one) (a two) (a three) (a three.succ))) :=
  residues_iff_combine a x

/-- Modulo 2730 each of 1365, 910, 546, 1170 and 1470 equals its square, the product of two
different ones is zero, and their sum is one. -/
theorem five_switches_are_orthogonal_idempotents :
    Omega.And
      (∀ i, Omega.Nat.lt i five →
        IntCong (Omega.Int.ofNat modulus) (Omega.Int.mul (switches i) (switches i)) (switches i))
      (Omega.And
        (∀ i j, Omega.Nat.lt i five → Omega.Nat.lt j five → Omega.Not (Omega.Eq i j) →
          IntCong (Omega.Int.ofNat modulus) (Omega.Int.mul (switches i) (switches j))
            Omega.Int.zero)
        (IntCong (Omega.Int.ofNat modulus)
          (Omega.Int.ofNat (Omega.Nat.add (Omega.Nat.add (Omega.Nat.add (Omega.Nat.add switch2
            switch3) switch5) switch7) switch13)) Omega.Int.one)) :=
  switches_idempotent

end D5.S3.Arith.EuclideanDivision.FiveResidueChannels
