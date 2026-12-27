/- GID: D5/S3/Arith/EuclideanDivision/ResidueChannelRing
   generality: G
   mirror-B: D5/B/S3/Arith/EuclideanDivision/ResidueChannelRing
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: For pairwise coprime moduli the integers modulo the product are the product of the residue rings; the integers that are one for a single modulus invert the map and are orthogonal idempotents. -/

module
prelude
public import OmegaMath.Arithmetic.Euclidean.ResidueRing

/-! The integers modulo a product and the product of the residue rings.

The moduli are the entries of a finite list `s` of natural numbers with product `s.prod`. The ring
`residueRing m` has the integers as elements and congruence modulo `m` as equality. The ring
`NatList.channelRing s` has families of integers as elements. Its operations act at every position,
and two families are equal when they are congruent, at every position of the list, for the modulus
there. The map `NatList.channels` sends an integer to the family with this integer at every
position, which reads its residue for every modulus. `NatList.Switches s e` says that `e i` is
congruent to one for the modulus at position `i` and to zero for the moduli at all other positions,
for every position `i` of the list. `NatList.weightedSum a e n` is the sum of `a i * e i` over
`i < n`.

The theorems apply proofs from `Omega.Arithmetic.NatList` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.EuclideanDivision.ResidueChannelRing

open Omega Omega.Arithmetic

/-- For pairwise coprime moduli the map to the residues is a ring isomorphism. Two integers are
congruent modulo the product exactly when their families of residues are equal, every family is
reached, and the map preserves zero, one, sums, products and negatives. -/
theorem channel_ring_isomorphism {s : NatList} (coprime : NatList.PairwiseCoprime s) :
    Omega.And
      (∀ x y : Omega.Int, Omega.Iff ((residueRing s.prod).eqv x y)
        ((NatList.channelRing s).eqv (NatList.channels x) (NatList.channels y)))
      (Omega.And
        (∀ a : Omega.Nat → Omega.Int, Omega.Exists fun x : Omega.Int =>
          (NatList.channelRing s).eqv (NatList.channels x) a)
        (Omega.And
          (∀ k, (NatList.channelRing s).eqv (NatList.channels ((residueRing s.prod).constant k))
            ((NatList.channelRing s).constant k))
          (Omega.And
            (∀ x y, (NatList.channelRing s).eqv (NatList.channels ((residueRing s.prod).add x y))
              ((NatList.channelRing s).add (NatList.channels x) (NatList.channels y)))
            (Omega.And
              (∀ x y, (NatList.channelRing s).eqv (NatList.channels ((residueRing s.prod).mul x y))
                ((NatList.channelRing s).mul (NatList.channels x) (NatList.channels y)))
              (∀ x, (NatList.channelRing s).eqv (NatList.channels ((residueRing s.prod).neg x))
                ((NatList.channelRing s).neg (NatList.channels x))))))) :=
  NatList.crt_ring_isomorphism coprime

/-- The inverse of the map to the residues. For pairwise coprime moduli switches exist. For any
switches `e`, the integers with residues `a i` are exactly those congruent to the sum of
`a i * e i` modulo the product. -/
theorem switches_invert_channels {s : NatList} (coprime : NatList.PairwiseCoprime s) :
    Omega.And (Omega.Exists fun e : Omega.Nat → Omega.Int => NatList.Switches s e)
      (∀ e : Omega.Nat → Omega.Int, NatList.Switches s e →
        ∀ (a : Omega.Nat → Omega.Int) (x : Omega.Int), Omega.Iff (NatList.Solves s a x)
          (IntCong (Omega.Int.ofNat s.prod) x (NatList.weightedSum a e (NatList.length s)))) :=
  Omega.And.intro (Omega.Exists.intro _ (NatList.crtSolve_switches coprime))
    (fun _ switches a x => NatList.solves_iff_weightedSum coprime switches a x)

/-- For pairwise coprime moduli and any switches `e`, modulo the product every switch equals its
square, the product of two different switches is zero, and the sum of all switches is one. -/
theorem switches_are_orthogonal_idempotents {s : NatList} (coprime : NatList.PairwiseCoprime s)
    {e : Omega.Nat → Omega.Int} (switches : NatList.Switches s e) :
    Omega.And
      (∀ i, Omega.Nat.lt i (NatList.length s) →
        IntCong (Omega.Int.ofNat s.prod) (Omega.Int.mul (e i) (e i)) (e i))
      (Omega.And
        (∀ i j, Omega.Nat.lt i (NatList.length s) → Omega.Nat.lt j (NatList.length s) →
          Omega.Not (Omega.Eq i j) →
          IntCong (Omega.Int.ofNat s.prod) (Omega.Int.mul (e i) (e j)) Omega.Int.zero)
        (IntCong (Omega.Int.ofNat s.prod)
          (NatList.weightedSum (fun _ => Omega.Int.one) e (NatList.length s)) Omega.Int.one)) :=
  NatList.switches_idempotent_orthogonal coprime switches

end D5.S3.Arith.EuclideanDivision.ResidueChannelRing
