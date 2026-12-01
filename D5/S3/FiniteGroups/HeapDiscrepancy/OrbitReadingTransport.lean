/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Transport between equivariant readings preserves fibers and composes along action orbits. -/

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Operations

/-!
An equivariant group-valued reading provides coordinates inside every action orbit. The change
between readings has an explicit inverse, including when the acting group is noncommutative.
-/

@[expose] public section

namespace D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport


variable {A : Type u} {X : Type v}

/-- Compatibility of a group-valued reading with a right translation. -/
def Reads (G : Omega.AddGroup A) (move : X → A → X) (f : X → A) : Prop :=
  ∀ x a, Eq (f (move x a)) (G.add (f x) a)

/-- Displace a point along its orbit so that the target reading recovers the source value. -/
def transfer (G : Omega.AddGroup A) (move : X → A → X) (f g : X → A) (x : X) : X :=
  move x (G.add (G.neg (g x)) (f x))

private theorem prependNeg (G : Omega.AddGroup A) (laws : G.Laws) (a b : A) :
    Eq (G.add (G.neg a) (G.add a b)) b :=
  (laws.1 (G.neg a) a b).symm.trans
    ((Omega.congrArg (fun z => G.add z b) (laws.2.2 a)).trans (laws.2.1 b))

private theorem prependPos (G : Omega.AddGroup A) (laws : G.Laws) (a b : A) :
    Eq (G.add a (G.add (G.neg a) b)) b :=
  (laws.1 a (G.neg a) b).symm.trans
    ((Omega.congrArg (fun z => G.add z b) (Omega.AddGroup.addNegCancel laws a)).trans (laws.2.1 b))

variable (G : Omega.AddGroup A) (laws : G.Laws) (move : X → A → X)
include laws

/-- The transferred point recovers the source reading in the target coordinates. -/
theorem transfer_reads (f g : X → A) (hg : Reads G move g) (x : X) :
    Eq (g (transfer G move f g x)) (f x) :=
  (hg x _).trans (prependPos G laws (g x) (f x))

/-- An orbit point has the desired reading exactly at the explicit displacement. -/
theorem transfer_unique (f g : X → A) (hg : Reads G move g) (x : X) (a : A) :
    Omega.And (Omega.Iff (Eq (g (move x a)) (f x)) (Eq a (G.add (G.neg (g x)) (f x))))
      (Omega.Iff (Eq (move x a) (transfer G move f g x)) (Eq a (G.add (G.neg (g x)) (f x)))) :=
  have recover (h : Eq (g (move x a)) (f x)) : Eq a (G.add (G.neg (g x)) (f x)) :=
    (prependNeg G laws (g x) a).symm.trans
      (Omega.congrArg (G.add (G.neg (g x))) ((hg x a).symm.trans h))
  ⟨⟨recover, fun h => (Omega.congrArg (fun b => g (move x b)) h).trans
      (transfer_reads G laws move f g hg x)⟩,
    ⟨fun h => recover ((Omega.congrArg g h).trans (transfer_reads G laws move f g hg x)),
      fun h => Omega.congrArg (move x) h⟩⟩

variable (compose : ∀ x a b, Eq (move (move x a) b) (move x (G.add a b)))
include compose

/-- Changing readings through an intermediate coordinate agrees with direct transport. -/
theorem transfer_comp (f g h : X → A) (hg : Reads G move g) (hh : Reads G move h) (x : X) :
    Eq (transfer G move g h (transfer G move f g x)) (transfer G move f h x) :=
  let a := G.add (G.neg (g x)) (f x)
  let y := transfer G move f g x
  let b := G.add (G.neg (h y)) (g y)
  have join : Eq (transfer G move g h y) (move x (G.add a b)) := compose x a b
  have val := (transfer_reads G laws move g h hh y).trans (transfer_reads G laws move f g hg x)
  join.trans ((transfer_unique G laws move f h hh x _).2.mpr
    ((transfer_unique G laws move f h hh x _).1.mp ((Omega.congrArg h join.symm).trans val)))

/-- Transfer commutes with every right translation. -/
theorem transfer_equivariant (f g : X → A) (hf : Reads G move f) (hg : Reads G move g)
    (x : X) (a : A) :
    Eq (move (transfer G move f g x) a) (transfer G move f g (move x a)) :=
  let b := G.add (G.neg (g x)) (f x)
  let c := G.add (G.neg a) (G.add b a)
  have join : Eq (move (move x a) c) (move (transfer G move f g x) a) :=
    (compose x a c).trans ((Omega.congrArg (move x) (prependPos G laws a (G.add b a))).trans
      (compose x b a).symm)
  have val := (hg (transfer G move f g x) a).trans
    ((Omega.congrArg (fun z => G.add z a) (transfer_reads G laws move f g hg x)).trans (hf x a).symm)
  join.symm.trans ((transfer_unique G laws move f g hg (move x a) c).2.mpr
    ((transfer_unique G laws move f g hg (move x a) c).1.mp ((Omega.congrArg g join).trans val)))

/-- The round trip acts by zero, even before imposing the identity axiom at the point. -/
theorem transfer_reverse (f g : X → A) (hf : Reads G move f) (hg : Reads G move g) (x : X) :
    Eq (transfer G move g f (transfer G move f g x)) (move x G.zero) :=
  (transfer_comp G laws move compose f g f hg hf x).trans (Omega.congrArg (move x) (laws.2.2 (f x)))

end D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport
