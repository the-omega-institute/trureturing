/- GID: D5/S3/Combinatorics/BinaryCochains/OctahedronRepair
   generality: G
   mirror-B: D5/B/S3/Combinatorics/BinaryCochains/OctahedronRepair
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: On the octahedron, a pair of opposite defective faces needs exactly three edges, and three halves of an edge per defective face is the best ratio in general. -/

module
prelude
public import OmegaMath.Combinatorics.Cochain.OctahedronRepair

/-! Repair of binary edge labellings on the octahedron.

The theorems apply proofs from `Omega.BinaryCochain` of OmegaMath. The octahedron has three classes
of two opposite vertices, each class indexed by the two bits. Its edges join vertices of different
classes, and its faces `(a, b, c)` take one vertex from each class. The face opposite to `(x, y, z)`
is `(¬x, ¬y, ¬z)`. Bits are added by exclusive or, `d0` is the gradient of a vertex labelling and
`d1` the curl of an edge labelling. The weight counts the edges with value one, and the defects are
the faces with curl one.

`crossing x y z` is the edge labelling that belongs to the face `(x, y, z)`. The first theorem lists
its edges.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Combinatorics.BinaryCochains.OctahedronRepair

/-- The labelling `crossing x y z` is one on exactly three edges: from the opposite of `x` to the
opposite of `y`, from the opposite of `x` to `z`, and from `y` to `z`. Its curl is one exactly on
the face `(x, y, z)` and the opposite face. -/
theorem crossing_edges_and_curl (x y z : Omega.Bool) :
    Omega.And
      (Omega.And
        (∀ a b, Omega.Iff (Omega.Eq ((Omega.BinaryCochain.crossing x y z).ab a b) Omega.Bool.true)
          (Omega.And (Omega.Eq a x.not) (Omega.Eq b y.not)))
        (Omega.And
          (∀ a c, Omega.Iff
            (Omega.Eq ((Omega.BinaryCochain.crossing x y z).ac a c) Omega.Bool.true)
            (Omega.And (Omega.Eq a x.not) (Omega.Eq c z)))
          (∀ b c, Omega.Iff
            (Omega.Eq ((Omega.BinaryCochain.crossing x y z).bc b c) Omega.Bool.true)
            (Omega.And (Omega.Eq b y) (Omega.Eq c z)))))
      (∀ a b c, Omega.Iff
        (Omega.Eq (Omega.BinaryCochain.d1 (Omega.BinaryCochain.crossing x y z) a b c)
          Omega.Bool.true)
        (Omega.BinaryCochain.Antipodal x y z a b c)) :=
  ⟨Omega.BinaryCochain.crossing_support x y z, Omega.BinaryCochain.d1_crossing x y z⟩

/-- The curl of an edge labelling is one exactly on the face `(x, y, z)` and the opposite face if
and only if adding some gradient turns the labelling into `crossing x y z`. -/
theorem opposite_defects_iff (x y z : Omega.Bool)
    (f : Omega.BinaryCochain.Edge Omega.Bool Omega.Bool Omega.Bool) :
    Omega.Iff
      (∀ a b c, Omega.Iff (Omega.Eq (Omega.BinaryCochain.d1 f a b c) Omega.Bool.true)
        (Omega.BinaryCochain.Antipodal x y z a b c))
      (Omega.Exists fun g : Omega.BinaryCochain.Potential Omega.Bool Omega.Bool Omega.Bool =>
        Omega.BinaryCochain.Edge.Same (f.add (Omega.BinaryCochain.d0 g))
          (Omega.BinaryCochain.crossing x y z)) :=
  Omega.BinaryCochain.antipodal_defects_iff x y z f

/-- If the curl of an edge labelling is one exactly on the face `(x, y, z)` and the opposite face,
adding a gradient always leaves at least three edges with value one, and some gradient leaves
exactly the three edges of `crossing x y z`. -/
theorem opposite_defects_minimum (x y z : Omega.Bool)
    (f : Omega.BinaryCochain.Edge Omega.Bool Omega.Bool Omega.Bool)
    (h : ∀ a b c, Omega.Iff (Omega.Eq (Omega.BinaryCochain.d1 f a b c) Omega.Bool.true)
      (Omega.BinaryCochain.Antipodal x y z a b c)) :
    Omega.And
      (Omega.Exists fun g : Omega.BinaryCochain.Potential Omega.Bool Omega.Bool Omega.Bool =>
        Omega.And
          (Omega.BinaryCochain.Edge.Same (f.add (Omega.BinaryCochain.d0 g))
            (Omega.BinaryCochain.crossing x y z))
          (Omega.Eq (Omega.BinaryCochain.weight (f.add (Omega.BinaryCochain.d0 g)))
            Omega.Nat.zero.succ.succ.succ))
      (∀ g, Omega.Nat.le Omega.Nat.zero.succ.succ.succ
        (Omega.BinaryCochain.weight (f.add (Omega.BinaryCochain.d0 g)))) :=
  Omega.BinaryCochain.antipodal_minimum x y z f h

/-- For natural numbers `p` and `q`, every edge labelling can be changed by a gradient so that `q`
times its weight is at most `p` times the number of its defects if and only if `3 q ≤ 2 p`. For
positive `q` the ratio `p / q = 3 / 2` is therefore the least one that always suffices. -/
theorem repair_ratio_iff (p q : Omega.Nat) :
    Omega.Iff
      (∀ f : Omega.BinaryCochain.Edge Omega.Bool Omega.Bool Omega.Bool,
        Omega.Exists fun g : Omega.BinaryCochain.Potential Omega.Bool Omega.Bool Omega.Bool =>
          Omega.Nat.le
            (Omega.Nat.mul q (Omega.BinaryCochain.weight (f.add (Omega.BinaryCochain.d0 g))))
            (Omega.Nat.mul p (Omega.BinaryCochain.defects f)))
      (Omega.Nat.le (Omega.Nat.mul Omega.Nat.zero.succ.succ.succ q)
        (Omega.Nat.mul Omega.Nat.zero.succ.succ p)) :=
  Omega.BinaryCochain.repair_ratio_iff p q

end D5.S3.Combinatorics.BinaryCochains.OctahedronRepair
