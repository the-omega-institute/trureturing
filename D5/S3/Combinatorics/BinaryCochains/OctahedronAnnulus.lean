/- GID: D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus
   generality: G
   mirror-B: D5/B/S3/Combinatorics/BinaryCochains/OctahedronAnnulus
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: On the octahedron without two opposite faces, the sum around one great circle decides which of two classes an edge labelling with zero curl belongs to, and no contraction exists. -/

module
prelude
public import OmegaMath.Combinatorics.Cochain.Annulus

/-! Binary edge labellings on the octahedron with two opposite faces removed.

The theorems apply proofs from `Omega.BinaryCochain` of OmegaMath. All vertices and edges of the
octahedron are kept, and the faces `(x, y, z)` and `(¬x, ¬y, ¬z)` are removed. `ClosedOff x y z f`
says that the curl of `f` is zero on the other six faces. `parity2 f.ab` is the sum modulo two of
`f` over the four edges between the first two classes, which form a great circle. The labelling
`crossing x y z` is one on three edges, one of each great circle.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus

/-- An edge labelling is a gradient exactly when its curl is zero on the six kept faces and its sum
around the great circle through the first two classes is zero. -/
theorem gradient_iff_even_circle (x y z : Omega.Bool)
    (f : Omega.BinaryCochain.Edge Omega.Bool Omega.Bool Omega.Bool) :
    Omega.Iff
      (Omega.Exists fun g : Omega.BinaryCochain.Potential Omega.Bool Omega.Bool Omega.Bool =>
        Omega.BinaryCochain.Edge.Same f (Omega.BinaryCochain.d0 g))
      (Omega.And (Omega.BinaryCochain.ClosedOff x y z f)
        (Omega.Eq (Omega.BinaryCochain.parity2 f.ab) Omega.Bool.false)) :=
  Omega.BinaryCochain.gradient_iff_closedOff_even x y z f

/-- An edge labelling differs by a gradient from `crossing x y z` exactly when its curl is zero on
the six kept faces and its sum around the great circle through the first two classes is one. -/
theorem crossing_class_iff_odd_circle (x y z : Omega.Bool)
    (f : Omega.BinaryCochain.Edge Omega.Bool Omega.Bool Omega.Bool) :
    Omega.Iff
      (Omega.Exists fun g : Omega.BinaryCochain.Potential Omega.Bool Omega.Bool Omega.Bool =>
        Omega.BinaryCochain.Edge.Same (f.add (Omega.BinaryCochain.d0 g))
          (Omega.BinaryCochain.crossing x y z))
      (Omega.And (Omega.BinaryCochain.ClosedOff x y z f)
        (Omega.Eq (Omega.BinaryCochain.parity2 f.ab) Omega.Bool.true)) :=
  Omega.BinaryCochain.crossing_iff_closedOff_odd x y z f

/-- If the curl is zero on the six kept faces and the sum around the great circle through the first
two classes is one, at least three edges have value one after adding any gradient. -/
theorem odd_circle_needs_three_edges (x y z : Omega.Bool)
    (f : Omega.BinaryCochain.Edge Omega.Bool Omega.Bool Omega.Bool)
    (closed : Omega.BinaryCochain.ClosedOff x y z f)
    (odd : Omega.Eq (Omega.BinaryCochain.parity2 f.ab) Omega.Bool.true)
    (g : Omega.BinaryCochain.Potential Omega.Bool Omega.Bool Omega.Bool) :
    Omega.Nat.le Omega.Nat.zero.succ.succ.succ
      (Omega.BinaryCochain.weight (f.add (Omega.BinaryCochain.d0 g))) :=
  Omega.BinaryCochain.three_le_of_odd_circle closed odd g

/-- With faces `(0, 0, 0)` and `(1, 1, 1)` removed, there are no maps `h₁` from edge to vertex
labellings and `h₂` from labellings of the six kept faces to edge labellings such that
`d₀ (h₁ e) + h₂ (d₁ e) = e` holds for every edge labelling `e`. The maps are arbitrary: neither
additivity nor `h₂ 0 = 0` is assumed. -/
theorem no_contraction :
    Omega.Not (Omega.Exists fun h₁ :
        Omega.BinaryCochain.Edge Omega.Bool Omega.Bool Omega.Bool →
          Omega.BinaryCochain.Potential Omega.Bool Omega.Bool Omega.Bool =>
      Omega.Exists fun h₂ : Omega.BinaryCochain.BandFaces →
          Omega.BinaryCochain.Edge Omega.Bool Omega.Bool Omega.Bool =>
        ∀ e, Omega.BinaryCochain.Edge.Same
          ((Omega.BinaryCochain.d0 (h₁ e)).add (h₂ (Omega.BinaryCochain.bandCurl e))) e) :=
  Omega.BinaryCochain.band_no_contraction

end D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus
