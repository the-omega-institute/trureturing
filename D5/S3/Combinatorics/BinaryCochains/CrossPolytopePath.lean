/- GID: D5/S3/Combinatorics/BinaryCochains/CrossPolytopePath
   generality: G
   mirror-B: D5/B/S3/Combinatorics/BinaryCochains/CrossPolytopePath
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: On the boundary of the four-dimensional cross-polytope, a labelling of four triangles has its defects on two opposite tetrahedra, and adding the curl of an edge labelling never leaves fewer than four triangles. -/

module
prelude
public import OmegaMath.Combinatorics.Cochain.CrossPolytope

/-! Binary triangle labellings on the boundary of the four-dimensional cross-polytope.

The theorem applies a proof from `Omega.BinaryCochain` of OmegaMath. The complex has four classes of
two opposite vertices, thirty-two triangles with vertices in three different classes, and sixteen
tetrahedra with one vertex in each class. Bits are added by exclusive or. `d2 F` is the sum of a
triangle labelling over the four faces of a tetrahedron, and `curl4 e` is the curl of an edge
labelling.

`crossing4 x y z t` labels the four triangles crossed on the way from the tetrahedron `(x, y, z, t)`
to the opposite one when its vertices are exchanged one at a time in the order of the classes.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Combinatorics.BinaryCochains.CrossPolytopePath

/-- The labelling `crossing4 x y z t` is one on four triangles. Its sum is one on exactly two
tetrahedra, `(x, y, z, t)` and the opposite one, and after adding the curl of any edge labelling at
least four triangles have value one. -/
theorem opposite_tetrahedra_need_four (x y z t : Omega.Bool) :
    Omega.And
      (Omega.Eq (Omega.BinaryCochain.weight4 (Omega.BinaryCochain.crossing4 x y z t))
        Omega.Nat.zero.succ.succ.succ.succ)
      (Omega.And
        (Omega.Eq (Omega.BinaryCochain.defects4 (Omega.BinaryCochain.crossing4 x y z t))
          Omega.Nat.zero.succ.succ)
        (Omega.And
          (∀ a b c d, Omega.Iff
            (Omega.Eq (Omega.BinaryCochain.d2 (Omega.BinaryCochain.crossing4 x y z t) a b c d)
              Omega.Bool.true)
            (Omega.BinaryCochain.Antipodal4 x y z t a b c d))
          (∀ e : Omega.BinaryCochain.Edge4 Omega.Bool Omega.Bool Omega.Bool Omega.Bool,
            Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ
              (Omega.BinaryCochain.weight4
                ((Omega.BinaryCochain.crossing4 x y z t).add (Omega.BinaryCochain.curl4 e)))))) :=
  Omega.BinaryCochain.monotone_path_sharp x y z t

end D5.S3.Combinatorics.BinaryCochains.CrossPolytopePath
