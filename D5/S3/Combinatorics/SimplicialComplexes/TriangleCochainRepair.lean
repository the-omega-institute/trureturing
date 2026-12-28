/- GID: D5/S3/Combinatorics/SimplicialComplexes/TriangleCochainRepair
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SimplicialComplexes/TriangleCochainRepair
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Counting the ordered tetrahedra on which the coboundary of a function on ordered triangles is nonzero, and repairing the function by a function on edges. -/

module
prelude
public import OmegaMath.Topology.SimplexCochainRepair

/-! Repairing a function on ordered triangles by a function on ordered edges.

`V` is a set of vertices and `G` a commutative group on `A`. For a function `e` on ordered pairs,
`d1 G e` is the function `(i, j, k) ↦ e(j, k) - e(i, k) + e(i, j)` on ordered triples, and for a
function `F` on ordered triples, `d2 G F` is the function
`(r, i, j, k) ↦ F(i, j, k) - F(r, j, k) + F(r, i, k) - F(r, i, j)` on ordered quadruples. The
entries of triples and quadruples may repeat. `H2 r F` is the function `(i, j) ↦ F(r, i, j)` read
off at the vertex `r`. `FaceError G F e` holds for the triples on which `F` differs from `d1 G e`,
and `TetraDefect G F` for the quadruples on which `d2 G F` is not zero.

`HasCard E n` says that there are exactly `n` elements modulo `E`, `HasNumbering E n` that they can
be numbered by the indices below `n`, `HasCount E P n` that exactly `n` of them satisfy `P`, and
`HasSum E P c s` that the values of `c` on the elements that satisfy `P` have the sum `s`.

The theorems apply proofs from `Omega.SimplicialCoboundary` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Combinatorics.SimplicialComplexes.TriangleCochainRepair

open Omega Omega.FiniteCount Omega.SimplicialCoboundary

universe u v

variable {V : Type u} {A : Type v} {G : AddCommGroup A}

/-- The two coboundaries written with alternating signs. -/
theorem alternating_signs (laws : G.Laws) :
    Omega.And
      (∀ (e : C1 V A) (i j k : V), Omega.Eq (d1 G e i j k)
        (G.add (G.sub (e j k) (e i k)) (e i j)))
      (∀ (F : C2 V A) (r i j k : V), Omega.Eq (d2 G F r i j k)
        (G.sub (G.add (G.sub (F i j k) (F r j k)) (F r i k)) (F r i j))) :=
  Omega.And.intro (d1_eq_alternating laws) (d2_eq_alternating laws)

/-- Let `V` be finite with `n ≥ 1` elements, let `F` be a function on ordered triples, let
`errors r` be the number of triples on which `F` differs from the coboundary of the function read
off at `r`, and let `d` be the number of quadruples on which the coboundary of `F` is not zero. The
numbers `errors r` add up to `d`. Some vertex `r` satisfies `n * errors r ≤ d`. Every function on
edges satisfies `d ≤ 4 * n * m`, where `m` is the number of triples on which `F` differs from its
coboundary. The coboundary of `F` is zero everywhere exactly when `F` is the coboundary of a
function on edges. -/
theorem defect_count_and_repair (laws : G.Laws) {n : Omega.Nat}
    (vertices : HasCard (Omega.Eq (α := V)) n) (inhabited : Omega.Exists fun _ : V => Omega.True)
    (F : C2 V A) {errors : V → Omega.Nat}
    (faces : ∀ r, HasCount Omega.Eq (FaceError G F (H2 r F)) (errors r)) {d : Omega.Nat}
    (defects : HasCount Omega.Eq (TetraDefect G F) d) :
    Omega.And (HasSum Omega.Eq (fun _ => Omega.True) errors d)
      (Omega.And (Omega.Exists fun r => Omega.Nat.le (Omega.Nat.mul n (errors r)) d)
        (Omega.And (∀ (e : C1 V A) (m : Omega.Nat), HasCount Omega.Eq (FaceError G F e) m →
            Omega.Nat.le d (Omega.Nat.mul (Omega.Nat.mul 4 n) m))
          (Omega.Iff (∀ r i j k, Omega.Eq (d2 G F r i j k) G.zero)
            (Omega.Exists fun e : C1 V A => ∀ i j k, Omega.Eq (F i j k) (d1 G e i j k))))) :=
  tetra_defects_incidence_repair_and_exactness laws vertices inhabited F faces defects

/-- The numbers in the previous theorem exist when the vertices can be numbered and every element
of the group is zero or not zero. This covers the errors of the functions read off at the vertices,
the errors of any function on edges, and the quadruples on which the coboundary is not zero. -/
theorem counts_exist (laws : G.Laws) {n : Omega.Nat}
    (vertices : HasNumbering (Omega.Eq (α := V)) n)
    (test : ∀ a : A, Omega.Or (Omega.Eq a G.zero) (Omega.Not (Omega.Eq a G.zero))) (F : C2 V A) :
    Omega.And
      (Omega.Exists fun errors : V → Omega.Nat =>
        ∀ r, HasCount Omega.Eq (FaceError G F (H2 r F)) (errors r))
      (Omega.And (∀ e : C1 V A, Omega.Exists (HasCount Omega.Eq (FaceError G F e)))
        (Omega.Exists (HasCount Omega.Eq (TetraDefect G F)))) :=
  exists_repair_counts laws vertices test F

end D5.S3.Combinatorics.SimplicialComplexes.TriangleCochainRepair
