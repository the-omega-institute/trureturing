/- GID: D5/S3/HomologicalAlgebra/SurfaceCurl/SignedFirstCohomologyCount
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/SurfaceCurl/SignedFirstCohomologyCount
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The number of elements of first cohomology of a signed surface with removed faces, as a criterion for gradients to be curl-free. -/

module
prelude
public import OmegaMath.Topology.Surface.FirstCohomologyCount

/-! First cohomology of a signed surface with removed faces, counted over a finite commutative
coefficient group.

The edges have a left face, a right face and a sign, given by `M` and `sign`, and a tail and a head,
given by `N`. Equality of edges, of faces and of vertices can be tested. `firstCohomology` consists
of the edge functions whose signed curl vanishes at every face outside `S`; two of them are equal
when their difference is the gradient of a vertex function. `HasCard R n` says that a type has
exactly `n` elements when elements related by `R` are identified, and `HasCount R P n` counts in the
same way the elements with the property `P`. The theorems apply proofs from `Omega.Multigraph` of
OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.HomologicalAlgebra.SurfaceCurl.SignedFirstCohomologyCount

open Omega (Multigraph Enumeration GroupOps)
open Omega.FiniteCount (HasCard HasCount)

universe u v w x

variable {E : Type u} {F : Type v} (M : Multigraph E F) (sign : E → Omega.Bool)
variable {V : Type x} (N : Multigraph E V)
variable {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (law : G.CommLaws)

include law

/-- Let `n` be the number of coefficients and `t` the number of coefficients whose double is zero.
Let there be `e` edges, `v` vertices, `c` connected components of the edge graph and `s` faces
outside `S`. Let `p` and `m` be the numbers of orientable and of non-orientable linked classes
without faces of `S`, and `h` the number of elements of first cohomology. The signed curl of every
gradient vanishes at all faces outside `S` exactly when
`h * n ^ (v + s) = n ^ (e + c + p) * t ^ m`. -/
theorem gradients_curl_free_iff_count (faces : Enumeration F) (S : F → Prop)
    {n t e v c s p m h : Omega.Nat} (coefficients : HasCard G.eqv n)
    (twoTorsion : HasCount G.eqv (fun a => G.eqv (G.add a a) G.zero) t)
    (edges : HasCard (Omega.Eq (α := E)) e) (vertices : HasCard (Omega.Eq (α := V)) v)
    (components : HasCard N.Linked c)
    (remaining : HasCount (Omega.Eq (α := F)) (fun f => Omega.Not (S f)) s)
    (orientable : HasCount M.Linked
      (fun q => Omega.And (M.Avoids S q) (M.Orientable sign q)) p)
    (nonorientable : HasCount M.Linked
      (fun q => Omega.And (M.Avoids S q) (Omega.Not (M.Orientable sign q))) m)
    (cohomology : HasCard (M.firstCohomology sign N law S).eqv h) :
    Omega.Iff (∀ g : V → A, M.SignedClosedOff sign G S (N.gradient G g))
      (Omega.Eq (Omega.Nat.mul h (Omega.Nat.pow n (Omega.Nat.add v s)))
        (Omega.Nat.mul (Omega.Nat.pow n (Omega.Nat.add (Omega.Nat.add e c) p))
          (Omega.Nat.pow t m))) :=
  M.card_first_cohomology sign N law faces S coefficients twoTorsion edges vertices components
    remaining orientable nonorientable cohomology

/-- All numbers in the count exist when the coefficients, the faces and the vertices are finite and
every face is known to lie outside `S` or not to lie outside `S`. -/
theorem counts_exist (faces : Enumeration F) (S : F → Prop) {n v : Omega.Nat}
    (coefficients : HasCard G.eqv n) (vertices : HasCard (Omega.Eq (α := V)) v)
    (decided : ∀ f, Omega.Or (Omega.Not (S f)) (Omega.Not (Omega.Not (S f)))) :
    Omega.And (Omega.Exists (HasCount G.eqv (fun a => G.eqv (G.add a a) G.zero)))
      (Omega.And (Omega.Exists (HasCard (Omega.Eq (α := E))))
        (Omega.And (Omega.Exists (HasCard N.Linked))
          (Omega.And
            (Omega.Exists (HasCount (Omega.Eq (α := F)) (fun f => Omega.Not (S f))))
            (Omega.And
              (Omega.Exists (HasCount M.Linked
                (fun q => Omega.And (M.Avoids S q) (M.Orientable sign q))))
              (Omega.And
                (Omega.Exists (HasCount M.Linked
                  (fun q => Omega.And (M.Avoids S q) (Omega.Not (M.Orientable sign q)))))
                (Omega.Exists (HasCard (M.firstCohomology sign N law S).eqv))))))) :=
  M.exists_cohomology_counts sign N law faces S coefficients vertices decided

end D5.S3.HomologicalAlgebra.SurfaceCurl.SignedFirstCohomologyCount
