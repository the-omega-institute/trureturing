/- GID: D5/S3/LinearAlgebra/ChosenProjectionWords
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/ChosenProjectionWords
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Two fixed words in composition and one negation give the intersection and the sum of any two linear subspaces of the three-dimensional space over the field with four elements, each given by one chosen projection. -/

module
prelude
public import OmegaMath.Matrix.F4Subspace.Linear
public import OmegaMath.Matrix.F4Subspace.Sharpness
public import OmegaMath.Matrix.F4Subspace.NotClosed
public import OmegaMath.Matrix.F4Subspace.NoClosedChoice

/-! Intersections and sums of linear subspaces by words in composition and one negation.

Matrices of size three over the field with four elements act on column vectors. A projection is a
matrix `P` with `P P = P`, not necessarily symmetric. `InImage X v` says that `v` is a value of `X`.
The negation `M3.neg`, written `N` below, is `1 - X` on projections and `X` on every other matrix.

With `W = N(P) Q P Q` the two words are `meet P Q = Q P Q N(W)` and
`join P Q = N(N(W) N(P) N(Q) N(P))`. `ProjectsOntoMeet P Q M` says that `M` is a projection whose
image is the intersection of the images of `P` and `Q`, and `ProjectsOntoSum P Q J` that `J` is a
projection whose image is their sum.

`Subspace` has the forty-four values zero, whole, and a line and a plane for each of the twenty-one
lines through the origin. The chosen projection of the line through `p` is `v ↦ T(v) p`, where the
row `T` with `T(p) = 1` is given by a trace, and that of a plane is the complement of the chosen
projection of a line.

All subspaces here contain the origin. Affine subspaces are not covered.

The theorems apply proofs from `Omega.F4Subspace` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.ChosenProjectionWords

open Omega
open Omega.F4Subspace
open Omega.F4Subspace.M3 (InImage)

/-- The negation is `1 - X` on projections and `X` on every other matrix. It is an involution on all
matrices, takes projections to projections, and commutes with every change of basis and with
transposition. -/
theorem negation_laws :
    Omega.And (∀ X : M3, Omega.Eq (X.mul X) X → Omega.And (Omega.Eq X.neg (M3.one.add X))
        (Omega.Eq (X.neg.mul X.neg) X.neg))
      (Omega.And (∀ X : M3, Omega.Not (Omega.Eq (X.mul X) X) → Omega.Eq X.neg X)
        (Omega.And (∀ X : M3, Omega.Eq X.neg.neg X)
          (Omega.And
            (∀ g h X : M3, Omega.Eq (g.mul h) M3.one → Omega.Eq (h.mul g) M3.one →
              Omega.Eq ((g.mul X).mul h).neg ((g.mul X.neg).mul h))
            (∀ X : M3, Omega.Eq X.transpose.neg X.neg.transpose)))) :=
  Omega.And.intro (fun _ h => Omega.And.intro (M3.neg_of_idempotent h) (M3.neg_idempotent h))
    (Omega.And.intro (fun _ h => M3.neg_of_not_idempotent h)
      (Omega.And.intro M3.neg_neg
        (Omega.And.intro (fun _ _ X gh hg => M3.neg_conj gh hg X) M3.neg_transpose)))

/-- Every linear subspace of the space with three coordinates in the field with four elements, with
decided membership, is the image of exactly one of the forty-four chosen projections. The negation
of a chosen projection is a chosen projection. -/
theorem linear_subspace_has_one_chosen_projection :
    Omega.And
      (∀ S : V3 → Prop, IsLinear S → (∀ v, Omega.Or (S v) (Omega.Not (S v))) →
        Omega.Exists (fun U : Subspace =>
          Omega.And (∀ v, Omega.Iff (S v) (InImage U.projection v))
            (∀ V : Subspace, (∀ v, Omega.Iff (S v) (InImage V.projection v)) → Omega.Eq V U)))
      (Omega.And (∀ U : Subspace, Omega.And (Omega.Eq (U.projection.mul U.projection) U.projection)
          (Omega.And (IsLinear (InImage U.projection))
            (Omega.Eq U.projection.neg U.complement.projection)))
        (Omega.And (∀ U V : Subspace, Omega.Iff (Omega.Eq U.code V.code) (Omega.Eq U V))
          (∀ n : Omega.Nat, Omega.Iff (Omega.Exists (fun U : Subspace => Omega.Eq U.code n))
            (Omega.Nat.lt n 44)))) :=
  Omega.And.intro (fun _ linear decided => Subspace.exists_unique_of_linear linear decided)
    (Omega.And.intro (fun U => Omega.And.intro U.idempotent
        (Omega.And.intro (isLinear_image U.projection) U.neg_projection))
      (Omega.And.intro Subspace.code_eq_iff Subspace.exists_code_iff))

/-- For every two of the forty-four subspaces, oblique ones included, the word `Q P Q N(W)` in their
chosen projections is a projection onto the intersection and the word `N(N(W) N(P) N(Q) N(P))` is a
projection onto the sum. The words are the same for all pairs. Their values need not be the chosen
projections of the results. -/
theorem words_give_intersection_and_sum (U V : Subspace) :
    Omega.And
      (ProjectsOntoMeet U.projection V.projection (M3.meet U.projection V.projection))
      (ProjectsOntoSum U.projection V.projection (M3.join U.projection V.projection)) :=
  Omega.And.intro (Subspace.meet_projects U V) (Subspace.join_projects U V)

/-- For commuting projections the two words are the product `P Q` and `1 - (1 - P)(1 - Q)`. This
covers the eight diagonal matrices with the entries zero and one, which are chosen projections. -/
theorem words_of_commuting_projections :
    Omega.And
      (∀ P Q : M3, Omega.Eq (P.mul P) P → Omega.Eq (Q.mul Q) Q →
        Omega.Eq (P.mul Q) (Q.mul P) →
          Omega.And (Omega.Eq (M3.meet P Q) (P.mul Q))
            (Omega.Eq (M3.join P Q)
              (M3.one.add ((M3.one.add P).mul (M3.one.add Q)))))
      (∀ a b c : Omega.Bool, Omega.Exists (fun U : Subspace => Omega.Eq U.projection
        (M3.diagonal (Subspace.bit a) (Subspace.bit b) (Subspace.bit c)))) :=
  Omega.And.intro (fun _ _ hP hQ h => words_of_commute hP hQ h)
    Subspace.exists_projection_eq_diagonal

/-- For arbitrary projections the words have exact conditions. The first word gives the
intersection exactly when `P` and `Q` are not projections onto two different planes whose
complements have a product of trace one. The second word gives the sum exactly when `P` and `Q` are
not projections onto two different lines whose product has trace one. -/
theorem words_valid_iff_trace_condition (P Q : M3) (hP : Omega.Eq (P.mul P) P)
    (hQ : Omega.Eq (Q.mul Q) Q) :
    Omega.And (Omega.Iff (ProjectsOntoMeet P Q (M3.meet P Q)) (GoodMeet P Q))
      (Omega.Iff (ProjectsOntoSum P Q (M3.join P Q)) (GoodJoin P Q)) :=
  Omega.And.intro (meet_projects_iff hP hQ) (join_projects_iff hP hQ)

/-- The words must not be nested without choosing a projection again. It is false that for all
chosen `P`, `Q` and `R` the second word, applied to the value of the first word at `P` and `Q` and
to `R`, gives a projection onto the sum of the two images. -/
theorem words_cannot_be_nested :
    Omega.Not (∀ U V W : Subspace,
      ProjectsOntoSum (M3.meet U.projection V.projection) W.projection
        (M3.join (M3.meet U.projection V.projection) W.projection)) :=
  fun h => Subspace.join_meet_fails.right.right
    (h Subspace.exampleP Subspace.exampleQ Subspace.exampleR)

/-- No other choice that contains complements makes the values chosen again. Let `s` choose one
projection for each of the forty-four subspaces so that `1 - X` of a chosen projection is chosen.
Then for every operation `N` on matrices that commutes with changes of basis, no expression in
products, sums, scalars and `N` gives for all pairs the chosen projection onto the sum, and none
gives for all pairs the chosen projection onto the intersection. -/
theorem no_complemented_choice_is_closed (s : Subspace → M3) (choice : IsChoice s) (N : M3 → M3)
    (equivariant : Equivariant N) (f : Formula) :
    Omega.And
      (Omega.Not (∀ U V, Omega.Exists (fun W =>
        Omega.And (Omega.Eq (f.eval N (s U) (s V)) (s W))
          (ProjectsOntoSum (s U) (s V) (f.eval N (s U) (s V))))))
      (Omega.Not (∀ U V, Omega.Exists (fun W =>
        Omega.And (Omega.Eq (f.eval N (s U) (s V)) (s W))
          (ProjectsOntoMeet (s U) (s V) (f.eval N (s U) (s V)))))) :=
  Omega.And.intro (IsChoice.sum_not_closed choice equivariant f)
    (IsChoice.meet_not_closed choice equivariant f)

end D5.S3.LinearAlgebra.ChosenProjectionWords
