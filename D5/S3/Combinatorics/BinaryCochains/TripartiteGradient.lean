/- GID: D5/S3/Combinatorics/BinaryCochains/TripartiteGradient
   generality: G
   mirror-B: D5/B/S3/Combinatorics/BinaryCochains/TripartiteGradient
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: On a complete tripartite graph with nonempty classes of any size, a binary edge labelling with zero sum on every triangle is a gradient. -/

module
prelude
public import OmegaMath.Combinatorics.Cochain.Tripartite

/-! Binary edge labellings of a complete tripartite graph.

The theorem applies a proof from `Omega.BinaryCochain` of OmegaMath. An edge labelling is three
functions with values in the two bits, one for each pair of vertex classes, and a vertex labelling
is three functions, one for each class. Bits are added by exclusive or. The gradient `d0 g` has on
each edge the sum of the two end values of `g`, and the curl `d1 f` has on each triangle the sum of
its three edge values. `Edge.Same` is equality of the values on every edge.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Combinatorics.BinaryCochains.TripartiteGradient

/-- If each of the three vertex classes has a vertex, the curl of an edge labelling is zero on
every triangle exactly when the labelling is the gradient of some vertex labelling. -/
theorem zero_curl_iff_gradient {A : Type u} {B : Type v} {C : Type w} (a₀ : A) (b₀ : B) (c₀ : C)
    (f : Omega.BinaryCochain.Edge A B C) :
    Omega.Iff (∀ a b c, Omega.Eq (Omega.BinaryCochain.d1 f a b c) Omega.Bool.false)
      (Omega.Exists fun g : Omega.BinaryCochain.Potential A B C =>
        Omega.BinaryCochain.Edge.Same f (Omega.BinaryCochain.d0 g)) :=
  Omega.BinaryCochain.closed_iff_gradient a₀ b₀ c₀ f

end D5.S3.Combinatorics.BinaryCochains.TripartiteGradient
