/- GID: D5/S3/Topology/StableCategory/RelativeGraphFactorObstruction
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/RelativeGraphFactorObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A retracting neighborhood of a rigid subcomplex obstructs graph factors at the same subdivision depth. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.RelativeConeRigidity
import D5.S3.Topology.StableCategory.OrdinaryContiguityLift

/-! A graph factor of the inclusion cannot leave a retracting neighborhood
when contiguity fixes the original vertices. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.RelativeGraphFactorObstruction

open BarycentricGraphDistance (Face Vertex vertexSet graphSetEdist)
open BarycentricNeighborhoodIteration (ContainsBall FullIn containsBall_iteratedSubdivision
  iteratedAmbient iteratedSubcomplex subdivision subdivision_full)
open BarycentricBaseRigidity (Contiguous MaximalFaceCriterion baseAtDepth ambientAtDepth
  baseVertexAtDepth baseAtDepth_le includeVertex contiguity_chain_fixes_original_vertices
  faceImage skeleton)
open OrdinaryContiguityLift (Simplicial includeSubcomplex include_subcomplex_simplicial)
open Relation (ReflTransGen)
open SimpleGraph (Walk)
open scoped ENat

open private retainIn iterated_le subdivideIn bisect_walk singleton_subdivision
  singleton_mem_of_mem subdivision_adj_of_lt contiguous_walk_bounds
  from D5.S3.Topology.BarycentricBaseRigidity
open private mem_faceImage_iff from D5.S3.Topology.GraphSubdivisionIntervals

noncomputable section

local instance (priority := 2000) (V : Type*) : DecidableEq V := Classical.decEq V

private theorem walk_of_le_then_walk {V : Type}
    {J P : PreAbstractSimplicialComplex V} {x y z : Vertex (subdivision J P)}
    (hxy : y.val ≤ x.val) (q : (skeleton (subdivision J P)).Walk y z) :
    ∃ p : (skeleton (subdivision J P)).Walk x z, p.length ≤ q.length + 1 := by
  by_cases he : x = y
  · subst x
    exact ⟨q, Nat.le_succ _⟩
  · have hlt : y.val < x.val := lt_of_le_of_ne hxy (fun h => he (Subtype.ext h.symm))
    exact ⟨.cons (subdivision_adj_of_lt hlt).symm q, le_rfl⟩

private theorem near_retained_vertex {V I : Type} {K A : PreAbstractSimplicialComplex V}
    (hAK : A ≤ K) (anchor : I → Vertex A) {radius : ℕ}
    (dist : ∀ x : Vertex A, ∃ a, ∃ w : (skeleton A).Walk x (anchor a),
      w.length + 1 ≤ radius) (n : ℕ) (x : Vertex (iteratedSubcomplex K A n)) :
    ∃ a, ∃ w : (skeleton (iteratedSubcomplex K A n)).Walk x (retainIn hAK n (anchor a)),
      w.length + 1 ≤ radius * 2 ^ n := by
  induction n with
  | zero =>
    obtain ⟨a, w, hw⟩ := dist x
    exact ⟨a, w, hw.trans (Eq.ge (Nat.mul_one radius))⟩
  | succ n ih =>
    let J := (iteratedAmbient K n).2
    let P := iteratedSubcomplex K A n
    let hPJ : P ≤ J := iterated_le hAK n
    have hx : x.val.val ∈ P := singleton_subdivision.mp x.property
    obtain ⟨b, hb⟩ := (P.isRelLowerSet_faces hx).1
    let p : Vertex P := ⟨b, singleton_mem_of_mem hx hb⟩
    obtain ⟨a, w, hlen⟩ := ih p
    obtain ⟨q, hq⟩ := bisect_walk hPJ w
    obtain ⟨path, hpath⟩ := walk_of_le_then_walk (x := x)
      (Finset.singleton_subset_iff.mpr hb) q
    refine ⟨a, path, (Nat.add_le_add_right hpath 1).trans ?_⟩
    rw [hq, pow_succ', ← Nat.mul_left_comm 2 radius]
    simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using Nat.mul_le_mul_left 2 hlen

/-- All vertices in a contiguous row stay in a full neighborhood when the
preceding row is already known to keep the original vertices fixed.
The source and target ambient subdivisions use the same depth. -/
private theorem row_in_neighborhood {V I : Type} {K A W : PreAbstractSimplicialComplex V}
    (hAK : A ≤ K) (hW : FullIn W K) {radius : ℕ}
    (near : ContainsBall K A W radius) (anchor : I → Vertex A)
    (dist : ∀ x : Vertex A, ∃ a, ∃ w : (skeleton A).Walk x (anchor a),
      w.length + 1 ≤ radius) (n : ℕ)
    {f : Vertex (iteratedSubcomplex K A n) → Vertex (iteratedAmbient K n).2}
    (simplicial : Simplicial f)
    (fixed : ∀ a, f (retainIn hAK n (anchor a)) =
      includeVertex (iterated_le hAK n) (retainIn hAK n (anchor a)))
    (x : Vertex (iteratedSubcomplex K A n)) :
    ({(f x).val} : Finset (iteratedAmbient K n).1) ∈ iteratedSubcomplex K W n := by
  let J := (iteratedAmbient K n).2
  let B := iteratedSubcomplex K A n
  have self : Contiguous f f := fun _ hs => by
    simpa only [Finset.union_self] using simplicial _ hs
  obtain ⟨a, w, hw⟩ := near_retained_vertex hAK anchor dist n x
  have hdist := (contiguous_walk_bounds self w).1
  rw [fixed a] at hdist
  let b := retainIn hAK n (anchor a)
  have hn : (skeleton J).edist (f x) (includeVertex (iterated_le hAK n) b) ≤
      ((radius * 2 ^ n : ℕ) : ℕ∞) :=
    hdist.trans (ENat.natCast_le_natCast.mpr ((Nat.le_succ _).trans hw))
  apply containsBall_iteratedSubdivision hAK hW near n (f x)
  unfold graphSetEdist
  exact iInf_le_of_le (⟨f x, Set.mem_singleton _⟩ : ({f x} : Set (Vertex J)))
    (iInf_le_of_le (⟨includeVertex (iterated_le hAK n) b, b.property⟩ : vertexSet J B) hn)


private theorem full_at_depth {V : Type} {K W : PreAbstractSimplicialComplex V}
    (hW : FullIn W K) (n : ℕ) :
    FullIn (iteratedSubcomplex K W n) (iteratedAmbient K n).2 := by
  cases n with
  | zero => exact hW
  | succ n => exact subdivision_full _ _

/-- Fixed original vertices trap the inclusion's contiguity class in the
subdivided full neighborhood. When that neighborhood retracts to a rigid base,
every endpoint has a left inverse and preserves the size of every base face. -/
private theorem injective_endpoint_of_anchors
    {V I : Type} {K A W : PreAbstractSimplicialComplex V}
    (hAK : A ≤ K) (hW : FullIn W K) {radius : ℕ}
    (near : ContainsBall K A W radius) (anchor : I → Vertex A)
    (dist : ∀ x : Vertex A, ∃ a, ∃ w : (skeleton A).Walk x (anchor a),
      w.length + 1 ≤ radius) (n : ℕ)
    : let letA := iteratedSubcomplex K A n
      let letW := iteratedSubcomplex K W n
      let inc := includeVertex (iterated_le hAK n)
      ∀ (rho : Vertex letW → Vertex letA), Simplicial rho →
        (∀ x : Vertex letA, ∀ hx : {x.val} ∈ letW, rho ⟨x.val, hx⟩ = x) →
        MaximalFaceCriterion letA letA →
        (∀ {f}, ReflTransGen Contiguous inc f →
          ∀ a, f (retainIn hAK n (anchor a)) = inc (retainIn hAK n (anchor a))) →
        ∀ {g}, ReflTransGen Contiguous inc g → Function.Injective g := by
  intro letA letW inc rho hrho ret rigid fixed g hg
  let J := (iteratedAmbient K n).2
  have incSimplicial : Simplicial inc :=
    include_subcomplex_simplicial (iterated_le hAK n)
  have simpRow {f} (hf : ReflTransGen Contiguous inc f) : Simplicial f := by
    cases hf with
    | refl => exact incSimplicial
    | tail _ hab =>
      intro s hs
      exact (J.isRelLowerSet_faces (hab s hs)).2 Finset.subset_union_right
        (Finset.image_nonempty.mpr (letA.isRelLowerSet_faces hs).1.attach)
  let lifted (f : Vertex letA → Vertex J) (hf : ReflTransGen Contiguous inc f) :
      Vertex letA → Vertex letW :=
    fun x => ⟨(f x).val, row_in_neighborhood hAK hW near anchor dist n (simpRow hf) (fixed hf) x⟩
  have hchain {f} (hf : ReflTransGen Contiguous inc f) :
      ReflTransGen Contiguous (lifted inc .refl) (lifted f hf) := by
    induction hf with
    | refl => exact .refl
    | @tail b c hb hbc ih =>
      refine ih.tail ?_
      intro s hs
      change faceImage b hs ∪ faceImage c hs ∈ letW
      apply (full_at_depth hW n).2 ⟨_, hbc s hs⟩
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨x, _, rfl⟩ := (mem_faceImage_iff b hs v).mp hv
        exact (lifted b hb x).property
      · obtain ⟨x, _, rfl⟩ := (mem_faceImage_iff c hs v).mp hv
        exact (lifted c (hb.tail hbc) x).property
  have liftedId : rho ∘ lifted inc .refl = id :=
    funext fun x => ret x (lifted inc .refl x).property
  have postChain := OrdinaryContiguityLift.comp_chains
    (id : Vertex letA → Vertex letA) rho (include_subcomplex_simplicial (le_refl letA))
    hrho (hchain hg)
  change ReflTransGen Contiguous (rho ∘ lifted inc .refl) (rho ∘ lifted g hg) at postChain
  rw [liftedId] at postChain
  have fixedAll (x : Vertex letA) : rho (lifted g hg x) = x :=
    contiguity_chain_fixes_original_vertices (le_rfl : letA ≤ letA) rigid 0 postChain x
  intro x y hxy
  have projected : rho (lifted g hg x) = rho (lifted g hg y) :=
    congrArg rho (Subtype.ext (congrArg (fun v : Vertex J => v.val) hxy))
  exact (fixedAll x).symm.trans (projected.trans (fixedAll y))


/-- A full neighborhood that retracts to a rigid subcomplex keeps every endpoint
of the relative inclusion's contiguity class injective. The original vertices
are fixed by the incident-maximal-face criterion. All subdivisions are ordinary,
and the source and ambient have the same depth. -/
theorem injective_endpoint_of_retracting_neighborhood
    {V : Type} {K A W : PreAbstractSimplicialComplex V}
    (hAK : A ≤ K) (criterion : MaximalFaceCriterion K A) (hW : FullIn W K)
    (near : ContainsBall K A W 1) (depth : ℕ) :
    let B := baseAtDepth K A depth
    let T := baseAtDepth K W depth
    ∀ (rho : Vertex T → Vertex B), Simplicial rho →
      (∀ x : Vertex B, ∀ hx : {x.val} ∈ T, rho ⟨x.val, hx⟩ = x) →
      MaximalFaceCriterion B B →
      ∀ {g}, ReflTransGen Contiguous (includeVertex (baseAtDepth_le hAK depth)) g →
        Function.Injective g := by
  cases depth with
  | zero =>
    intro B T rho hrho ret rigid g hg
    have dist (x : Vertex A) :
        ∃ a : Vertex A, ∃ w : (skeleton A).Walk x a, w.length + 1 ≤ 1 :=
      ⟨x, .nil, by change 1 ≤ 1; exact le_rfl⟩
    exact injective_endpoint_of_anchors hAK hW near id dist 0 rho hrho ret rigid
      (fun hf => contiguity_chain_fixes_original_vertices hAK criterion 0 hf) hg
  | succ n =>
    intro B T rho hrho ret rigid g hg
    let J := BarycentricBaseRigidity.sd K
    let P := subdivision K A
    let P_le : P ≤ J := (subdivision_full K A).1
    let hT : FullIn (subdivision K W) J := subdivision_full K W
    have near' : ContainsBall J P (subdivision K W) 2 := by
      have h := containsBall_iteratedSubdivision hAK hW near 1
      change ContainsBall J P (subdivision K W) (1 * 2 ^ 1) at h
      rwa [one_mul, pow_one] at h
    let anchor (a : Vertex A) : Vertex P := subdivideIn hAK a
    have dist (x : Vertex P) :
        ∃ a : Vertex A, ∃ w : (skeleton P).Walk x (anchor a), w.length + 1 ≤ 2 := by
      have hx : x.val.val ∈ A := singleton_subdivision.mp x.property
      obtain ⟨b, hb⟩ := (A.isRelLowerSet_faces hx).1
      let a : Vertex A := ⟨b, singleton_mem_of_mem hx hb⟩
      let nil : (skeleton P).Walk (anchor a) (anchor a) := .nil
      obtain ⟨p, hp⟩ := walk_of_le_then_walk (x := x) (Finset.singleton_subset_iff.mpr hb) nil
      exact ⟨a, p, Nat.add_le_add_right hp 1⟩
    exact injective_endpoint_of_anchors P_le hT near' anchor dist n rho hrho ret rigid
      (fun hf => contiguity_chain_fixes_original_vertices hAK criterion (n + 1) hf) hg

/-- An injective simplicial map into a graph forces every source face to be
an edge or a vertex. In particular a fixed-neighborhood endpoint on a base
containing a triangle cannot factor simplicially through a graph. -/
theorem no_graph_factor_of_injective_endpoint {X Y Z : Type}
    {A : PreAbstractSimplicialComplex X} {G : PreAbstractSimplicialComplex Y}
    {K : PreAbstractSimplicialComplex Z}
    (a : Vertex A → Vertex G) (b : Vertex G → Vertex K)
    (ha : Simplicial a) (hb : Function.Injective (b ∘ a))
    (graph : ∀ t ∈ G, t.card ≤ 2) {s : Finset X} (hs : s ∈ A) : s.card ≤ 2 := by
  have ha' : Function.Injective a := fun _ _ h => hb (congrArg b h)
  have inj : Function.Injective (fun x : {x // x ∈ s} =>
      (a ⟨x.val, singleton_mem_of_mem hs x.property⟩).val) := by
    intro x y h
    exact Subtype.ext (congrArg (fun v : Vertex A => v.val) (ha' (Subtype.ext h)))
  have card : (faceImage a hs).card = s.card := by
    unfold faceImage
    rw [Finset.card_image_of_injective _ inj, Finset.card_attach]
  exact card ▸ graph (faceImage a hs) (ha s hs)


end

end D5.S3.Topology.StableCategory.RelativeGraphFactorObstruction
