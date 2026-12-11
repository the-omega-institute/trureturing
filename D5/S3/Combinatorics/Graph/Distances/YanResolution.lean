/- GID: D5/S3/Combinatorics/Graph/Distances/YanResolution
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/YanResolution
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite connected induced-K₂,₄-free graphs with both root types contain a convex induced obstruction. -/

import D5.S3.Combinatorics.Graph.Distances.YanConvexK23
import D5.S3.Combinatorics.Graph.Distances.YanRootedQuadrangle
import D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube

section

/-! Boolean cube labels and the punctured cube in Yan, Xie, Huang, and Xu's
Problem 5.2 (arXiv:2612.06800v1). -/

set_option autoImplicit false

open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Distances.YanHypercubeBridge

open SimpleGraph
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open MedicoConvexSubgraph (GeodesicallyConvex Medico)
open YanCubeFace (RootedQuadrangle exists_convex_punctured_cube_face)
open MedicoPartialCube (hypercube_dist_eq_hammingDist)

variable {V : Type*} {G : SimpleGraph V}

/-- A Boolean word is determined by its set of true coordinates. -/
private def trueCoords {n : ℕ} : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun i => x i = true
  invFun s i := decide (i ∈ s)
  left_inv x := by
    funext i
    cases h : x i <;> simp [h]
  right_inv s := by
    ext i
    simp

private theorem trueCoords_false {n : ℕ} : trueCoords (fun _ : Fin n => false) = ∅ := by
  ext i
  simp [trueCoords]

private theorem hammingDist_eq_card_symmDiff {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = (trueCoords x ∆ trueCoords y).card := by
  unfold hammingDist
  congr 1
  ext i
  cases hx : x i <;> cases hy : y i <;> simp [trueCoords, Finset.mem_symmDiff, hx, hy]

/-- The Boolean hypercube embedding gives finite-set labels for the same graph distances. -/
theorem exists_finset_labelling_of_medico [Finite V] (hconn : G.Connected)
    {μ : V} (hμ : Medico G μ)
    (hNoK23 : ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G) :
    ∃ n : ℕ, ∃ label : V ↪ Finset (Fin n), ∀ x y,
      G.dist x y = (label x ∆ label y).card := by
  obtain ⟨n, encode, hEncode⟩ :=
    MedicoPartialCube.exists_isometric_hypercube_embedding_of_medico hconn hμ hNoK23
  refine ⟨n, encode.trans trueCoords.toEmbedding, ?_⟩
  intro x y
  exact (hEncode x y).symm.trans
    ((hypercube_dist_eq_hammingDist _ _).trans (hammingDist_eq_card_symmDiff _ _))

/-- The induced subgraph of the Boolean 3-cube with the all-false word deleted. -/
def puncturedCube3 : SimpleGraph {x : Fin 3 → Bool // x ≠ fun _ => false} :=
  (hypercube 3).induce {x | x ≠ fun _ => false}

/-- A good root adjacent to a bad root in an isometrically labelled graph yields an
induced punctured 3-cube whose image contains every ambient shortest walk between its vertices. -/
theorem exists_convex_punctured_cube {α : Type*} [DecidableEq α] (label : V ↪ Finset α)
    (hIso : ∀ x y, G.dist x y = (label x ∆ label y).card)
    {w v : V} (hEdge : G.Adj w v)
    (hGood : RootedQuadrangle G w) (hBad : ¬ RootedQuadrangle G v) :
    ∃ f : puncturedCube3 ↪g G,
      GeodesicallyConvex ((⊤ : G.Subgraph).induce (Set.range f)) := by
  obtain ⟨_, directions, missing, hDim, hMissing, _, _, e, _, hDist, hConvex⟩ :=
    exists_convex_punctured_cube_face label hIso hEdge hGood hBad
  let index := directions.equivFinOfCardEq hDim
  let coord : Fin 3 ↪ α := index.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have coord_mem (i : Fin 3) : coord i ∈ directions := (index.symm i).property
  have translated_subset {s : Finset α} (hs : s ⊆ directions) :
      missing ∆ s ⊆ directions :=
    Finset.symmDiff_subset_union.trans (Finset.union_subset hMissing hs)
  let toOffset (x : {x : Fin 3 → Bool // x ≠ fun _ => false}) :
      ↥(directions.powerset.erase missing) := by
    refine ⟨missing ∆ (trueCoords x.val).map coord, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
    · intro h
      apply x.property
      apply trueCoords.injective
      rw [trueCoords_false, ← Finset.map_eq_empty (f := coord), ← symmDiff_right_inj (a := missing)]
      simpa only [← Finset.bot_eq_empty, symmDiff_bot] using h
    · apply Finset.mem_powerset.mpr (translated_subset ?_)
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact coord_mem j
  have offset_injective : Function.Injective toOffset := by
    intro x y h
    apply Subtype.ext
    apply trueCoords.injective
    apply Finset.map_injective coord
    exact symmDiff_right_inj.mp (congrArg Subtype.val h)
  have offset_surjective : Function.Surjective toOffset := by
    intro s
    let t := missing ∆ s.val
    have ht : t ⊆ directions :=
      translated_subset (Finset.mem_powerset.mp (Finset.mem_erase.mp s.property).2)
    let a := Finset.univ.filter fun i => coord i ∈ t
    have hMap : a.map coord = t := by
      ext i
      simp only [a, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hi
        let j : ↥directions := ⟨i, ht hi⟩
        have hCoord : coord (index j) = i :=
          congrArg Subtype.val (index.symm_apply_apply j)
        exact ⟨index j, by rwa [hCoord], hCoord⟩
    have hOffset : missing ∆ (trueCoords (trueCoords.symm a)).map coord = s.val := by
      rw [Equiv.apply_symm_apply, hMap, symmDiff_symmDiff_cancel_left]
    have hNonzero : trueCoords.symm a ≠ fun _ => false := by
      intro h
      apply (Finset.mem_erase.mp s.property).1
      rw [h, trueCoords_false, Finset.map_empty, ← Finset.bot_eq_empty, symmDiff_bot] at hOffset
      exact hOffset.symm
    exact ⟨⟨trueCoords.symm a, hNonzero⟩, Subtype.ext hOffset⟩
  let f : puncturedCube3 ↪g G :=
    { toFun := fun x => e (toOffset x)
      inj' := e.injective.comp offset_injective
      map_rel_iff' := by
        intro x y
        change G.Adj (e (toOffset x)) (e (toOffset y)) ↔ hammingDist x.val y.val = 1
        rw [← dist_eq_one_iff_adj, hDist]
        change ((missing ∆ (trueCoords x.val).map coord) ∆
          (missing ∆ (trueCoords y.val).map coord)).card = 1 ↔ _
        rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff,
          hammingDist_eq_card_symmDiff]
        simp only [Finset.symmDiff_def, ← Finset.map_sdiff, ← Finset.map_union, Finset.card_map] }
  refine ⟨f, ?_⟩
  have hRange : Set.range f = Set.range e := by
    change Set.range (e ∘ toOffset) = Set.range e
    rw [Set.range_comp, offset_surjective.range_eq, Set.image_univ]
  rwa [hRange]

end D5.S3.Combinatorics.Graph.Distances.YanHypercubeBridge

end

section

/-! The convex obstruction in Yan, Xie, Huang, and Xu's Problem 5.2
(arXiv:2612.06800v1). -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.YanResolution

open SimpleGraph
open MedicoConvexSubgraph (Between GeodesicallyConvex Medico)
open YanCubeFace (RootedQuadrangle)
open YanHypercubeBridge (puncturedCube3)

/-- A finite connected induced-`K₂,₄`-free graph with a medico vertex and a
non-medico vertex has an induced punctured 3-cube or an induced `K₂,₃` whose
image contains every ambient shortest walk between its vertices. -/
theorem exists_convex_punctured_cube_or_k23 {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hMedico : ∃ μ, Medico G μ) (hNonmedian : ∃ r, ¬ Medico G r)
    (hNoK24 : ¬ (completeBipartiteGraph (Fin 2) (Fin 4)).IsIndContained G) :
    (∃ e : puncturedCube3 ↪g G,
      GeodesicallyConvex ((⊤ : G.Subgraph).induce (Set.range e))) ∨
    (∃ e : completeBipartiteGraph (Fin 2) (Fin 3) ↪g G,
      GeodesicallyConvex ((⊤ : G.Subgraph).induce (Set.range e))) := by
  classical
  obtain ⟨μ, hμ⟩ := hMedico
  by_cases hK23 : (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G
  · obtain ⟨e⟩ := hK23
    refine Or.inr ⟨e, ?_⟩
    intro x y hx hy p hp
    apply p.toSubgraph_le_induce_support.trans
    apply Subgraph.induce_mono_right
    intro z hz
    have hzSupport : z ∈ p.support := hz
    have hp₁ := length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hzSupport)
    have hp₂ := length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hzSupport)
    have hBetween : Between G x z y := by
      unfold Between
      rw [← hp₁, ← hp₂, ← Walk.length_append, Walk.take_spec, hp]
    exact YanConvexK23.convex_range_of_induced_k23 hconn hμ hNoK24 e hx hy hBetween
  · obtain ⟨_, label, hIso⟩ :=
      YanHypercubeBridge.exists_finset_labelling_of_medico hconn hμ hK23
    obtain ⟨r, hr⟩ := hNonmedian
    have hBad : ¬ RootedQuadrangle G r := by
      intro hQuad
      apply hr
      intro x y _ _ _
      exact YanModular.existsUnique_median_of_rootedQuadrangle hconn label hIso hQuad x y
    obtain ⟨u, v, huv, hGood, hBad⟩ := YanRooted.exists_adj_good_bad_of_connected hconn
      (YanRooted.rootedQuadrangle_of_medico hμ) hBad
    exact Or.inl (YanHypercubeBridge.exists_convex_punctured_cube label hIso huv hGood hBad)

end D5.S3.Combinatorics.Graph.Distances.YanResolution

end
