/- GID: D5/S3/Geometry/PlanarTriangulation/MeshInterpolation
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal mesh interpolation lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.OptimalMesh

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

theorem affine_map_respects_weights {ι : Type*} [Fintype ι] (p : ι → Point)
    (f : Point →ᵃ[ℝ] ℝ) {w : ι → ℝ} {x : Point}
    (hw : represents p x w) : f x = ∑ i, w i * f (p i) := by
  have hm := Finset.map_affineCombination (Finset.univ : Finset ι) p w hw.2.1 f
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw.2.1,
    Finset.affineCombination_eq_linear_combination _ _ _ hw.2.1,hw.2.2] at hm
  simpa only [Function.comp_apply,smul_eq_mul] using hm

def indexedMesh {ι : Type*} (p : ι → Point) (T : Set (Set Point))
    (S : Finset ι) : Prop := p '' (S : Set ι) ∈ T

theorem unique_mesh_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hg : GeneralPosition (Set.range p))
    (T : Set (Set Point)) (hT : FullMesh (Set.range p) T)
    {x : Point} (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃! w, represents p x w ∧ ∃ S, indexedMesh p T S ∧ supportedOn S w := by
  classical
  obtain ⟨A,hA,hAx⟩ := hT.2.2.1 x hx
  have hAfinite : A.Finite := (Set.finite_range p).subset (hT.1 A hA).1
  let S := ((Set.finite_univ : (Set.univ : Set ι).Finite).subset
    (Set.subset_univ (p ⁻¹' A))).toFinset
  have eS : p '' (S : Set ι) = A := by
    rw [Set.Finite.coe_toFinset, Set.image_preimage_eq_iff]
    exact (hT.1 A hA).1
  obtain ⟨v,hv,hvS⟩ := weights_from_supported_hull p hp S (eS.symm ▸ hAx)
  have hSmesh : indexedMesh p T S := by unfold indexedMesh; rwa [eS]
  refine ⟨v,⟨hv,S,hSmesh,hvS⟩,?_⟩
  rintro w ⟨hw,U,hU,hwU⟩
  have hxU := supported_hull_from_weights p U hw hwU
  have he := hT.2.2.2 _ hA _ hU
  have hxJ : x ∈ convexHull ℝ (p '' ((S ∩ U : Finset ι) : Set ι)) := by
    rw [Finset.coe_inter,Set.image_inter hp,eS,← he]
    exact ⟨hAx,hxU⟩
  obtain ⟨u,hu,huJ⟩ := weights_from_supported_hull p hp (S ∩ U) hxJ
  have same_on_face (V : Finset ι) (hV : indexedMesh p T V)
      (a b : ι → ℝ) (ha : represents p x a) (hb : represents p x b)
      (haV : supportedOn V a) (hbV : supportedOn V b) : a = b := by
    have hAI : AffineIndependent ℝ (fun i : V => p i) :=
      (affineIndepOn_iff_image (k := ℝ) hp.injOn).mpr (hg _ (hT.1 _ hV).1 (hT.1 _ hV).2)
    have sub_sums (f : ι → ℝ) (hf : supportedOn V f) : (∑ j : V, f j) = ∑ j, f j := by
      rw [univ_eq_attach,sum_attach,sum_subset (subset_univ V) (fun i _ hi => hf i hi)]
    have sub_vec (f : ι → ℝ) (hf : supportedOn V f) : (∑ j : V, f j • p j) = ∑ j, f j • p j := by
      let g (i : ι) : Point := f i • p i
      change (∑ j : V, g j) = ∑ j, g j
      rw [univ_eq_attach,sum_attach]
      exact sum_subset (subset_univ V) (fun i _ hi => by simp [g,hf i hi])
    have hsum : (∑ j : V, a j) = ∑ j : V, b j := by rw [sub_sums a haV,sub_sums b hbV,ha.2.1,hb.2.1]
    have hvec : (∑ j : V, a j • p j) = ∑ j : V, b j • p j := by rw [sub_vec a haV,sub_vec b hbV,ha.2.2,hb.2.2]
    funext i
    by_cases hi : i ∈ V
    · exact hAI.eq_of_sum_eq_sum hsum hvec ⟨i,hi⟩ (Finset.mem_univ _)
    · rw [haV i hi,hbV i hi]
  have hs1 : supportedOn S u := fun i hi => huJ i (fun hm => hi (Finset.mem_inter.mp hm).1)
  have hs2 : supportedOn U u := fun i hi => huJ i (fun hm => hi (Finset.mem_inter.mp hm).2)
  exact (same_on_face U hU w u hw hu hwU hs2).trans
    (same_on_face S (hSmesh) u v hu hv hs1 hvS)

end D5.S3.Geometry.PlanarTriangulation
