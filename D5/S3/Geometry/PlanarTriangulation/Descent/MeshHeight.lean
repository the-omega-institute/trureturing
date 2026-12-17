/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/MeshHeight
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal mesh height lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.PartialOrderDescent
import Mathlib.Topology.LocallyFinite

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

theorem affine_map_respects_weights {ι : Type*} [Fintype ι] (p : ι → Point)
    (f : Point →ᵃ[ℝ] ℝ) {w : ι → ℝ} {x : Point}
    (hw : represents p x w) : f x = ∑ i, w i * f (p i) := by
  have hm := Finset.map_affineCombination (Finset.univ : Finset ι) p w hw.2.1 f
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw.2.1,
    Finset.affineCombination_eq_linear_combination _ _ _ hw.2.1,hw.2.2] at hm
  simpa only [Function.comp_apply,smul_eq_mul] using hm

private theorem sum_affine_apply {ι : Type*} {s : Finset ι}
    (f : ι → Point →ᵃ[ℝ] ℝ) (x : Point) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, AffineMap.coe_add, Pi.add_apply, ih]

/-- The heights at a noncollinear triple determine an affine plane. -/
theorem exists_face_plane {ι : Type*} [DecidableEq ι] (p : ι → Point)
    (h : ι → ℝ) (S : Finset ι) (hS : S.card = 3)
    (hind : AffineIndependent ℝ (fun i : S => p i)) :
    ∃ f : Point →ᵃ[ℝ] ℝ, ∀ i ∈ S, f (p i) = h i := by
  classical
  have htop := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simpa [Point,Module.finrank_fintype_fun_eq_card] using hS)
  let b : AffineBasis S ℝ Point := ⟨fun i => p i,hind,htop⟩
  refine ⟨∑ i : S, h i • b.coord i, fun i hi => ?_⟩
  rw [sum_affine_apply]
  simp only [AffineMap.coe_smul,Pi.smul_apply,smul_eq_mul]
  rw [show p i = b ⟨i,hi⟩ from rfl]
  simp [AffineBasis.coord_apply]

noncomputable def meshHeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p))
    (h : ι → ℝ) (T : Mesh (range p)) (x : Point) : ℝ := by
  classical
  exact if hx : x ∈ convexHull ℝ (range p) then
    ∑ i, (unique_mesh_weights p hp hgp T T.property hx).choose i * h i
  else 0

theorem meshHeight_of_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (T : Mesh (range p))
    (S : Finset ι) (hS : indexedMesh p T S)
    {x : Point} {w : ι → ℝ} (hw : represents p x w) (hwS : supportedOn S w) :
    meshHeight p hp hgp h T x = ∑ i, w i * h i := by
  classical
  have hx : x ∈ convexHull ℝ (range p) :=
    (convexHull_mono (image_subset_range _ _)) (supported_hull_from_weights p S hw hwS)
  unfold meshHeight
  rw [dite_eq_left hx]
  rw [(unique_mesh_weights p hp hgp T T.property hx).choose_spec.2 w ⟨hw,S,hS,hwS⟩]

theorem meshHeight_eq_face_plane {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (T : Mesh (range p))
    (S : Finset ι) (hS : indexedMesh p T S) (f : Point →ᵃ[ℝ] ℝ)
    (hf : ∀ i ∈ S, f (p i) = h i) :
    EqOn (meshHeight p hp hgp h T) f (convexHull ℝ (p '' (S : Set ι))) := by
  intro x hx
  obtain ⟨w,hw,hws⟩ := weights_from_supported_hull p hp S hx
  rw [meshHeight_of_weights p hp hgp h T S hS hw hws,affine_map_respects_weights p f hw]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [hf i hi]
  · rw [hws i hi,zero_mul,zero_mul]

theorem meshHeight_at_vertex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (T : Mesh (range p)) (i : ι) :
    meshHeight p hp hgp h T (p i) = h i := by
  classical
  obtain ⟨A,hA,hiA⟩ := T.property.2.1 (p i) (mem_range_self i)
  let S := univ.filter fun j => p j ∈ A
  have hEq : p '' (S : Set ι) = A := by
    have hpre : (S : Set ι) = p ⁻¹' A := by ext j; simp [S]
    rw [hpre]
    exact image_preimage_eq_of_subset (T.property.1 A hA).1
  let w (j : ι) := if j = i then (1 : ℝ) else 0
  have hw : represents p (p i) w := by
    refine ⟨fun j => by dsimp [w]; split <;> norm_num, by simp [w], ?_⟩
    simp only [w,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hws : supportedOn S w := by
    intro j hj
    refine ite_eq_right (fun e => hj ?_)
    subst j
    exact mem_filter.mpr ⟨mem_univ _,hiA⟩
  have hs : indexedMesh p T S := by unfold indexedMesh; rwa [hEq]
  rw [meshHeight_of_weights p hp hgp h T S hs hw hws]
  simp [w]

end D5.S3.Geometry.PlanarTriangulation
