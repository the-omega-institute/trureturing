/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/ImprovingFlip
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unsupported meshes admit height-decreasing flips toward the unique lower triangulation. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.FlipHeight
import D5.S3.Geometry.PlanarTriangulation.Descent.PartialOrderDescent

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

def HeightImproves {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (U T : Mesh (range p)) : Prop :=
  (∀ x ∈ convexHull ℝ (range p), meshHeight p hp hgp h U x ≤ meshHeight p hp hgp h T x) ∧
  ∃ x ∈ convexHull ℝ (range p), meshHeight p hp hgp h U x < meshHeight p hp hgp h T x

theorem unsupported_mesh_has_improving_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (T : Mesh (range p))
    (hexp : ∀ j w, represents p (p j) w → h j ≤ ∑ i, w i * h i)
    (hn : ¬ globallySupported p h T) :
    ∃ U : Mesh (range p), DiagonalFlip (range p) T.val U.val ∧ HeightImproves p hp hgp h U T := by
  classical
  obtain ⟨A,B,f,g,x,y,s,t,r,hA,hB,_,hX,hTf,hTg,hs,_,hr,_,_,hslt,hrlt⟩ :=
    unsupported_mesh_has_bend p hp hgp h T hn
  obtain ⟨q,hq,hqunion,hAe,hBe⟩ := two_triangles_as_omissions
    (T.property.1 A hA).2 (T.property.1 B hB).2 hX
  have hqsub : range q ⊆ range p :=
    hqunion ▸ union_subset (T.property.1 A hA).1 (T.property.1 B hB).1
  have hmem (i : Fin 4) : q i ∈ range p := hqsub (mem_range_self i)
  let e0 (i : Fin 4) := (hmem i).choose
  have heq (i : Fin 4) : p (e0 i) = q i := (hmem i).choose_spec
  let e : Fin 4 ↪ ι := ⟨e0,fun i j he => hq ((heq i).symm.trans ((congrArg p he).trans (heq j)))⟩
  have hqe : p ∘ e = q := funext heq
  have he (i : Fin 4) : p (e i) = q i := heq i
  have hqA (i : Fin 4) (hi : i ≠ 0) : q i ∈ A := by
    rw [hAe]
    exact ⟨mem_range_self i,fun he => hi (hq he)⟩
  have hqB (i : Fin 4) (hi : i ≠ 1) : q i ∈ B := by
    rw [hBe]
    exact ⟨mem_range_self i,fun he => hi (hq he)⟩
  have hf (i : Fin 4) (hi : i ≠ 0) : f (q i) = h (e i) := by
    rw [← hTf (subset_convexHull ℝ A (hqA i hi)),← heq,meshHeight_at_vertex]
    rfl
  have hg (i : Fin 4) (hi : i ≠ 1) : g (q i) = h (e i) := by
    rw [← hTg (subset_convexHull ℝ B (hqB i hi)),← heq,meshHeight_at_vertex]
    rfl
  have hs' : AffineMap.lineMap x y s ∈ convexHull ℝ (range q \ {q 0}) := hAe ▸ hs
  have hr' : AffineMap.lineMap x y r ∈ convexHull ℝ (range q \ {q 1}) := hBe ▸ hr
  have h1 := bend_vertex_inequality q f g (a := 0) (b := 1)
    (fun i hi hj => (hf i hi).trans (hg i hj).symm) hs' hslt
  have h0 := bend_vertex_inequality q g f (a := 1) (b := 0)
    (fun i hi hj => (hg i hi).trans (hf i hj).symm) hr' hrlt
  rw [hf 1 (by decide)] at h1
  rw [hg 0 (by decide)] at h0
  let last (i : Fin 3) := q i.succ
  have hlast : Function.Injective last := hq.comp (Fin.succ_injective 3)
  have hlastRange : range last = A := by
    rw [hAe]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨mem_range_self i.succ, fun he => i.succ_ne_zero (hq he)⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      refine Fin.cases ?_ (fun j => ?_) i hi
      · intro h; exact (h rfl).elim
      · intro _; exact ⟨j, rfl⟩
  let onFace : Fin 3 ↪ A :=
    ⟨fun i => ⟨last i, hlastRange ▸ mem_range_self i⟩,
      fun _ _ eq => hlast (congrArg Subtype.val eq)⟩
  have hAI : AffineIndependent ℝ last :=
    (hgp A (T.property.1 A hA).1 (T.property.1 A hA).2).comp_embedding onFace
  have hexp' (j : Fin 4) (w : Fin 4 → ℝ) (hw : represents q (q j) w) :
      h (e j) ≤ ∑ i, w i * h (e i) := by
    apply exposed_under_embedding e p h hexp j w
    rw [hqe,he j]
    exact hw
  obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := lower_crossing_of_bend q hAI (fun i => h (e i)) f g hf hg h0 h1 hexp'
  have hcross : (openSegment ℝ (p (e 0)) (p (e 1)) ∩
      openSegment ℝ (p (e 2)) (p (e 3))).Nonempty := by simpa only [he] using hc
  have hA' : range (p ∘ e) \ {p (e 0)} ∈ T.val := by rwa [hqe, he, ← hAe]
  have hB' : range (p ∘ e) \ {p (e 1)} ∈ T.val := by rwa [hqe, he, ← hBe]
  have hTf' : EqOn (meshHeight p hp hgp h T) f
      (convexHull ℝ (range (p ∘ e) \ {p (e 0)})) := by rwa [hqe, he, ← hAe]
  obtain ⟨U, hTU, _, hweak, hstrict⟩ :=
    flip_lowers_interpolant p hp hgp h T e f (heq 0 ▸ h0) hcross hA' hB' hTf'
  have hpatch : (interior (convexHull ℝ (range (p ∘ e)))).Nonempty := by
    have htriangle := triangle_full_dimensional hgp
      (T.property.1 _ hA').1 (T.property.1 _ hA').2
    exact htriangle.mono (interior_mono (convexHull_mono Set.sdiff_subset))
  obtain ⟨z, hz⟩ := hpatch
  have hsub : range (p ∘ e) ⊆ range p := by
    rw [hqe]
    exact hqsub
  exact ⟨U, hTU, fun x _ => hweak x, z, convexHull_mono hsub (interior_subset hz),
    (hstrict z).mpr hz⟩

/-- Every full triangulation can be improved towards the unique lower
    triangulation, giving connectivity of the flip graph. -/
theorem meshes_connected {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ)
    (hg : GeneralHeights p h)
    (hexp : ∀ j w, represents p (p j) w → h j ≤ ∑ i, w i * h i)
    (A B : Mesh (range p)) : Relation.ReflTransGen Flip A B := by
  apply flip_graph_connected_of_unique_minimum (finite_range p) (HeightImproves p hp hgp h) _ _ _ A B
  · rintro X ⟨_,x,_,hx⟩
    exact lt_irrefl _ hx
  · rintro X Y Z ⟨hXYweak,x,hx,hXYstrict⟩ ⟨hYZweak,_,_,_⟩
    exact ⟨fun w hw => (hXYweak w hw).trans (hYZweak w hw),
      x,hx,hXYstrict.trans_le (hYZweak x hx)⟩
  · intro X Y hX hY
    have gs (T : Mesh (range p)) (hT : ∀ C, Flip T C → ¬ HeightImproves p hp hgp h C T) :
        globallySupported p h T := by
      by_contra hn
      obtain ⟨U,hTU,himp⟩ := unsupported_mesh_has_improving_flip p hp hgp h T hexp hn
      exact hT U (Or.inl hTU) himp
    have all_indep (S : Finset ι) (hS : S.card ≤ 3) :
        AffineIndependent ℝ (fun i : S => p i) :=
      affineIndependent_small p S hp.injOn
        (fun Q hQ => hgp Q (hQ.trans (image_subset_range _ _))) hS
    exact Subtype.ext
      (mesh_unique_of_support p hp h hg all_indep X.property Y.property (gs X hX) (gs Y hY))

end D5.S3.Geometry.PlanarTriangulation
