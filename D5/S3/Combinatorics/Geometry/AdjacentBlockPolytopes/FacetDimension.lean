/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Retained-edge and coordinate supporting faces have codimension one. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.RetainedEdges
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Affine dimensions of the faces certified by strict slack in the other inequalities. -/

set_option autoImplicit false

open Set AffineSubspace

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

variable {m a : ℕ}

private theorem span_direction_of_open_slice {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : V →L[ℝ] ℝ) {S U : Set V} (hU : IsOpen U)
    {x : V} (hx : x ∈ U) (hS : S ⊆ {y | L y = L x})
    (hsub : U ∩ {y | L y = L x} ⊆ S) :
    (affineSpan ℝ S).direction = L.toLinearMap.ker := by
  apply le_antisymm
  · rw [← AffineSubspace.direction_mk' x L.toLinearMap.ker]
    apply AffineSubspace.direction_le
    apply affineSpan_le.mpr
    intro y hy
    have hh : L y = L x := hS hy
    simpa [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub] using
      sub_eq_zero.mpr hh
  · intro v hv
    have hv₀ : L v = 0 := hv
    have hopen : IsOpen ((fun t : ℝ => x + t • v) ⁻¹' U) :=
      hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hzero : (0 : ℝ) ∈ (fun t : ℝ => x + t • v) ⁻¹' U := by simpa using hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
    let t := ε / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have hnear : x + t • v ∈ U := hball (by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
      dsimp [t]
      linarith)
    have hlevel : L (x + t • v) = L x := by simp [map_add, map_smul, hv₀]
    have hsx : x ∈ affineSpan ℝ S := subset_affineSpan ℝ S (hsub ⟨hx, rfl⟩)
    have hsy : x + t • v ∈ affineSpan ℝ S :=
      subset_affineSpan ℝ S (hsub ⟨hnear, hlevel⟩)
    have hvec := AffineSubspace.vsub_mem_direction hsy hsx
    rw [vsub_eq_sub, add_sub_cancel_left] at hvec
    exact (Submodule.smul_mem_iff _ ht.ne').mp hvec

private theorem facet_rank {S U : Set (Fin (m * a) → ℝ)}
    (L : (Fin (m * a) → ℝ) →L[ℝ] ℝ) (hL : Function.Surjective L)
    (hU : IsOpen U) {x : Fin (m * a) → ℝ} (hx : x ∈ U) (hS : S ⊆ {y | L y = L x})
    (hsub : U ∩ {y | L y = L x} ⊆ S) :
    Module.finrank ℝ (affineSpan ℝ S).direction + 1 = m * a := by
  rw [span_direction_of_open_slice L hU hx hS hsub]
  have hne : L.toLinearMap ≠ 0 := by
    obtain ⟨v, hv⟩ := hL 1
    intro h
    have hz : L v = 0 := LinearMap.congr_fun h v
    rw [hz] at hv
    exact zero_ne_one hv
  rw [Module.Dual.finrank_ker_add_one_of_ne_zero hne, Module.finrank_fin_fun]

private theorem isOpen_slack (g : Shape m) (b : Fin m → ℝ)
    (J : Set (Fin (m * a))) (E : Set (Fin m)) :
    IsOpen {y : Fin (m * a) → ℝ | (∀ j ∈ J, 0 < y j) ∧
      ∀ e ∈ E, g.Active e → edgeSum y e < b e} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_apply j)
  · refine isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => ?_
    simpa only [edgeForm_apply] using isOpen_lt (edgeForm (a := a) e).continuous
      (continuous_const (y := b e))

/-- A retained edge cuts out a supporting face of codimension one. -/
theorem retained_face_finrank (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {e : Fin m} (he : Retained g b e) :
    Module.finrank ℝ (affineSpan ℝ
      {y ∈ polytope g b a | edgeSum y e = b e}).direction + 1 = m * a := by
  obtain ⟨x, hx, hxe, hxs⟩ := (retained_iff_strict_edge_point g ha hb he.1).mp he
  let U : Set (Fin (m * a) → ℝ) :=
    {y | (∀ j ∈ (Set.univ : Set (Fin (m * a))), 0 < y j) ∧
      ∀ f ∈ ({e}ᶜ : Set (Fin m)), g.Active f → edgeSum y f < b f}
  refine facet_rank (U := U) (x := x) (edgeForm e) (edgeForm_surjective g ha e)
    (isOpen_slack g b Set.univ {e}ᶜ) ⟨fun j _ => hx j, fun f hf hactive => hxs f hactive hf⟩ ?_ ?_
  · intro y hy
    simpa only [mem_ofPred_eq, edgeForm_apply, hxe] using hy.2
  · rintro y ⟨⟨hy, hs⟩, heq⟩
    have hye : edgeSum y e = b e := by simpa only [mem_ofPred_eq, edgeForm_apply, hxe] using heq
    refine ⟨⟨fun i => (hy i (mem_univ _)).le, fun f hf => ?_⟩, hye⟩
    by_cases hef : f = e
    · subst f
      exact hye.le
    · exact (hs f hef hf).le

/-- Each coordinate nonnegativity inequality cuts out a face of codimension one. -/
theorem coordinate_face_finrank (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (i : Fin (m * a)) :
    Module.finrank ℝ (affineSpan ℝ
      {y ∈ polytope g b a | y i = 0}).direction + 1 = m * a := by
  classical
  obtain ⟨δ, hδ, hsmall⟩ := exists_small g hb
  let s : ℝ := δ / (4 * a)
  have hpos : 0 < s := by dsimp [s]; positivity
  let x (j : Fin (m * a)) : ℝ := if j = i then 0 else s
  have hxi : x i = 0 := by simp [x]
  let U : Set (Fin (m * a) → ℝ) :=
    {y | (∀ j ∈ ({i}ᶜ : Set (Fin (m * a))), 0 < y j) ∧
      ∀ f ∈ (Set.univ : Set (Fin m)), g.Active f → edgeSum y f < b f}
  have hx : x ∈ U := by
    refine ⟨fun j hj => ?_, fun f _ hf => ?_⟩
    · have hn : j ≠ i := hj
      simpa [x, hn] using hpos
    · have hxle : edgeSum x f ≤ edgeSum (fun _ => s) f :=
        Finset.sum_le_sum fun j _ => by by_cases h : j = i <;> simp [x, h, hpos.le]
      have hs : edgeSum (fun _ : Fin (m * a) => s) f = δ / 2 := by
        rw [edgeSum_const g, nsmul_eq_mul]
        dsimp [s]
        push_cast
        have ha' : (a : ℝ) ≠ 0 := by positivity
        field_simp <;> norm_num
      rw [hs] at hxle
      exact hxle.trans_lt ((by linarith : δ / 2 < δ).trans_le (hsmall f hf))
  refine facet_rank (U := U) (x := x) (ContinuousLinearMap.proj i)
    (fun r => ⟨fun _ => r, rfl⟩) (isOpen_slack g b {i}ᶜ Set.univ) hx ?_ ?_
  · intro y hy
    change y i = x i
    exact hy.2.trans hxi.symm
  · rintro y ⟨⟨hy, hs⟩, heq⟩
    change y i = x i at heq
    rw [hxi] at heq
    refine ⟨⟨fun j => ?_, fun f hf => (hs f (mem_univ _) hf).le⟩, heq⟩
    by_cases hji : j = i
    · subst j
      exact heq.ge
    · exact (hy j hji).le

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
