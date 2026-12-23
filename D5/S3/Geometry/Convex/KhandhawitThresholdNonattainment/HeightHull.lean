/- GID: D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/HeightHull
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/KhandhawitThresholdNonattainment/HeightHull
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equality of the determinant-height area bound determines the normalized hull. -/

import D5.S3.Analytic.Torsion.PlanarFanPolynomialApproximation
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

namespace D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment

noncomputable section

namespace HeightHull

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

private abbrev Plane := ℝ × ℝ

def area (K : Set Plane) : ℝ := (volume : Measure Plane).real K

private def det (x y : Plane) : ℝ := x.1 * y.2 - x.2 * y.1

private def height (u v x : Plane) : ℝ := det (v - u) (x - u)

private def triangle (u v w : Plane) : Set Plane := convexHull ℝ {u, v, w}

/-- Actual Lebesgue area in product coordinates, including degenerate triangles. -/
private theorem triangle_area (u v w : Plane) : area (triangle u v w) = |height u v w| / 2 := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let a : ℂ := ⟨(v - u).1, (v - u).2⟩
  let b : ℂ := ⟨(w - u).1, (w - u).2⟩
  let S : Set ℂ := convexHull ℝ {0, a, b}
  let T : Set Plane := triangle 0 (v - u) (w - u)
  have himage : Complex.measurableEquivRealProd '' S = T := by
    change Complex.equivRealProdLm.toLinearMap '' convexHull ℝ {0, a, b} =
      convexHull ℝ {0, v - u, w - u}
    rw [LinearMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, map_zero]
    rfl
  have hpre : Complex.measurableEquivRealProd ⁻¹' T = S := by
    rw [← himage, Set.preimage_image_eq _ Complex.measurableEquivRealProd.injective]
  have hvol := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv T
  rw [hpre] at hvol
  have htranslate : (fun x : Plane => u + x) '' T = triangle u v w := by
    change (AffineEquiv.constVAdd ℝ Plane u).toAffineMap ''
        convexHull ℝ {0, v - u, w - u} = convexHull ℝ {u, v, w}
    rw [AffineMap.image_convexHull]
    simp [vadd_eq_add, add_comm u]
  have htranslated : volume (triangle u v w) = volume T := by
    rw [← htranslate, image_add_left, measure_preimage_add]
  rw [area, measureReal_def, htranslated, ← hvol]
  change (volume (convexHull ℝ {0, a, b})).toReal = _
  rw [D5.S3.Analytic.Torsion.PlanarFanPolynomialApproximation.triangle_volume,
    ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (by norm_num))]
  rfl

private def detForm (d : Plane) : Plane →ₗ[ℝ] ℝ :=
  d.1 • LinearMap.snd ℝ ℝ ℝ - d.2 • LinearMap.fst ℝ ℝ ℝ

@[simp] private theorem detForm_apply (d x : Plane) : detForm d x = det d x := rfl

private theorem height_eq (u v x : Plane) :
    height u v x = detForm (v - u) x - detForm (v - u) u := by
  rw [← map_sub]
  rfl

@[simp] private theorem height_base_left (u v : Plane) : height u v u = 0 := by
  simp [height, det]

@[simp] private theorem height_base_right (u v : Plane) : height u v v = 0 := by
  simp [height, det, mul_comm]

/-- A linear determinant height bound on generators holds throughout their hull. -/
private theorem height_nonpos_of_hull {S : Set Plane} {u v : Plane}
    (h : ∀ x ∈ S, height u v x ≤ 0) {x : Plane} (hx : x ∈ convexHull ℝ S) :
    height u v x ≤ 0 := by
  rw [height_eq, sub_nonpos]
  apply convexHull_min (t := {y | detForm (v-u) y ≤ detForm (v-u) u}) _
      (convex_halfSpace_le (detForm (v-u)).isLinear _) hx
  intro y hy
  exact sub_nonpos.mp (by rw [← height_eq]; exact h y hy)

private theorem height_nonneg_of_hull {S : Set Plane} {u v : Plane}
    (h : ∀ x ∈ S, 0 ≤ height u v x) {x : Plane} (hx : x ∈ convexHull ℝ S) :
    0 ≤ height u v x := by
  rw [height_eq, sub_nonneg]
  apply convexHull_min (t := {y | detForm (v-u) u ≤ detForm (v-u) y}) _
      (convex_halfSpace_ge (detForm (v-u)).isLinear _) hx
  intro y hy
  exact sub_nonneg.mp (by rw [← height_eq]; exact h y hy)

private theorem triangle_compact (u v w : Plane) : IsCompact (triangle u v w) :=
  ((Set.finite_singleton w).insert v |>.insert u).isCompact_convexHull ℝ

private theorem triangle_subset {K : Set Plane} (hK : Convex ℝ K)
    {u v w : Plane} (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) : triangle u v w ⊆ K := by
  apply convexHull_min _ hK
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- A proper affine baseline has zero Lebesgue area. -/
private theorem baseline_null {u v : Plane} (huv : v ≠ u) :
    volume {x : Plane | height u v x = 0} = 0 := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let f := detForm (v-u)
  have hker : f.ker ≠ ⊤ := by
    intro htop
    have hz (x : Plane) : f x = 0 := LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
    have hx := hz (0, 1)
    have hy := hz (1, 0)
    change (v.1-u.1)*1 - (v.2-u.2)*0 = 0 at hx
    change (v.1-u.1)*0 - (v.2-u.2)*1 = 0 at hy
    exact huv (Prod.ext (by linarith) (by linarith))
  have hset : {x : Plane | height u v x = 0} = (fun x : Plane => x + u) '' (f.ker : Set Plane) := by
    ext x
    constructor
    · intro hx
      exact ⟨x-u, hx, sub_add_cancel _ _⟩
    · rintro ⟨y, hy, rfl⟩
      change f (y+u-u) = 0
      rw [add_sub_cancel_right]
      exact hy
  rw [hset, image_add_right, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume f.ker hker

/-- Opposite closed half-planes meet along a null set, even with a collinear apex. -/
private theorem opposite_triangle_union_area {u v p q : Plane} (huv : v ≠ u)
    (hp : height u v p ≤ 0) (hq : 0 ≤ height u v q) :
    area (triangle u v p ∪ triangle u v q) = (height u v q - height u v p) / 2 := by
  have hleft {x : Plane} (hx : x ∈ triangle u v p) : height u v x ≤ 0 := by
    apply height_nonpos_of_hull _ hx
    intro y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> simp_all
  have hright {x : Plane} (hx : x ∈ triangle u v q) : 0 ≤ height u v x := by
    apply height_nonneg_of_hull _ hx
    intro y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> simp_all
  have hnull : volume (triangle u v p ∩ triangle u v q) = 0 :=
    measure_mono_null (fun _ hx => le_antisymm (hleft hx.1) (hright hx.2)) (baseline_null huv)
  have hsum := measureReal_union_add_inter (μ := (volume : Measure Plane))
    (triangle_compact u v q).isClosed.measurableSet (triangle_compact u v p).measure_lt_top.ne
    (triangle_compact u v q).measure_lt_top.ne
  change area (triangle u v p ∪ triangle u v q) + area (triangle u v p ∩ triangle u v q) =
    area (triangle u v p) + area (triangle u v q) at hsum
  have hzero : area (triangle u v p ∩ triangle u v q) = 0 := by simp [area, measureReal_def, hnull]
  rw [hzero, add_zero, triangle_area, triangle_area, abs_of_nonpos hp, abs_of_nonneg hq] at hsum
  linarith

/-- A closed subset of a compact convex body with full interior and equal area exhausts it. -/
private theorem eq_of_closed_subset_of_equal_area {K U : Set Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hU : IsClosed U) (hsub : U ⊆ K) (heq : area K = area U) : K = U := by
  have hfinite : volume K ≠ ∞ := hK.measure_lt_top.ne
  have hdiff : (volume : Measure Plane).real (K \ U) = 0 := by
    rw [measureReal_sdiff hsub hU.measurableSet hfinite]
    exact sub_eq_zero.mpr heq
  have hnull : volume (K \ U) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset hfinite)).mp hdiff
  have hinside : interior K ⊆ U := by
    intro p hp
    by_contra hpu
    have hopen : IsOpen (interior K \ U) := isOpen_interior.sdiff hU
    have hne : (interior (interior K \ U)).Nonempty := by
      rw [hopen.interior_eq]
      exact ⟨p, hp, hpu⟩
    have hpos := measure_pos_of_nonempty_interior (μ := (volume : Measure Plane)) hne
    have hle : volume (interior K \ U) ≤ volume (K \ U) :=
      measure_mono fun _ hx => ⟨interior_subset hx.1, hx.2⟩
    rw [hnull] at hle
    exact (not_lt_of_ge hle) hpos
  have hclosure := closure_minimal hinside hU
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint, hK.isClosed.closure_eq]
    at hclosure
  exact hclosure.antisymm hsub

/-- The height difference equals the area lower bound only if the actual apices are on
opposite closed sides and their two triangles exhaust the body. -/
private theorem height_triangles_eq {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) {u v p q : Plane}
    (hu : u ∈ K) (hv : v ∈ K) (hp : p ∈ K) (hq : q ∈ K)
    (hspan : height u v p < height u v q)
    (heq : area K = (height u v q - height u v p) / 2) :
    height u v p ≤ 0 ∧ 0 ≤ height u v q ∧ K = triangle u v p ∪ triangle u v q := by
  have hP := triangle_subset hconv hu hv hp
  have hQ := triangle_subset hconv hu hv hq
  have hpa : area (triangle u v p) ≤ area K := measureReal_mono hP hK.measure_lt_top.ne
  have hqa : area (triangle u v q) ≤ area K := measureReal_mono hQ hK.measure_lt_top.ne
  rw [triangle_area, heq] at hpa hqa
  -- Compare each triangle separately before adding their areas.
  have hneg : height u v p ≤ 0 := by linarith [le_abs_self (height u v q)]
  have hpos : 0 ≤ height u v q := by linarith [neg_le_abs (height u v p)]
  have huv : v ≠ u := by
    rintro rfl
    simp [height, det] at hspan
  have hUarea := opposite_triangle_union_area huv hneg hpos
  refine ⟨hneg, hpos, eq_of_closed_subset_of_equal_area hK hconv hint ?_ (union_subset hP hQ) ?_⟩
  · exact (triangle_compact u v p).isClosed.union (triangle_compact u v q).isClosed
  · exact heq.trans hUarea.symm

/-- The actual four-generator hull, with no prior sign or polygon-order assumptions. -/
private theorem height_hull_eq {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) {u v p q : Plane}
    (hu : u ∈ K) (hv : v ∈ K) (hp : p ∈ K) (hq : q ∈ K)
    (hspan : height u v p < height u v q)
    (heq : area K = (height u v q - height u v p) / 2) :
    height u v p ≤ 0 ∧ 0 ≤ height u v q ∧ K = convexHull ℝ {u, v, p, q} := by
  obtain ⟨hneg, hpos, hU⟩ := height_triangles_eq hK hconv hint hu hv hp hq hspan heq
  refine ⟨hneg, hpos, Subset.antisymm ?_ ?_⟩
  · rw [hU]
    apply union_subset <;> apply convexHull_mono <;> intro x hx <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢ <;>
      rcases hx with rfl | rfl | rfl <;> simp
  · apply convexHull_min _ hconv
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- The positive-width rectangle premise supplies the required full interior. -/
private theorem interior_nonempty_of_rectangle {K : Set Plane} {r t a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR : Icc r (r+a) ×ˢ Icc t (t+b) ⊆ K) :
    (interior K).Nonempty := by
  apply Set.Nonempty.mono (interior_mono hR)
  rw [interior_prod_eq, interior_Icc, interior_Icc]
  exact ⟨(r+a/2,t+b/2), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Direct supplier for the area-contact theorem in product coordinates. -/
private theorem height_hull_eq_of_rectangle {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    {r t a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : Icc r (r+a) ×ˢ Icc t (t+b) ⊆ K)
    {u v p q : Plane} (hu : u ∈ K) (hv : v ∈ K) (hp : p ∈ K) (hq : q ∈ K)
    (hspan : height u v p < height u v q)
    (heq : area K = (height u v q - height u v p) / 2) :
    height u v p ≤ 0 ∧ 0 ≤ height u v q ∧ K = convexHull ℝ {u, v, p, q} :=
  height_hull_eq hK hconv (interior_nonempty_of_rectangle ha hb hR) hu hv hp hq hspan heq

@[simp] private theorem height_zero_left (v x : Plane) : height 0 v x = det v x := by
  simp [height]

/-- The source triangle increments give the actual determinant height difference. -/
private theorem normalized_height_span (θ φ : ℝ) (p : Plane) :
    let δ := φ - θ
    let B : Plane := (Real.cos φ, -Real.sin φ)
    let q : Plane := (p.1 + (Real.cos δ + Real.sqrt 3 * Real.sin δ) / 4,
      p.2 + (Real.sqrt 3 * Real.cos δ - Real.sin δ) / 4)
    det B q - det B p = Real.cos (Real.pi / 6 - θ) / 2 := by
  dsimp [det]
  calc
    _ = (Real.sqrt 3 * (Real.cos φ * Real.cos (φ - θ) + Real.sin φ * Real.sin (φ - θ)) +
        (Real.sin φ * Real.cos (φ - θ) - Real.cos φ * Real.sin (φ - θ))) / 4 := by ring
    _ = (Real.sqrt 3 * Real.cos θ + Real.sin θ) / 4 := by
      rw [← Real.cos_sub, ← Real.sin_sub, show φ - (φ - θ) = θ by ring]
    _ = _ := by
      rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
      ring

/-- Height equality determines the hull of the two segment endpoints and two triangle vertices. -/
theorem normalized_height_hull_eq (a θ φ : ℝ) (T₁ : Plane) (r t : ℝ) (K : Set Plane)
    (ha₀ : 15 / 32 < a) (ha₁ : a < 1 / 2)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 12)
    (hK : IsCompact K) (hconv : Convex ℝ K) :
    let δ := φ - θ
    let s := Real.sin φ
    let c := Real.cos φ
    let D := Real.sin δ
    let C := Real.cos δ
    let k := Real.sqrt 3
    let b := (1 - a) / 2
    let L₁ : Plane := (0, 0)
    let L₂ : Plane := (c, -s)
    let T₂ : Plane := (T₁.1 + C / 2, T₁.2 - D / 2)
    let T₃ : Plane := (T₁.1 + (C + k * D) / 4, T₁.2 + (k * C - D) / 4)
    L₁ ∈ K → L₂ ∈ K →
    convexHull ℝ {T₁, T₂, T₃} ⊆ K →
    {x : Plane | r ≤ x.1 ∧ x.1 ≤ r + a ∧ t ≤ x.2 ∧ x.2 ≤ t + b} ⊆ K →
    area K = (a * s + b * c) / 2 →
    a * s + b * c = Real.cos (Real.pi / 6 - θ) / 2 →
    K = convexHull ℝ {L₁, L₂, T₁, T₃} := by
  intro δ s c D C k b L₁ L₂ T₂ T₃ hL₁ hL₂ hT hR hArea hscalar
  have hT₁ : T₁ ∈ K := hT (subset_convexHull ℝ _ (by simp))
  have hT₃ : T₃ ∈ K := hT (subset_convexHull ℝ _ (by simp))
  have ha : 0 < a := by linarith only [ha₀]
  have hb : 0 < b := by dsimp [b]; linarith only [ha₁]
  have hrect : Icc r (r+a) ×ˢ Icc t (t+b) ⊆ K := by
    intro x hx
    exact hR ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  have hΔ : det L₂ T₃ - det L₂ T₁ = Real.cos (Real.pi / 6 - θ) / 2 :=
    normalized_height_span θ φ T₁
  have hcos : 0 < Real.cos (Real.pi / 6 - θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hspan : height L₁ L₂ T₁ < height L₁ L₂ T₃ := by
    change height 0 L₂ T₁ < height 0 L₂ T₃
    simp only [height_zero_left]
    linarith
  have heq : area K = (height L₁ L₂ T₃ - height L₁ L₂ T₁) / 2 := by
    change area K = (height 0 L₂ T₃ - height 0 L₂ T₁) / 2
    rw [height_zero_left, height_zero_left, hΔ, hArea, hscalar]
  exact (height_hull_eq_of_rectangle hK hconv ha hb hrect hL₁ hL₂ hT₁ hT₃ hspan heq).2.2

end HeightHull

end

end D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment
