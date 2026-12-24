/- GID: D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Measure-preserving rectangle coordinates and fixed-segment isometries describe the physical angle lifts. -/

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

namespace Placement

open Set MeasureTheory
open scoped ComplexConjugate

/-- The unit direction of a counterclockwise angle in the physical Euclidean plane. -/
private def direction (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem direction_add (x y : ℝ) :
    direction (x + y) = direction x * direction y := by
  simp only [direction, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] private theorem direction_zero : direction 0 = 1 := by simp [direction]

@[simp] private theorem direction_re (θ : ℝ) : (direction θ).re = Real.cos θ := by
  simp [direction, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

@[simp] private theorem direction_im (θ : ℝ) : (direction θ).im = Real.sin θ := by
  simp [direction, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private def turn (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp θ)

/-- Rotate the rectangle to horizontal and then take real and imaginary coordinates. -/
def coordinates (φ : ℝ) : ℂ ≃ᵐ (ℝ × ℝ) :=
  (turn (-φ)).toHomeomorph.toMeasurableEquiv.trans Complex.measurableEquivRealProd

private theorem coordinates_apply (φ : ℝ) (z : ℂ) :
    coordinates φ z = Complex.measurableEquivRealProd (direction (-φ) * z) := rfl

private def coordinateLinear (φ : ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ :=
  Complex.equivRealProdCLM.toLinearMap.comp (turn (-φ)).toLinearEquiv.toLinearMap

private theorem coordinates_convexHull (φ : ℝ) (S : Set ℂ) :
    coordinates φ '' convexHull ℝ S = convexHull ℝ (coordinates φ '' S) :=
  (coordinateLinear φ).image_convexHull S

private theorem coordinates_measurePreserving (φ : ℝ) : MeasurePreserving (coordinates φ) :=
  Complex.volume_preserving_equiv_real_prod.comp (turn (-φ)).measurePreserving

private theorem coordinates_volume (φ : ℝ) (S : Set ℂ) :
    volume (coordinates φ '' S) = volume S := by
  rw [(coordinates φ).image_eq_preimage_symm]
  exact (MeasurePreserving.symm (coordinates φ) (coordinates_measurePreserving φ))
    |>.measure_preimage_equiv S

@[simp] private theorem coordinates_zero (φ : ℝ) : coordinates φ 0 = (0, 0) := by
  simp [coordinates_apply]

@[simp] private theorem coordinates_one (φ : ℝ) :
    coordinates φ 1 = (Real.cos φ, -Real.sin φ) := by
  simp [coordinates_apply]

private theorem coordinates_add_direction (φ θ : ℝ) (p z : ℂ) :
    coordinates φ (p + direction θ * z) =
      coordinates φ p + Complex.measurableEquivRealProd (direction (θ - φ) * z) := by
  simp only [coordinates_apply, mul_add, ← mul_assoc, ← direction_add,
    show -φ + θ = θ - φ by ring, Complex.measurableEquivRealProd_apply,
    Complex.add_re, Complex.add_im, Prod.mk_add_mk]

private def unitSegment : Set ℂ := segment ℝ 0 1

private def triangleVertices (θ : ℝ) (p : ℂ) : Set ℂ :=
  {p, p + direction θ * (1 / 2), p + direction (θ + Real.pi / 3) * (1 / 2)}

/-- Equilateral triangle of side 1/2, with counterclockwise labeling from p. -/
private def triangle (θ : ℝ) (p : ℂ) : Set ℂ := convexHull ℝ (triangleVertices θ p)

private def rectangleVertices (a b φ : ℝ) (q : ℂ) : Set ℂ :=
  {q, q + direction φ * ⟨a, 0⟩, q + direction φ * ⟨0, b⟩,
    q + direction φ * ⟨a, b⟩}

/-- Rectangle with base vertex q and directed side of length a at angle φ. -/
private def rectangle (a b φ : ℝ) (q : ℂ) : Set ℂ := convexHull ℝ (rectangleVertices a b φ q)

/-- Hull of the three physical bodies with the segment fixed. -/
def hull (a b φ θ : ℝ) (p q : ℂ) : Set ℂ :=
  convexHull ℝ (unitSegment ∪ triangle θ p ∪ rectangle a b φ q)

private def box (r t a b : ℝ) : Set (ℝ × ℝ) :=
  {x | r ≤ x.1 ∧ x.1 ≤ r + a ∧ t ≤ x.2 ∧ x.2 ≤ t + b}

private theorem coordinates_triangle (φ θ : ℝ) (p : ℂ) :
    let P := coordinates φ p
    coordinates φ '' triangle θ p = convexHull ℝ {P,
      (P.1 + Real.cos (φ - θ) / 2, P.2 - Real.sin (φ - θ) / 2),
      (P.1 + (Real.cos (φ - θ) + Real.sqrt 3 * Real.sin (φ - θ)) / 4,
        P.2 + (Real.sqrt 3 * Real.cos (φ - θ) - Real.sin (φ - θ)) / 4)} := by
  intro P
  have h₂ : coordinates φ (p + direction θ * (1 / 2)) =
      (P.1 + Real.cos (φ - θ) / 2, P.2 - Real.sin (φ - θ) / 2) := by
    rw [coordinates_add_direction]
    have hang : θ - φ = -(φ - θ) := by ring
    rw [hang]
    apply Prod.ext <;>
      simp [P, -neg_sub, Complex.mul_re, Complex.mul_im] <;> ring
  have h₃ : coordinates φ (p + direction (θ + Real.pi / 3) * (1 / 2)) =
      (P.1 + (Real.cos (φ - θ) + Real.sqrt 3 * Real.sin (φ - θ)) / 4,
        P.2 + (Real.sqrt 3 * Real.cos (φ - θ) - Real.sin (φ - θ)) / 4) := by
    rw [coordinates_add_direction]
    have hang : θ + Real.pi / 3 - φ = -(φ - θ) + Real.pi / 3 := by ring
    rw [hang]
    apply Prod.ext <;>
      simp [P, -neg_sub, Complex.mul_re, Complex.mul_im,
        Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring
  simp only [triangle, coordinates_convexHull, triangleVertices, image_insert_eq, image_singleton,
    h₂, h₃, P]

private theorem coordinates_rectangle (a b φ : ℝ) (q : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let Q := coordinates φ q
    coordinates φ '' rectangle a b φ q = box Q.1 Q.2 a b := by
  intro Q
  have h (x y : ℝ) : coordinates φ (q + direction φ * ⟨x, y⟩) =
      (Q.1 + x, Q.2 + y) := by
    rw [coordinates_add_direction, sub_self, direction_zero, one_mul]
    rfl
  simp only [rectangle, coordinates_convexHull, rectangleVertices, image_insert_eq, image_singleton,
    h, add_zero]
  have hcorners :
      ({Q, (Q.1 + a, Q.2), (Q.1, Q.2 + b), (Q.1 + a, Q.2 + b)} : Set (ℝ × ℝ)) =
        ({Q.1, Q.1 + a} : Set ℝ) ×ˢ ({Q.2, Q.2 + b} : Set ℝ) := by
    ext x
    rcases x with ⟨x, y⟩
    rcases Q with ⟨r, t⟩
    simp only [mem_insert_iff, mem_singleton_iff, mem_prod, Prod.mk.injEq]
    tauto
  rw [hcorners, convexHull_prod, convexHull_pair, convexHull_pair,
    segment_eq_Icc (le_add_of_nonneg_right ha), segment_eq_Icc (le_add_of_nonneg_right hb)]
  ext x
  simp only [box, mem_ofPred_eq, mem_prod, mem_Icc, and_assoc]

private theorem hull_compact (a b φ θ : ℝ) (p q : ℂ) : IsCompact (hull a b φ θ p q) := by
  rw [hull, rectangle, convexHull_convexHull_union_right, unitSegment, triangle,
    ← convexHull_pair, union_assoc, convexHull_convexHull_union_left,
    union_left_comm, convexHull_convexHull_union_left]
  apply Set.Finite.isCompact_convexHull
  simp [triangleVertices, rectangleVertices]

private theorem coordinates_unitSegment (φ : ℝ) :
    coordinates φ '' unitSegment = segment ℝ (0, 0) (Real.cos φ, -Real.sin φ) := by
  rw [unitSegment, ← convexHull_pair, coordinates_convexHull, image_insert_eq, image_singleton,
    coordinates_zero, coordinates_one, convexHull_pair]

/-- The physical hull supplies the geometric hypotheses of the normalized argument. -/
theorem representative_supplier (a b φ θ : ℝ) (p q : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let K := coordinates φ '' hull a b φ θ p q
    let P := coordinates φ p
    let Q := coordinates φ q
    IsCompact K ∧ Convex ℝ K ∧
    (0, 0) ∈ K ∧ (Real.cos φ, -Real.sin φ) ∈ K ∧
    convexHull ℝ {P,
      (P.1 + Real.cos (φ - θ) / 2, P.2 - Real.sin (φ - θ) / 2),
      (P.1 + (Real.cos (φ - θ) + Real.sqrt 3 * Real.sin (φ - θ)) / 4,
        P.2 + (Real.sqrt 3 * Real.cos (φ - θ) - Real.sin (φ - θ)) / 4)} ⊆ K ∧
    box Q.1 Q.2 a b ⊆ K ∧
    volume.real K = volume.real (hull a b φ θ p q) := by
  intro K P Q
  have hS : unitSegment ⊆ hull a b φ θ p q :=
    fun _ hx => subset_convexHull ℝ _ (Or.inl (Or.inl hx))
  have hT : triangle θ p ⊆ hull a b φ θ p q :=
    fun _ hx => subset_convexHull ℝ _ (Or.inl (Or.inr hx))
  have hR : rectangle a b φ q ⊆ hull a b φ θ p q :=
    fun _ hx => subset_convexHull ℝ _ (Or.inr hx)
  have hSn : segment ℝ (0, 0) (Real.cos φ, -Real.sin φ) ⊆ K := by
    rw [← coordinates_unitSegment]
    exact image_mono hS
  refine ⟨?_, ?_, hSn (left_mem_segment ℝ _ _), hSn (right_mem_segment ℝ _ _), ?_, ?_, ?_⟩
  · exact (hull_compact a b φ θ p q).image
      (Complex.equivRealProdCLM.continuous.comp (turn (-φ)).continuous)
  · dsimp [K, hull]
    rw [coordinates_convexHull]
    exact convex_convexHull ℝ _
  · simpa only [coordinates_triangle, P] using image_mono (f := coordinates φ) hT
  · simpa only [coordinates_rectangle a b φ q ha hb, Q] using
      image_mono (f := coordinates φ) hR
  · exact congrArg ENNReal.toReal (coordinates_volume φ (hull a b φ θ p q))


/-- The half turn about the midpoint of the fixed segment. -/
private def halfTurn : ℂ ≃ᵃ[ℝ] ℂ :=
  (turn Real.pi).toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ ℂ 1)

/-- Reflection across the line of the fixed segment. -/
private def reflect : ℂ ≃ᵃ[ℝ] ℂ := Complex.conjLIE.toLinearEquiv.toAffineEquiv

@[simp] private theorem halfTurn_apply (z : ℂ) : halfTurn z = 1 - z := by
  change 1 + direction Real.pi * z = _
  have hπ : direction Real.pi = -1 := Complex.exp_pi_mul_I
  rw [hπ, neg_one_mul, sub_eq_add_neg]

@[simp] private theorem reflect_apply (z : ℂ) : reflect z = conj z := rfl

private theorem halfTurn_isometry : Isometry halfTurn :=
  (isometry_add_left (1 : ℂ)).comp (turn Real.pi).isometry

private theorem reflect_isometry : Isometry reflect := Complex.conjLIE.isometry

private theorem halfTurn_measurePreserving : MeasurePreserving halfTurn :=
  (measurePreserving_add_left volume 1).comp (turn Real.pi).measurePreserving

private theorem reflect_measurePreserving : MeasurePreserving reflect :=
  Complex.conjLIE.measurePreserving

private theorem affine_volume (f : ℂ ≃ᵃ[ℝ] ℂ) (hi : Isometry f)
    (hm : MeasurePreserving f) (S : Set ℂ) : volume (f '' S) = volume S := by
  let e : ℂ ≃ᵐ ℂ := (show ℂ ≃ᵢ ℂ from ⟨f.toEquiv, hi⟩).toHomeomorph.toMeasurableEquiv
  change volume (e '' S) = _
  rw [e.image_eq_preimage_symm]
  exact (MeasurePreserving.symm e hm).measure_preimage_equiv S

private theorem halfTurn_unitSegment : halfTurn '' unitSegment = unitSegment := by
  change halfTurn.toAffineMap '' segment ℝ 0 1 = segment ℝ 0 1
  rw [image_segment]
  change segment ℝ (halfTurn 0) (halfTurn 1) = _
  simp [segment_symm ℝ (1 : ℂ) 0]

private theorem reflect_unitSegment : reflect '' unitSegment = unitSegment := by
  change reflect.toAffineMap '' segment ℝ 0 1 = segment ℝ 0 1
  rw [image_segment]
  change segment ℝ (reflect 0) (reflect 1) = _
  simp

private theorem direction_conj (θ : ℝ) : conj (direction θ) = direction (-θ) := by
  apply Complex.ext <;> simp

private theorem direction_pi_sub (θ : ℝ) : direction (Real.pi - θ) = -conj (direction θ) := by
  rw [sub_eq_add_neg, direction_add, ← direction_conj, show direction Real.pi = -1
    from Complex.exp_pi_mul_I, neg_one_mul]

private theorem direction_triangle (θ : ℝ) :
    direction (θ + Real.pi / 3 + Real.pi / 3) = direction (θ + Real.pi / 3) - direction θ := by
  have hu : direction (Real.pi / 3) * direction (Real.pi / 3) =
      direction (Real.pi / 3) - 1 := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.sub_re, Real.cos_pi_div_three, Real.sin_pi_div_three]
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp [Complex.mul_im, Complex.sub_im, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
  calc
    _ = direction θ * (direction (Real.pi / 3) * direction (Real.pi / 3)) := by
      rw [direction_add (θ + Real.pi / 3), direction_add θ, mul_assoc]
    _ = _ := by rw [hu, mul_sub, mul_one, ← direction_add]

private theorem halfTurn_triangle (θ : ℝ) (p : ℂ) :
    halfTurn '' triangle θ p =
      triangle (θ + Real.pi / 3) (halfTurn (p + direction (θ + Real.pi / 3) * (1 / 2))) := by
  let P := halfTurn (p + direction (θ + Real.pi / 3) * (1 / 2))
  have h₂ : P + direction (θ + Real.pi / 3) * (1 / 2) = halfTurn p := by
    simp only [P, halfTurn_apply]
    ring
  have h₃ : P + direction (θ + Real.pi / 3 + Real.pi / 3) * (1 / 2) =
      halfTurn (p + direction θ * (1 / 2)) := by
    rw [direction_triangle]
    simp only [P, halfTurn_apply]
    ring
  change halfTurn.toAffineMap '' convexHull ℝ (triangleVertices θ p) = _
  rw [AffineMap.image_convexHull, triangle]
  change convexHull ℝ (halfTurn '' triangleVertices θ p) =
    convexHull ℝ (triangleVertices (θ + Real.pi / 3) P)
  congr 1
  simp only [triangleVertices, image_insert_eq, image_singleton, h₂, h₃]
  change {halfTurn p, halfTurn (p + direction θ * (1 / 2)), P} = _
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem reflect_triangle (θ : ℝ) (p : ℂ) :
    reflect '' triangle θ p =
      triangle (Real.pi / 3 - θ) (reflect (p + direction (θ + Real.pi / 3) * (1 / 2))) := by
  let P := reflect (p + direction (θ + Real.pi / 3) * (1 / 2))
  have hd₂ : direction (Real.pi / 3 - θ) =
      conj (direction θ) - conj (direction (θ + Real.pi / 3)) := by
    rw [direction_conj, direction_conj,
      show -θ = -(θ + Real.pi / 3) + Real.pi / 3 by ring, ← direction_triangle,
      show -(θ + Real.pi / 3) + Real.pi / 3 + Real.pi / 3 = Real.pi / 3 - θ by ring]
  have hd₃ : direction (Real.pi / 3 - θ + Real.pi / 3) =
      -conj (direction (θ + Real.pi / 3)) := by
    rw [show Real.pi / 3 - θ + Real.pi / 3 = Real.pi - (θ + Real.pi / 3) by ring,
      direction_pi_sub]
  have h₂ : P + direction (Real.pi / 3 - θ) * (1 / 2) =
      reflect (p + direction θ * (1 / 2)) := by
    rw [hd₂]
    simp only [P, reflect_apply, map_add, map_mul, map_div₀, map_one, map_ofNat]
    ring
  have h₃ : P + direction (Real.pi / 3 - θ + Real.pi / 3) * (1 / 2) = reflect p := by
    rw [hd₃]
    simp only [P, reflect_apply, map_add, map_mul, map_div₀, map_one, map_ofNat]
    ring
  change reflect.toAffineMap '' convexHull ℝ (triangleVertices θ p) = _
  rw [AffineMap.image_convexHull, triangle]
  change convexHull ℝ (reflect '' triangleVertices θ p) =
    convexHull ℝ (triangleVertices (Real.pi / 3 - θ) P)
  congr 1
  simp only [triangleVertices, image_insert_eq, image_singleton, h₂, h₃]
  change {reflect p, reflect (p + direction θ * (1 / 2)), P} = _
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem halfTurn_rectangle (a b φ : ℝ) (q : ℂ) :
    halfTurn '' rectangle a b φ q =
      rectangle a b φ (halfTurn (q + direction φ * ⟨a, b⟩)) := by
  let Q := halfTurn (q + direction φ * ⟨a, b⟩)
  have hc (x y : ℝ) : Q + direction φ * ⟨x, y⟩ =
      halfTurn (q + direction φ * ⟨a - x, b - y⟩) := by
    apply Complex.ext <;>
      simp [Q, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring
  change halfTurn.toAffineMap '' convexHull ℝ (rectangleVertices a b φ q) = _
  rw [AffineMap.image_convexHull, rectangle]
  change convexHull ℝ (halfTurn '' rectangleVertices a b φ q) =
    convexHull ℝ (rectangleVertices a b φ Q)
  congr 1
  simp only [rectangleVertices, image_insert_eq, image_singleton, hc, sub_zero, sub_self]
  have h0 : direction φ * (⟨0, 0⟩ : ℂ) = 0 := mul_zero _
  rw [h0, add_zero]
  change {halfTurn q, halfTurn (q + direction φ * ⟨a, 0⟩),
    halfTurn (q + direction φ * ⟨0, b⟩), Q} = _
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem reflect_rectangle (a b φ : ℝ) (q : ℂ) :
    reflect '' rectangle a b φ q =
      rectangle a b (Real.pi - φ) (reflect (q + direction φ * ⟨a, 0⟩)) := by
  let Q := reflect (q + direction φ * ⟨a, 0⟩)
  have hc (x y : ℝ) : Q + direction (Real.pi - φ) * ⟨x, y⟩ =
      reflect (q + direction φ * ⟨a - x, y⟩) := by
    rw [direction_pi_sub]
    apply Complex.ext <;> simp [Q, Complex.mul_re, Complex.mul_im] <;> ring
  change reflect.toAffineMap '' convexHull ℝ (rectangleVertices a b φ q) = _
  rw [AffineMap.image_convexHull, rectangle]
  change convexHull ℝ (reflect '' rectangleVertices a b φ q) =
    convexHull ℝ (rectangleVertices a b (Real.pi - φ) Q)
  congr 1
  simp only [rectangleVertices, image_insert_eq, image_singleton, hc, sub_zero, sub_self]
  have h0 : direction φ * (⟨0, 0⟩ : ℂ) = 0 := mul_zero _
  rw [h0, add_zero]
  change {reflect q, Q, reflect (q + direction φ * ⟨0, b⟩),
    reflect (q + direction φ * ⟨a, b⟩)} = _
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto


private theorem image_hull (f : ℂ ≃ᵃ[ℝ] ℂ) {a b φ θ φ' θ' : ℝ} {p q p' q' : ℂ}
    (hL : f '' unitSegment = unitSegment)
    (hT : f '' triangle θ p = triangle θ' p')
    (hR : f '' rectangle a b φ q = rectangle a b φ' q') :
    f '' hull a b φ θ p q = hull a b φ' θ' p' q' := by
  change f.toAffineMap '' convexHull ℝ _ = _
  rw [AffineMap.image_convexHull]
  change convexHull ℝ (f '' (unitSegment ∪ triangle θ p ∪ rectangle a b φ q)) = _
  rw [image_union, image_union, hL, hT, hR, hull]

private theorem halfTurn_hull (a b φ θ : ℝ) (p q : ℂ) :
    halfTurn '' hull a b φ θ p q =
      hull a b φ (θ + Real.pi / 3) (halfTurn (p + direction (θ + Real.pi / 3) * (1 / 2)))
        (halfTurn (q + direction φ * ⟨a, b⟩)) :=
  image_hull halfTurn halfTurn_unitSegment (halfTurn_triangle θ p) (halfTurn_rectangle a b φ q)

private theorem reflect_hull (a b φ θ : ℝ) (p q : ℂ) :
    reflect '' hull a b φ θ p q =
      hull a b (Real.pi - φ) (Real.pi / 3 - θ)
        (reflect (p + direction (θ + Real.pi / 3) * (1 / 2)))
        (reflect (q + direction φ * ⟨a, 0⟩)) :=
  image_hull reflect reflect_unitSegment (reflect_triangle θ p) (reflect_rectangle a b φ q)

private theorem halfTurn_hull_surjective (a b φ θ : ℝ) (p q : ℂ) :
    ∃ p₀ q₀, halfTurn '' hull a b φ θ p₀ q₀ = hull a b φ (θ + Real.pi / 3) p q := by
  refine ⟨halfTurn.symm p - direction (θ + Real.pi / 3) * (1 / 2),
    halfTurn.symm q - direction φ * ⟨a, b⟩, ?_⟩
  simp only [halfTurn_hull, sub_add_cancel, AffineEquiv.apply_symm_apply]

private theorem reflect_hull_surjective (a b φ θ : ℝ) (p q : ℂ) :
    ∃ p₀ q₀, reflect '' hull a b φ θ p₀ q₀ =
      hull a b (Real.pi - φ) (Real.pi / 3 - θ) p q := by
  refine ⟨reflect.symm p - direction (θ + Real.pi / 3) * (1 / 2),
    reflect.symm q - direction φ * ⟨a, 0⟩, ?_⟩
  simp only [reflect_hull, sub_add_cancel, AffineEquiv.apply_symm_apply]

/-- Each physical angle pair is the image of a placement at the representative pair
by an area-preserving isometry that preserves the fixed unit segment. -/
theorem physical_lifts (a b φ θ φ' θ' : ℝ) (p q : ℂ)
    (hangle : (φ', θ') = (φ, θ) ∨ (φ', θ') = (φ, θ + Real.pi / 3) ∨
      (φ', θ') = (Real.pi - φ, Real.pi / 3 - θ) ∨
      (φ', θ') = (Real.pi - φ, 2 * Real.pi / 3 - θ)) :
    ∃ (p₀ q₀ : ℂ) (f : ℂ ≃ᵃ[ℝ] ℂ),
      Isometry f ∧ MeasurePreserving f ∧ f '' unitSegment = unitSegment ∧
      f '' hull a b φ θ p₀ q₀ = hull a b φ' θ' p q ∧
      volume.real (hull a b φ' θ' p q) = volume.real (hull a b φ θ p₀ q₀) := by
  suffices h : ∃ (p₀ q₀ : ℂ) (f : ℂ ≃ᵃ[ℝ] ℂ),
      Isometry f ∧ MeasurePreserving f ∧ f '' unitSegment = unitSegment ∧
      f '' hull a b φ θ p₀ q₀ = hull a b φ' θ' p q by
    obtain ⟨p₀, q₀, f, hi, hm, hL, hh⟩ := h
    refine ⟨p₀, q₀, f, hi, hm, hL, hh, ?_⟩
    rw [← hh]
    exact congrArg ENNReal.toReal (affine_volume f hi hm _)
  rcases hangle with h | h | h | h <;> obtain ⟨hφ, hθ⟩ := Prod.mk.inj h <;>
    subst φ' <;> subst θ'
  · exact ⟨p, q, AffineEquiv.refl ℝ ℂ, isometry_id, MeasurePreserving.id volume,
      image_id _, image_id _⟩
  · obtain ⟨p₀, q₀, hh⟩ := halfTurn_hull_surjective a b φ θ p q
    exact ⟨p₀, q₀, halfTurn, halfTurn_isometry, halfTurn_measurePreserving, halfTurn_unitSegment, hh⟩
  · obtain ⟨p₀, q₀, hh⟩ := reflect_hull_surjective a b φ θ p q
    exact ⟨p₀, q₀, reflect, reflect_isometry, reflect_measurePreserving, reflect_unitSegment, hh⟩
  · obtain ⟨p₁, q₁, hh₁⟩ := halfTurn_hull_surjective a b
      (Real.pi - φ) (Real.pi / 3 - θ) p q
    obtain ⟨p₀, q₀, hh₀⟩ := reflect_hull_surjective a b φ θ p₁ q₁
    refine ⟨p₀, q₀, reflect.trans halfTurn, halfTurn_isometry.comp reflect_isometry,
      halfTurn_measurePreserving.comp reflect_measurePreserving, ?_, ?_⟩
    · change (fun z => halfTurn (reflect z)) '' unitSegment = unitSegment
      rw [← image_image halfTurn reflect, reflect_unitSegment, halfTurn_unitSegment]
    · change (fun z => halfTurn (reflect z)) '' hull a b φ θ p₀ q₀ = _
      rw [← image_image halfTurn reflect, hh₀, hh₁,
        show Real.pi / 3 - θ + Real.pi / 3 = 2 * Real.pi / 3 - θ by ring]

end Placement

end

end D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment
