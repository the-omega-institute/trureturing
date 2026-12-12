/- GID: D5/S3/Geometry/Gluing/OrientedTriangleChart
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/OrientedTriangleChart
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Homotopy.HomotopyGroup]
   utility: none
   digest: An ordered barycentric triangle gives an explicit chart of the square quotient. -/
import D5.S3.Geometry.Gluing.CubeStripCompression
import D5.S3.Geometry.Gluing.FiniteTwoSkeletonQuotient

/-! The diagonal of the square divides the chart into two affine pieces. -/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped unitInterval ContinuousMap

namespace D5.S3.Geometry.OrientedTriangleChart

open FiniteSimplexBoundarySphere (Simplex FaceIndex AmbientFace faceCoordinateHomeomorph
  faceCoordinateHomeomorph_boundary faceBoundary)
open FiniteTwoSkeletonQuotient (Triangle sphereChart)

private def weights (z : I^(Fin 2)) : Fin 3 → ℝ :=
  ![1 - max (z 0 : ℝ) (z 1 : ℝ),
    (z 0 : ℝ) - min (z 0 : ℝ) (z 1 : ℝ) / 2,
    (z 1 : ℝ) - min (z 0 : ℝ) (z 1 : ℝ) / 2]

private theorem weights_nonneg (z : I^(Fin 2)) (i : Fin 3) : 0 ≤ weights z i := by
  have h0 := (z 0).2
  have h1 := (z 1).2
  fin_cases i
  · exact sub_nonneg.mpr (max_le h0.2 h1.2)
  · change 0 ≤ (z 0 : ℝ) - min (z 0 : ℝ) (z 1 : ℝ) / 2
    linarith [min_le_left (z 0 : ℝ) (z 1 : ℝ), h0.1]
  · change 0 ≤ (z 1 : ℝ) - min (z 0 : ℝ) (z 1 : ℝ) / 2
    linarith [min_le_right (z 0 : ℝ) (z 1 : ℝ), h1.1]

private theorem weights_sum (z : I^(Fin 2)) : ∑ i, weights z i = 1 := by
  rw [Fin.sum_univ_three]
  change 1 - max (z 0 : ℝ) (z 1 : ℝ) + ((z 0 : ℝ) - min (z 0 : ℝ) (z 1 : ℝ) / 2) +
    ((z 1 : ℝ) - min (z 0 : ℝ) (z 1 : ℝ) / 2) = 1
  linarith [max_add_min (z 0 : ℝ) (z 1 : ℝ)]

private theorem continuous_weights (i : Fin 3) : Continuous (fun z => weights z i) := by
  have hc (k : Fin 2) : Continuous (fun z : I^(Fin 2) => (z k : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply k)
  fin_cases i
  · exact continuous_const.sub ((hc 0).max (hc 1))
  · exact (hc 0).sub (((hc 0).min (hc 1)).div_const 2)
  · exact (hc 1).sub (((hc 0).min (hc 1)).div_const 2)

private def squareSimplexMap {Λ : Type*} [Fintype Λ] (e : Fin 3 ≃ Λ)
    (z : I^(Fin 2)) : Simplex Λ :=
  ⟨WithLp.toLp 2 (fun i => weights z (e.symm i)), fun i => weights_nonneg z (e.symm i),
    (e.symm.sum_comp (weights z)).trans (weights_sum z)⟩

private theorem simplex_three_sum {Λ : Type*} [Fintype Λ] (e : Fin 3 ≃ Λ)
    (p : Simplex Λ) : p.1 (e 0) + p.1 (e 1) + p.1 (e 2) = 1 := by
  rw [← Fin.sum_univ_three (fun i => p.1 (e i)), e.sum_comp]
  exact p.2.2

private def simplexSquareMap {Λ : Type*} [Fintype Λ] (e : Fin 3 ≃ Λ)
    (p : Simplex Λ) (k : Fin 2) : I :=
  ⟨p.1 (e k.succ) + min (p.1 (e 1)) (p.1 (e 2)), by
    have he := simplex_three_sum e p
    have hn := p.2.1 (e 0)
    refine ⟨add_nonneg (p.2.1 _) (le_min (p.2.1 _) (p.2.1 _)), ?_⟩
    fin_cases k
    · change p.1 (e 1) + min (p.1 (e 1)) (p.1 (e 2)) ≤ 1
      linarith [min_le_right (p.1 (e 1)) (p.1 (e 2))]
    · change p.1 (e 2) + min (p.1 (e 1)) (p.1 (e 2)) ≤ 1
      linarith [min_le_left (p.1 (e 1)) (p.1 (e 2))]⟩

/-- The square in coordinates zero and one parametrizes an ordered barycentric triangle.
The two affine pieces have positive determinant in barycentric coordinates one and two. -/
def squareSimplex {Λ : Type*} [Fintype Λ] (e : Fin 3 ≃ Λ) : (I^(Fin 2)) ≃ₜ Simplex Λ where
  toFun := squareSimplexMap e
  invFun := simplexSquareMap e
  left_inv z := by
    have h (j : Fin 3) : (squareSimplexMap e z).1 (e j) = weights z j := by
      change weights z (e.symm (e j)) = _
      rw [e.symm_apply_apply]
    funext k
    apply Subtype.ext
    change (squareSimplexMap e z).1 (e k.succ) +
      min ((squareSimplexMap e z).1 (e 1)) ((squareSimplexMap e z).1 (e 2)) = (z k : ℝ)
    simp only [h]
    let x : ℝ := z 0
    let y : ℝ := z 1
    have hmin : min (x - min x y / 2) (y - min x y / 2) = min x y / 2 := by
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left (sub_le_sub_right hxy _), min_eq_left hxy]
        ring
      · rw [min_eq_right (sub_le_sub_right hyx _), min_eq_right hyx]
        ring
    fin_cases k
    · change x - min x y / 2 + min (x - min x y / 2) (y - min x y / 2) = x
      rw [hmin]
      ring
    · change y - min x y / 2 + min (x - min x y / 2) (y - min x y / 2) = y
      rw [hmin]
      ring
  right_inv p := by
    apply Subtype.ext
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change weights (simplexSquareMap e p) (e.symm (e i)) = p.1 (e i)
    rw [e.symm_apply_apply]
    let a := p.1 (e 0)
    let b := p.1 (e 1)
    let c := p.1 (e 2)
    let m := min b c
    have h : a + b + c = 1 := simplex_three_sum e p
    have hmin : min (b + m) (c + m) = m + m := by
      dsimp [m]
      rcases le_total b c with hbc | hcb
      · rw [min_eq_left (add_le_add_left hbc _), min_eq_left hbc]
      · rw [min_eq_right (add_le_add_left hcb _), min_eq_right hcb]
    fin_cases i
    · change 1 - max (b + m) (c + m) = a
      linarith [max_add_min (b + m) (c + m)]
    · change b + m - min (b + m) (c + m) / 2 = b
      rw [hmin]
      ring
    · change c + m - min (b + m) (c + m) / 2 = c
      rw [hmin]
      ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 (fun _ : Λ => ℝ)).comp
      (continuous_pi (fun i => continuous_weights (e.symm i)))
  continuous_invFun := by
    have hc (i : Fin 3) : Continuous (fun p : Simplex Λ => p.1 (e i)) :=
      (PiLp.continuous_apply 2 (fun _ : Λ => ℝ) (e i)).comp continuous_subtype_val
    exact continuous_pi (fun k => ((hc k.succ).add ((hc 1).min (hc 2))).subtype_mk _)

private theorem weights_boundary (z : I^(Fin 2)) :
    (∃ j, weights z j = 0) ↔ z ∈ Cube.boundary (Fin 2) := by
  let x : ℝ := z 0
  let y : ℝ := z 1
  have h0 := (z 0).2
  have h1 := (z 1).2
  have hz (i : Fin 2) : z i = 0 ↔ (z i : ℝ) = 0 := Subtype.ext_iff
  have ho (i : Fin 2) : z i = 1 ↔ (z i : ℝ) = 1 := Subtype.ext_iff
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · change 1 - max x y = 0 at hj
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy] at hj
        exact ⟨1, Or.inr ((ho 1).2 (by change y = 1; linarith))⟩
      · rw [max_eq_left hyx] at hj
        exact ⟨0, Or.inr ((ho 0).2 (by change x = 1; linarith))⟩
    · change x - min x y / 2 = 0 at hj
      exact ⟨0, Or.inl ((hz 0).2 (by
        change x = 0
        linarith [min_le_left x y, show 0 ≤ x from h0.1]))⟩
    · change y - min x y / 2 = 0 at hj
      exact ⟨1, Or.inl ((hz 1).2 (by
        change y = 0
        linarith [min_le_right x y, show 0 ≤ y from h1.1]))⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · rcases hi with hi | hi
      · have hx : x = 0 := (hz 0).1 hi
        refine ⟨1, ?_⟩
        change x - min x y / 2 = 0
        rw [hx, min_eq_left h1.1]
        ring
      · have hx : x = 1 := (ho 0).1 hi
        refine ⟨0, ?_⟩
        change 1 - max x y = 0
        rw [hx, max_eq_left h1.2, sub_self]
    · rcases hi with hi | hi
      · have hy : y = 0 := (hz 1).1 hi
        refine ⟨2, ?_⟩
        change y - min x y / 2 = 0
        rw [hy, min_eq_right h0.1]
        ring
      · have hy : y = 1 := (ho 1).1 hi
        refine ⟨0, ?_⟩
        change 1 - max x y = 0
        rw [hy, max_eq_right h0.2, sub_self]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered square chart in the original ambient coordinates of a triangular face. -/
def squareFace {s : Finset V} (e : Fin 3 ≃ FaceIndex V s) :
    (I^(Fin 2)) ≃ₜ AmbientFace s :=
  (squareSimplex e).trans (faceCoordinateHomeomorph s)

/-- The square boundary is carried onto the union of the three original edges. -/
theorem squareFace_boundary {s : Finset V} (e : Fin 3 ≃ FaceIndex V s) (z : I^(Fin 2)) :
    faceBoundary s (squareFace e z) ↔ z ∈ Cube.boundary (Fin 2) := by
  change faceBoundary s (faceCoordinateHomeomorph s (squareSimplex e z)) ↔ _
  rw [faceCoordinateHomeomorph_boundary, ← weights_boundary]
  change (∃ j, weights z (e.symm j) = 0) ↔ ∃ j, weights z j = 0
  exact (e.symm.surjective.exists (p := fun j => weights z j = 0)).symm

open FiniteTwoSkeletonQuotient (triangleBoundarySphere)
open FiniteConeUnionWedge (subsetSetoid)
open FiniteSimplexBoundarySphere (faceBoundarySetoid)

variable {K B : PreAbstractSimplicialComplex V}

/-- The based homeomorphism into the precise sphere used by the quotient
two-skeleton, with coordinate order supplied by the oriented triangle. -/
def squareSphere (t : Triangle K B) (e : Fin 3 ≃ FaceIndex V t.val) :
    CubeSphereWedge.Sphere ≃ₜ EuclideanSphereJoin.StdSphere 2 :=
  (Homeomorph.Quotient.congr (squareFace e) (rX := subsetSetoid (Cube.boundary (Fin 2)))
    (rY := faceBoundarySetoid t.val) (fun z w => by
      change (z = w ∨ (_ ∧ _)) ↔ (squareFace e z = squareFace e w ∨ (_ ∧ _))
      rw [(squareFace e).injective.eq_iff, squareFace_boundary, squareFace_boundary])).trans
    (triangleBoundarySphere t)

/-- The quotient comparison agrees pointwise with the original triangle chart. -/
theorem squareSphere_apply (t : Triangle K B) (e : Fin 3 ≃ FaceIndex V t.val) (z : I^(Fin 2)) :
    squareSphere t e (CubeSphereWedge.sphereQuotient z) = sphereChart t (squareFace e z) := rfl

/-- The collapsed boundaries correspond under the chart comparison. -/
theorem squareSphere_base (t : Triangle K B) (e : Fin 3 ≃ FaceIndex V t.val) :
    squareSphere t e CubeSphereWedge.sphereBase = FiniteTwoSkeletonQuotient.sphereBase t :=
  (FiniteTwoSkeletonQuotient.sphereChart_base_iff t _).2
    ((squareFace_boundary e _).2 ⟨0, Or.inl rfl⟩)

end D5.S3.Geometry.OrientedTriangleChart
