/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart]
   utility: none
   digest: The normalized volume of an integral simplex is the absolute determinant of its lifted vertices. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.LatticeSimplexEhrhart
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Pointwise ENNReal
namespace D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

open Matrix
variable {d : ℕ}

def standardPoints (d : ℕ) : Vertices d → RPoint d :=
  Fin.cases 0 (fun i => Pi.single i 1)

def standardLatticeSimplex (d : ℕ) : Set (RPoint d) :=
  convexHull ℝ (Set.range (standardPoints d))

/-- Lebesgue volume in affine-lattice coordinates, with the standard lattice simplex of volume one. -/
def normalizedVolume (S : Set (RPoint d)) : ℝ :=
  (volume S).toReal / (volume (standardLatticeSimplex d)).toReal

private theorem standard_measure_pos (d : ℕ) :
    0 < (volume (standardLatticeSimplex d)).toReal := by
  have hcompact : IsCompact (standardLatticeSimplex d) :=
    (Set.finite_range _).isCompact_convexHull ℝ
  have hspan : affineSpan ℝ (standardLatticeSimplex d) = ⊤ := by
    rw [standardLatticeSimplex, affineSpan_convexHull,
      affineSpan_eq_span_of_zero_mem
        (subset_affineSpan ℝ (Set.range (standardPoints d)) (show (0 : RPoint d) ∈ _ from ⟨0, rfl⟩))]
    have h : Set.range (Pi.basisFun ℝ (Fin d)) ⊆ Set.range (standardPoints d) := by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, by simp [standardPoints, Pi.basisFun_apply]⟩
    have ht : Submodule.span ℝ (Set.range (standardPoints d)) = ⊤ :=
      top_unique (by simpa only [Module.Basis.span_eq] using Submodule.span_mono (R := ℝ) h)
    rw [ht]
    rfl
  apply ENNReal.toReal_pos ?_ hcompact.measure_ne_top
  apply (Measure.measure_pos_of_nonempty_interior _ _).ne'
  exact (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr hspan

def edgeMatrix (v : Vertices d → ZPoint d) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => v j.succ i - v 0 i

private theorem det_edges_eq_det_lift (v : Vertices d → ZPoint d) :
    (edgeMatrix v).det = (liftVertices v).det := by
  let A := liftVertices v
  let B : Lift d := fun i j => Fin.cases (A i 0) (fun j => A i j.succ - A i 0) j
  have hBA : B.det = A.det := by
    rw [← Matrix.det_transpose B, ← Matrix.det_transpose A]
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => Fin.cases 0 (fun _ => -1) j) 0
    · rfl
    · intro j i
      refine Fin.cases ?_ (fun j => ?_) j
      · change A i 0 = A i 0 + 0 * A i 0
        ring
      · change A i j.succ - A i 0 = A i j.succ + (-1) * A i 0
        ring
  rw [← hBA, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : ∀ j : Fin d, B 0 j.succ = 0 := by
    intro j
    change A 0 j.succ - A 0 0 = 0
    simp [A]
  have hsub : B.submatrix Fin.succ (0 : Vertices d).succAbove = edgeMatrix v := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_zero]
    rfl
  rw [show B 0 0 = 1 by rfl, hsub]
  simp [h0]

theorem normalizedVolume_simplex (v : Vertices d → ZPoint d) :
    normalizedVolume (simplexHull v) = ((liftVertices v).det.natAbs : ℝ) := by
  let M := realMatrix (edgeMatrix v)
  let f : RPoint d →ₗ[ℝ] RPoint d := Matrix.toLin' M
  let p : RPoint d := castVector (v 0)
  let g : RPoint d →ᵃ[ℝ] RPoint d :=
    (AffineEquiv.constVAdd ℝ (RPoint d) p).toAffineMap.comp f.toAffineMap
  have hgp (x : RPoint d) : g x = p + f x := rfl
  have hv (j : Vertices d) : g (standardPoints d j) = castVector (v j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · change p + f 0 = p
      rw [map_zero, add_zero]
    · rw [hgp]
      ext l
      simp only [Pi.add_apply]
      change (v 0 l : ℝ) + (Matrix.toLin' M (Pi.single i 1)) l = (v i.succ l : ℝ)
      rw [Matrix.toLin'_apply, Matrix.mulVec_single]
      simp [M, realMatrix, edgeMatrix]
  have he : simplexHull v = g '' standardLatticeSimplex d := by
    rw [standardLatticeSimplex, AffineMap.image_convexHull, ← Set.range_comp]
    exact congrArg (fun f => convexHull ℝ (Set.range f))
      (show castVector ∘ v = g ∘ standardPoints d from funext fun j => (hv j).symm)
  have himage : g '' standardLatticeSimplex d =
      (fun x : RPoint d => -p + x) ⁻¹' (f '' standardLatticeSimplex d) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simp [hgp, ← add_assoc]⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hy, by rw [hgp, hxy]; simp⟩
  have hdet : LinearMap.det f = ((liftVertices v).det : ℝ) := by
    rw [show LinearMap.det f = M.det from LinearMap.det_toLin' M]
    simp [M, realMatrix, ← Int.cast_det, det_edges_eq_det_lift]
  rw [normalizedVolume, he, himage, measure_preimage_add, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), hdet]
  rw [mul_div_assoc, div_self (standard_measure_pos d).ne', mul_one, ← Int.cast_abs, Nat.cast_natAbs]

end D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
