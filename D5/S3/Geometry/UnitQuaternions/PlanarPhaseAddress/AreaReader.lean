/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual planar area for the nested phase reader is independent of tie conventions and has sharp depth four. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ENNReal Matrix

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AreaReader

set_option autoImplicit false
set_option relaxedAutoImplicit false


open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

noncomputable section

abbrev Point := Fin 2 → ℝ

def rootDomain : Set Point :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

def planePoint (v : Vertex) : Point := ![(v 0 : ℝ) / height v, (v 1 : ℝ) / height v]

def sideMatrix (A : Frame) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun j i => planePoint (A i.castSucc) j - planePoint (A 2) j

def triangle (A : Frame) : Set Point :=
  (fun x : Point => planePoint (A 2) + x) '' ((sideMatrix A).toLin' '' rootDomain)

private theorem side_det (A : Frame) (hp : ∀ i, 0 < height (A i)) :
    (sideMatrix A).det = (determinant A : ℝ) /
      ((height (A 0):ℝ) * height (A 1) * height (A 2)) := by
  have h0 : ((height (A 0) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hp 0).ne'
  have h1 : ((height (A 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hp 1).ne'
  have h2 : ((height (A 2) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hp 2).ne'
  rw [Matrix.det_fin_two]
  simp only [sideMatrix, planePoint, Fin.castSucc_zero, Fin.castSucc_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, determinant, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast]
  field_simp [h0,h1,h2]
  simp only [height, Nat.cast_add]
  ring

private theorem abs_side_det (A : Frame) (hp : ∀ i, 0 < height (A i)) :
    |(sideMatrix A).det| = (area A : ℝ) := by
  have positive (i : Coordinate) : (0 : ℝ) < height (A i) := by exact_mod_cast hp i
  rw [side_det A hp, abs_div, abs_of_pos (mul_pos (mul_pos (positive 0) (positive 1)) (positive 2))]
  simp [area, Nat.cast_natAbs, Int.cast_abs]

theorem planar_area_formula (A : Frame) (hp : ∀ i, 0 < height (A i)) :
    volume (triangle A) = ENNReal.ofReal (area A : ℝ) * volume rootDomain := by
  unfold triangle
  rw [image_add_left, measure_preimage_add, addHaar_image_linearMap, LinearMap.det_toLin', abs_side_det A hp]

private theorem rootDomain_basic :
    Icc (0 : Point) (fun _ => (1/2 : ℝ)) ⊆ rootDomain ∧ rootDomain ⊆ Icc (0 : Point) 1 := by
  constructor
  · intro x h
    exact ⟨h.1 0,h.1 1,by linarith [h.2 0,h.2 1]⟩
  · intro x hx
    change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 at hx
    constructor
    · intro i
      fin_cases i
      · exact hx.1
      · exact hx.2.1
    · intro i
      fin_cases i
      · change x 0 ≤ (1:ℝ); linarith [hx.2.1,hx.2.2]
      · change x 1 ≤ (1:ℝ); linarith [hx.1,hx.2.2]

private theorem rootArea_pos : 0 < volume rootDomain := by
  have le := measure_mono rootDomain_basic.1 (μ := (volume : Measure Point))
  rw [Real.volume_Icc_pi] at le
  norm_num [Fin.prod_univ_succ] at le
  exact lt_of_lt_of_le (by positivity) le

private theorem rootArea_finite : volume rootDomain ≠ ⊤ := by
  have le := measure_mono rootDomain_basic.2 (μ := (volume : Measure Point))
  rw [Real.volume_Icc_pi] at le
  norm_num [Fin.prod_univ_succ, Pi.one_apply] at le
  exact ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) le

def normalizedArea (cell : Set Point) : ℝ≥0∞ :=
  volume cell / volume rootDomain

theorem normalized_triangle_area (A : Frame) (hp : ∀ i, 0 < height (A i)) :
    normalizedArea (triangle A) = ENNReal.ofReal (area A : ℝ) := by
  unfold normalizedArea
  rw [planar_area_formula A hp, ENNReal.mul_div_cancel_right rootArea_pos.ne' rootArea_finite]

abbrev Coefficients := Coordinate → ℝ

def basisMatrix (A : Frame) : Matrix Coordinate Coordinate ℝ :=
  fun i j => A j i

def liftPoint (p : Point) : Coefficients := ![p 0, p 1, 1 - p 0 - p 1]

def barycentric (A : Frame) (p : Point) : Coefficients :=
  (basisMatrix A)⁻¹ *ᵥ liftPoint p

private theorem sum_mulVec (A : Frame) (q : Coefficients) :
    ∑ i : Coordinate, (basisMatrix A *ᵥ q) i = ∑ i : Coordinate, (height (A i) : ℝ) * q i := by
  simp [basisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, height, Nat.cast_add]
  ring

private theorem determinant_basis (A : Frame) : (basisMatrix A).det = (determinant A : ℝ) := by
  rw [Matrix.det_fin_three]
  simp only [basisMatrix, determinant, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

private theorem triangle_iff_nonnegative_raw (A : Frame) (hp : ∀ j, 0 < height (A j)) (x : Point) :
    x ∈ triangle A ↔ ∃ q : Coefficients, (∀ j, 0 ≤ q j) ∧ basisMatrix A *ᵥ q = liftPoint x := by
  have positive (j : Coordinate) : (0:ℝ) < height (A j) := by exact_mod_cast hp j
  have nz (j : Coordinate) : (height (A j) : ℝ) ≠ 0 := (positive j).ne'
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    change 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1 at hz
    let q : Coefficients := ![z 0 / height (A 0), z 1 / height (A 1),
      (1-z 0-z 1) / height (A 2)]
    refine ⟨q,?_,?_⟩
    · intro j
      fin_cases j <;> simp [q, div_nonneg, (positive _).le, hz.1, hz.2.1]
      exact div_nonneg (by linarith [hz.2.2]) (positive _).le
    · have hn : ∑ j : Coordinate, (basisMatrix A *ᵥ q) j = 1 := by
        rw [sum_mulVec]
        simp [Fin.sum_univ_succ, q, mul_div_cancel₀, nz]
      have h0 : (basisMatrix A *ᵥ q) 0 = (planePoint (A 2) + (sideMatrix A).toLin' z) 0 := by
        simp [basisMatrix, q, planePoint, sideMatrix, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_succ]
        ring
      have h1 : (basisMatrix A *ᵥ q) 1 = (planePoint (A 2) + (sideMatrix A).toLin' z) 1 := by
        simp [basisMatrix, q, planePoint, sideMatrix, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_succ]
        ring
      funext j
      fin_cases j
      · exact h0
      · exact h1
      · simp [Fin.sum_univ_succ] at hn
        change (basisMatrix A *ᵥ q) 2 =
          1 - (planePoint (A 2) + (sideMatrix A).toLin' z) 0 -
            (planePoint (A 2) + (sideMatrix A).toLin' z) 1
        rw [← h0, ← h1]
        linarith
  · rintro ⟨q,hq,hm⟩
    have hn := sum_mulVec A q
    rw [hm] at hn
    simp [Fin.sum_univ_succ,liftPoint] at hn
    let z : Point := ![(height (A 0):ℝ)*q 0,(height (A 1):ℝ)*q 1]
    have hz : z ∈ rootDomain := by
      refine ⟨mul_nonneg (positive 0).le (hq 0),mul_nonneg (positive 1).le (hq 1),?_⟩
      change (height (A 0):ℝ)*q 0 + (height (A 1):ℝ)*q 1 ≤ 1
      linarith [mul_nonneg (positive 2).le (hq 2)]
    refine ⟨(sideMatrix A).toLin' z,⟨z,hz,rfl⟩,?_⟩
    have q0 : z 0 / (height (A 0):ℝ) = q 0 :=
      (div_eq_iff (nz 0)).2 (mul_comm _ _)
    have q1 : z 1 / (height (A 1):ℝ) = q 1 :=
      (div_eq_iff (nz 1)).2 (mul_comm _ _)
    have q2 : (1 - z 0 - z 1)/(height (A 2):ℝ) = q 2 := by
      apply (div_eq_iff (nz 2)).2
      change 1 - (height (A 0):ℝ)*q 0 - (height (A 1):ℝ)*q 1 = _
      linear_combination hn
    have left (j : Fin 2) : ((planePoint (A 2) + (sideMatrix A).toLin' z) j) =
        (basisMatrix A *ᵥ q) j.castSucc := by
      have formula :
          (planePoint (A 2) + (sideMatrix A).toLin' z) j =
            (A 0 j.castSucc : ℝ) * (z 0 / (height (A 0) : ℝ)) +
            (A 1 j.castSucc : ℝ) * (z 1 / (height (A 1) : ℝ)) +
            (A 2 j.castSucc : ℝ) * ((1-z 0-z 1) / (height (A 2) : ℝ)) := by
        fin_cases j <;>
        simp [planePoint, sideMatrix, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_succ] <;> ring
      rw [formula, q0, q1, q2]
      simp [basisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      ring
    funext j
    change (planePoint (A 2) + (sideMatrix A).toLin' z) j = x j
    rw [left, hm]
    fin_cases j <;> rfl

private theorem triangle_iff_barycentric (A : Frame) (hp : ∀ j, 0 < height (A j))
    (hd : determinant A ≠ 0) (x : Point) :
    x ∈ triangle A ↔ ∀ j, 0 ≤ barycentric A x j := by
  have hdet : IsUnit (basisMatrix A).det := by
    rw [determinant_basis]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hd)
  rw [triangle_iff_nonnegative_raw A hp]
  constructor
  · rintro ⟨q,hq,hm⟩
    have e : barycentric A x = q := by
      rw [barycentric, ← hm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rwa [e]
  · intro h
    refine ⟨barycentric A x,h,?_⟩
    rw [barycentric, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private def branchMatrix (d : Digit) : Matrix Coordinate Coordinate ℝ :=
  ![!![1,1,1; 0,1,0; 0,0,1], !![1,0,0; 1,1,1; 0,0,1],
    !![1,0,0; 0,1,0; 1,1,1], !![0,1,1; 1,0,1; 1,1,0]] d

private theorem child_basis (A : Frame) (d : Digit) :
    basisMatrix (child A d) = basisMatrix A * branchMatrix d := by
  ext i j
  fin_cases d <;> fin_cases j <;>
    simp [branchMatrix, child, basisMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Nat.cast_add] <;> ring

private theorem child_heights (A : Frame) (d : Digit) (h : ∀ i, 0 < height (A i)) :
    ∀ i, 0 < height (child A d i) := by
  intro i
  have sum (v w : Vertex) : height (v+w) = height v + height w := by
    simp [height]
    omega
  have hp0 := h 0
  have hp1 := h 1
  have hp2 := h 2
  fin_cases d <;> fin_cases i <;> simp [child, sum] <;> omega

private theorem child_nonzero (A : Frame) (d : Digit) (h : determinant A ≠ 0) :
    determinant (child A d) ≠ 0 := by
  have e : (branchMatrix d).det ≠ 0 := by
    fin_cases d <;> norm_num [branchMatrix, Matrix.det_fin_three]
  have a : (basisMatrix A).det ≠ 0 := by rw [determinant_basis]; exact_mod_cast h
  have mul : (basisMatrix (child A d)).det ≠ 0 := by
    rw [child_basis, Matrix.det_mul]
    exact mul_ne_zero a e
  rw [determinant_basis] at mul
  exact_mod_cast mul

private def branchInverse (d : Digit) (q : Coefficients) : Coefficients :=
  ![![q 0-q 1-q 2, q 1, q 2],
    ![q 0, q 1-q 0-q 2, q 2],
    ![q 0, q 1, q 2-q 0-q 1],
    ![(q 1+q 2-q 0)/2, (q 0+q 2-q 1)/2, (q 0+q 1-q 2)/2]] d

private theorem branch_right_inverse (d : Digit) (q : Coefficients) :
    branchMatrix d *ᵥ branchInverse d q = q := by
  funext i
  fin_cases d <;> fin_cases i <;>
    simp [branchMatrix, branchInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem branch_left_inverse (d : Digit) (q : Coefficients) :
    branchInverse d (branchMatrix d *ᵥ q) = q := by
  funext i
  fin_cases d <;> fin_cases i <;>
    simp [branchMatrix, branchInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem bvec_nonnegative {d : Digit} {q : Coefficients} (h : ∀ i, 0 ≤ q i) :
    ∀ i, 0 ≤ (branchMatrix d *ᵥ q) i := by
  intro i
  fin_cases d <;> fin_cases i <;>
    simp [branchMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    linarith [h 0,h 1,h 2]

private theorem barycentric_unique (A : Frame) (hd : determinant A ≠ 0)
    (p : Point) (q : Coefficients) (h : basisMatrix A *ᵥ q = liftPoint p) :
    barycentric A p = q := by
  have hdet : IsUnit (basisMatrix A).det := by
    rw [determinant_basis]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hd)
  rw [barycentric, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private theorem child_region (A : Frame) (hp : ∀ j, 0 < height (A j))
    (hd : determinant A ≠ 0) (p : Point) (d : Digit) :
    p ∈ triangle (child A d) ↔ p ∈ triangle A ∧ (∀ i, 0 ≤ branchInverse d (barycentric A p) i) := by
  constructor
  · intro m
    obtain ⟨q,hq,hs⟩ := (triangle_iff_nonnegative_raw _ (child_heights A d hp) p).1 m
    rw [child_basis, ← Matrix.mulVec_mulVec] at hs
    have eq := barycentric_unique A hd p _ hs
    rw [eq, branch_left_inverse]
    exact ⟨(triangle_iff_nonnegative_raw A hp p).2 ⟨_,bvec_nonnegative hq,hs⟩,hq⟩
  · rintro ⟨m,h⟩
    obtain ⟨q,_,hs⟩ := (triangle_iff_nonnegative_raw A hp p).1 m
    have eq := barycentric_unique A hd p q hs
    rw [eq] at h
    apply (triangle_iff_nonnegative_raw _ (child_heights A d hp) p).2
    refine ⟨branchInverse d q,h,?_⟩
    rw [child_basis, ← Matrix.mulVec_mulVec, branch_right_inverse, hs]

private theorem branches_cover (q : Coefficients) (h : ∀ i, 0 ≤ q i) :
    ∃ d : Digit, ∀ i, 0 ≤ branchInverse d q i := by
  by_cases h0 : q 1+q 2 ≤ q 0
  · refine ⟨0,fun i => ?_⟩
    fin_cases i <;> simp [branchInverse] <;> linarith [h 1,h 2]
  by_cases h1 : q 0+q 2 ≤ q 1
  · refine ⟨1,fun i => ?_⟩
    fin_cases i <;> simp [branchInverse] <;> linarith [h 0,h 2]
  by_cases h2 : q 0+q 1 ≤ q 2
  · refine ⟨2,fun i => ?_⟩
    fin_cases i <;> simp [branchInverse] <;> linarith [h 0,h 1]
  refine ⟨3,fun i => ?_⟩
  fin_cases i <;> simp [branchInverse] <;> linarith

theorem child_partition_cover (A : Frame) (hp : ∀ i, 0 < height (A i)) (hd : determinant A ≠ 0) :
    (⋃ d : Digit, triangle (child A d)) = triangle A := by
  ext p
  simp only [Set.mem_iUnion, child_region A hp hd]
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · intro h
    obtain ⟨d,hd⟩ := branches_cover _ ((triangle_iff_barycentric A hp hd p).1 h)
    exact ⟨d,h,hd⟩

private theorem overlap_on_split (q : Coefficients) (d e : Digit)
    (different : d ≠ e)
    (left : ∀ i, 0 ≤ branchInverse d q i) (right : ∀ i, 0 ≤ branchInverse e q i) :
    ∃ i : Coordinate, 2 * q i = ∑ j : Coordinate, q j := by
  have l0 := left 0
  have l1 := left 1
  have l2 := left 2
  have r0 := right 0
  have r1 := right 1
  have r2 := right 2
  fin_cases d <;> fin_cases e
  all_goals try exact (different rfl).elim
  all_goals
      norm_num [branchInverse] at l0 l1 l2 r0 r1 r2
      first
      | refine ⟨0, ?_⟩; simp [Fin.sum_univ_succ]; linarith
      | refine ⟨1, ?_⟩; simp [Fin.sum_univ_succ]; linarith
      | refine ⟨2, ?_⟩; simp [Fin.sum_univ_succ]; linarith

private def liftMatrix : Matrix Coordinate (Fin 2) ℝ := !![1,0; 0,1; -1,-1]

private def barycentricMap (A : Frame) : Point →ᵃ[ℝ] Coefficients :=
  (((basisMatrix A)⁻¹).mulVecLin.comp liftMatrix.mulVecLin).toAffineMap +
    AffineMap.const ℝ Point (((basisMatrix A)⁻¹) *ᵥ ![0,0,1])

private theorem barycentricMap_apply (A : Frame) (p : Point) :
    barycentricMap A p = barycentric A p := by
  change (basisMatrix A)⁻¹ *ᵥ (liftMatrix *ᵥ p) + (basisMatrix A)⁻¹ *ᵥ ![0,0,1] = _
  rw [← Matrix.mulVec_add]
  congr 1
  funext j
  fin_cases j <;> simp [liftPoint, liftMatrix, dotProduct, Fin.sum_univ_succ]
  ring

private def splitLinear (i : Coordinate) : Coefficients →ₗ[ℝ] ℝ :=
  2 • LinearMap.proj i - ∑ j : Coordinate, LinearMap.proj j

private def splitPlane (A : Frame) (i : Coordinate) : AffineSubspace ℝ Point :=
  ({(0:ℝ)} : AffineSubspace ℝ ℝ).comap ((splitLinear i).toAffineMap.comp (barycentricMap A))

private theorem mem_splitPlane (A : Frame) (i : Coordinate) (p : Point) :
    p ∈ splitPlane A i ↔ 2 * barycentric A p i = ∑ j : Coordinate, barycentric A p j := by
  rw [splitPlane, AffineSubspace.mem_comap, AffineSubspace.mem_singleton_iff]
  simp [splitLinear, AffineMap.comp_apply, barycentricMap_apply, sub_eq_zero]

private theorem raw_vertex (A : Frame) (i : Coordinate) (hi : 0 < height (A i)) :
    basisMatrix A *ᵥ Pi.single i ((height (A i):ℝ)⁻¹) = liftPoint (planePoint (A i)) := by
  have pos : (0:ℝ) < height (A i) := by exact_mod_cast hi
  rw [Matrix.mulVec_single]
  funext j
  fin_cases j <;> simp [basisMatrix, liftPoint, planePoint, div_eq_mul_inv]
  field_simp [pos.ne']
  simp [height]
  ring

private theorem split_plane_null (A : Frame) (hp : ∀ i, 0 < height (A i))
    (hd : determinant A ≠ 0) (i : Coordinate) : volume (splitPlane A i : Set Point) = 0 := by
  apply Measure.addHaar_affineSubspace
  intro eq
  have on : planePoint (A i) ∈ splitPlane A i := by rw [eq]; exact AffineSubspace.mem_top _ _ _
  apply (mem_splitPlane A i _).1 at on
  rw [barycentric_unique A hd _ _ (raw_vertex A i (hp i))] at on
  simp [Finset.sum_pi_single'] at on
  have pos : (0:ℝ) < (height (A i):ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp i)
  linarith

theorem child_intersections_null (A : Frame) (hp : ∀ i, 0 < height (A i))
    (hd : determinant A ≠ 0) (d e : Digit) (different : d ≠ e) :
    volume (triangle (child A d) ∩ triangle (child A e)) = 0 := by
  apply measure_mono_null (t := ⋃ i : Coordinate, (splitPlane A i : Set Point))
  · intro p h
    have left := (child_region A hp hd p d).1 h.1
    have right := (child_region A hp hd p e).1 h.2
    obtain ⟨i,hi⟩ := overlap_on_split _ d e different left.2 right.2
    exact Set.mem_iUnion.mpr ⟨i,(mem_splitPlane A i p).2 hi⟩
  · exact measure_iUnion_null_iff.mpr (split_plane_null A hp hd)

private theorem triangle_measurable (A : Frame) (hp : ∀ i, 0 < height (A i))
    (hd : determinant A ≠ 0) : MeasurableSet (triangle A) := by
  have h : Continuous (barycentric A) := by
    rw [← funext (barycentricMap_apply A)]
    exact (barycentricMap A).continuous_of_finiteDimensional
  have eq : triangle A = ⋂ i : Coordinate, {p | 0 ≤ barycentric A p i} := by
    ext p
    simp [triangle_iff_barycentric A hp hd p]
  rw [eq]
  exact (isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp h)).measurableSet

private theorem frame_valid : ∀ n k : ℕ,
    (∀ i, 0 < height (frameAt n k i)) ∧ determinant (frameAt n k) ≠ 0
  | 0, _ => by
    change (∀ i, 0 < height (root i)) ∧ determinant root ≠ 0
    decide +kernel
  | n+1, k => by
    have h := frame_valid n (k/4)
    exact ⟨child_heights _ _ h.1,child_nonzero _ _ h.2⟩

private def parent {n : ℕ} (w : Address (n+1)) : Address n :=
  ⟨w.val/4, (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).2 (by simpa [pow_succ] using w.isLt)⟩

private def finalDigit {n : ℕ} (w : Address (n+1)) : Digit :=
  ⟨w.val % 4, Nat.mod_lt _ (by decide)⟩

private def append {n : ℕ} (w : Address n) (d : Digit) : Address (n+1) :=
  ⟨w.val*4+d.val, by rw [pow_succ]; have := w.isLt; have := d.isLt; omega⟩

private theorem append_digits {n : ℕ} (w : Address n) (d : Digit) :
    parent (append w d) = w ∧ finalDigit (append w d) = d := by
  have := d.isLt
  constructor
  · apply Fin.ext
    simp [parent,append]
    omega
  · apply Fin.ext
    simp [append,finalDigit]

private theorem append_reconstruct {n : ℕ} (w : Address (n+1)) :
    append (parent w) (finalDigit w) = w := by
  apply Fin.ext
  simp [parent,append,finalDigit]
  omega

def cell {n : ℕ} (w : Address n) : Set Point :=
  triangle (frameAt n w)

private theorem cell_child {n : ℕ} (w : Address (n+1)) :
    cell w = triangle (child (frameAt n (parent w)) (finalDigit w)) := rfl

private theorem cell_subset_parent {n : ℕ} (w : Address (n+1)) : cell w ⊆ cell (parent w) := by
  intro p hp
  rw [cell_child] at hp
  have h := frame_valid n (parent w)
  exact ((child_region _ h.1 h.2 p _).1 hp).1

private theorem root_triangle : triangle root = rootDomain := by
  have matrix : basisMatrix root = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [basisMatrix, root, Matrix.one_apply]
  ext p
  rw [triangle_iff_nonnegative_raw root (frame_valid 0 0).1, matrix]
  simp only [Matrix.one_mulVec, exists_eq_right]
  constructor
  · intro h
    exact ⟨h 0,h 1,by have t := h 2; simp [liftPoint] at t; linarith⟩
  · rintro ⟨h0,h1,hs⟩ i
    fin_cases i <;> simp [liftPoint] <;> linarith

theorem depth_cover (n : ℕ) : (⋃ w : Address n, cell w) = rootDomain := by
  induction n with
  | zero => ext p; simp [cell,frameAt,root_triangle]
  | succ n ih =>
    ext p
    constructor
    · intro h
      obtain ⟨w,hw⟩ := Set.mem_iUnion.1 h
      rw [← ih]
      exact Set.mem_iUnion.2 ⟨parent w,cell_subset_parent w hw⟩
    · intro h
      rw [← ih] at h
      obtain ⟨w,hw⟩ := Set.mem_iUnion.1 h
      have hv := frame_valid n w
      change p ∈ triangle (frameAt n w) at hw
      rw [← child_partition_cover _ hv.1 hv.2] at hw
      obtain ⟨d,hd⟩ := Set.mem_iUnion.1 hw
      refine Set.mem_iUnion.2 ⟨append w d,?_⟩
      rw [cell_child, (append_digits _ _).1, (append_digits _ _).2]
      exact hd

theorem depth_intersections_null {n : ℕ} (w v : Address n) (h : w ≠ v) :
    volume (cell w ∩ cell v) = 0 := by
  induction n with
  | zero =>
    exfalso
    apply h
    apply Fin.ext
    have a : w.val < 1 := w.isLt
    have b : v.val < 1 := v.isLt
    omega
  | succ n ih =>
    by_cases same : parent w = parent v
    · have hv := frame_valid n (parent w)
      have diff : finalDigit w ≠ finalDigit v := by
        intro eq
        exact h (by rw [← append_reconstruct w, ← append_reconstruct v, same, eq])
      rw [cell_child w,cell_child v,← same]
      exact child_intersections_null _ hv.1 hv.2 _ _ diff
    · exact measure_mono_null (Set.inter_subset_inter (cell_subset_parent w) (cell_subset_parent v))
        (ih _ _ same)

def areaLaw {n : ℕ} (owner : Point → Address n) : Prop :=
  ∀ p ∈ rootDomain, p ∈ cell (owner p)

theorem areaLaw_exists (n : ℕ) : ∃ owner : Point → Address n, areaLaw owner := by
  classical
  have locate (p : Point) (hp : p ∈ rootDomain) : ∃ w : Address n, p ∈ cell w := by
    rw [← depth_cover n] at hp
    exact Set.mem_iUnion.1 hp
  refine ⟨fun p => if hp : p ∈ rootDomain then (locate p hp).choose else
    ⟨0,pow_pos (by decide) n⟩,?_⟩
  intro p hp
  simpa [hp] using (locate p hp).choose_spec

def unitPhase (p : Phase) : rationalUnitCircle :=
  ⟨phaseCoordinates p, coordinates_on_unit_circle p⟩

private theorem unitPhase_injective : Function.Injective unitPhase := by
  intro a b samePoint
  exact coordinates_distinct_and_unit.1 a b (congrArg Subtype.val samePoint)

def decodedEvent {n : ℕ} (owner : Point → Address n) (decode : Address n → Phase) (p : Phase) :
    Set Point := {x | x ∈ rootDomain ∧ unitPhase (decode (owner x)) = unitPhase p}

def labelCells {n : ℕ} (decode : Address n → Phase) (p : Phase) : Finset (Address n) :=
  Finset.univ.filter (fun w => decode w = p)

theorem any_tie_convention_probability {n : ℕ} (owner : Point → Address n) (h : areaLaw owner)
    (decode : Address n → Phase) (p : Phase) :
    normalizedArea (decodedEvent owner decode p) = ENNReal.ofReal (phaseMass decode p : ℝ) := by
  let picked := labelCells decode p
  let named := ⋃ w ∈ picked, cell w
  have subset : decodedEvent owner decode p ⊆ named := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨owner x, Set.mem_iUnion.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,unitPhase_injective hx.2⟩, h x hx.1⟩⟩
  have null : volume (named \ decodedEvent owner decode p) = 0 := by
    apply measure_mono_null (t := ⋃ a : Address n, ⋃ b : Address n, ⋃ _ : a ≠ b, cell a ∩ cell b)
    · rintro x ⟨inside,outside⟩
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 inside
      obtain ⟨hw',hx⟩ := Set.mem_iUnion.1 hw
      have rootMem : x ∈ rootDomain := by
        rw [← depth_cover n]
        exact Set.mem_iUnion.2 ⟨w,hx⟩
      have sign := (Finset.mem_filter.1 hw').2
      have diff : w ≠ owner x := by
        intro same
        exact outside ⟨rootMem,congrArg unitPhase (same ▸ sign)⟩
      exact Set.mem_iUnion.2 ⟨w,Set.mem_iUnion.2 ⟨owner x,Set.mem_iUnion.2 ⟨diff,hx,h x rootMem⟩⟩⟩
    · exact measure_iUnion_null_iff.2 (fun a => measure_iUnion_null_iff.2 (fun b =>
        measure_iUnion_null_iff.2 (fun diff => depth_intersections_null a b diff)))
  have masses : volume named = ∑ w ∈ picked, volume (cell w) := by
    apply measure_biUnion_finset₀
    · intro a _ b _ diff
      exact depth_intersections_null a b diff
    · intro w _
      have valid := frame_valid n w
      exact (triangle_measurable _ valid.1 valid.2).nullMeasurableSet
  have mass : ∀ w : Address n, normalizedArea (cell w) = ENNReal.ofReal (cellArea w : ℝ) :=
    fun w => normalized_triangle_area _ (frame_valid n w).1
  unfold normalizedArea
  rw [measure_eq_measure_of_null_sdiff subset null, masses, div_eq_mul_inv, Finset.sum_mul]
  change (∑ w ∈ picked, normalizedArea (cell w)) = _
  simp_rw [mass]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => by
    simp only [cellArea,area]
    positivity)]
  congr 1
  unfold phaseMass
  rw [← Finset.sum_filter, Rat.cast_sum]
  rfl

theorem measured_reader_matches {n : ℕ} (owner : Point → Address n) (h : areaLaw owner)
    (decode : Address n → Phase) :
    (∀ p : Phase, normalizedArea (decodedEvent owner decode p) = ENNReal.ofReal (targetMass p : ℝ)) ↔
      realizesTarget decode := by
  unfold realizesTarget
  simp_rw [any_tie_convention_probability owner h decode]
  constructor
  · intro law p
    have nonneg : (0 : ℝ) ≤ (phaseMass decode p : ℝ) := by
      have ratPos : 0 ≤ phaseMass decode p := by
        unfold phaseMass
        apply Finset.sum_nonneg
        intro w _
        by_cases eq : decode w = p
        · rw [ite_eq_left eq]
          unfold cellArea area
          positivity
        · simp [eq]
      exact_mod_cast ratPos
    have right : (0 : ℝ) ≤ (targetMass p : ℝ) := by unfold targetMass; positivity
    have e := congrArg ENNReal.toReal (law p)
    rw [ENNReal.toReal_ofReal nonneg, ENNReal.toReal_ofReal right] at e
    exact_mod_cast e
  · intro law p
    rw [law p]

def planarTargetReader (n : ℕ) : Prop :=
  ∃ (owner : Point → Address n) (decode : Address n → Phase), areaLaw owner ∧
    ∀ p : Phase, normalizedArea (decodedEvent owner decode p) = ENNReal.ofReal (targetMass p : ℝ)

theorem planar_reader_optimal_depth : IsLeast {n : ℕ | planarTargetReader n} 4 := by
  obtain ⟨owner,h⟩ := areaLaw_exists 4
  refine ⟨⟨owner,tableReader,h,(measured_reader_matches owner h tableReader).2 four_digit_reader⟩,?_⟩
  rintro n ⟨o,d,law,hitting⟩
  exact exact_depth.2 (show n ∈ {n : ℕ | ∃ decode : Address n → Phase, realizesTarget decode} from
    ⟨d,(measured_reader_matches o law d).1 hitting⟩)

theorem planar_reader_central_refinement (owner : Point → Address 4) (decode : Address 4 → Phase)
    (h : areaLaw owner)
    (hit : ∀ p : Phase, normalizedArea (decodedEvent owner decode p) = ENNReal.ofReal (targetMass p : ℝ)) :
    Odd (centralCount decode 6) ∧ Odd (centralCount decode 7) ∧
      ∃ a b : Address 4, centralPrefix a ∧ centralPrefix b ∧ decode a ≠ decode b :=
  any_four_digit_reader_refines_center decode ((measured_reader_matches owner h decode).1 hit)

end
end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AreaReader
