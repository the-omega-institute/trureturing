/- GID: D5/S3/Arith/Lattices/Golay/LeechCubicProbeRank
   generality: I
   mirror-B: D5/B/S3/Arith/Lattices/Golay/LeechCubicProbeRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The regular actual Golay cubic probes have exterior coefficient rank sixty-six. -/


import D5.S3.Arith.Lattices.Golay.LeechCubicRotation
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-! Regular supported probes in the original ordered Golay coordinates. -/

open scoped BigOperators
open Matrix

namespace D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank
open LeechCubicRotation

set_option maxRecDepth 65536

/-- Exact characteristic-zero coefficient algebra; omega squared is minus three. -/
abbrev K := QuadraticAlgebra ℚ (-3) 0

/-- Coordinates of the four projected axes in the projected difference frame. -/
def axisCoordinates : Fin 4 → Fin 2 → K :=
  ![![⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩],
    ![⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩],
    ![⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩],
    ![⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩]]

/-- The spectral projection on one literal ordered tetrad. -/
def blockProjection : Matrix (Fin 4) (Fin 4) K := fun i j =>
  ⟨(if i = j then 1/2 else 0),
    -((hadamard i j : ℚ) + if i = j then 1 else 0)/6⟩

/-- The literal cubic block, over the exact coefficient algebra. -/
def blockCubic : Matrix (Fin 4) (Fin 4) K :=
  fun i j => algebraMap ℚ K ((hadamard i j : ℚ)/2)

/-- The actual cubic defect on one ordered tetrad. -/
def blockDefect : Matrix (Fin 4) (Fin 4) K := 1 - blockCubic

/-- Projected differences of the first and last pair of axes in a tetrad. -/
def blockFrame : Matrix (Fin 4) (Fin 2) K := fun i k =>
  (blockProjection * blockDefect) i ⟨2*k.val, by omega⟩ -
  (blockProjection * blockDefect) i ⟨2*k.val+1, by omega⟩

/-- The chart is for the projection of the actual defect, on every axis. -/
theorem four_axis_chart :
    blockFrame * Matrix.transpose axisCoordinates = blockProjection * blockDefect := by
  decide +kernel

/-- This is the spectral projection for the literal Hadamard block. -/
theorem block_spectral :
    blockProjection * blockProjection = blockProjection ∧
    blockCubic * blockProjection = (⟨-1/2, 1/2⟩ : K) • blockProjection := by
  decide +kernel

/-- A polarization is a difference of the first or last pair of one ordered tetrad. -/
def alphaAxes (t : Fin 12) : Fin 24 × Fin 24 :=
  (tetrad ⟨t.val/2, by omega⟩ ⟨2*(t.val%2), by omega⟩,
   tetrad ⟨t.val/2, by omega⟩ ⟨2*(t.val%2)+1, by omega⟩)

/-- Rows and exterior columns are grouped with lengths eleven through one. -/
abbrev Index := (t : Fin 11) × Fin (11-t.val)

/-- The upper member of the increasing exterior pair indexed by a column. -/
def upper (c : Index) : Fin 12 := ⟨c.1.val+1+c.2.val, by have := c.2.isLt; omega⟩

/-- The lower member of the increasing exterior pair. -/
def lower (c : Index) : Fin 12 := ⟨c.1.val, by omega⟩

/-- The complementary axis list, followed by the two common final-tetrad anchors. -/
def gammaAxes (r : Index) : (Fin 6 × Fin 4) × (Fin 6 × Fin 4) :=
  let t := r.1.val
  let k := r.2.val
  if t < 10 then
    if k < 9-t then
      let p := t+1+k
      ((5, 0), if t%2=0 ∧ k=0 then (⟨t/2, by omega⟩, 2)
        else (⟨p/2, by omega⟩, ⟨p%2, by omega⟩))
    else if k = 9-t then ((5, 0), (5, 1))
    else ((5, 2), (5, 3))
  else ((5, 2), (0, 0))

/-- The exact integer preimage of the polarization in the original Golay coordinates. -/
def alphaPreimage (t : Fin 12) : IntegerLeech.IntVector :=
  shortVector (alphaAxes t).1 (alphaAxes t).2 1 (-1)

/-- The regular probe's exact integer preimage. -/
def gammaPreimage (r : Index) : IntegerLeech.IntVector :=
  let a := gammaAxes r
  shortVector (tetrad a.1.1 a.1.2) (tetrad a.2.1 a.2.2) 1 1

/-- The actual real defect vectors, using the existing cubic operator. -/
noncomputable def alpha (t : Fin 12) : RealLeech.Space :=
  let x := RealLeech.castLinear (alphaPreimage t)
  x - cubic x

/-- The actual regular real defect probes. -/
noncomputable def gamma (r : Index) : RealLeech.Space :=
  let x := RealLeech.castLinear (gammaPreimage r)
  x - cubic x

private theorem support_facts :
    (∀ t, (alphaAxes t).1 ≠ (alphaAxes t).2) ∧
    (∀ r : Index, let a := gammaAxes r
      tetrad a.1.1 a.1.2 ≠ tetrad a.2.1 a.2.2) ∧
    (∀ r : Index, ∀ i, alphaPreimage (lower r) i = 0 ∨ gammaPreimage r i = 0) := by
  decide +kernel

/-- All sixty-six pairs are actual lattice vectors of square twelve and are orthogonal. -/
theorem actual_probes (r : Index) :
    alpha (lower r) ∈ RealLeech.lattice ∧ gamma r ∈ RealLeech.lattice ∧
    RealLeech.pairing (alpha (lower r)) (alpha (lower r)) = 12 ∧
    RealLeech.pairing (gamma r) (gamma r) = 12 ∧
    RealLeech.pairing (alpha (lower r)) (gamma r) = 0 := by
  have ha := short_probe _ _ (support_facts.1 (lower r)) 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hg := short_probe _ _ (support_facts.2.1 r) 1 1 (Or.inl rfl) (Or.inl rfl)
  refine ⟨ha.2.2.1, hg.2.2.1, ha.2.2.2, hg.2.2.2, ?_⟩
  apply defect_orthogonal
  intro i
  rcases support_facts.2.2 r i with hi | hi
  · left; change (alphaPreimage (lower r) i : ℝ) = 0; rw [hi]; norm_num
  · right; change (gammaPreimage r i : ℝ) = 0; rw [hi]; norm_num

/-- Coordinates of a preimage, normalized by the actual difference vectors of size four. -/
def preimageCoordinates (x : IntegerLeech.IntVector) (k : Fin 12) : K :=
  ∑ j : Fin 4, axisCoordinates j ⟨k.val%2, by omega⟩ *
    algebraMap ℚ K ((x (tetrad ⟨k.val/2, by omega⟩ j) : ℚ)/4)

private theorem alpha_coordinates : ∀ t k : Fin 12,
    preimageCoordinates (alphaPreimage t) k = if t = k then 1 else 0 := by
  decide +kernel

/-- Coordinates computed from the two actual support axes. -/
def gammaCoordinates (r : Index) (k : Fin 12) : K :=
  let a := gammaAxes r
  (if a.1.1.val = k.val/2 then axisCoordinates a.1.2 ⟨k.val%2, by omega⟩ else 0) +
  (if a.2.1.val = k.val/2 then axisCoordinates a.2.2 ⟨k.val%2, by omega⟩ else 0)

/-- The regular coordinates are computed from the actual integer preimages. -/
theorem gamma_coordinates : ∀ r : Index, ∀ k,
    preimageCoordinates (gammaPreimage r) k = gammaCoordinates r k := by
  decide +kernel

/-- Exterior coefficient rows of the regular supports in their projected difference frame. -/
def coefficientMatrix : Matrix Index Index K := fun r c =>
  (if lower r = lower c then gammaCoordinates r (upper c) else 0) -
  (if lower r = upper c then gammaCoordinates r (lower c) else 0)

/-- Each matrix entry is the actual alternating two by two coordinate coefficient. -/
theorem coefficientMatrix_actual (r c : Index) :
    coefficientMatrix r c =
      preimageCoordinates (alphaPreimage (lower r)) (lower c) *
        preimageCoordinates (gammaPreimage r) (upper c) -
      preimageCoordinates (alphaPreimage (lower r)) (upper c) *
        preimageCoordinates (gammaPreimage r) (lower c) := by
  rw [alpha_coordinates, alpha_coordinates, gamma_coordinates, gamma_coordinates]
  simp [coefficientMatrix, ite_mul]

private theorem triangular : coefficientMatrix.BlockTriangular
    (fun r : Index => OrderDual.toDual r.1) := by
  decide +kernel

private def diagonalBlock (t : Fin 11) : Matrix (Fin (11-t.val)) (Fin (11-t.val)) K :=
  fun i j => coefficientMatrix ⟨t,i⟩ ⟨t,j⟩

private def blockInverse (t : Fin 11) : Matrix (Fin (11-t.val)) (Fin (11-t.val)) K :=
  match t with
  | ⟨0, _⟩ => ![![⟨1, (-1/3)⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, (1/3)⟩, ⟨0, (1/3)⟩],
      ![0, 1, ⟨-1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 1, ⟨-1, 0⟩, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, ⟨0, 1⟩, 0, 0, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 0, 1, ⟨-1, 0⟩, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, ⟨0, 1⟩, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 0, 0, 0, 1, ⟨-1, 0⟩, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨1, _⟩ => ![![1, ⟨-1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 1, ⟨-1, 0⟩, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, ⟨0, 1⟩, 0, 0, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 1, ⟨-1, 0⟩, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, ⟨0, 1⟩, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 0, 0, 1, ⟨-1, 0⟩, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 0, 0, 0, 0, ⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![0, 0, 0, 0, 0, 0, 0, 0, ⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨2, _⟩ => ![![⟨1, (-1/3)⟩, 0, 0, 0, 0, 0, 0, ⟨0, (1/3)⟩, ⟨0, (1/3)⟩],
      ![0, 1, ⟨-1, 0⟩, 0, 0, 0, 0, 0, 0],
      ![0, 1, ⟨0, 1⟩, 0, 0, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 1, ⟨-1, 0⟩, 0, 0, 0, 0],
      ![0, 0, 0, 1, ⟨0, 1⟩, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 0, 1, ⟨-1, 0⟩, 0, 0],
      ![0, 0, 0, 0, 0, 1, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 0, 0, 0, ⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![0, 0, 0, 0, 0, 0, 0, ⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨3, _⟩ => ![![1, ⟨-1, 0⟩, 0, 0, 0, 0, 0, 0],
      ![1, ⟨0, 1⟩, 0, 0, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 1, ⟨-1, 0⟩, 0, 0, 0, 0],
      ![0, 0, 1, ⟨0, 1⟩, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 1, ⟨-1, 0⟩, 0, 0],
      ![0, 0, 0, 0, 1, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 0, 0, ⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![0, 0, 0, 0, 0, 0, ⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨4, _⟩ => ![![⟨1, (-1/3)⟩, 0, 0, 0, 0, ⟨0, (1/3)⟩, ⟨0, (1/3)⟩],
      ![0, 1, ⟨-1, 0⟩, 0, 0, 0, 0],
      ![0, 1, ⟨0, 1⟩, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 1, ⟨-1, 0⟩, 0, 0],
      ![0, 0, 0, 1, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, 0, ⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![0, 0, 0, 0, 0, ⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨5, _⟩ => ![![1, ⟨-1, 0⟩, 0, 0, 0, 0],
      ![1, ⟨0, 1⟩, 0, 0, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 1, ⟨-1, 0⟩, 0, 0],
      ![0, 0, 1, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, 0, ⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![0, 0, 0, 0, ⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨6, _⟩ => ![![⟨1, (-1/3)⟩, 0, 0, ⟨0, (1/3)⟩, ⟨0, (1/3)⟩],
      ![0, 1, ⟨-1, 0⟩, 0, 0],
      ![0, 1, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, 0, ⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![0, 0, 0, ⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨7, _⟩ => ![![1, ⟨-1, 0⟩, 0, 0],
      ![1, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
      ![0, 0, ⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![0, 0, ⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨8, _⟩ => ![![⟨1, (-1/3)⟩, ⟨0, (1/3)⟩, ⟨0, (1/3)⟩],
      ![0, ⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![0, ⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨9, _⟩ => ![![⟨(-1/2), (-1/2)⟩, ⟨(1/2), (-1/2)⟩],
      ![⟨(-1/2), (1/2)⟩, ⟨(-1/2), (-1/2)⟩]]
  | ⟨10, _⟩ => ![![⟨1, (-1/3)⟩]]

private theorem block_inverse (t : Fin 11) : diagonalBlock t * blockInverse t = 1 := by
  fin_cases t <;> decide +kernel

/-- A root of minus three, used for the characteristic-zero lift. -/
noncomputable def complexRoot : ℂ := (Real.sqrt 3 : ℂ) * Complex.I

private theorem complexRoot_square : complexRoot * complexRoot = (-3 : ℂ) := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    exact_mod_cast hs
  dsimp [complexRoot]
  calc
    _ = (Real.sqrt 3 : ℂ)^2 * Complex.I^2 := by ring
    _ = -3 := by rw [h, Complex.I_sq]; norm_num

/-- Exact lift into the complex numbers; no finite-field inference is used. -/
noncomputable def complexLift : K →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨complexRoot, by simpa using complexRoot_square⟩

/-- The complex exterior coefficient matrix of the actual regular supports. -/
noncomputable def complexMatrix : Matrix Index Index ℂ := coefficientMatrix.map complexLift

private theorem diagonal_det_ne_zero (t : Fin 11) :
    ((diagonalBlock t).map complexLift).det ≠ 0 := by
  have hi : (diagonalBlock t).map complexLift * (blockInverse t).map complexLift = 1 := by
    rw [← Matrix.map_mul, block_inverse]
    simp
  have hd := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

private def fiberEquiv (t : (Fin 11)ᵒᵈ) :
    Fin (11-(OrderDual.ofDual t).val) ≃
      {r : Index // OrderDual.toDual r.1 = t} where
  toFun i := ⟨⟨OrderDual.ofDual t,i⟩, rfl⟩
  invFun r := by
    have h : r.val.1 = OrderDual.ofDual t := r.property
    exact h ▸ r.val.2
  left_inv i := rfl
  right_inv r := by
    rcases r with ⟨⟨u,i⟩,h⟩
    change u = OrderDual.ofDual t at h
    subst u
    rfl

/-- Nondegeneracy over the complex numbers for the explicitly defined regular probes. -/
theorem complex_det_ne_zero : complexMatrix.det ≠ 0 := by
  unfold complexMatrix
  rw [(triangular.map complexLift).det_fintype]
  apply Finset.prod_ne_zero_iff.mpr
  intro t _
  have h := diagonal_det_ne_zero (OrderDual.ofDual t)
  have he := Matrix.det_reindex_self (fiberEquiv t)
    ((diagonalBlock (OrderDual.ofDual t)).map complexLift)
  rw [← he] at h
  have hm : Matrix.reindex (fiberEquiv t) (fiberEquiv t)
      ((diagonalBlock (OrderDual.ofDual t)).map complexLift) =
      (coefficientMatrix.map complexLift).toSquareBlock
        (fun r : Index => OrderDual.toDual r.1) t := by
    ext ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩
    change a = OrderDual.ofDual t at ha
    change b = OrderDual.ofDual t at hb
    subst a
    subst b
    rfl
  rwa [hm] at h

/-- The actual regular probe coefficient rank is sixty-six in characteristic zero. -/
theorem complex_rank : complexMatrix.rank = 66 := by
  rw [Matrix.rank_of_det_ne_zero complex_det_ne_zero]
  decide +kernel

/-- The sixty-six exterior coefficient rows are linearly independent over the complex numbers. -/
theorem complex_rows_independent : LinearIndependent ℂ complexMatrix :=
  Matrix.linearIndependent_rows_of_det_ne_zero complex_det_ne_zero

private theorem cubic_in_ordered_coordinates (x : RealLeech.Space) (b : Fin 6) (i : Fin 4) :
    cubic x (tetrad b i) =
      (∑ j : Fin 4, (hadamard i j : ℝ) * x (tetrad b j))/2 := by
  fin_cases b <;> fin_cases i <;> rfl

/-- The lifted defect matrix is the complexification of the existing real cubic defect. -/
theorem actual_defect_coordinates (x : RealLeech.Space) (b : Fin 6) (i : Fin 4) :
    (∑ j : Fin 4, complexLift (blockDefect i j) * (x (tetrad b j) : ℂ)) =
      ((x - cubic x) (tetrad b i) : ℂ) := by
  simp only [Pi.sub_apply, cubic_in_ordered_coordinates]
  fin_cases i <;>
    norm_num [blockDefect, blockCubic, complexLift, QuadraticAlgebra.lift_apply_apply,
      LeechCubicRotation.hadamard, Fin.sum_univ_succ, Matrix.one_apply, Matrix.sub_apply] <;>
    simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      zero_smul, add_zero] <;> ring

private def pairCoordinate (b : Fin 6) (k : Fin 2) : Fin 12 := ⟨2*b.val+k.val, by omega⟩

/-- The projected actual preimage in each ordered tetrad, with the size-four normalization. -/
def projectedPreimage (x : IntegerLeech.IntVector) (b : Fin 6) : Fin 4 → K :=
  (blockProjection * blockDefect) *ᵥ
    (fun j => algebraMap ℚ K ((x (tetrad b j) : ℚ)/4))

/-- Every projected preimage has the claimed coordinates in the actual defect difference frame. -/
theorem projected_preimage_coordinates (x : IntegerLeech.IntVector) (b : Fin 6) :
    projectedPreimage x b = blockFrame *ᵥ
      (fun k : Fin 2 => preimageCoordinates x (pairCoordinate b k)) := by
  have hdiv (k : Fin 2) : (pairCoordinate b k).val/2 = b.val := by
    dsimp [pairCoordinate]; omega
  have hmod (k : Fin 2) : (pairCoordinate b k).val%2 = k.val := by
    dsimp [pairCoordinate]; omega
  unfold projectedPreimage
  rw [← four_axis_chart, ← Matrix.mulVec_mulVec]
  congr 1
  funext k
  change (∑ j : Fin 4, axisCoordinates j k *
    algebraMap ℚ K ((x (tetrad b j) : ℚ)/4)) = _
  simp only [preimageCoordinates, hdiv, hmod]

/-- The projected preimage is exactly the spectral projection of the actual real defect. -/
theorem complex_projected_preimage (x : IntegerLeech.IntVector) (b : Fin 6) (i : Fin 4) :
    complexLift (projectedPreimage x b i) =
      ∑ j : Fin 4, complexLift (blockProjection i j) *
        (((RealLeech.castLinear x - cubic (RealLeech.castLinear x)) (tetrad b j) : ℂ)/4) := by
  unfold projectedPreimage
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hx (k : Fin 4) :
      complexLift (algebraMap ℚ K ((x (tetrad b k) : ℚ)/4)) =
        ((RealLeech.castLinear x (tetrad b k) : ℂ)/4) := by
    simp [RealLeech.castLinear]
  simp_rw [hx, ← mul_div_assoc, ← Finset.sum_div, actual_defect_coordinates]
  simp only [← mul_div_assoc, ← Finset.sum_div]

private def blockDecoder : Matrix (Fin 2) (Fin 4) K :=
  ![![⟨1/2, 1/2⟩, 0, 0, 0], ![1, ⟨1/2, -1/2⟩, 0, 0]]

private theorem frame_left_inverse : blockDecoder * blockFrame = 1 := by
  decide +kernel

/-- The projected defect differences are independent after the characteristic-zero lift. -/
theorem complex_frame_injective :
    Function.Injective (Matrix.mulVec ((blockFrame).map complexLift)) := by
  have hi : blockDecoder.map complexLift * blockFrame.map complexLift = 1 := by
    rw [← Matrix.map_mul, frame_left_inverse]; simp
  intro v w h
  have he := congrArg (Matrix.mulVec (blockDecoder.map complexLift)) h
  simpa only [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec] using he

/-- Reordering by the six ordered tetrads covers each actual Golay coordinate exactly once. -/
theorem tetrad_bijective : Function.Bijective (fun p : Fin 6 × Fin 4 => tetrad p.1 p.2) := by
  decide +kernel

private def currentInverse (r : Index) : K :=
  if r.1.val = 10 then ⟨1, -1/3⟩
  else if r.2.val < 9-r.1.val then ⟨1, 1⟩
  else if r.2.val = 9-r.1.val then ⟨1/2, 1/2⟩ else ⟨1/2, -1/2⟩

private theorem current_inverse : ∀ r : Index,
    gammaCoordinates r 11 * currentInverse r = 1 := by
  decide +kernel

/-- The same current, the last difference coordinate, is nonzero on every regular probe. -/
theorem current_ne_zero (r : Index) : complexLift (gammaCoordinates r 11) ≠ 0 := by
  have h := congrArg complexLift (current_inverse r)
  simp only [map_mul, map_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-- The Cartan coordinate carrier dual to the projected difference coordinates. -/
abbrev Cartan := Fin 12 → ℂ

/-- Evaluation by the projected coordinate vector of an actual integer preimage. -/
noncomputable def preimageCovector (x : IntegerLeech.IntVector) : Module.Dual ℂ Cartan where
  toFun v := ∑ k, complexLift (preimageCoordinates x k) * v k
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum, mul_left_comm]

/-- Exterior dual row obtained from the actual polarization and regular probe. -/
noncomputable def exteriorRow (r : Index) : Module.Dual ℂ (⋀[ℂ]^2 Cartan) :=
  exteriorPower.pairingDual ℂ Cartan 2 (exteriorPower.ιMulti ℂ 2
    ![preimageCovector (alphaPreimage (lower r)), preimageCovector (gammaPreimage r)])

private noncomputable def coordinateVector (k : Fin 12) : Cartan :=
  Pi.single k 1

private noncomputable def exteriorCoordinate (c : Index) : ⋀[ℂ]^2 Cartan :=
  exteriorPower.ιMulti ℂ 2 ![coordinateVector (lower c), coordinateVector (upper c)]

private theorem preimageCovector_coordinate (x : IntegerLeech.IntVector) (k : Fin 12) :
    preimageCovector x (coordinateVector k) = complexLift (preimageCoordinates x k) := by
  classical
  simp [preimageCovector, coordinateVector, Pi.single_apply]

/-- The full complex matrix consists of evaluations of the actual exterior-dual rows. -/
theorem exteriorRow_coordinates (r c : Index) :
    exteriorRow r (exteriorCoordinate c) = complexMatrix r c := by
  rw [exteriorRow, exteriorCoordinate, exteriorPower.pairingDual_ιMulti_ιMulti,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    preimageCovector_coordinate]
  rw [complexMatrix, Matrix.map_apply, coefficientMatrix_actual]
  simp only [map_sub, map_mul]
  ring

private noncomputable def exteriorEvaluation :
    Module.Dual ℂ (⋀[ℂ]^2 Cartan) →ₗ[ℂ] (Index → ℂ) where
  toFun f c := f (exteriorCoordinate c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The sixty-six actual exterior-dual probe rows are linearly independent. -/
theorem exterior_rows_independent : LinearIndependent ℂ exteriorRow := by
  apply LinearIndependent.of_comp exteriorEvaluation
  have he : exteriorEvaluation ∘ exteriorRow = complexMatrix := by
    ext r c
    exact exteriorRow_coordinates r c
  rw [he]
  exact complex_rows_independent

/-- All twelve projected difference coordinates are unique across the original six tetrads. -/
theorem complex_coordinates_unique (v w : Fin 12 → ℂ)
    (h : ∀ b : Fin 6, blockFrame.map complexLift *ᵥ
      (fun k => v (pairCoordinate b k)) = blockFrame.map complexLift *ᵥ
      (fun k => w (pairCoordinate b k))) : v = w := by
  ext t
  let b : Fin 6 := ⟨t.val/2, by omega⟩
  let k : Fin 2 := ⟨t.val%2, by omega⟩
  have he := congrFun (complex_frame_injective (h b)) k
  have hp : pairCoordinate b k = t := by
    apply Fin.ext
    dsimp [pairCoordinate, b, k]
    omega
  simpa only [hp] using he

private theorem exterior_card_dimension :
    Fintype.card Index = Module.finrank ℂ (Module.Dual ℂ (⋀[ℂ]^2 Cartan)) := by
  rw [Subspace.dual_finrank_eq, exteriorPower.finrank_eq]
  norm_num [Cartan, Module.finrank_pi, Module.finrank_self]
  decide +kernel

/-- The regular actual probe rows form a basis of the entire exterior dual. -/
noncomputable def exteriorRowBasis : Module.Basis Index ℂ (Module.Dual ℂ (⋀[ℂ]^2 Cartan)) :=
  basisOfLinearIndependentOfCardEqFinrank exterior_rows_independent exterior_card_dimension

/-- No nonzero exterior vector is invisible to all sixty-six actual regular rows. -/
theorem exterior_rows_separate (z : ⋀[ℂ]^2 Cartan) :
    (∀ r : Index, exteriorRow r z = 0) ↔ z = 0 := by
  constructor
  · intro hz
    apply (Module.forall_dual_apply_eq_zero_iff ℂ z).mp
    intro f
    have hspan := exterior_rows_independent.span_eq_top_of_card_eq_finrank
      exterior_card_dimension
    have hf : f ∈ Submodule.span ℂ (Set.range exteriorRow) := by rw [hspan]; trivial
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨r,rfl⟩ := hf; exact hz r
    | zero => rfl
    | add f g _ _ hf hg => simp [hf,hg]
    | smul a f _ hf => simp [hf]
  · rintro rfl r
    exact map_zero _

#print axioms complex_coordinates_unique
#print axioms exterior_rows_separate

#print axioms actual_defect_coordinates
#print axioms complex_projected_preimage
#print axioms projected_preimage_coordinates
#print axioms complex_frame_injective
#print axioms current_ne_zero
#print axioms exterior_rows_independent

#print axioms four_axis_chart
#print axioms block_spectral
#print axioms actual_probes
#print axioms coefficientMatrix_actual
#print axioms complex_det_ne_zero
#print axioms complex_rank
#print axioms complex_rows_independent

end D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank
