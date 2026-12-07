/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The real single-sheet quaternion density realizes the labelled Bloch beat. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Matrix.PosDef

/-!
# Single-sheet Klein64 density matrices

Appendix J.5.3, “Qubit families” (formalization request #1639). Components are
indexed by the vertex-frame row of the square. The fixed left or right
quaternion index chooses one of the six supported families of `K`.
-/

noncomputable section

namespace D5.S3.Quantum.AURICOmega.LabelledQubit

open Matrix
open scoped BigOperators Matrix

abbrev Axis := Fin 4
abbrev Mat := Matrix Axis Axis ℝ

/-- The fixed quaternion index, in the order `i, j, k`. -/
inductive QubitFamily
  | row (left : Fin 3)
  | column (right : Fin 3)
  deriving DecidableEq, Fintype

/-- Given the left index, these are the right indices in the axis, even, and
odd frames respectively. The even row consists of `(i,k), (j,i), (k,j)`. -/
private def rightIndex (frame left : Fin 3) : Fin 3 :=
  ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]] frame left

private def leftIndex (frame right : Fin 3) : Fin 3 :=
  ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] frame right

/-- The cell of `K` carrying the component of the indicated vertex frame. -/
def QubitFamily.cell : QubitFamily → Row → Fin 3 × Fin 3
  | .row a, frame => (a, rightIndex frame a)
  | .column b, frame => (leftIndex frame b, b)

private def imaginaryUnit (a : Fin 3) : Quaternion ℚ :=
  ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] a

private def quaternionBasis (j : Axis) : Quaternion ℚ :=
  ![1, imaginaryUnit 0, imaginaryUnit 1, imaginaryUnit 2] j

private def coordinates (q : Quaternion ℚ) (i : Axis) : ℚ :=
  ![q.re, q.imI, q.imJ, q.imK] i

private def lrRat (a b : Fin 3) : Matrix Axis Axis ℚ :=
  fun i j => coordinates (imaginaryUnit a * quaternionBasis j * imaginaryUnit b) i

private abbrev castMatrix : Matrix Axis Axis ℚ →+* Mat :=
  (Rat.castHom ℝ).mapMatrix

/-- The real matrix of `q ↦ a q b`, in the ordered quaternion basis `1,i,j,k`.
Its columns are the images of the basis vectors. -/
def leftRight (a b : Fin 3) : Mat := castMatrix (lrRat a b)

private def basisRat (f : QubitFamily) (i : Row) : Matrix Axis Axis ℚ :=
  lrRat (f.cell i).1 (f.cell i).2

/-- The observable carrying the amplitude in vertex-frame row `i`. -/
def observable (f : QubitFamily) (i : Row) : Mat :=
  leftRight (f.cell i).1 (f.cell i).2

/-- The entries of `K`, indexed first by the left and then by the right unit. -/
def coefficientMatrix (M : Mat) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => (M * leftRight a b).trace

private def blochMatrix (f : QubitFamily) (v : Row → ℝ) : Mat :=
  ∑ i, v i • observable f i

/-- The real four-dimensional state in the original quaternion coordinates. -/
def density (f : QubitFamily) (v : Row → ℝ) : Mat :=
  (1 / 4 : ℝ) • (1 + blochMatrix f v)

set_option maxRecDepth 4096 in
private theorem lrRat_trace : ∀ a b : Fin 3, (lrRat a b).trace = 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem lrRat_trace_mul : ∀ a b c d : Fin 3,
    (lrRat a b * lrRat c d).trace = if a = c ∧ b = d then 4 else 0 := by
  decide +kernel

private theorem cast_trace (M : Matrix Axis Axis ℚ) :
    (castMatrix M).trace = (M.trace : ℝ) := by
  simp [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply]

private theorem observable_trace (f : QubitFamily) (i : Row) :
    (observable f i).trace = 0 := by
  rw [observable, leftRight, cast_trace, lrRat_trace]
  norm_num

/-- Recover the signed amplitudes in their actual cells of `K`. -/
theorem coefficientMatrix_density (f : QubitFamily) (v : Row → ℝ) (a b : Fin 3) :
    coefficientMatrix (density f v) a b =
      ∑ i, if f.cell i = (a, b) then v i else 0 := by
  have h (i : Row) : (observable f i * leftRight a b).trace =
      if f.cell i = (a, b) then 4 else 0 := by
    rw [observable, leftRight, leftRight, ← map_mul, cast_trace, lrRat_trace_mul]
    simp only [Prod.ext_iff]
    split <;> norm_num
  simp only [coefficientMatrix, density, blochMatrix, Matrix.smul_mul, add_mul, one_mul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.sum_mul, Matrix.trace_sum, smul_eq_mul,
    show (leftRight a b).trace = 0 by rw [leftRight, cast_trace, lrRat_trace]; norm_num,
    zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]
  split <;> ring

private theorem cell_injective : ∀ f : QubitFamily, Function.Injective f.cell := by
  decide +kernel

/-- Frame row `i` has coefficient `v i` in its unique active cell of `K`. -/
theorem coefficientMatrix_density_cell (f : QubitFamily) (v : Row → ℝ) (i : Row) :
    coefficientMatrix (density f v) (f.cell i).1 (f.cell i).2 = v i := by
  rw [coefficientMatrix_density]
  simpa only [Prod.eta, (cell_injective f).eq_iff] using
    (Finset.sum_ite_eq' Finset.univ i v).trans (if_pos (Finset.mem_univ i))

/-- Every signed Bloch vector gives a trace-one matrix. -/
theorem density_trace (f : QubitFamily) (v : Row → ℝ) : (density f v).trace = 1 := by
  norm_num [density, blochMatrix, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum,
    observable_trace]

set_option maxRecDepth 4096 in
private theorem basisRat_symm : ∀ f i, (basisRat f i).transpose = basisRat f i := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem basisRat_square : ∀ f i, basisRat f i * basisRat f i = 1 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem basisRat_anticommute : ∀ f i j, i ≠ j →
    basisRat f i * basisRat f j = -(basisRat f j * basisRat f i) := by
  decide +kernel

private theorem observable_square (f : QubitFamily) (i : Row) :
    observable f i * observable f i = 1 := by
  change castMatrix (basisRat f i) * castMatrix (basisRat f i) = 1
  rw [← map_mul, basisRat_square, map_one]

private theorem observable_anticommute (f : QubitFamily) {i j : Row} (h : i ≠ j) :
    observable f i * observable f j = -(observable f j * observable f i) := by
  change castMatrix (basisRat f i) * castMatrix (basisRat f j) =
    -(castMatrix (basisRat f j) * castMatrix (basisRat f i))
  rw [← map_mul, ← map_mul, ← map_neg, basisRat_anticommute _ _ _ h]

private theorem blochMatrix_square (f : QubitFamily) (v : Row → ℝ) :
    blochMatrix f v * blochMatrix f v = radiusSq (populations v) • (1 : Mat) := by
  simp only [blochMatrix, radiusSq, populations, Fin.sum_univ_three]
  have h01 := observable_anticommute f (by decide : (0 : Row) ≠ 1)
  have h02 := observable_anticommute f (by decide : (0 : Row) ≠ 2)
  have h12 := observable_anticommute f (by decide : (1 : Row) ≠ 2)
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, observable_square,
    h01, h02, h12, smul_neg, ← mul_smul, add_smul, pow_two]
  rw [mul_comm (v 1) (v 0), mul_comm (v 2) (v 0), mul_comm (v 2) (v 1)]
  abel

private theorem density_square (f : QubitFamily) (v : Row → ℝ) :
    density f v * density f v =
      (1 / 16 : ℝ) • ((1 + radiusSq (populations v)) • (1 : Mat) +
        (2 : ℝ) • blochMatrix f v) := by
  have h : (1 + blochMatrix f v) * (1 + blochMatrix f v) =
      (1 + radiusSq (populations v)) • (1 : Mat) + (2 : ℝ) • blochMatrix f v := by
    simp only [add_mul, mul_add, one_mul, mul_one, blochMatrix_square,
      add_smul, one_smul, two_smul]
    abel
  rw [density, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
  norm_num

/-- The population purity is the trace of the square of the real density. -/
theorem density_purity (f : QubitFamily) (v : Row → ℝ) :
    (density f v * density f v).trace = purity (populations v) := by
  rw [density_square]
  simp [blochMatrix, purity, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum,
    observable_trace]
  ring

private def halfFrame : Matrix Axis Axis ℚ :=
  (1 / 2 : ℚ) • !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

/-- Rational columns of the axis, even and odd vertex frames, used before casting to real matrices. -/
def rationalVertexFrame (j : Row) : Matrix Axis Axis ℚ :=
  ![1, halfFrame, diagonal ![-1, 1, 1, 1] * halfFrame] j

/-- Columns give the axis, even half-integer, or odd half-integer vertex frame.
The odd frame is obtained from the even frame by flipping its first coordinate. -/
def vertexFrame (j : Row) : Mat := castMatrix (rationalVertexFrame j)

set_option maxRecDepth 4096 in
private theorem frameRat_ortho : ∀ j, (rationalVertexFrame j).transpose * rationalVertexFrame j = 1 := by
  decide +kernel

private theorem cast_transpose (M : Matrix Axis Axis ℚ) :
    (castMatrix M).transpose = castMatrix M.transpose := rfl

/-- The physical vertex-frame matrices have orthonormal columns. -/
theorem vertexFrame_orthonormal (j : Row) : (vertexFrame j).transpose * vertexFrame j = 1 := by
  rw [vertexFrame, cast_transpose, ← map_mul, frameRat_ortho, map_one]

private theorem cast_diagonal (v : Axis → ℚ) :
    castMatrix (diagonal v) = diagonal (fun i => (v i : ℝ)) := by
  ext i j
  by_cases h : i = j <;> simp [RingHom.mapMatrix_apply, Matrix.diagonal, h]

private def pinchRat (j : Row) (M : Matrix Axis Axis ℚ) : Matrix Axis Axis ℚ :=
  rationalVertexFrame j * diagonal (diag ((rationalVertexFrame j).transpose * M * rationalVertexFrame j)) *
    (rationalVertexFrame j).transpose

set_option maxRecDepth 4096 in
private theorem pinchRat_one : ∀ j, pinchRat j 1 = 1 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem pinchRat_observable : ∀ f j i,
    pinchRat j (basisRat f i) = if j = i then basisRat f i else 0 := by
  decide +kernel

/-- Change into the indicated orthonormal frame, take the diagonal, and change back. -/
def frameDiagonal (j : Row) : Mat →ₗ[ℝ] Mat :=
  let U := vertexFrame j
  { toFun := fun M => U * diagonal (diag (U.transpose * M * U)) * U.transpose
    map_add' := by
      intro M N
      have hd (a b : Axis → ℝ) : diagonal (a + b) = diagonal a + diagonal b :=
        (diagonalLinearMap Axis ℝ ℝ).map_add a b
      simp only [mul_add, add_mul, diag_add, hd]
    map_smul' := by
      intro c M
      simp only [Matrix.mul_smul, Matrix.smul_mul, diag_smul, diagonal_smul,
        RingHom.id_apply] }

private theorem frameDiagonal_cast (j : Row) (M : Matrix Axis Axis ℚ) :
    frameDiagonal j (castMatrix M) = castMatrix (pinchRat j M) := by
  change castMatrix (rationalVertexFrame j) *
    diagonal (diag ((castMatrix (rationalVertexFrame j)).transpose * castMatrix M *
      castMatrix (rationalVertexFrame j))) * (castMatrix (rationalVertexFrame j)).transpose = _
  have h := (castMatrix.map_mul ((rationalVertexFrame j).transpose * M) (rationalVertexFrame j)).trans
    (congrArg (fun N => N * castMatrix (rationalVertexFrame j)) (castMatrix.map_mul _ _))
  simp only [pinchRat, map_mul, cast_diagonal, cast_transpose]
  rw [← h]
  rfl

/-- Retain all diagonal entries in the physical frame and multiply its
off-diagonal entries by `c`. -/
def frameDephase (c : ℝ) (j : Row) (M : Mat) : Mat :=
  c • M + (1 - c) • frameDiagonal j M

private def damp (c : ℝ) (j : Row) (v : Row → ℝ) (i : Row) : ℝ :=
  (if j = i then 1 else c) * v i

/-- The actual vertex frame retains its own signed component. -/
theorem frameDephase_density (c : ℝ) (j : Row) (f : QubitFamily) (v : Row → ℝ) :
    frameDephase c j (density f v) = density f (damp c j v) := by
  have h₁ : frameDiagonal j 1 = 1 := by
    rw [← map_one castMatrix, frameDiagonal_cast, pinchRat_one]
  have hA (i : Row) : frameDiagonal j (observable f i) =
      if j = i then observable f i else 0 := by
    change frameDiagonal j (castMatrix (basisRat f i)) =
      if j = i then castMatrix (basisRat f i) else 0
    rw [frameDiagonal_cast, pinchRat_observable]
    split <;> simp
  simp only [frameDephase, density, map_smul, map_add, h₁, blochMatrix, map_sum, hA,
    smul_comm c (1 / 4 : ℝ) (_ + _), smul_comm (1 - c) (1 / 4 : ℝ) (_ + _),
    ← smul_add, smul_add c, smul_add (1 - c), Finset.smul_sum]
  congr 1
  rw [add_add_add_comm, ← add_smul, show c + (1 - c) = 1 by ring, one_smul,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j = i
  · simp [damp, h, ← mul_smul, ← add_smul]
    congr 1
    ring
  · simp [damp, h, mul_smul]

/-- Trace-normalized matrix squaring. -/
def squareNormalize (M : Mat) : Mat := ((M * M).trace)⁻¹ • (M * M)

private theorem radiusSq_nonneg (v : Row → ℝ) : 0 ≤ radiusSq (populations v) :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

private theorem squareNormalize_density (f : QubitFamily) (v : Row → ℝ) :
    squareNormalize (density f v) =
      density f (fun i => 2 * v i / (1 + radiusSq (populations v))) := by
  have h : (1 + radiusSq (populations v)) ≠ 0 := by linarith [radiusSq_nonneg v]
  rw [squareNormalize, density_purity, density_square]
  simp only [density, purity, smul_smul, smul_add, blochMatrix, Finset.smul_sum]
  have h₁ : ((1 + radiusSq (populations v)) / 4)⁻¹ *
      ((1 / 16 : ℝ) * (1 + radiusSq (populations v))) = 1 / 4 := by
    field_simp
    ring
  rw [h₁]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  field_simp
  ring

/-- Appendix J.5.3's co-moving labelled beat at critical retention, for every
row and column family. The two operations act on real four-by-four matrices. -/
theorem physical_blochBeat (j : Row) (f : QubitFamily) (v : Row → ℝ) :
    squareNormalize (frameDephase criticalRetention j (density f v)) =
      density f (blochBeat j v) := by
  rw [frameDephase_density, squareNormalize_density]
  rfl

/-- The density is real symmetric, hence Hermitian over the real scalars. -/
theorem density_isHermitian (f : QubitFamily) (v : Row → ℝ) :
    (density f v).IsHermitian := by
  have h (i : Row) : (observable f i).transpose = observable f i := by
    change (castMatrix (basisRat f i)).transpose = castMatrix (basisRat f i)
    rw [cast_transpose, basisRat_symm]
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  simp [density, blochMatrix, transpose_sum, h]

private theorem density_quadratic (f : QubitFamily) (v : Row → ℝ) :
    density f v * density f v =
      (1 / 2 : ℝ) • density f v +
        ((radiusSq (populations v) - 1) / 16) • (1 : Mat) := by
  rw [density_square, density]
  simp only [smul_add, smul_smul, add_assoc]
  rw [add_comm (((1 / 2 : ℝ) * (1 / 4)) • blochMatrix f v),
    ← add_assoc, ← add_smul]
  congr 1 <;> congr 1 <;> ring

/-- Bloch radius in the real quaternion coordinates. -/
def densityRadius (v : Row → ℝ) : ℝ := Real.sqrt (radiusSq (populations v))

private theorem density_eigenvalue (f : QubitFamily) (v : Row → ℝ) (i : Axis) :
    (density_isHermitian f v).eigenvalues i = (1 + densityRadius v) / 4 ∨
      (density_isHermitian f v).eigenvalues i = (1 - densityRadius v) / 4 := by
  let H := density_isHermitian f v
  let u : Axis → ℝ := ⇑(H.eigenvectorBasis i)
  let eigenvalue := H.eigenvalues i
  have hu : u ≠ 0 := by
    intro he
    apply H.eigenvectorBasis.toBasis.ne_zero i
    exact PiLp.ext (congrFun he)
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have he : density f v *ᵥ u = eigenvalue • u := H.mulVec_eigenvectorBasis i
  have hmul : (eigenvalue * eigenvalue) • u =
      ((1 / 2 : ℝ) * eigenvalue + (radiusSq (populations v) - 1) / 16) • u := calc
    _ = (density f v * density f v) *ᵥ u := by
      rw [← mulVec_mulVec, he, mulVec_smul, he, smul_smul]
    _ = _ := by
      rw [density_quadratic, add_mulVec, smul_mulVec, smul_mulVec, he, one_mulVec,
        smul_smul, add_smul]
  have heigenvalue := mul_right_cancel₀ hk (congrFun hmul k)
  have hR : densityRadius v ^ 2 = radiusSq (populations v) :=
    Real.sq_sqrt (radiusSq_nonneg v)
  have hfactor : (eigenvalue - (1 + densityRadius v) / 4) *
      (eigenvalue - (1 - densityRadius v) / 4) = 0 := by
    nlinarith only [heigenvalue, hR]
  simpa only [mul_eq_zero, sub_eq_zero] using hfactor

/-- At positive radius the characteristic polynomial has two distinct roots,
each of multiplicity two. -/
theorem density_charpoly (f : QubitFamily) (v : Row → ℝ) (hr : 0 < densityRadius v) :
    (density f v).charpoly =
      (Polynomial.X - Polynomial.C ((1 + densityRadius v) / 4)) ^ 2 *
      (Polynomial.X - Polynomial.C ((1 - densityRadius v) / 4)) ^ 2 := by
  have ht := (density_isHermitian f v).trace_eq_sum_eigenvalues
  rw [density_trace, Fin.sum_univ_four] at ht
  simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
  rw [(density_isHermitian f v).charpoly_eq, Fin.prod_univ_four]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rcases density_eigenvalue f v 0 with h₀ | h₀ <;>
    rcases density_eigenvalue f v 1 with h₁ | h₁ <;>
    rcases density_eigenvalue f v 2 with h₂ | h₂ <;>
    rcases density_eigenvalue f v 3 with h₃ | h₃ <;>
    simp only [h₀, h₁, h₂, h₃] at ht ⊢ <;>
    first | linarith | ring

/-- Positivity of the trace-one density is exactly the Bloch ball condition. -/
theorem density_posSemidef_iff (f : QubitFamily) (v : Row → ℝ) :
    (density f v).PosSemidef ↔ physical (populations v) := by
  rw [(density_isHermitian f v).posSemidef_iff_eigenvalues_nonneg]
  simp only [Pi.le_def, Pi.zero_apply]
  have hn : 0 ≤ densityRadius v := Real.sqrt_nonneg _
  have hR : densityRadius v ≤ 1 ↔ radiusSq (populations v) ≤ 1 := by
    rw [densityRadius, Real.sqrt_le_iff]
    norm_num
  constructor
  · intro hp
    refine ⟨fun i => sq_nonneg (v i), hR.mp ?_⟩
    by_contra! hr
    have hall (i : Axis) : (density_isHermitian f v).eigenvalues i =
        (1 + densityRadius v) / 4 := by
      rcases density_eigenvalue f v i with h | h
      · exact h
      · have hi := hp i
        linarith
    have ht := (density_isHermitian f v).trace_eq_sum_eigenvalues
    simp only [density_trace, Fin.sum_univ_four, hall, RCLike.ofReal_real_eq_id, id_eq] at ht
    linarith
  · intro hp i
    rcases density_eigenvalue f v i with h | h <;>
      rw [h] <;> linarith [hR.mpr hp.2]

end D5.S3.Quantum.AURICOmega.LabelledQubit
