/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A shared Gram frame gives a linear bound on the normalized spectral tail. -/

import D5.S3.Quantum.Measurement.OverlapLowRankDistance
import D5.S3.Quantum.Schatten.SingularValueOrder
import D5.S3.Quantum.Matrix.CartesianVariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Logic.Equiv.Option
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Basis
open Matrix
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Unitary conjugation preserves the squared Frobenius norm of a
residual without any Hermiticity assumption. -/
private theorem frobenius_in_basis (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    RHLinalg.frobSq ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)) = RHLinalg.frobSq A := by
  let W := (U : Matrix n n ℂ)
  have cancel : W * Wᴴ = 1 := mem_unitaryGroup_iff.mp U.2
  have eq : (Wᴴ * A * W)ᴴ * (Wᴴ * A * W) = Wᴴ * (Aᴴ * A) * W := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Wᴴ * Aᴴ * (W * Wᴴ) * A * W := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [cancel, Matrix.mul_assoc]
  unfold RHLinalg.frobSq
  change ((Wᴴ*A*W)ᴴ*(Wᴴ*A*W)).trace.re = (Aᴴ*A).trace.re
  rw [eq, Matrix.trace_mul_comm (Wᴴ * (Aᴴ * A)) W, ← Matrix.mul_assoc, cancel, Matrix.one_mul]

/-- A row outer product remains a row outer product in the new basis. -/
private theorem outer_in_basis (U : Matrix n n ℂ) (v : n → ℂ) :
    Uᴴ * vecMulVec (star v) v * U = vecMulVec (star (v ᵥ* U)) (v ᵥ* U) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_vecMul]

/-- The largest eigenvalue of a positive unit Frobenius frame has
squared magnitude at least the reciprocal of the dimension. -/
theorem largest_square_of_unit_frame (A : Matrix n n ℂ) (pos : A.PosSemidef)
    (normOne : RHLinalg.frobSq A = 1) (k : n)
    (top : ∀ i, pos.isHermitian.eigenvalues i ≤ pos.isHermitian.eigenvalues k) :
    1 ≤ (Fintype.card n : ℝ)*(pos.isHermitian.eigenvalues k)^2 := by
  let U := pos.isHermitian.eigenvectorUnitary
  let eig := pos.isHermitian.eigenvalues
  have spectral : (U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ) = diagonal (fun j => (eig j : ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal, U, eig] using
      pos.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have one := (frobenius_in_basis U A).trans normOne
  rw [spectral] at one
  have squares : (∑ j, (eig j)^2) = 1 := by
    unfold RHLinalg.frobSq at one
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at one
    simpa only [RCLike.re_eq_complex_re, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, pow_two] using one
  rw [← squares]
  calc
    _ ≤ ∑ j : n, eig k ^ 2 := Finset.sum_le_sum fun j _ =>
      (sq_le_sq₀ (pos.eigenvalues_nonneg j) (pos.eigenvalues_nonneg k)).mpr (top j)
    _ = _ := by simp [eig]

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Basis

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Tail

variable {J K : Type} [Fintype J] [Fintype K]

private theorem young_three_halves (x y : ℝ) :
    (x+y)^2 ≤ (3/2)*x^2 + 3*y^2 := by
  nlinarith [sq_nonneg (x-2*y)]

/-- In the common-frame case, a positive gap in each leading coefficient
lets the centered off-diagonal residual bound the common tail energy linearly. -/
private theorem common_frame_tail (u v : J → K → ℂ) (a b : J → ℂ) (L D g : ℝ) (gap : 0 < g)
    (firstTail : (∑ i, ∑ j, ‖u i j‖^2) = L)
    (secondTail : (∑ i, ∑ j, ‖v i j‖^2) = L)
    (floor : ∀ i, g ≤ ‖b i‖^2)
    (compare : ∀ i, ‖a i‖^2 / 2 ≤ ‖b i‖^2)
    (residualBound : (∑ i, ∑ j,
      ‖star (b i) * v i j - (1/2 : ℂ) * star (a i) * u i j‖^2) ≤ D) :
    L ≤ 12*D/g := by
  let r (i : J) (j : K) := star (b i) * v i j - (1/2 : ℂ) * star (a i) * u i j
  have coordinate (i : J) (j : K) :
      ‖v i j‖^2 ≤ (3/4)*‖u i j‖^2 + (3/g)*‖r i j‖^2 := by
    let x := (1/2 : ℂ) * star (a i) * u i j
    have eq : star (b i) * v i j = x + r i j := by dsimp [x,r]; ring
    have tri : ‖star (b i) * v i j‖ ≤ ‖x‖ + ‖r i j‖ := by
      rw [eq]
      exact norm_add_le _ _
    have quad := (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg x) (norm_nonneg (r i j)))).mpr tri
    have yn := quad.trans (young_three_halves ‖x‖ ‖r i j‖)
    have halfNorm : ‖(1/2 : ℂ)‖ = 1/2 := by
      rw [show (1 / 2 : ℂ) = ((1/2 : ℝ):ℂ) by norm_num, Complex.norm_real]
      norm_num
    dsimp [x] at yn
    simp only [norm_mul, Complex.norm_conj, halfNorm] at yn
    have cpos : 0 < ‖b i‖^2 := gap.trans_le (floor i)
    have linear := mul_le_mul_of_nonneg_right (compare i)
      (sq_nonneg ‖u i j‖)
    have rescaled := mul_le_mul_of_nonneg_right (floor i)
      (show 0 ≤ (3/g)*‖r i j‖^2 by positivity)
    have exactScale : g * ((3/g)*‖r i j‖^2) = 3*‖r i j‖^2 := by
      field_simp [gap.ne']
    rw [exactScale] at rescaled
    apply (mul_le_mul_iff_right₀ cpos).mp
    nlinarith only [yn, linear, rescaled]
  have aggregate := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => coordinate i j
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at aggregate
  rw [firstTail, secondTail] at aggregate
  have e := mul_le_mul_of_nonneg_left residualBound (by positivity : 0 ≤ 3/g)
  change (3/g)*∑ i, ∑ j, ‖r i j‖^2 ≤ (3/g)*D at e
  linarith [show (3/g)*D*4 = 12*D/g by ring]

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Tail

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Frame
open Matrix
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Tail (common_frame_tail)

variable {J K : Type} [Fintype J] [Fintype K]

private def rowOuter (r : Option K → ℂ) : Matrix (Option K) (Option K) ℂ :=
  fun x y => star (r x) * r y

private def frame (f : J → Option K → ℂ) : Matrix (Option K) (Option K) ℂ :=
  ∑ i, rowOuter (f i)

private theorem diag_outer (v : Option K → ℂ) (k : Option K) :
    rowOuter v k k = (‖v k‖^2 : ℝ) := by
  unfold rowOuter
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- On an exactly common frame, a small centered residual bounds the tail
trace linearly. The distinguished coordinate is the chosen leading eigendirection. -/
private theorem common_frame_tail_trace (u v : J → Option K → ℂ) (h D : ℝ) (leading : 0 < h)
    (common : frame u = frame v) (leadingValue : frame u none none = (h:ℂ))
    (offdiag : ∀ j : K, frame u none (some j) = 0)
    (small : Real.sqrt D ≤ h/16) :
    let E := fun i => rowOuter (v i) - (1/2:ℂ) • rowOuter (u i) - (1/8:ℂ) • frame u
    (∑ i, ∑ x, ∑ y, ‖E i x y‖^2) ≤ D →
    (∑ i, ∑ j : K, ‖v i (some j)‖^2) ≤ 192*D/h := by
  dsimp only
  let E := fun i => rowOuter (v i) - (1/2:ℂ) • rowOuter (u i) - (1/8:ℂ) • frame u
  change (∑ i, ∑ x, ∑ y, ‖E i x y‖^2) ≤ D → _
  intro bound
  have D0 : 0 ≤ D := (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg ‖E i x y‖).trans bound
  have eqTail (j : K) : (∑ i, ‖u i (some j)‖^2) = ∑ i, ‖v i (some j)‖^2 := by
    have law := congrArg (fun M : Matrix (Option K) (Option K) ℂ =>
      (M (some j) (some j)).re) common
    simpa only [frame, Matrix.sum_apply, Complex.re_sum, diag_outer, Complex.ofReal_re] using law
  have tails : (∑ i, ∑ j : K, ‖u i (some j)‖^2) = ∑ i, ∑ j : K, ‖v i (some j)‖^2 := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => eqTail j
  have normBound (i : J) : ‖E i none none‖ ≤ Real.sqrt D := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt D0]
    have entry : ‖E i none none‖^2 ≤ ∑ y : Option K, ‖E i none y‖^2 :=
      Finset.single_le_sum (f := fun y : Option K => ‖E i none y‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ none)
    have row : (∑ y : Option K, ‖E i none y‖^2) ≤ ∑ x : Option K, ∑ y : Option K, ‖E i x y‖^2 :=
      Finset.single_le_sum (f := fun x : Option K => ∑ y : Option K, ‖E i x y‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ none)
    have matrix : (∑ x : Option K, ∑ y : Option K, ‖E i x y‖^2) ≤
        ∑ l, ∑ x : Option K, ∑ y : Option K, ‖E l x y‖^2 :=
      Finset.single_le_sum (f := fun l : J => ∑ x : Option K, ∑ y : Option K, ‖E l x y‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact entry.trans (row.trans (matrix.trans bound))
  have top (i : J) :
      h/16 + ‖u i none‖^2/2 ≤ ‖v i none‖^2 := by
    have diag : E i none none = ((‖v i none‖^2 - ‖u i none‖^2/2 - h/8 : ℝ) : ℂ) := by
      simp only [E, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diag_outer, leadingValue]
      push_cast
      ring
    have n := (normBound i).trans small
    rw [diag, Complex.norm_real, Real.norm_eq_abs] at n
    have low := (abs_le.mp n).1
    linarith
  have residual (i : J) (j : K) :
      E i none (some j) = star (v i none) * v i (some j) -
        (1/2:ℂ) * star (u i none) * u i (some j) := by
    simp only [E, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rowOuter,
      offdiag, mul_zero, sub_zero]
    ring
  have offEnergy :
      (∑ i, ∑ j, ‖star (v i none)*v i (some j) - (1/2:ℂ)*star (u i none)*u i (some j)‖^2) ≤ D := by
    simp_rw [← residual]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro i _
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ none))
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have applied := common_frame_tail (fun (i : J) (j : K) => u i (some j))
    (fun i j => v i (some j)) (fun i => u i none) (fun i => v i none) _ D (h/16)
    (by positivity) tails rfl (fun i => by linarith [top i, sq_nonneg ‖u i none‖])
    (fun i => by linarith [top i]) offEnergy
  convert applied using 1
  field_simp [leading.ne']
  ring

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Frame

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Cosine
open Matrix
open D5.S3.Quantum.Matrix.CartesianVariance (vectorize vectorize_norm_sq)

/-- Unit Frobenius norm and unit mutual trace force the Hermitian
frame matrices to coincide. -/
private theorem normalized_deficit (h L D : ℝ) (positive : 0 < h) (tailNonneg : 0 ≤ L)
    (unitNorm : 1 ≤ 8*h^2) (tailBound : L ≤ 192*D/h) :
    1 - h/(h+L) ≤ 1536*D := by
  have hD : 0 ≤ D := by
    have sign := tailNonneg.trans tailBound
    by_contra! negative
    have quotient : 192*D/h < 0 := div_neg_of_neg_of_pos (by linarith) positive
    linarith
  have sumPos : 0 < h+L := by linarith
  have rewrite : 1 - h/(h+L) = L/(h+L) := by
    field_simp [sumPos.ne']
    ring
  rw [rewrite]
  calc
    _ ≤ L/h := div_le_div_of_nonneg_left tailNonneg positive (by linarith)
    _ ≤ (192*D/h)/h := div_le_div_of_nonneg_right tailBound positive.le
    _ ≤ _ := by
      rw [div_div]
      apply (div_le_iff₀ (mul_pos positive positive)).2
      nlinarith [mul_nonneg hD (sub_nonneg.mpr unitNorm)]

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Cosine

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Transport
open Matrix
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Basis (frobenius_in_basis outer_in_basis largest_square_of_unit_frame)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Frame (rowOuter frame diag_outer common_frame_tail_trace)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Cosine (normalized_deficit)
open D5.S3.Quantum.Matrix.CartesianVariance (frobSq_eq_sum)
open scoped ComplexOrder

variable {J : Type} [Fintype J]

private def rawFrame (f : J → Fin 8 → ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  ∑ i, vecMulVec (star (f i)) (f i)

private theorem transformed_frame {I : Type} (e : Option I ≃ Fin 8)
    (W : Matrix (Fin 8) (Fin 8) ℂ) (f : J → Fin 8 → ℂ) :
    frame (fun i x => (f i ᵥ* W) (e x)) =
      (Wᴴ * rawFrame f * W).submatrix e e := by
  unfold frame rawFrame
  simp only [Matrix.mul_sum, Matrix.sum_mul, outer_in_basis]
  ext x y
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  rfl

/-- Reindexing a conjugated matrix converts its Frobenius energy into the
sum of squared coordinates in the selected basis. -/
private theorem energy_in_basis {I : Type} [Fintype I] (e : I ≃ Fin 8)
    (U : unitaryGroup (Fin 8) ℂ) (A : Matrix (Fin 8) (Fin 8) ℂ) :
    (∑ x : I, ∑ y : I, ‖((U : Matrix (Fin 8) (Fin 8) ℂ)ᴴ * A *
      (U : Matrix (Fin 8) (Fin 8) ℂ)) (e x) (e y)‖^2) = RHLinalg.frobSq A := by
  let B : Matrix (Fin 8) (Fin 8) ℂ := (U : Matrix (Fin 8) (Fin 8) ℂ)ᴴ * A * (U : Matrix (Fin 8) (Fin 8) ℂ)
  change (∑ x : I, ∑ y : I, ‖B (e x) (e y)‖^2) = _
  calc
    _ = ∑ x : I, ∑ y : Fin 8, ‖B (e x) y‖^2 := by
      apply Finset.sum_congr rfl
      intro x _
      exact e.sum_comp (fun y => ‖B (e x) y‖^2)
    _ = ∑ x : Fin 8, ∑ y : Fin 8, ‖B x y‖^2 :=
      e.sum_comp (fun x => ∑ y, ‖B x y‖^2)
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Complex.normSq_eq_norm_sq]
      exact (frobSq_eq_sum B).symm.trans (frobenius_in_basis U A)

/-- A measured common frame has a linear normalized spectral deficit
when the centered residual is small relative to its leading eigenvalue. -/
theorem common_frame_normalized_spectral_deficit
    (u v : J → Fin 8 → ℂ) (common : rawFrame u = rawFrame v)
    (pos : (rawFrame u).PosSemidef) (normOne : RHLinalg.frobSq (rawFrame u) = 1)
    (k : Fin 8) (top : ∀ i, pos.isHermitian.eigenvalues i ≤ pos.isHermitian.eigenvalues k)
    (D : ℝ) (small : Real.sqrt D ≤ pos.isHermitian.eigenvalues k/16)
    (bound : (∑ i, RHLinalg.frobSq
      (vecMulVec (star (v i)) (v i) - (1/2 : ℂ) • vecMulVec (star (u i)) (u i) -
        (1/8 : ℂ) • rawFrame u)) ≤ D) :
    1 - pos.isHermitian.eigenvalues k/(rawFrame u).trace.re ≤ 1536*D := by
  classical
  let eig := pos.isHermitian.eigenvalues
  let h := eig k
  let U := pos.isHermitian.eigenvectorUnitary
  let W := (U : Matrix (Fin 8) (Fin 8) ℂ)
  let e := Equiv.optionSubtypeNe k
  let f (i : J) (x : Option {j : Fin 8 // j ≠ k}) := (u i ᵥ* W) (e x)
  let g (i : J) (x : Option {j : Fin 8 // j ≠ k}) := (v i ᵥ* W) (e x)
  have spectral : Wᴴ * rawFrame u * W = diagonal (fun j => (eig j : ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal, U, W, eig] using
      pos.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have fFrame : frame f = (diagonal (fun j => (eig j : ℂ))).submatrix e e := by
    rw [show frame f = (Wᴴ * rawFrame u * W).submatrix e e from transformed_frame e W u, spectral]
  have common' : frame f = frame g := by
    rw [show frame f = (Wᴴ * rawFrame u * W).submatrix e e from transformed_frame e W u,
      show frame g = (Wᴴ * rawFrame v * W).submatrix e e from transformed_frame e W v, common]
  have leading : frame f none none = (h : ℂ) := by
    rw [fFrame, Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
    rfl
  have offdiag (i : {j : Fin 8 // j ≠ k}) : frame f none (some i) = 0 := by
    rw [fFrame, Matrix.submatrix_apply, Matrix.diagonal_apply_ne]
    exact fun same => i.property (congrArg id same).symm
  let E (i : J) := vecMulVec (star (v i)) (v i) -
    (1/2 : ℂ) • vecMulVec (star (u i)) (u i) - (1/8 : ℂ) • rawFrame u
  let E' (i : J) := rowOuter (g i) - (1/2 : ℂ) • rowOuter (f i) - (1/8 : ℂ) • frame f
  have transformed (i : J) : E' i = (Wᴴ * E i * W).submatrix e e := by
    have rows (w : J → Fin 8 → ℂ) :
        rowOuter (fun x => (w i ᵥ* W) (e x)) =
          (Wᴴ * vecMulVec (star (w i)) (w i) * W).submatrix e e := by
      rw [outer_in_basis]
      rfl
    change rowOuter (fun x => (v i ᵥ* W) (e x)) -
        (1/2 : ℂ) • rowOuter (fun x => (u i ᵥ* W) (e x)) -
        (1/8 : ℂ) • frame f = _
    rw [rows, rows, show frame f = (Wᴴ * rawFrame u * W).submatrix e e from
      transformed_frame e W u]
    unfold E
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have residual : (∑ i, ∑ x, ∑ y, ‖E' i x y‖^2) ≤ D := by
    refine le_trans ?_ bound
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    simp only [transformed i, Matrix.submatrix_apply]
    exact energy_in_basis e U (E i)
  have big : 1 ≤ 8*h^2 := by
    simpa [h, eig] using largest_square_of_unit_frame (rawFrame u) pos normOne k top
  have h0 : 0 ≤ h := pos.eigenvalues_nonneg k
  have hPos : 0 < h := by
    refine lt_of_le_of_ne h0 ?_
    intro zero
    rw [← zero] at big
    norm_num at big
  let L := ∑ i, ∑ j : {i : Fin 8 // i ≠ k}, ‖g i (some j)‖^2
  have tail : L ≤ 192*D/h :=
    common_frame_tail_trace f g h D hPos common' leading offdiag small residual
  have tail0 : 0 ≤ L := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have tailEigen (j : {i : Fin 8 // i ≠ k}) :
      (∑ i, ‖g i (some j)‖^2) = eig j.1 := by
    have row := congrArg (fun A : Matrix _ _ ℂ => (A (some j) (some j)).re)
      (common'.symm.trans fFrame)
    simpa only [e, frame, Matrix.sum_apply, Complex.re_sum, diag_outer, Matrix.submatrix_apply,
      Matrix.diagonal_apply_eq, Equiv.optionSubtypeNe_some, Complex.ofReal_re] using row
  have traceEq : (rawFrame u).trace.re = h + L := by
    have traceLaw := congrArg Complex.re pos.isHermitian.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum, Complex.ofReal_re] at traceLaw
    change _ = ∑ i, eig i at traceLaw
    rw [traceLaw, ← e.sum_comp eig, Fintype.sum_option]
    change h + _ = h + L
    congr 1
    dsimp [L]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact (tailEigen j).symm
  rw [traceEq]
  exact normalized_deficit h L D hPos tail0 big tail


end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Transport
