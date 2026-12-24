/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicBlockTransport
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicBlockTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Chronological Pell projection, squaring, and real block invariants. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-! The five-coordinate Pell block follows the native row projection and projective square. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport

/-- Coordinates of the symmetric block matrix with top-left entries
`(u,z;z,v)` and remaining diagonal entries `h,k`. -/
structure BlockCoordinates (R : Type) where
  u : R
  v : R
  z : R
  h : R
  k : R
  deriving DecidableEq

namespace BlockCoordinates

variable {R S : Type} [CommRing R] [CommRing S]

def map (f : R →+* S) (a : BlockCoordinates R) : BlockCoordinates S :=
  ⟨f a.u, f a.v, f a.z, f a.h, f a.k⟩

def seed : BlockCoordinates R :=
  ⟨4, 1, 2, 0, 0⟩

/-- The zero-based row labels `0, 1, 2` are rows 1, 2, 3 in R589. -/
def pinch (t : R) (a : BlockCoordinates R) (row : Fin 3) : BlockCoordinates R :=
  let s := 1 - t
  if row = 0 then
    ⟨s * a.u + t * a.h, s * a.v + t * a.k, (1 - 2 * t) * a.z,
      t * a.u + s * a.h, t * a.v + s * a.k⟩
  else if row = 1 then
    ⟨s * a.u + t * a.k, s * a.v + t * a.h, (1 - 2 * t) * a.z,
      t * a.v + s * a.h, t * a.u + s * a.k⟩
  else
    ⟨s * a.u + t * a.v, t * a.u + s * a.v, a.z,
      s * a.h + t * a.k, t * a.h + s * a.k⟩

def square (a : BlockCoordinates R) : BlockCoordinates R :=
  ⟨a.u ^ 2 + a.z ^ 2, a.v ^ 2 + a.z ^ 2, a.z * (a.u + a.v), a.h ^ 2, a.k ^ 2⟩

def step (t : R) (a : BlockCoordinates R) (row : Fin 3) : BlockCoordinates R :=
  (pinch t a row).square

def read (a : BlockCoordinates R) : R :=
  10 * a.z - 2 * a.u - 12 * a.v - 7 * (a.h + a.k)

@[simp] private theorem map_seed (f : R →+* S) : map f seed = seed := by
  simp [map, seed, map_ofNat]

private theorem map_pinch (f : R →+* S) (t : R) (a : BlockCoordinates R) (row : Fin 3) :
    map f (pinch t a row) = pinch (f t) (map f a) row := by
  by_cases h0 : row = 0
  · simp [pinch, map, h0, map_ofNat]
  by_cases h1 : row = 1
  · simp [pinch, map, h1, map_ofNat]
  · simp [pinch, map, h0, h1]

private theorem map_square (f : R →+* S) (a : BlockCoordinates R) :
    map f a.square = (map f a).square := by
  simp [map, square]

@[simp] private theorem map_step (f : R →+* S) (t : R) (a : BlockCoordinates R) (row : Fin 3) :
    map f (step t a row) = step (f t) (map f a) row := by
  rw [step, step, map_square, map_pinch]

@[simp] private theorem map_read (f : R →+* S) (a : BlockCoordinates R) :
    f a.read = (map f a).read := by
  simp [map, read, map_ofNat]

private theorem map_foldl (f : R →+* S) (t : R) (rows : List (Fin 3)) (a : BlockCoordinates R) :
    map f (rows.foldl (step t) a) = rows.foldl (step (f t)) (map f a) := by
  induction rows generalizing a with
  | nil => rfl
  | cons row rows ih => simp only [List.foldl_cons, ih, map_step]

end BlockCoordinates
end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeProjection

open scoped Matrix
open D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw (productPerm)
open D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
  (frameDephase square)
open PellRelativeMinusCap (Coefficients)
open private Coefficients.pinch frameDephase_payload
  from D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap

private abbrev RationalMat := Matrix (Fin 4) (Fin 4) ℚ
private abbrev Coordinates := BlockCoordinates ℚ

/-- The R589 columns before dividing by `√2`. -/
def basis : RationalMat :=
  !![1, 0, 1, 0; 0, 1, 0, 1; 0, 1, 0, -1; -1, 0, 1, 0]

def block (a : Coordinates) : RationalMat :=
  !![a.u, a.z, 0, 0; a.z, a.v, 0, 0; 0, 0, a.h, 0; 0, 0, 0, a.k]

/-- Conjugation from the block basis to the frozen initial coordinates. -/
def embed (a : Coordinates) : RationalMat :=
  (1 / 2 : ℚ) • (basis * block a * basisᵀ)

/-- The existing Pell payload coordinates for the five entries of the block. -/
def coefficients (a : Coordinates) : Coefficients :=
  ⟨(a.u + a.v + a.h + a.k) / 4, a.z / 2, (a.u - a.v + a.h - a.k) / 4,
    (a.u - a.v - a.h + a.k) / 4, (a.u + a.v - a.h - a.k) / 4⟩

private theorem coefficients_payload (a : Coordinates) :
    (coefficients a).payload = embed a := by
  ext i j
  simp only [embed, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [Coefficients.payload, coefficients, basis, block, square] <;> ring

private theorem coefficients_pinch (t : ℚ) (a : Coordinates) (r : Fin 3) :
    coefficients (BlockCoordinates.pinch t a r) =
      Coefficients.pinch (1 - 2 * t) r (coefficients a) := by
  fin_cases r <;>
    norm_num [coefficients, BlockCoordinates.pinch, Coefficients.pinch, Fin.ext_iff] <;>
      ring_nf <;> trivial

/-- On the R589 block, each existing comoving frame dephasing agrees with the
same zero-based row of the integral-coordinate pinch. -/
private theorem frameDephase_embed (t : ℚ) (a : Coordinates) (r : Fin 3) :
    frameDephase (1 - 2 * t) r (embed a) = embed (BlockCoordinates.pinch t a r) := by
  rw [← coefficients_payload, frameDephase_payload, ← coefficients_pinch,
    coefficients_payload]

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeProjection

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
namespace NativeProjection.Real

open scoped Matrix
open LabelledQubit (Mat frameDephase frameDiagonal vertexFrame)
open LabelledQubit.Laboratory (beatProduct)
open LabelledQubit.NativeFrameLaw (productPerm)
open RationalLabTransfer (castMat chronologicalRows chronologicalRows_get chronologicalRows_length)
open private cast_smul cast_transpose from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryTransport
open private frameDephase_beatProduct from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryTransport

noncomputable section

private def blockMatrix {R : Type} [Zero R] (a : BlockCoordinates R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![a.u, a.z, 0, 0; a.z, a.v, 0, 0; 0, 0, a.h, 0; 0, 0, 0, a.k]

/-- The checked rational change of basis acting on a real symmetric block. -/
def embedReal (a : BlockCoordinates ℝ) : Mat :=
  (1 / 2 : ℝ) • (castMat NativeProjection.basis * blockMatrix a * (castMat NativeProjection.basis)ᵀ)

private theorem cast_embed (a : BlockCoordinates ℚ) :
    castMat (NativeProjection.embed a) = embedReal (a.map (Rat.castHom ℝ)) := by
  have h : castMat (NativeProjection.block a) = blockMatrix (a.map (Rat.castHom ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [NativeProjection.block, blockMatrix, BlockCoordinates.map, RingHom.mapMatrix_apply]
  simp only [NativeProjection.embed, embedReal, cast_smul, map_mul, cast_transpose,
    h, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

private theorem continuous_embed {X : Type} [TopologicalSpace X]
    (a : X → BlockCoordinates ℝ)
    (hu : Continuous fun x => (a x).u) (hv : Continuous fun x => (a x).v)
    (hz : Continuous fun x => (a x).z) (hh : Continuous fun x => (a x).h)
    (hk : Continuous fun x => (a x).k) : Continuous fun x => embedReal (a x) := by
  have hb : Continuous fun x => blockMatrix (a x) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact hu | exact hv | exact hz | exact hh | exact hk | exact continuous_const
  unfold embedReal
  fun_prop

private theorem continuous_dephase {X : Type} [TopologicalSpace X] (r : Fin 3)
    {c : X → ℝ} {Y : X → Mat} (hc : Continuous c) (hY : Continuous Y) :
    Continuous fun x => frameDephase (c x) r (Y x) := by
  have hD : Continuous fun x => frameDiagonal r (Y x) := by
    change Continuous fun x => vertexFrame r *
      Matrix.diagonal (Matrix.diag ((vertexFrame r)ᵀ * Y x * vertexFrame r)) * (vertexFrame r)ᵀ
    fun_prop
  unfold frameDephase
  fun_prop

private def coordinates {R : Type} (x : Fin 6 → R) : BlockCoordinates R :=
  ⟨x 1, x 2, x 3, x 4, x 5⟩

/-- Lift the checked row identity using continuity in the six real inputs. -/
private theorem frameDephase_embedReal (t : ℝ) (a : BlockCoordinates ℝ) (r : Fin 3) :
    frameDephase (1 - 2 * t) r (embedReal a) = embedReal (a.pinch t r) := by
  let lhs (x : Fin 6 → ℝ) := frameDephase (1 - 2 * x 0) r (embedReal (coordinates x))
  let rhs (x : Fin 6 → ℝ) := embedReal (BlockCoordinates.pinch (x 0) (coordinates x) r)
  have hlhs : Continuous lhs := by
    apply continuous_dephase
    · fun_prop
    · apply continuous_embed <;> dsimp only [coordinates] <;> fun_prop
  have hrhs : Continuous rhs := by
    apply continuous_embed <;>
      by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;>
      simp only [BlockCoordinates.pinch, coordinates, h0, h1, ite_true, ite_false] <;> fun_prop
  have dense : DenseRange (Pi.map (fun _ : Fin 6 => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have equality := dense.equalizer hlhs hrhs (by
    funext x
    have h := congrArg castMat (NativeProjection.frameDephase_embed (x 0) (coordinates x) r)
    rw [RationalLabTransfer.cast_frameDephase, cast_embed, cast_embed,
      BlockCoordinates.map_pinch] at h
    simpa [lhs, rhs, Pi.map, coordinates, BlockCoordinates.map] using h)
  rcases a with ⟨u, v, z, h, k⟩
  exact congrFun equality ![t, u, v, z, h, k]

/-- The unchanged laboratory row zero pulls back along the existing word action. -/
private theorem native_frameDephase_embedReal (gs : List (Fin 64)) (t : ℝ)
    (a : BlockCoordinates ℝ) :
    let U := beatProduct gs
    let r := (productPerm gs).symm 0
    frameDephase (1 - 2 * t) 0 (U * embedReal a * Uᵀ) =
      U * embedReal (a.pinch t r) * Uᵀ := by
  dsimp only
  have h := frameDephase_beatProduct gs (1 - 2 * t) ((productPerm gs).symm 0) (embedReal a)
  rw [(productPerm gs).apply_symm_apply 0] at h
  rw [h, frameDephase_embedReal]
end

end NativeProjection.Real
end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeTerminalSign

noncomputable def traceBlock (a : BlockCoordinates ℝ) : ℝ :=
  a.u + a.v + a.h + a.k

noncomputable def readerBlock (a : BlockCoordinates ℝ) : ℝ :=
  2 * a.u - 2 * a.v + 4 * a.z

private theorem reader_nonneg (a : BlockCoordinates ℝ)
    (hx : 0 ≤ 2 * a.z) (ha : 0 ≤ a.u - a.v + a.h - a.k)
    (hb : 0 ≤ a.u - a.v - a.h + a.k) : 0 ≤ readerBlock a := by
  unfold readerBlock
  linarith


end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeTerminalSign

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeTerminalSign

open scoped Matrix
open LabelledQubit (Mat frameDephase)
open LabelledQubit.Laboratory (beatMatrix beatProduct act_orthogonal)
open LabelledQubit.NativeFrameLaw (productPerm)
open PellLaboratoryBellGap (projectiveFold)
open LaboratoryKernelWeight (lastPinch)
open NativeProjection.Real (embedReal native_frameDephase_embedReal)
open RationalLabTransfer (chronologicalRows)
open private frameDephase_zero_row lastPinch_smul seedVector from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap
open private beatProduct_snoc chronologicalRows_snoc from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryTransport
open NativeProjection.Real (blockMatrix)

noncomputable section

private abbrev basisReal : Mat := RationalLabTransfer.castMat NativeProjection.basis

private theorem basis_entries :
    basisReal = !![1, 0, 1, 0; 0, 1, 0, 1; 0, 1, 0, -1; -1, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [NativeProjection.basis, RationalLabTransfer.castMat, RingHom.mapMatrix_apply]

private theorem basis_orthogonal : basisRealᵀ * basisReal = (2 : ℝ) • (1 : Mat) := by
  rw [basis_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.smul_apply, Matrix.one_apply]

private theorem block_sq (a : BlockCoordinates ℝ) :
    blockMatrix a * blockMatrix a = blockMatrix a.square := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockMatrix, BlockCoordinates.square, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem embed_sq (a : BlockCoordinates ℝ) :
    embedReal a * embedReal a = embedReal a.square := by
  unfold embedReal
  change ((1 / 2 : ℝ) • (basisReal * blockMatrix a * basisRealᵀ)) * _ = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc basisRealᵀ basisReal, basis_orthogonal]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  rw [← Matrix.mul_assoc (blockMatrix a), block_sq]
  norm_num

private theorem seed_embed :
    Matrix.vecMulVec seedVector seedVector = (2 : ℝ) • embedReal BlockCoordinates.seed := by
  unfold embedReal
  change _ = (2 : ℝ) • ((1 / 2 : ℝ) •
    (basisReal * blockMatrix (BlockCoordinates.seed : BlockCoordinates ℝ) * basisRealᵀ))
  rw [basis_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.vecMulVec, seedVector, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, blockMatrix, BlockCoordinates.seed, Fin.sum_univ_four,
      Matrix.vecMul, dotProduct]

private theorem beatProduct_orthogonal (gs : List (Fin 64)) :
    (beatProduct gs)ᵀ * beatProduct gs = 1 := by
  induction gs using List.reverseRecOn with
  | nil => simp [beatProduct]
  | append_singleton gs g ih =>
    rw [beatProduct_snoc, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (beatMatrix g)ᵀ, act_orthogonal, Matrix.one_mul, ih]

/-- The doubled-gate projective scale, starting with the doubled block seed. -/
def scale : ℕ → ℤ
  | 0 => 2
  | n + 1 => 16 * scale n ^ 2

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  induction n with
  | zero => decide
  | succ n ih => exact mul_pos (by decide) (pow_pos ih _)

noncomputable def nativeBlock (t : ℝ) (gs : List (Fin 64)) : BlockCoordinates ℝ :=
  (chronologicalRows gs).foldl (BlockCoordinates.step t) BlockCoordinates.seed

/-- For all real parameters, the frozen projective fold has the exact
chronological block itinerary and integer scale. -/
private theorem projectiveFold_eq (t : ℝ) (gs : List (Fin 64)) :
    let U := beatProduct gs
    projectiveFold (1 - 2 * t) gs =
      (scale gs.length : ℝ) • (U * embedReal (nativeBlock t gs) * Uᵀ) := by
  dsimp only
  induction gs using List.reverseRecOn with
  | nil =>
    simpa [projectiveFold, scale, nativeBlock, beatProduct, chronologicalRows] using seed_embed
  | append_singleton gs g ih =>
    let U := beatProduct (gs ++ [g])
    let a := nativeBlock t gs
    let b := a.pinch t ((productPerm (gs ++ [g])).symm 0)
    let α := (scale gs.length : ℝ)
    let A := (2 : ℝ) • beatMatrix g
    have hmove : A * projectiveFold (1 - 2 * t) gs * Aᵀ =
        (4 * α) • (U * embedReal a * Uᵀ) := by
      rw [ih]
      simp only [A, U, a, α, beatProduct_snoc, Matrix.transpose_mul, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      congr 1
      ring
    have hpinch : lastPinch (1 - 2 * t) (A * projectiveFold (1 - 2 * t) gs * Aᵀ) =
        (4 * α) • (U * embedReal b * Uᵀ) := by
      rw [hmove, lastPinch_smul, ← frameDephase_zero_row]
      exact congrArg (fun M : Mat => (4 * α) • M) (native_frameDephase_embedReal _ _ _)
    have hblock : nativeBlock t (gs ++ [g]) = b.square := by
      simp [nativeBlock, chronologicalRows_snoc, List.foldl_append, b, a, BlockCoordinates.step]
    have horth : Uᵀ * U = 1 := beatProduct_orthogonal _
    have hscale : (scale (gs ++ [g]).length : ℝ) = (4 * α) * (4 * α) := by
      simp [scale, α]
      ring
    conv_lhs =>
      unfold projectiveFold
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change lastPinch (1 - 2 * t) (A * projectiveFold (1 - 2 * t) gs * Aᵀ) *
      lastPinch (1 - 2 * t) (A * projectiveFold (1 - 2 * t) gs * Aᵀ) =
      (scale (gs ++ [g]).length : ℝ) • (U * embedReal (nativeBlock t (gs ++ [g])) * Uᵀ)
    rw [hpinch, hblock, hscale]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, horth, Matrix.one_mul,
      ← Matrix.mul_assoc (embedReal b), embed_sq]

end

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeTerminalSign

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeTerminalSign

noncomputable section

def xCoord (a : BlockCoordinates ℝ) : ℝ := 2 * a.z
def aCoord (a : BlockCoordinates ℝ) : ℝ := a.u - a.v + a.h - a.k
def bCoord (a : BlockCoordinates ℝ) : ℝ := a.u - a.v - a.h + a.k
def qCoord (a : BlockCoordinates ℝ) : ℝ := a.u + a.v - a.h - a.k

/-- The unnormalized block quantities needed for the physical cube and terminal reader. -/
structure RealBlockInvariant (a : BlockCoordinates ℝ) : Prop where
  u_nonneg : 0 ≤ a.u
  v_nonneg : 0 ≤ a.v
  h_nonneg : 0 ≤ a.h
  k_nonneg : 0 ≤ a.k
  z_nonneg : 0 ≤ a.z
  x_le_uv : xCoord a ≤ a.u + a.v
  trace_pos : 0 < traceBlock a
  a_nonneg : 0 ≤ aCoord a
  b_nonneg : 0 ≤ bCoord a
  q_nonneg : 0 ≤ qCoord a

private theorem mixed_nonneg {t x y : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ 1 - t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ (1 - t) * x + t * y :=
  add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

private theorem mixed_lower {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 - 2 * t) * x ≤ (1 - t) * x + t * y := by
  nlinarith only [mul_nonneg ht hx, mul_nonneg ht hy]

private theorem pinch_invariant {a : BlockCoordinates ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hret : 0 ≤ 1 - 2 * t) (ha : RealBlockInvariant a) (row : Fin 3) :
    RealBlockInvariant (a.pinch t row) := by
  have hs : 0 ≤ 1 - t := by linarith
  obtain ⟨hu, hv, hh, hk, hz, hx, hT, hA, hB, hQ⟩ := ha
  unfold xCoord at hx
  unfold traceBlock at hT
  unfold aCoord at hA
  unfold bCoord at hB
  unfold qCoord at hQ
  fin_cases row
  · have hx' := mul_le_mul_of_nonneg_left hx hret
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact mixed_nonneg ht hs hu hh
    · exact mixed_nonneg ht hs hv hk
    · exact add_nonneg (mul_nonneg ht hu) (mul_nonneg hs hh)
    · exact add_nonneg (mul_nonneg ht hv) (mul_nonneg hs hk)
    · exact mul_nonneg hret hz
    · simp [BlockCoordinates.pinch, xCoord]
      nlinarith only [hx', mixed_lower ht hu hh, mixed_lower ht hv hk]
    · simp [BlockCoordinates.pinch, traceBlock]
      nlinarith only [hT]
    · simp [BlockCoordinates.pinch, aCoord]
      nlinarith only [hA]
    · simp [BlockCoordinates.pinch, bCoord]
      nlinarith only [mul_nonneg hret hB]
    · simp [BlockCoordinates.pinch, qCoord]
      nlinarith only [mul_nonneg hret hQ]
  · have hx' := mul_le_mul_of_nonneg_left hx hret
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact mixed_nonneg ht hs hu hk
    · exact mixed_nonneg ht hs hv hh
    · exact add_nonneg (mul_nonneg ht hv) (mul_nonneg hs hh)
    · exact add_nonneg (mul_nonneg ht hu) (mul_nonneg hs hk)
    · exact mul_nonneg hret hz
    · simp [BlockCoordinates.pinch, xCoord]
      nlinarith only [hx', mixed_lower ht hu hk, mixed_lower ht hv hh]
    · simp [BlockCoordinates.pinch, traceBlock]
      nlinarith only [hT]
    · simp [BlockCoordinates.pinch, aCoord]
      nlinarith only [mul_nonneg hret hA]
    · simp [BlockCoordinates.pinch, bCoord]
      nlinarith only [hB]
    · simp [BlockCoordinates.pinch, qCoord]
      nlinarith only [mul_nonneg hret hQ]
  · refine ⟨?_, ?_, ?_, ?_, hz, ?_, ?_, ?_, ?_, ?_⟩
    · exact mixed_nonneg ht hs hu hv
    · exact add_nonneg (mul_nonneg ht hu) (mul_nonneg hs hv)
    · exact mixed_nonneg ht hs hh hk
    · exact add_nonneg (mul_nonneg ht hh) (mul_nonneg hs hk)
    · simp [BlockCoordinates.pinch, xCoord]
      nlinarith only [hx]
    · simp [BlockCoordinates.pinch, traceBlock]
      nlinarith only [hT]
    · simp [BlockCoordinates.pinch, aCoord]
      nlinarith only [mul_nonneg hret hA]
    · simp [BlockCoordinates.pinch, bCoord]
      nlinarith only [mul_nonneg hret hB]
    · simp [BlockCoordinates.pinch, qCoord]
      nlinarith only [hQ]

private theorem square_invariant {a : BlockCoordinates ℝ} (ha : RealBlockInvariant a) :
    RealBlockInvariant a.square := by
  obtain ⟨hu, hv, hh, hk, hz, _, hT, hA, hB, hQ⟩ := ha
  have hx : 0 ≤ xCoord a := by unfold xCoord; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 ≤ a.u ^ 2 + a.z ^ 2
    positivity
  · change 0 ≤ a.v ^ 2 + a.z ^ 2
    positivity
  · exact sq_nonneg _
  · exact sq_nonneg _
  · exact mul_nonneg hz (add_nonneg hu hv)
  · simp [BlockCoordinates.square, xCoord]
    nlinarith only [sq_nonneg (a.u - a.z), sq_nonneg (a.v - a.z)]
  · suffices h :
        4 * traceBlock a.square = traceBlock a ^ 2 + 2 * (xCoord a) ^ 2 +
          (aCoord a) ^ 2 + (bCoord a) ^ 2 + (qCoord a) ^ 2 by
      nlinarith only [h, sq_pos_of_pos hT, sq_nonneg (xCoord a), sq_nonneg (aCoord a),
        sq_nonneg (bCoord a), sq_nonneg (qCoord a)]
    simp [BlockCoordinates.square, traceBlock, xCoord, aCoord, bCoord, qCoord]
    ring
  · suffices h : 2 * aCoord a.square = traceBlock a * aCoord a + bCoord a * qCoord a by
      nlinarith only [h, mul_nonneg hT.le hA, mul_nonneg hB hQ]
    simp [BlockCoordinates.square, traceBlock, aCoord, bCoord, qCoord]
    ring
  · suffices h : 2 * bCoord a.square = traceBlock a * bCoord a + aCoord a * qCoord a by
      nlinarith only [h, mul_nonneg hT.le hB, mul_nonneg hA hQ]
    simp [BlockCoordinates.square, traceBlock, aCoord, bCoord, qCoord]
    ring
  · suffices h :
        2 * qCoord a.square = traceBlock a * qCoord a + (xCoord a) ^ 2 + aCoord a * bCoord a by
      nlinarith only [h, mul_nonneg hT.le hQ, sq_nonneg (xCoord a), mul_nonneg hA hB]
    simp [BlockCoordinates.square, traceBlock, xCoord, aCoord, bCoord, qCoord]
    ring

private theorem seed_invariant :
    RealBlockInvariant (BlockCoordinates.seed : BlockCoordinates ℝ) := by
  constructor <;> norm_num [BlockCoordinates.seed, xCoord, aCoord, bCoord, qCoord, traceBlock]

private theorem real_row_fold_invariant {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (rows : List (Fin 3)) :
    RealBlockInvariant
      (rows.foldl (BlockCoordinates.step ((1 - c) / 2)) BlockCoordinates.seed) := by
  let t : ℝ := (1 - c) / 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hret : 0 ≤ 1 - 2 * t := by dsimp [t]; linarith
  have hp (a : BlockCoordinates ℝ) (ha : RealBlockInvariant a) :
      RealBlockInvariant (rows.foldl (BlockCoordinates.step t) a) := by
    induction rows generalizing a with
    | nil => exact ha
    | cons row rows ih => exact ih _ (square_invariant (pinch_invariant ht hret ha row))
  exact hp _ seed_invariant

private theorem RealBlockInvariant.cube {a : BlockCoordinates ℝ} (ha : RealBlockInvariant a) :
    xCoord a / traceBlock a ∈ Set.Icc 0 1 ∧ aCoord a / traceBlock a ∈ Set.Icc 0 1 ∧
    bCoord a / traceBlock a ∈ Set.Icc 0 1 ∧ qCoord a / traceBlock a ∈ Set.Icc 0 1 := by
  have normalized (y : ℝ) (hy : 0 ≤ y) (hle : y ≤ traceBlock a) :
      y / traceBlock a ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hy ha.trace_pos.le, (div_le_iff₀ ha.trace_pos).2 (by simpa using hle)⟩
  refine ⟨normalized _ ?_ ?_, normalized _ ha.a_nonneg ?_, normalized _ ha.b_nonneg ?_,
    normalized _ ha.q_nonneg ?_⟩
  · unfold xCoord
    exact mul_nonneg (by norm_num) ha.z_nonneg
  · unfold traceBlock
    linarith only [ha.x_le_uv, ha.h_nonneg, ha.k_nonneg]
  · unfold aCoord traceBlock
    linarith only [ha.v_nonneg, ha.k_nonneg]
  · unfold bCoord traceBlock
    linarith only [ha.v_nonneg, ha.h_nonneg]
  · unfold qCoord traceBlock
    linarith only [ha.h_nonneg, ha.k_nonneg]

private theorem RealBlockInvariant.reader_nonneg {a : BlockCoordinates ℝ}
    (ha : RealBlockInvariant a) :
    0 ≤ readerBlock a :=
  NativeTerminalSign.reader_nonneg a (mul_nonneg (by norm_num) ha.z_nonneg) ha.a_nonneg ha.b_nonneg

private theorem native_block_invariant {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (gs : List (Fin 64)) :
    RealBlockInvariant (nativeBlock ((1 - c) / 2) gs) :=
  real_row_fold_invariant hc hc₁ _

end

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeTerminalSign
