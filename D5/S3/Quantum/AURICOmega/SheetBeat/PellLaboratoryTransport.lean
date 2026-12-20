/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryTransport
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native finite gate products transport the selected readout as a signed cross. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame
import D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Infix

/-! Native gate products carry a laboratory Bell reader into its comoving coordinates. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

open Klein64TwoSheetPurity
open scoped Matrix
open private gateTable gate_eq_table from D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

/-- A sign bit is true exactly for a negative sign. -/
noncomputable def crossSign (negative : Bool) : ℚ := if negative then -1 else 1

theorem crossSign_xor (a b : Bool) :
    crossSign (a ^^ b) = crossSign a * crossSign b := by
  cases a <;> cases b <;> decide +kernel

/-- The two axis indices are permuted independently. Signs are stored at source indices. -/
structure SignedSquareAction where
  row : Equiv.Perm (Fin 3)
  col : Equiv.Perm (Fin 3)
  negative : Fin 3 → Fin 3 → Bool

namespace SignedSquareAction

def identity : SignedSquareAction := ⟨Equiv.refl _, Equiv.refl _, fun _ _ => false⟩

/-- Apply the first pullback, then the second. Evaluate the second sign at the moved axis. -/
def thenAction (first second : SignedSquareAction) : SignedSquareAction where
  row := first.row.trans second.row
  col := first.col.trans second.col
  negative b k := first.negative b k ^^ second.negative (first.row b) (first.col k)

def ActsBy (A : SignedSquareAction) (G : Mat) : Prop :=
  ∀ b k, Gᵀ * square b k * G = crossSign (A.negative b k) • square (A.row b) (A.col k)

theorem actsBy_one : identity.ActsBy (1 : Mat) := by
  intro b k
  simp [identity, crossSign]

theorem ActsBy.mul {A B : SignedSquareAction} {G H : Mat}
    (hG : A.ActsBy G) (hH : B.ActsBy H) : (A.thenAction B).ActsBy (G * H) := by
  intro b k
  calc
    (G * H)ᵀ * square b k * (G * H) = Hᵀ * (Gᵀ * square b k * G) * H := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = crossSign (A.negative b k) • (Hᵀ * square (A.row b) (A.col k) * H) := by
      rw [hG b k, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
      rw [hH, smul_smul]
      simp only [thenAction, crossSign_xor, Equiv.trans_apply]

end SignedSquareAction

/-- The six images in lexicographic order on `(p 0, p 1, p 2)`. -/
private def perm3 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
    (Equiv.swap 0 1).trans (Equiv.swap 0 2),
    (Equiv.swap 0 2).trans (Equiv.swap 0 1), Equiv.swap 0 2]

-- Each entry stores the row permutation, column permutation, and nine sign bits.
private def gateActionData : Fin 64 → Fin 6 × Fin 6 × Nat := ![
  (1, 3, 373), (2, 0, 360), (2, 0, 54), (1, 3, 222),
  (2, 0, 195), (1, 3, 384), (1, 3, 43), (2, 0, 413),
  (5, 0, 195), (1, 4, 5), (1, 4, 347), (5, 0, 360),
  (1, 4, 430), (5, 0, 54), (5, 0, 413), (1, 4, 240),
  (5, 0, 45), (1, 4, 235), (1, 4, 437), (5, 0, 390),
  (1, 4, 320), (5, 0, 216), (5, 0, 371), (1, 4, 30),
  (1, 3, 6), (2, 0, 27), (2, 0, 325), (1, 3, 429),
  (2, 0, 432), (1, 3, 243), (1, 3, 344), (2, 0, 238),
  (5, 0, 432), (1, 4, 374), (1, 4, 40), (5, 0, 27),
  (1, 4, 221), (5, 0, 325), (5, 0, 238), (1, 4, 387),
  (1, 3, 232), (2, 0, 245), (2, 0, 427), (1, 3, 323),
  (2, 0, 350), (1, 3, 29), (1, 3, 438), (2, 0, 0),
  (1, 3, 411), (2, 0, 390), (2, 0, 216), (1, 3, 48),
  (2, 0, 45), (1, 3, 366), (1, 3, 197), (2, 0, 371),
  (5, 0, 350), (1, 4, 408), (1, 4, 198), (5, 0, 245),
  (1, 4, 51), (5, 0, 427), (5, 0, 0), (1, 4, 365)]

def gateAction (g : Fin 64) : SignedSquareAction :=
  let (r, c, mask) := gateActionData g
  ⟨perm3 r, perm3 c, fun b k => mask.testBit (3 * b.val + k.val)⟩

private def gateIndex (block slot : Fin 8) : Fin 64 :=
  ⟨8 * block.val + slot.val, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all 72 matrix conjugations in this block.
private theorem gateTable_block0 :
    ∀ slot : Fin 8, (gateAction (gateIndex 0 slot)).ActsBy (gateTable (gateIndex 0 slot)) := by
  unfold SignedSquareAction.ActsBy
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all 72 matrix conjugations in this block.
private theorem gateTable_block1 :
    ∀ slot : Fin 8, (gateAction (gateIndex 1 slot)).ActsBy (gateTable (gateIndex 1 slot)) := by
  unfold SignedSquareAction.ActsBy
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all 72 matrix conjugations in this block.
private theorem gateTable_block2 :
    ∀ slot : Fin 8, (gateAction (gateIndex 2 slot)).ActsBy (gateTable (gateIndex 2 slot)) := by
  unfold SignedSquareAction.ActsBy
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all 72 matrix conjugations in this block.
private theorem gateTable_block3 :
    ∀ slot : Fin 8, (gateAction (gateIndex 3 slot)).ActsBy (gateTable (gateIndex 3 slot)) := by
  unfold SignedSquareAction.ActsBy
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all 72 matrix conjugations in this block.
private theorem gateTable_block4 :
    ∀ slot : Fin 8, (gateAction (gateIndex 4 slot)).ActsBy (gateTable (gateIndex 4 slot)) := by
  unfold SignedSquareAction.ActsBy
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all 72 matrix conjugations in this block.
private theorem gateTable_block5 :
    ∀ slot : Fin 8, (gateAction (gateIndex 5 slot)).ActsBy (gateTable (gateIndex 5 slot)) := by
  unfold SignedSquareAction.ActsBy
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all 72 matrix conjugations in this block.
private theorem gateTable_block6 :
    ∀ slot : Fin 8, (gateAction (gateIndex 6 slot)).ActsBy (gateTable (gateIndex 6 slot)) := by
  unfold SignedSquareAction.ActsBy
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all 72 matrix conjugations in this block.
private theorem gateTable_block7 :
    ∀ slot : Fin 8, (gateAction (gateIndex 7 slot)).ActsBy (gateTable (gateIndex 7 slot)) := by
  unfold SignedSquareAction.ActsBy
  decide +kernel

theorem gateTable_signedSquare (g : Fin 64) : (gateAction g).ActsBy (gateTable g) := by
  let block : Fin 8 := ⟨g.val / 8, by omega⟩
  let slot : Fin 8 := ⟨g.val % 8, by omega⟩
  have hg : gateIndex block slot = g := by
    apply Fin.ext
    change 8 * (g.val / 8) + g.val % 8 = g.val
    omega
  suffices h : ∀ (b k : Fin 8),
      (gateAction (gateIndex b k)).ActsBy (gateTable (gateIndex b k)) by
    simpa only [hg] using h block slot
  intro b
  fin_cases b
  · exact gateTable_block0
  · exact gateTable_block1
  · exact gateTable_block2
  · exact gateTable_block3
  · exact gateTable_block4
  · exact gateTable_block5
  · exact gateTable_block6
  · exact gateTable_block7

theorem gate_signedSquare (g : Fin 64) : (gateAction g).ActsBy (gate g) := by
  rw [gate_eq_table]
  exact gateTable_signedSquare g

/-- `gateProduct` lists the latest gate first. Its pullback starts with that gate. -/
def gateProductAction : List (Fin 64) → SignedSquareAction
  | [] => SignedSquareAction.identity
  | g :: gs => (gateAction g).thenAction (gateProductAction gs)

theorem gateProduct_signedSquare (gs : List (Fin 64)) :
    (gateProductAction gs).ActsBy (gateProduct gs) := by
  induction gs with
  | nil => simpa [gateProductAction, gateProduct] using SignedSquareAction.actsBy_one
  | cons g gs ih =>
    simpa [gateProductAction, gateProduct] using (gate_signedSquare g).mul ih


end D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

namespace D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

open Klein64TwoSheetPurity
open scoped Matrix
open private gateTable gate_eq_table from D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

/-- A cross has four arms. Both equalities hold at its center, so the center is omitted. -/
noncomputable def crossCoeff (r c : Fin 3) (negative : Fin 3 → Fin 3 → Bool) (b k : Fin 3) : ℚ :=
  if (b = r ∧ k ≠ c) ∨ (b ≠ r ∧ k = c) then crossSign (negative b k) else 0

noncomputable def signedCross (r c : Fin 3) (negative : Fin 3 → Fin 3 → Bool) : Mat :=
  comb (crossCoeff r c negative)

/-- Inverse permutations recover the source when signs are indexed at the destination. -/
def SignedSquareAction.crossSigns (A : SignedSquareAction)
    (negative : Fin 3 → Fin 3 → Bool) (b k : Fin 3) : Bool :=
  let i := A.row.symm b
  let j := A.col.symm k
  negative i j ^^ A.negative i j

theorem signedCross_of_actsBy {A : SignedSquareAction} {G : Mat}
    (h : A.ActsBy G) (r c : Fin 3) (negative : Fin 3 → Fin 3 → Bool) :
    Gᵀ * signedCross r c negative * G =
      signedCross (A.row r) (A.col c) (A.crossSigns negative) := by
  unfold signedCross comb
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Fintype.sum_equiv A.row _ _ fun b => ?_
  refine Fintype.sum_equiv A.col _ _ fun k => ?_
  rw [h b k, smul_smul]
  congr 1
  simp [crossCoeff, SignedSquareAction.crossSigns, crossSign_xor, ite_mul]

theorem gateTable_signedCross (g : Fin 64) (r c : Fin 3)
    (negative : Fin 3 → Fin 3 → Bool) :
    (gateTable g)ᵀ * signedCross r c negative * gateTable g =
      signedCross ((gateAction g).row r) ((gateAction g).col c)
        ((gateAction g).crossSigns negative) :=
  signedCross_of_actsBy (gateTable_signedSquare g) r c negative

theorem gateProduct_signedCross (gs : List (Fin 64)) (r c : Fin 3)
    (negative : Fin 3 → Fin 3 → Bool) :
    (gateProduct gs)ᵀ * signedCross r c negative * gateProduct gs =
      signedCross ((gateProductAction gs).row r) ((gateProductAction gs).col c)
        ((gateProductAction gs).crossSigns negative) :=
  signedCross_of_actsBy (gateProduct_signedSquare gs) r c negative


end D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

namespace D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory

open NativeFrameLaw (beatPerm productPerm)
open scoped Matrix
noncomputable section

/-- The gates are listed in application order, with each new matrix multiplying on the left. -/
def beatProduct (gs : List (Fin 64)) : Mat :=
  gs.foldl (fun U g => beatMatrix g * U) 1

private theorem beatProduct_snoc (gs : List (Fin 64)) (g : Fin 64) :
    beatProduct (gs ++ [g]) = beatMatrix g * beatProduct gs := by
  simp [beatProduct, List.foldl_append]

private theorem act_conjugate (g : Fin 64) (U Y : Mat) :
    act g (U * Y * Uᵀ) = (beatMatrix g * U) * Y * (beatMatrix g * U)ᵀ := by
  simp only [act, Matrix.transpose_mul, Matrix.mul_assoc]

theorem squareNormalize_conj_beatProduct (gs : List (Fin 64)) (Y : Mat) :
    squareNormalize (beatProduct gs * Y * (beatProduct gs)ᵀ) =
      beatProduct gs * squareNormalize Y * (beatProduct gs)ᵀ := by
  induction gs using List.reverseRecOn with
  | nil => simp [beatProduct]
  | append_singleton gs g ih =>
      rw [beatProduct_snoc, ← act_conjugate, act_squareNormalize, ih, act_conjugate]

private theorem frameDephase_beatProduct (gs : List (Fin 64)) (c : ℝ) (r : Row) (Y : Mat) :
    frameDephase c (productPerm gs r) (beatProduct gs * Y * (beatProduct gs)ᵀ) =
      beatProduct gs * frameDephase c r Y * (beatProduct gs)ᵀ := by
  induction gs using List.reverseRecOn with
  | nil => simp [beatProduct, productPerm]
  | append_singleton gs g ih =>
      have h : productPerm (gs ++ [g]) = (productPerm gs).trans (beatPerm g) := by
        exact congrArg Equiv.symm (NativeFrameLaw.productPerm_append_symm gs g)
      rw [h, Equiv.trans_apply, beatProduct_snoc, ← act_conjugate, act_dephase, ih,
        act_conjugate]

/-- The new beat's inverse acts first when a laboratory row is pulled back. -/
theorem pullbackRow_snoc (gs : List (Fin 64)) (g : Fin 64) (r : Row) :
    (productPerm (gs ++ [g])).symm r = (productPerm gs).symm ((beatPerm g).symm r) := by
  rw [NativeFrameLaw.productPerm_append_symm, Equiv.trans_apply]

/-- The real laboratory matrix fold at retention `c`. -/
def laboratoryFold (c : ℝ) (gs : List (Fin 64)) (Y : Mat) : Mat :=
  gs.foldl (fun M g => squareNormalize (frameDephase c 0 (act g M))) Y

private def comovingStep (c : ℝ) (s : Equiv.Perm Row × Mat) (g : Fin 64) :
    Equiv.Perm Row × Mat :=
  let inverseFrame := (beatPerm g).symm.trans s.1
  (inverseFrame, squareNormalize (frameDephase c (inverseFrame 0) s.2))

private def comovingState (c : ℝ) (gs : List (Fin 64)) (Y : Mat) : Equiv.Perm Row × Mat :=
  gs.foldl (comovingStep c) (Equiv.refl Row, Y)

private theorem comovingState_snoc (c : ℝ) (gs : List (Fin 64)) (g : Fin 64) (Y : Mat) :
    comovingState c (gs ++ [g]) Y = comovingStep c (comovingState c gs Y) g := by
  simp [comovingState, List.foldl_append]

private theorem comovingState_permutation (c : ℝ) (gs : List (Fin 64)) (Y : Mat) :
    (comovingState c gs Y).1 = (productPerm gs).symm := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
      rw [comovingState_snoc]
      change (beatPerm g).symm.trans (comovingState c gs Y).1 = _
      rw [ih, NativeFrameLaw.productPerm_append_symm]

/-- The matrix fold pinches in the pullback of laboratory row zero after each beat. -/
def comovingFold (c : ℝ) (gs : List (Fin 64)) (Y : Mat) : Mat :=
  (comovingState c gs Y).2

theorem comovingFold_snoc (c : ℝ) (gs : List (Fin 64)) (g : Fin 64) (Y : Mat) :
    comovingFold c (gs ++ [g]) Y =
      squareNormalize (frameDephase c ((productPerm (gs ++ [g])).symm 0)
        (comovingFold c gs Y)) := by
  simp only [comovingFold, comovingState_snoc, comovingStep, comovingState_permutation,
    NativeFrameLaw.productPerm_append_symm]

theorem laboratoryFold_eq (c : ℝ) (gs : List (Fin 64)) (Y : Mat) :
    laboratoryFold c gs Y = beatProduct gs * comovingFold c gs Y * (beatProduct gs)ᵀ := by
  induction gs using List.reverseRecOn with
  | nil => simp [laboratoryFold, beatProduct, comovingFold, comovingState]
  | append_singleton gs g ih =>
      have hLab : laboratoryFold c (gs ++ [g]) Y =
          squareNormalize (frameDephase c 0 (act g (laboratoryFold c gs Y))) := by
        simp [laboratoryFold, List.foldl_append]
      rw [hLab, ih, act_conjugate, ← beatProduct_snoc, comovingFold_snoc]
      let r := (productPerm (gs ++ [g])).symm 0
      have hr : productPerm (gs ++ [g]) r = 0 := (productPerm (gs ++ [g])).apply_symm_apply 0
      have hDephase := frameDephase_beatProduct (gs ++ [g]) c r (comovingFold c gs Y)
      rw [hr] at hDephase
      rw [hDephase, squareNormalize_conj_beatProduct]

/-- Pull an arbitrary laboratory readout back through the terminal matrix. -/
theorem trace_cyclic_transfer (U Y B : Mat) :
    ((U * Y * Uᵀ) * B).trace = (Y * (Uᵀ * B * U)).trace := by
  rw [Matrix.mul_assoc U Y Uᵀ, Matrix.mul_assoc U _ B, Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

/-- The frozen four laboratory settings in the computational coordinates. -/
def laboratoryBell : Mat :=
  let E := fun r k => (Rat.castHom ℝ).mapMatrix (SheetBeat.Klein64NineMatrixSquare.square r k)
  E 0 2 + E 2 1 + E 2 0 - E 1 2

theorem laboratoryBell_trace_transfer (c : ℝ) (gs : List (Fin 64)) (Y : Mat) :
    (laboratoryFold c gs Y * laboratoryBell).trace =
      (comovingFold c gs Y * ((beatProduct gs)ᵀ * laboratoryBell * beatProduct gs)).trace := by
  rw [laboratoryFold_eq, trace_cyclic_transfer]

end
end D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory

namespace D5.S3.Quantum.AURICOmega.SheetBeat.RationalLabTransfer

open scoped Matrix
open Klein64NineMatrixSquare
open PellRelativeMinusCap (Coefficients normalizedSquare)
open LabelledQubit.NativeFrameLaw (beatPerm productPerm productPerm_append_symm)
open private frameDephase_split frame_orthogonal signTable_diagPart
  from D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open private pinchRat frameDiagonal_cast
  from D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
open private normalizedSquare_frameDephase_payload
  from D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap

noncomputable section

abbrev Mat := Matrix (Fin 4) (Fin 4) ℚ

/-- Entrywise rational-to-real map in the shared quaternion coordinates. -/
abbrev castMat : Mat →+* LabelledQubit.Mat := (Rat.castHom ℝ).mapMatrix

private theorem cast_injective : Function.Injective castMat := by
  intro X Y h
  ext i j
  exact (Rat.cast_injective (α := ℝ)) (congrArg (fun M : LabelledQubit.Mat => M i j) h)

private theorem cast_transpose (Y : Mat) : castMat Yᵀ = (castMat Y)ᵀ := rfl

private theorem cast_trace (Y : Mat) : (castMat Y).trace = (Y.trace : ℝ) := by
  simp [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply]

private theorem cast_smul (c : ℚ) (Y : Mat) : castMat (c • Y) = (c : ℝ) • castMat Y := by
  ext i j
  simp [Matrix.smul_apply, RingHom.mapMatrix_apply]

/-- The rational frames differ from the physical columns by signed permutations. -/
private def columnChange (r : Fin 3) : Mat := (frame r)ᵀ * LabelledQubit.rationalVertexFrame r

private theorem columnChange_entries : ∀ (r : Fin 3) (i j : Fin 4),
    columnChange r i j = 0 ∨ columnChange r i j = 1 ∨ columnChange r i j = -1 := by
  intro r i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;> decide +kernel

private theorem columnChange_orthogonal : ∀ r : Fin 3, (columnChange r)ᵀ * columnChange r = 1 := by
  decide +kernel

private theorem diagonal_eq_diagPart (Y : Mat) :
    Matrix.diagonal (Matrix.diag Y) = diagPart Y := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.diag, diagPart, h]

private theorem physical_pinch_eq (r : Fin 3) (Y : Mat) :
    pinchRat r Y = frame r * diagPart ((frame r)ᵀ * Y * frame r) * (frame r)ᵀ := by
  have hF : LabelledQubit.rationalVertexFrame r = frame r * columnChange r := by
    rw [columnChange, ← Matrix.mul_assoc, (frame_orthogonal r).1, one_mul]
  rw [pinchRat, diagonal_eq_diagPart, hF, Matrix.transpose_mul]
  calc
    _ = frame r * (columnChange r *
          diagPart ((columnChange r)ᵀ * ((frame r)ᵀ * Y * frame r) * columnChange r) *
          (columnChange r)ᵀ) * (frame r)ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [signTable_diagPart _ _ (columnChange_orthogonal r) (columnChange_entries r)]

theorem cast_frameDephase (c : ℚ) (r : Fin 3) (Y : Mat) :
    castMat (frameDephase c r Y) = LabelledQubit.frameDephase (c : ℝ) r (castMat Y) := by
  rw [LabelledQubit.frameDephase, frameDiagonal_cast, physical_pinch_eq, frameDephase_split,
    map_add, cast_smul, cast_smul, Rat.cast_sub, Rat.cast_one]

theorem cast_normalizedSquare (Y : Mat) :
    castMat (normalizedSquare Y) = LabelledQubit.squareNormalize (castMat Y) := by
  simp only [normalizedSquare, LabelledQubit.squareNormalize, cast_smul, Rat.cast_inv,
    ← cast_trace, map_mul]

private theorem cast_gate (g : Fin 64) :
    castMat (gate g) = LabelledQubit.Laboratory.beatMatrix g := rfl

/-- The accumulated matrix multiplies each new chronological beat on the left. -/
def chronologicalProduct (gs : List (Fin 64)) : Mat := gateProduct gs.reverse

theorem chronologicalProduct_snoc (gs : List (Fin 64)) (g : Fin 64) :
    chronologicalProduct (gs ++ [g]) = gate g * chronologicalProduct gs := by
  simp [chronologicalProduct, gateProduct, List.reverse_append]

theorem cast_chronologicalProduct (gs : List (Fin 64)) :
    castMat (chronologicalProduct gs) = LabelledQubit.Laboratory.beatProduct gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [chronologicalProduct, gateProduct, LabelledQubit.Laboratory.beatProduct]
  | append_singleton gs g ih =>
    rw [chronologicalProduct_snoc, map_mul, cast_gate, ih]
    simp [LabelledQubit.Laboratory.beatProduct, List.foldl_append]

/-- Pinch in the pullback of laboratory row zero for each nonempty prefix. -/
def chronologicalRows (gs : List (Fin 64)) : List (Fin 3) :=
  gs.inits.tail.map (fun pre => (productPerm pre).symm 0)

private theorem chronologicalRows_snoc (gs : List (Fin 64)) (g : Fin 64) :
    chronologicalRows (gs ++ [g]) =
      chronologicalRows gs ++ [(productPerm (gs ++ [g])).symm 0] := by
  cases gs <;> simp [chronologicalRows]

theorem chronologicalRows_append (gs : List (Fin 64)) (g : Fin 64) :
    chronologicalRows (gs ++ [g]) =
      chronologicalRows gs ++ [(productPerm gs).symm ((beatPerm g).symm 0)] := by
  rw [chronologicalRows_snoc, productPerm_append_symm, Equiv.trans_apply]

theorem chronologicalRows_length (gs : List (Fin 64)) :
    (chronologicalRows gs).length = gs.length := by
  simp [chronologicalRows, List.length_inits]

theorem chronologicalRows_get (gs : List (Fin 64)) (i : ℕ) (hi : i < gs.length) :
    (chronologicalRows gs)[i]'(by rwa [chronologicalRows_length]) =
      (productPerm (gs.take (i + 1))).symm 0 := by
  simp only [chronologicalRows, List.getElem_map, List.getElem_tail, List.getElem_inits]

/-- Laboratory evolution over the rationals at a fixed laboratory row zero. -/
def laboratoryFold (c : ℚ) (gs : List (Fin 64)) (Y : Mat) : Mat :=
  gs.foldl (fun M g => normalizedSquare (frameDephase c 0 (gate g * M * (gate g)ᵀ))) Y

/-- Evolution in the initial coordinates using the chronological pullback rows. -/
def comovingFold (c : ℚ) (gs : List (Fin 64)) (Y : Mat) : Mat :=
  (chronologicalRows gs).foldl (fun M r => normalizedSquare (frameDephase c r M)) Y

theorem cast_laboratoryFold (c : ℚ) (gs : List (Fin 64)) (Y : Mat) :
    castMat (laboratoryFold c gs Y) =
      LabelledQubit.Laboratory.laboratoryFold (c : ℝ) gs (castMat Y) := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    simp only [laboratoryFold, LabelledQubit.Laboratory.laboratoryFold,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [cast_normalizedSquare, cast_frameDephase, map_mul, map_mul, cast_transpose, cast_gate, ih]
    rfl

theorem cast_comovingFold (c : ℚ) (gs : List (Fin 64)) (Y : Mat) :
    castMat (comovingFold c gs Y) =
      LabelledQubit.Laboratory.comovingFold (c : ℝ) gs (castMat Y) := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [LabelledQubit.Laboratory.comovingFold_snoc, ← ih]
    simp only [comovingFold, chronologicalRows_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil, cast_normalizedSquare, cast_frameDephase]

/-- The laboratory and comoving outputs are conjugate over the rationals. -/
theorem laboratoryFold_eq (c : ℚ) (gs : List (Fin 64)) (Y : Mat) :
    laboratoryFold c gs Y =
      chronologicalProduct gs * comovingFold c gs Y * (chronologicalProduct gs)ᵀ := by
  apply cast_injective
  rw [cast_laboratoryFold, LabelledQubit.Laboratory.laboratoryFold_eq]
  simp only [map_mul, cast_transpose, cast_chronologicalProduct, cast_comovingFold]

/-- Terminal trace transfer for an arbitrary rational reader. -/
theorem laboratoryTrace (c : ℚ) (gs : List (Fin 64)) (Y B : Mat) :
    (laboratoryFold c gs Y * B).trace =
      (comovingFold c gs Y * ((chronologicalProduct gs)ᵀ * B * chronologicalProduct gs)).trace := by
  rw [laboratoryFold_eq, Matrix.mul_assoc (chronologicalProduct gs) _ (chronologicalProduct gs)ᵀ,
    Matrix.mul_assoc (chronologicalProduct gs) _ B, Matrix.trace_mul_comm (chronologicalProduct gs)]
  simp only [Matrix.mul_assoc]

/-- The same chronological row list is the input to the Pell coefficient fold. -/
theorem comovingFold_payload (c : ℚ) (gs : List (Fin 64)) (p : Coefficients) :
    comovingFold c gs p.payload =
      ((chronologicalRows gs).foldl (fun q r => q.step c r) p).payload := by
  unfold comovingFold
  generalize chronologicalRows gs = rows
  induction rows generalizing p with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.foldl_cons, normalizedSquare_frameDephase_payload, ih]

/-- The frozen four-setting Bell reader in rational coordinates. -/
def laboratoryBell : Mat := square 0 2 + square 2 1 + square 2 0 - square 1 2

theorem cast_laboratoryBell :
    castMat laboratoryBell = LabelledQubit.Laboratory.laboratoryBell := by
  simp only [laboratoryBell, LabelledQubit.Laboratory.laboratoryBell, map_sub, map_add]

/-- The terminal pullback of the fixed laboratory reader. -/
def terminalBell (gs : List (Fin 64)) : Mat :=
  (chronologicalProduct gs)ᵀ * laboratoryBell * chronologicalProduct gs

/-- Direct rational Bell trace on the Pell coefficient fold. -/
theorem laboratoryBell_pellTrace (c : ℚ) (gs : List (Fin 64)) (p : Coefficients) :
    (laboratoryFold c gs p.payload * laboratoryBell).trace =
      (((chronologicalRows gs).foldl (fun q r => q.step c r) p).payload *
        terminalBell gs).trace := by
  rw [laboratoryTrace, comovingFold_payload, terminalBell]

/-- The signed real laboratory score is the cast of the rational terminal score. -/
theorem realLaboratoryBell_pellTrace (c : ℚ) (gs : List (Fin 64)) (p : Coefficients) :
    (LabelledQubit.Laboratory.laboratoryFold (c : ℝ) gs (castMat p.payload) *
      LabelledQubit.Laboratory.laboratoryBell).trace =
      (((((chronologicalRows gs).foldl (fun q r => q.step c r) p).payload *
        terminalBell gs).trace : ℚ) : ℝ) := by
  rw [← cast_laboratoryFold, ← cast_laboratoryBell, ← map_mul, cast_trace,
    laboratoryBell_pellTrace]


end

end D5.S3.Quantum.AURICOmega.SheetBeat.RationalLabTransfer

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryTransport

open RationalLabTransfer
open scoped Matrix

/-- Read the laboratory output against the terminal pullback of the reader. -/
theorem terminal_trace (c : ℚ) (gs : List (Fin 64)) (Y B : Mat) :
    (laboratoryFold c gs Y * B).trace =
      (comovingFold c gs Y * ((chronologicalProduct gs)ᵀ * B * chronologicalProduct gs)).trace :=
  laboratoryTrace c gs Y B

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryTransport
