/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.has_hit_at_mod8_root; result=D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.no_hit_at_mod8_root; claim=D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.has_hit_at_mod8_root
   digest: Two residue roots exclude exact finite Pell threshold hits. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial
import Mathlib.Data.ZMod.Basic

/-! Exact finite Pell threshold refutation at two modulo-eight residue roots. -/

set_option autoImplicit false
set_option warningAsError true

-- The utility header stores its full declaration selectors on a single line.
set_option linter.style.longLine false

open D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
open D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeTerminalSign
open private BlockCoordinates.map_seed BlockCoordinates.map_step
  BlockCoordinates.map_read BlockCoordinates.map_foldl from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
open private beatProduct_orthogonal scale_pos projectiveFold_eq native_block_invariant
  RealBlockInvariant.cube RealBlockInvariant.reader_nonneg from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

open Polynomial

noncomputable def affineRetention : Polynomial ℤ := 1 - 2 * X

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

namespace Mod8Residue2

open BlockCoordinates

private abbrev State := BlockCoordinates (ZMod 8)

private def state : Fin 7 → State :=
  ![⟨4, 1, 2, 0, 0⟩, ⟨4, 5, 6, 0, 4⟩, ⟨4, 5, 6, 4, 0⟩, ⟨0, 5, 2, 0, 0⟩,
    ⟨4, 5, 2, 0, 4⟩, ⟨4, 5, 2, 4, 0⟩, ⟨0, 5, 6, 0, 0⟩]

private def target : Fin 7 → Fin 3 → Fin 7 :=
  ![![1, 2, 3], ![4, 5, 6], ![4, 5, 6], ![1, 2, 3],
    ![1, 2, 3], ![1, 2, 3], ![4, 5, 6]]

private theorem transition (i : Fin 7) (row : Fin 3) :
    step (2 : ZMod 8) (state i) row = state (target i row) := by
  fin_cases i <;> fin_cases row <;> decide +kernel

/-- The seven states in the exact closure for `t = 2` in `ZMod 8`. -/
def inside : Set State :=
  Set.range state

private theorem seed_mem : (seed : State) ∈ inside := by
  exact ⟨0, by decide +kernel⟩

private theorem step_mem (a : State) (ha : a ∈ inside) (row : Fin 3) :
    step (2 : ZMod 8) a row ∈ inside := by
  rcases ha with ⟨i, rfl⟩
  exact ⟨target i row, (transition i row).symm⟩

/-- Every side edge of the exact closure has comparison residue four. -/
private theorem side_read (a : State) (ha : a ∈ inside) (row : Fin 3)
    (hside : row = 0 ∨ row = 1) : read (step (2 : ZMod 8) a row) = 4 := by
  rcases ha with ⟨i, rfl⟩
  rw [transition]
  rcases hside with rfl | rfl <;> fin_cases i <;> decide +kernel

private theorem fold_mem (rows : List (Fin 3)) {a : State} (ha : a ∈ inside) :
    rows.foldl (step (2 : ZMod 8)) a ∈ inside := by
  induction rows generalizing a with
  | nil => exact ha
  | cons row rows ih => exact ih (step_mem a ha row)

/-- The integer five-coordinate recurrence and any other ring realization have the
same final comparison modulo eight after a side row if the retention maps to two. -/
private theorem mapped_fold_read_eq_four {R : Type} [CommRing R] (f : R →+* ZMod 8) (t : R)
    (ht : f t = 2) (rows : List (Fin 3)) (row : Fin 3) (hside : row = 0 ∨ row = 1) :
    f (read (step t (rows.foldl (step t) seed) row)) = 4 := by
  rw [BlockCoordinates.map_read, BlockCoordinates.map_step,
    BlockCoordinates.map_foldl, BlockCoordinates.map_seed, ht]
  exact side_read _ (fold_mem rows seed_mem) row hside

/-- The signed comparison polynomial before the laboratory scale is restored. -/
noncomputable def comparisonPolynomial (rows : List (Fin 3)) (row : Fin 3) : Polynomial ℤ :=
  read (step Polynomial.X (rows.foldl (step Polynomial.X) seed) row)

theorem eval_comparisonPolynomial_eq_four (rows : List (Fin 3)) (row : Fin 3)
    (hside : row = 0 ∨ row = 1) :
    (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 8)) 2)
      (comparisonPolynomial rows row) = 4 := by
  exact mapped_fold_read_eq_four (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 8)) 2)
    Polynomial.X (by simp) rows row hside

/-- The dyadic experiment's two residues have identical transitions on the
seven reachable states. -/
private theorem step_six_eq_two (a : State) (ha : a ∈ inside) (row : Fin 3) :
    step (6 : ZMod 8) a row = step (2 : ZMod 8) a row := by
  rcases ha with ⟨i, rfl⟩
  fin_cases i <;> fin_cases row <;> decide +kernel

private theorem foldl_step_six_eq_two (rows : List (Fin 3)) {a : State} (ha : a ∈ inside) :
    rows.foldl (step (6 : ZMod 8)) a = rows.foldl (step (2 : ZMod 8)) a := by
  induction rows generalizing a with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.foldl_cons, step_six_eq_two a ha row]
    exact ih (step_mem a ha row)

private theorem mapped_fold_read_eq_four_six {R : Type} [CommRing R] (f : R →+* ZMod 8) (t : R)
    (ht : f t = 6) (rows : List (Fin 3)) (row : Fin 3) (hside : row = 0 ∨ row = 1) :
    f (read (step t (rows.foldl (step t) seed) row)) = 4 := by
  have hmem := fold_mem rows seed_mem
  rw [BlockCoordinates.map_read, BlockCoordinates.map_step,
    BlockCoordinates.map_foldl, BlockCoordinates.map_seed, ht, foldl_step_six_eq_two rows seed_mem,
    step_six_eq_two _ hmem row]
  exact side_read _ hmem row hside

private theorem eval_comparisonPolynomial_eq_four_at_mod8_residue
    {r : ZMod 8} (hr : r = 2 ∨ r = 6)
    (rows : List (Fin 3)) (row : Fin 3) (hside : row = 0 ∨ row = 1) :
    (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 8)) r)
      (comparisonPolynomial rows row) = 4 := by
  rcases hr with rfl | rfl
  · exact eval_comparisonPolynomial_eq_four rows row hside
  · exact mapped_fold_read_eq_four_six (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 8)) 6)
      Polynomial.X (by simp) rows row hside

end Mod8Residue2

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.NativeTerminalSign

open Polynomial Matrix
open D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial
  (signedThresholdPolynomial)
open PellLaboratoryBellGap (score projectiveFold)
open LabelledQubit.Laboratory (laboratoryBell)
open private scoreNumerator scoreDenominator eval_scoreNumerator eval_scoreDenominator from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial

abbrev evaluate (c : ℝ) := eval₂RingHom (Int.castRingHom ℝ) c
noncomputable abbrev numerator (c : ℝ) (gs : List (Fin 64)) :=
  ((projectiveFold c gs) * laboratoryBell).trace
noncomputable abbrev denominator (c : ℝ) (gs : List (Fin 64)) :=
  (projectiveFold c gs).trace

private theorem eval_signed (c : ℝ) (gs : List (Fin 64)) (s : ℤ) :
    evaluate c (signedThresholdPolynomial gs s) =
      5 * numerator c gs - 14 * (s : ℝ) * denominator c gs := by
  have hC (a : ℤ) : evaluate c (C a) = (a : ℝ) :=
    eval₂_C (Int.castRingHom ℝ) c
  simp only [signedThresholdPolynomial, map_sub, map_mul, map_ofNat,
    eval_scoreNumerator, eval_scoreDenominator, hC]

private theorem read_identity (a : BlockCoordinates ℝ) :
    2 * a.read = 5 * readerBlock a - 14 * traceBlock a := by
  unfold BlockCoordinates.read readerBlock traceBlock
  ring

/-- At a physical zero of a signed factor, the small-reader branch is
impossible, and a matching reader fixes the sign of that factor. -/
private theorem signed_zero_matching {N T L : ℝ} {s σ : ℤ}
    (hT : 0 < T) (hL : 0 ≤ L)
    (hs : s = 1 ∨ s = -1) (hσ : σ = 1 ∨ σ = -1)
    (hfactor : 5 * N - 14 * (s : ℝ) * T = 0)
    (hterminal : (-2 * T ≤ N ∧ N ≤ 2 * T) ∨ N = (σ : ℝ) * L) :
    s = σ := by
  rcases hs with hs | hs <;> rcases hσ with hσ | hσ <;>
    simp only [hs, hσ] at hfactor hterminal ⊢ <;> norm_num at hfactor hterminal ⊢ <;>
    rcases hterminal with hsmall | hmatch <;> linarith

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.NativeTerminalSign

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.NativeTerminalSign

open scoped Matrix
open Polynomial Matrix
open D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial
  (signedThresholdPolynomial)
open LabelledQubit.Laboratory (beatProduct laboratoryBell)
open NativeProjection.Real (embedReal)
open RationalLabTransfer (chronologicalRows)
open private bell_entries from D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap
open private basis_entries from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
open private blockMatrix from D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport

private theorem basis_cast_entries :
    RationalLabTransfer.castMat NativeProjection.basis =
      (!![1, 0, 1, 0; 0, 1, 0, 1; 0, 1, 0, -1; -1, 0, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℝ) := basis_entries

private theorem embed_reader (a : BlockCoordinates ℝ) :
    (embedReal a * laboratoryBell).trace = readerBlock a := by
  unfold embedReal
  rw [basis_cast_entries, bell_entries, Matrix.smul_mul, Matrix.trace_smul]
  simp [trace, diag, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    blockMatrix, readerBlock, Matrix.vecMul, dotProduct]
  ring

private theorem embed_trace (a : BlockCoordinates ℝ) : (embedReal a).trace = traceBlock a := by
  unfold embedReal
  rw [basis_cast_entries, Matrix.trace_smul]
  simp [trace, diag, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    blockMatrix, traceBlock]
  ring

private theorem native_denominator (t : ℝ) (gs : List (Fin 64)) :
    denominator (1 - 2 * t) gs = (scale gs.length : ℝ) * traceBlock (nativeBlock t gs) := by
  unfold denominator
  rw [projectiveFold_eq, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle,
    beatProduct_orthogonal, Matrix.one_mul, embed_trace]

private theorem native_matching_numerator (t : ℝ) (gs : List (Fin 64)) (σ : ℤ)
    (hmatch : (beatProduct gs)ᵀ * laboratoryBell * beatProduct gs =
      (σ : ℝ) • laboratoryBell) :
    numerator (1 - 2 * t) gs =
      (σ : ℝ) * ((scale gs.length : ℝ) * readerBlock (nativeBlock t gs)) := by
  unfold numerator
  rw [projectiveFold_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (beatProduct gs), Matrix.mul_assoc, hmatch,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, embed_reader]
  ring

private theorem eval_comparison (t : ℝ) (gs : List (Fin 64))
    (rows : List (Fin 3)) (side : Fin 3) (hrows : chronologicalRows gs = rows ++ [side]) :
    evaluate t (Mod8Residue2.comparisonPolynomial rows side) = (nativeBlock t gs).read := by
  unfold Mod8Residue2.comparisonPolynomial nativeBlock
  rw [BlockCoordinates.map_read, BlockCoordinates.map_step,
    BlockCoordinates.map_foldl, BlockCoordinates.map_seed, hrows]
  simp [List.foldl_append]

/-- The actual frozen signed polynomial at a matching native terminal,
with its exact nonzero scale and chronological itinerary. -/
private theorem matching_polynomial (gs : List (Fin 64)) (σ : ℤ)
    (hmatch : (beatProduct gs)ᵀ * laboratoryBell * beatProduct gs =
      (σ : ℝ) • laboratoryBell) (rows : List (Fin 3)) (side : Fin 3)
    (hrows : chronologicalRows gs = rows ++ [side]) :
    (signedThresholdPolynomial gs σ).comp affineRetention =
      C (σ * (2 * scale gs.length)) * Mod8Residue2.comparisonPolynomial rows side := by
  apply Polynomial.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
  apply Polynomial.funext
  intro t
  simp only [Polynomial.eval_map]
  change evaluate t ((signedThresholdPolynomial gs σ).comp affineRetention) =
    evaluate t (C (σ * (2 * scale gs.length)) * Mod8Residue2.comparisonPolynomial rows side)
  have ha : evaluate t affineRetention = 1 - 2 * t := by simp [affineRetention]
  have hC (i : ℤ) : evaluate t (C i) = (i : ℝ) := eval₂_C (Int.castRingHom ℝ) t
  rw [show evaluate t ((signedThresholdPolynomial gs σ).comp affineRetention) =
      evaluate (evaluate t affineRetention) (signedThresholdPolynomial gs σ) from
      eval₂_comp _, ha, eval_signed, native_denominator,
      native_matching_numerator _ _ _ hmatch, map_mul, hC,
      eval_comparison _ _ _ _ hrows, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
  linear_combination (σ : ℝ) * (scale gs.length : ℝ) * (read_identity (nativeBlock t gs)).symm

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.NativeTerminalSign

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.NativeTerminalSign

open scoped Matrix
open LabelledQubit.NativeFrameLaw (beatPerm productPerm)
open LabelledQubit.Laboratory (beatProduct laboratoryBell trace_cyclic_transfer)
open Klein64NineMatrixSquare (gate gateAction gate_signedSquare signedCross crossCoeff comb square)
open RationalLabTransfer (castMat chronologicalProduct chronologicalRows)
open NativeProjection.Real (embedReal)
open private imageRow from D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
open private chronologicalRows_snoc cast_smul cast_transpose from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryTransport
open private blockMatrix from D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
open private basis_entries from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport

private abbrev QMat := Matrix (Fin 4) (Fin 4) ℚ
private abbrev Signs := Fin 3 → Fin 3 → Bool

private def onArms (r c i j : Fin 3) : Prop :=
  (i = r ∧ j ≠ c) ∨ (i ≠ r ∧ j = c)

private instance (r c i j : Fin 3) : Decidable (onArms r c i j) :=
  inferInstanceAs (Decidable ((i = r ∧ j ≠ c) ∨ (i ≠ r ∧ j = c)))

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private def parity (r c : Fin 3) (signs : Signs) : ZMod 2 :=
  ∑ i : Fin 3, ∑ j : Fin 3, if onArms r c i j then bit (signs i j) else 0

private def columnParity (c : Fin 3) : ZMod 2 := if c = 2 then 1 else 0

private theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  revert a b
  decide +kernel

private theorem parity_move (A : Klein64NineMatrixSquare.SignedSquareAction)
    (r c : Fin 3) (signs : Signs) :
    parity (A.row r) (A.col c) (A.crossSigns signs) =
      parity r c signs + parity r c A.negative := by
  unfold parity
  rw [← Finset.sum_add_distrib]
  refine Fintype.sum_equiv A.row.symm _ _ fun i => ?_
  rw [← Finset.sum_add_distrib]
  refine Fintype.sum_equiv A.col.symm _ _ fun j => ?_
  have harm : onArms (A.row r) (A.col c) i j ↔
      onArms r c (A.row.symm i) (A.col.symm j) := by
    simp only [onArms, ne_eq, Equiv.symm_apply_eq]
  simp only [← harm, Klein64NineMatrixSquare.SignedSquareAction.crossSigns]
  split <;> simp [bit_xor]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the parity of all 64 gates on each of the nine cross centers.
private theorem gate_parity : ∀ (g : Fin 64) (r c : Fin 3),
    parity r c (gateAction g).negative =
      columnParity ((gateAction g).col c) - columnParity c := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the row permutation for each of the 64 gates and three rows.
private theorem gate_row_table : ∀ (g : Fin 64) (r : Fin 3),
    imageRow g ((gateAction g).row r) = LabelledQubit.NativeFrameLaw.throatPerm.symm r := by
  decide +kernel

private theorem gate_row (g : Fin 64) (r : Fin 3) :
    (beatPerm g).symm r = (gateAction g).row r := by
  apply (beatPerm g).injective
  rw [Equiv.apply_symm_apply]
  change r = LabelledQubit.NativeFrameLaw.throatPerm (imageRow g ((gateAction g).row r))
  rw [gate_row_table, Equiv.apply_symm_apply]

private def rootSigns : Signs := fun i j => decide (i = 1 ∧ j = 2)

private theorem root_reader :
    RationalLabTransfer.laboratoryBell = signedCross 2 2 rootSigns := by
  decide +kernel

private theorem root_parity : parity 2 2 rootSigns = columnParity 2 := by
  decide +kernel

private theorem chronologicalProduct_cons (g : Fin 64) (gs : List (Fin 64)) :
    chronologicalProduct (g :: gs) = chronologicalProduct gs * gate g := by
  simp [chronologicalProduct, Klein64NineMatrixSquare.gateProduct, List.prod_append]

/-- The inverse row and the exact rational reader are transported together.
The row is distinct from the center of the cross, and the arm parity is fixed by its column. -/
private theorem terminal_cross (gs : List (Fin 64)) :
    ∃ (r c : Fin 3) (signs : Signs),
      (productPerm gs).symm 0 ≠ r ∧ parity r c signs = columnParity c ∧
      (chronologicalProduct gs)ᵀ * RationalLabTransfer.laboratoryBell *
        chronologicalProduct gs = signedCross r c signs := by
  induction gs with
  | nil =>
    refine ⟨2, 2, rootSigns, by decide +kernel, root_parity, ?_⟩
    simpa [chronologicalProduct, Klein64NineMatrixSquare.gateProduct] using root_reader
  | cons g gs ih =>
    rcases ih with ⟨r, c, signs, hrow, hparity, hreader⟩
    let A := gateAction g
    refine ⟨A.row r, A.col c, A.crossSigns signs, ?_, ?_, ?_⟩
    · change (beatPerm g).symm ((productPerm gs).symm 0) ≠ A.row r
      rw [gate_row]
      exact fun h => hrow (A.row.injective h)
    · rw [parity_move, hparity, gate_parity]
      abel
    · rw [chronologicalProduct_cons, Matrix.transpose_mul]
      calc
        _ = (gate g)ᵀ * ((chronologicalProduct gs)ᵀ * RationalLabTransfer.laboratoryBell *
              chronologicalProduct gs) * gate g := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hreader]
          exact Klein64NineMatrixSquare.signedCross_of_actsBy (gate_signedSquare g) r c signs

private def armSign (r c : Fin 3) (signs : Signs) (i j : Fin 3) : ℤ :=
  if onArms r c i j then if signs i j then -1 else 1 else 0

private theorem cast_armSign (r c : Fin 3) (signs : Signs) (i j : Fin 3) :
    (armSign r c signs i j : ℚ) = crossCoeff r c signs i j := by
  by_cases h : onArms r c i j <;> cases hs : signs i j <;>
    simp [armSign, crossCoeff, Klein64NineMatrixSquare.crossSign, onArms] at h ⊢ <;>
    simp [h, hs]

private def armNegatives (r c : Fin 3) (a b d e : Bool) : Signs :=
  fun i j =>
    if i = r then (if j = c + 1 then a else b)
    else if i = r + 1 then d else e

private abbrev Agrees (r c : Fin 3) (s t : Signs) : Prop :=
  ∀ i j, onArms r c i j → s i j = t i j

private theorem other_index (i r : Fin 3) (h : i ≠ r) : i = r + 1 ∨ i = r + 2 := by
  revert i r
  decide +kernel

private theorem armNegatives_agree (r c : Fin 3) (s : Signs) :
    Agrees r c s (armNegatives r c (s r (c + 1)) (s r (c + 2))
      (s (r + 1) c) (s (r + 2) c)) := by
  intro i j harm
  rcases harm with ⟨rfl, hj⟩ | ⟨hi, rfl⟩
  · rcases other_index j c hj with h | h
    · simp [armNegatives, h]
    · simp [armNegatives, h]
  · rcases other_index i r hi with h | h
    · simp [armNegatives, h]
    · simp [armNegatives, h]

private theorem parity_congr {r c : Fin 3} {s t : Signs} (h : Agrees r c s t) :
    parity r c s = parity r c t := by
  unfold parity
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i harm
    rw [h i j harm]
  · rfl

private theorem signedCross_congr {r c : Fin 3} {s t : Signs} (h : Agrees r c s t) :
    signedCross r c s = signedCross r c t := by
  unfold signedCross
  congr 1
  funext i j
  rw [← cast_armSign, ← cast_armSign]
  unfold armSign
  split
  · rename_i harm
    rw [h i j harm]
  · rfl

private def weight (r c : Fin 3) (s : Signs) : Fin 4 → ℤ :=
  ![armSign r c s 2 0 + armSign r c s 2 1,
    armSign r c s 0 2, -armSign r c s 1 2, armSign r c s 2 2]

private def budget (w : Fin 4 → ℤ) : ℤ :=
  max 0 (w 0) + max 0 (w 1) + max 0 (w 2) + max 0 (w 3)

private def Small (w : Fin 4 → ℤ) : Prop :=
  budget w ≤ 2 ∧ budget (fun i => -w i) ≤ 2

private instance (w : Fin 4 → ℤ) : Decidable (Small w) :=
  inferInstanceAs (Decidable (budget w ≤ 2 ∧ budget (fun i => -w i) ≤ 2))

private theorem weights_class : ∀ (r c : Fin 3) (a b d e : Bool),
    let s := armNegatives r c a b d e
    parity r c s = columnParity c →
      Small (weight r c s) ∨ r = 2 ∧ c = 2 ∧
        (Agrees 2 2 s rootSigns ∨ Agrees 2 2 s (fun i j => !(rootSigns i j))) := by
  decide +kernel

private theorem weights_congr {r c : Fin 3} {s t : Signs} (h : Agrees r c s t) :
    weight r c s = weight r c t := by
  have hentry (i j : Fin 3) : armSign r c s i j = armSign r c t i j := by
    unfold armSign
    split
    · rename_i harm
      rw [h i j harm]
    · rfl
  simp [weight, hentry]

private theorem negative_reader :
    signedCross 2 2 (fun i j => !(rootSigns i j)) = -RationalLabTransfer.laboratoryBell := by
  decide +kernel

/-- The four unnormalized block coordinates from the R594 reader bridge. -/
def readerCoordinates (a : BlockCoordinates ℝ) : Fin 4 → ℝ :=
  ![2 * a.z, a.u - a.v + a.h - a.k, a.u - a.v - a.h + a.k, a.u + a.v - a.h - a.k]

/-- The physical invariant supplies this premise at the terminal block. -/
def ReaderCube (a : BlockCoordinates ℝ) : Prop :=
  ∀ i, 0 ≤ readerCoordinates a i ∧ readerCoordinates a i ≤ traceBlock a

private theorem embed_pair (a : BlockCoordinates ℝ) (i j : Fin 3) :
    (embedReal a * castMat (square i j)).trace =
      if i = 2 ∧ (j = 0 ∨ j = 1) then readerCoordinates a 0
      else if i = 0 ∧ j = 2 then readerCoordinates a 1
      else if i = 1 ∧ j = 2 then -readerCoordinates a 2
      else if i = 2 ∧ j = 2 then readerCoordinates a 3 else 0 := by
  unfold embedReal
  have hb : castMat NativeProjection.basis =
      (!![1, 0, 1, 0; 0, 1, 0, 1; 0, 1, 0, -1; -1, 0, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℝ) := basis_entries
  rw [hb, Matrix.smul_mul, Matrix.trace_smul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Fin.sum_univ_four, blockMatrix, square, RingHom.mapMatrix_apply,
      readerCoordinates, Matrix.vecMul, dotProduct] <;> ring

private theorem cross_pair (a : BlockCoordinates ℝ) (r c : Fin 3) (s : Signs) :
    (embedReal a * castMat (signedCross r c s)).trace =
      ∑ i : Fin 4, (weight r c s i : ℝ) * readerCoordinates a i := by
  unfold signedCross comb
  simp only [map_sum castMat, Matrix.mul_sum, Matrix.trace_sum, cast_smul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, embed_pair]
  simp [Fin.sum_univ_three, Fin.sum_univ_four, weight, ← cast_armSign]
  ring

private theorem dot_le_budget (w : Fin 4 → ℤ) (a : BlockCoordinates ℝ)
    (h : ReaderCube a) :
    (∑ i : Fin 4, (w i : ℝ) * readerCoordinates a i) ≤ (budget w : ℝ) * traceBlock a := by
  calc
    _ ≤ ∑ i : Fin 4, ((max 0 (w i) : ℤ) : ℝ) * traceBlock a := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hw : (w i : ℝ) ≤ ((max 0 (w i) : ℤ) : ℝ) := by
        exact_mod_cast le_max_right 0 (w i)
      have hmax : (0 : ℝ) ≤ ((max 0 (w i) : ℤ) : ℝ) := by
        exact_mod_cast le_max_left 0 (w i)
      exact (mul_le_mul_of_nonneg_right hw (h i).1).trans
        (mul_le_mul_of_nonneg_left (h i).2 hmax)
    _ = _ := by
      simp [Fin.sum_univ_four, budget]
      ring

private theorem dot_bounds (w : Fin 4 → ℤ) (a : BlockCoordinates ℝ)
    (hcube : ReaderCube a) (hw : Small w) :
    let N := ∑ i : Fin 4, (w i : ℝ) * readerCoordinates a i
    (-2 * traceBlock a ≤ N ∧ N ≤ 2 * traceBlock a) := by
  have hT : 0 ≤ traceBlock a := (hcube 0).1.trans (hcube 0).2
  have hp : (budget w : ℝ) ≤ 2 := by exact_mod_cast hw.1
  have hn : (budget (fun i => -w i) : ℝ) ≤ 2 := by exact_mod_cast hw.2
  have hpos := (dot_le_budget w a hcube).trans (mul_le_mul_of_nonneg_right hp hT)
  have hneg := (dot_le_budget (fun i => -w i) a hcube).trans (mul_le_mul_of_nonneg_right hn hT)
  simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at hneg
  exact ⟨by linarith, hpos⟩

private theorem terminal_real (gs : List (Fin 64)) :
    castMat ((chronologicalProduct gs)ᵀ * RationalLabTransfer.laboratoryBell *
      chronologicalProduct gs) = (beatProduct gs)ᵀ * laboratoryBell * beatProduct gs := by
  rw [map_mul, map_mul, cast_transpose, RationalLabTransfer.cast_chronologicalProduct,
    RationalLabTransfer.cast_laboratoryBell]

/-- Every word over the frozen 64 addresses lands in the bounded-reader branch
or has an exact signed matching reader on a side row. -/
private theorem reachable_terminal_reader (gs : List (Fin 64)) (a : BlockCoordinates ℝ)
    (hcube : ReaderCube a) :
    let r := (productPerm gs).symm 0
    let B := (beatProduct gs)ᵀ * laboratoryBell * beatProduct gs
    let N := (embedReal a * B).trace
    (-2 * traceBlock a ≤ N ∧ N ≤ 2 * traceBlock a) ∨
      ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (r = 0 ∨ r = 1) ∧
        B = (σ : ℝ) • laboratoryBell := by
  dsimp only
  obtain ⟨r, c, s, hrow, hparity, hreader⟩ := terminal_cross gs
  have hB := (terminal_real gs).symm.trans (congrArg castMat hreader)
  let signs := armNegatives r c (s r (c + 1)) (s r (c + 2)) (s (r + 1) c) (s (r + 2) c)
  have hagree : Agrees r c s signs := armNegatives_agree r c s
  have hsigns := weights_class r c (s r (c + 1)) (s r (c + 2)) (s (r + 1) c) (s (r + 2) c)
    ((parity_congr hagree).symm.trans hparity)
  rcases hsigns with hsmall | ⟨hr, hc, hmatch⟩
  · left
    rw [hB, cross_pair, weights_congr hagree]
    exact dot_bounds _ a hcube hsmall
  · right
    subst r
    subst c
    have hside : (productPerm gs).symm 0 = 0 ∨ (productPerm gs).symm 0 = 1 := by
      have h : ∀ side : Fin 3, side ≠ 2 → side = 0 ∨ side = 1 := by decide +kernel
      exact h _ hrow
    rw [hB, signedCross_congr hagree]
    rcases hmatch with hpos | hneg
    · refine ⟨1, Or.inl rfl, hside, ?_⟩
      rw [signedCross_congr hpos, ← root_reader, RationalLabTransfer.cast_laboratoryBell]
      simp
    · refine ⟨-1, Or.inr rfl, hside, ?_⟩
      rw [signedCross_congr hneg, negative_reader, map_neg, RationalLabTransfer.cast_laboratoryBell]
      simp

/-- R594's numerator and the chronological terminal row on a nonempty word.
Only the block cube hypothesis is needed for this classification. -/
private theorem native_terminal_certificate (t : ℝ) (gs : List (Fin 64)) (hne : gs ≠ [])
    (hcube : ReaderCube (nativeBlock t gs)) :
    ∃ (rows : List (Fin 3)) (side : Fin 3),
      chronologicalRows gs = rows ++ [side] ∧
      ((-2 * denominator (1 - 2 * t) gs ≤ numerator (1 - 2 * t) gs ∧
        numerator (1 - 2 * t) gs ≤ 2 * denominator (1 - 2 * t) gs) ∨
        ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (side = 0 ∨ side = 1) ∧
          (beatProduct gs)ᵀ * laboratoryBell * beatProduct gs =
            (σ : ℝ) • laboratoryBell) := by
  have hrows : ∃ rows, chronologicalRows gs = rows ++ [(productPerm gs).symm 0] := by
    induction gs using List.reverseRecOn with
    | nil => exact (hne rfl).elim
    | append_singleton pre g _ => exact ⟨chronologicalRows pre, chronologicalRows_snoc pre g⟩
  obtain ⟨rows, hrows⟩ := hrows
  refine ⟨rows, (productPerm gs).symm 0, hrows, ?_⟩
  rcases reachable_terminal_reader gs (nativeBlock t gs) hcube with hsmall | hmatching
  · left
    unfold numerator
    rw [projectiveFold_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_cyclic_transfer, native_denominator]
    have hα : 0 ≤ (scale gs.length : ℝ) := by exact_mod_cast (scale_pos gs.length).le
    constructor
    · rw [mul_left_comm (-2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hsmall.1 hα
    · rw [mul_left_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hsmall.2 hα
  · exact Or.inr hmatching

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.NativeTerminalSign

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

open D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.NativeTerminalSign

open Polynomial Matrix
open PellLaboratoryBellGap (score score_sq_eq_threshold_iff)
open PellLaboratoryThresholdPolynomial (signedThresholdPolynomial)

open scoped Matrix
open LabelledQubit.Laboratory (beatProduct laboratoryBell)
open RationalLabTransfer (chronologicalRows)

private theorem realBlock_readerCube {a : BlockCoordinates ℝ} (ha : RealBlockInvariant a) :
    ReaderCube a := by
  have ⟨hx, hA, hB, hQ⟩ := RealBlockInvariant.cube ha
  have bounds (x : ℝ) (h : x / traceBlock a ∈ Set.Icc 0 1) :
      0 ≤ x ∧ x ≤ traceBlock a := by
    constructor
    · simpa only [zero_mul] using (le_div_iff₀ ha.trace_pos).mp h.1
    · simpa only [one_mul] using (div_le_iff₀ ha.trace_pos).mp h.2
  intro i
  fin_cases i
  · exact bounds _ hx
  · exact bounds _ hA
  · exact bounds _ hB
  · exact bounds _ hQ

open PellLaboratoryThresholdPolynomial (dvd_of_real_eval_zero)

theorem eval_comparisonPolynomial_at {R : Type} [CommRing R] (r : R)
    (rows : List (Fin 3)) (side : Fin 3) :
    eval₂RingHom (Int.castRingHom R) r (Mod8Residue2.comparisonPolynomial rows side) =
      BlockCoordinates.read (BlockCoordinates.step r
        (rows.foldl (BlockCoordinates.step r) BlockCoordinates.seed) side) := by
  unfold Mod8Residue2.comparisonPolynomial
  rw [BlockCoordinates.map_read, BlockCoordinates.map_step,
    BlockCoordinates.map_foldl, BlockCoordinates.map_seed]
  simp

/-- An exact native hit yields the comparison at the actual final side row. -/
theorem side_comparison_of_hit {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (gs : List (Fin 64)) (hne : gs ≠ []) (hit : score c gs ^ 2 = 196 / 25) :
    ∃ (rows : List (Fin 3)) (side : Fin 3), chronologicalRows gs = rows ++ [side] ∧
      (side = 0 ∨ side = 1) ∧ (Mod8Residue2.comparisonPolynomial rows side).eval₂
        (Int.castRingHom ℝ) ((1 - c) / 2) = 0 := by
  let t : ℝ := (1 - c) / 2
  have ht : 1 - 2 * t = c := by dsimp [t]; ring
  have hinvariant := native_block_invariant hc hc₁ gs
  obtain ⟨rows, side, hrows, hclass⟩ :=
    native_terminal_certificate t gs hne (realBlock_readerCube hinvariant)
  rw [ht] at hclass
  have hscale : 0 < (scale gs.length : ℝ) := by exact_mod_cast scale_pos gs.length
  have hden := native_denominator t gs
  rw [ht] at hden
  have hden_pos : 0 < denominator c gs := hden.symm ▸ mul_pos hscale hinvariant.trace_pos
  have hsquared := (score_sq_eq_threshold_iff hc hc₁ gs).mp hit
  change 25 * numerator c gs ^ 2 - 196 * denominator c gs ^ 2 = 0 at hsquared
  have hproduct : (5 * numerator c gs - 14 * denominator c gs) *
      (5 * numerator c gs + 14 * denominator c gs) = 0 := by
    linear_combination hsquared
  have hfactor : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      5 * numerator c gs - 14 * (s : ℝ) * denominator c gs = 0 := by
    rcases mul_eq_zero.mp hproduct with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using h⟩
  obtain ⟨s, hs, hzero⟩ := hfactor
  rcases hclass with hsmall | ⟨σ, hσ, hside, hmatch⟩
  · rcases hs with hs | hs <;> rw [hs] at hzero <;> norm_num at hzero <;>
      linarith only [hzero, hsmall.1, hsmall.2, hden_pos]
  · have hnum := native_matching_numerator t gs σ hmatch
    rw [ht] at hnum
    have hreader : 0 ≤ (scale gs.length : ℝ) * readerBlock (nativeBlock t gs) :=
      mul_nonneg hscale.le (RealBlockInvariant.reader_nonneg hinvariant)
    have hsign := signed_zero_matching hden_pos hreader hs hσ hzero (Or.inr hnum)
    have hσ_ne : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
    have hvanishes : evaluate c (signedThresholdPolynomial gs σ) = 0 := by
      rw [eval_signed, ← hsign]
      exact hzero
    have heval := congrArg (eval₂ (Int.castRingHom ℝ) t) (matching_polynomial gs σ hmatch rows side hrows)
    have ha : eval₂ (Int.castRingHom ℝ) t affineRetention = c := by
      simpa [affineRetention] using ht
    change eval₂ (Int.castRingHom ℝ) c (signedThresholdPolynomial gs σ) = 0 at hvanishes
    rw [eval₂_comp, ha, hvanishes, eval₂_mul, eval₂_C] at heval
    have hk : σ * (2 * scale gs.length) ≠ 0 :=
      mul_ne_zero hσ_ne (mul_ne_zero (by decide) (scale_pos gs.length).ne')
    have hcomparison := (zero_eq_mul.mp heval).resolve_left (Int.cast_ne_zero.mpr hk)
    exact ⟨rows, side, hrows, hside, hcomparison⟩

/-- A nonvanishing certificate for the native side read at a residue point
excludes an exact threshold hit at a real root of the same primitive relation. -/
private theorem no_hit_of_side_certificate {R : Type} [CommRing R] (r : R)
    (cert : ∀ (rows : List (Fin 3)) (side : Fin 3), (side = 0 ∨ side = 1) →
      BlockCoordinates.read (BlockCoordinates.step r
        (rows.foldl (BlockCoordinates.step r) BlockCoordinates.seed) side) ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (gs : List (Fin 64)) (hne : gs ≠ [])
    {Q : Polynomial ℤ} (hprim : Q.IsPrimitive) (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hroot : Q.eval₂ (Int.castRingHom ℝ) ((1 - c) / 2) = 0)
    (hmod : Q.eval₂ (Int.castRingHom R) r = 0) :
    score c gs ^ 2 ≠ 196 / 25 := by
  intro hit
  obtain ⟨rows, side, _, hside, hcomparison⟩ := side_comparison_of_hit hc hc₁ gs hne hit
  obtain ⟨G, hG⟩ := dvd_of_real_eval_zero hprim hirr hroot hcomparison
  apply cert rows side hside
  rw [← eval_comparisonPolynomial_at, hG, map_mul,
    show eval₂RingHom (Int.castRingHom R) r Q = 0 from hmod, zero_mul]

/-- An exact squared-score hit from a nonempty Pell word at a retention
whose primitive relation has residue root 2 or 6 modulo 8. -/
def has_hit_at_mod8_root : Prop :=
  ∃ (c : ℝ) (gs : List (Fin 64)) (Q : Polynomial ℤ) (r : ZMod 8),
    0 ≤ c ∧ c ≤ 1 ∧ gs ≠ [] ∧ (r = 2 ∨ r = 6) ∧
      Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      Q.eval₂ (Int.castRingHom ℝ) ((1 - c) / 2) = 0 ∧
      Q.eval₂ (Int.castRingHom (ZMod 8)) r = 0 ∧
      score c gs ^ 2 = 196 / 25

/-- The exact Pell threshold is excluded for every nonempty native word in
the specified algebraic residue classes. -/
theorem no_hit_at_mod8_root : ¬ has_hit_at_mod8_root := by
  rintro ⟨c, gs, Q, r, hc, hc₁, hne, hr, hprim, hirr, hroot, hmod, hit⟩
  refine no_hit_of_side_certificate r ?_ hc hc₁ gs hne hprim hirr hroot hmod hit
  intro rows side hside
  rw [← eval_comparisonPolynomial_at,
    Mod8Residue2.eval_comparisonPolynomial_eq_four_at_mod8_residue hr rows side hside]
  decide +kernel

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
