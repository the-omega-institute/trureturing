/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Guarded native Pell folds and the logarithmic phase increment. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows
import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Native Pell folds at a guarded identity cut and the logarithmic phase update. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase

open scoped Matrix
open GuardedChronologicalRows
  (guardWord guardRows guard_history chronologicalRows_append_of_identity)
open LabelledQubit.NativeFrameLaw (productPerm)
open LabelledQubit.Laboratory (beatProduct)
open PellLaboratoryBellGap (projectiveFold)
open PellLaboratoryDyadicBlockTransport (BlockCoordinates)
open PellLaboratoryDyadicBlockTransport.NativeProjection.Real (embedReal)
open PellLaboratoryDyadicBlockTransport.NativeTerminalSign
  (nativeBlock scale RealBlockInvariant aCoord bCoord)
open RationalLabTransfer
  (Mat castMat cast_chronologicalProduct chronologicalProduct chronologicalRows)
open private projectiveFold_eq pinch_invariant square_invariant seed_invariant
  from D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport

/-- At a prefix frame reset, the native Pell block continues from the actual
prefix through the literal guard rows and then the suffix rows. -/
theorem nativeBlock_guarded_eq (t : ℝ) (p s : List (Fin 64)) (g : ℕ)
    (hFrame : productPerm p = Equiv.refl (Fin 3)) :
    nativeBlock t (p ++ guardWord g ++ s) =
      (chronologicalRows s).foldl (BlockCoordinates.step t)
        ((guardRows g).foldl (BlockCoordinates.step t) (nativeBlock t p)) := by
  obtain ⟨_, hGuardFrame, _, hGuardRows⟩ := guard_history [] g rfl rfl
  have hEmpty : chronologicalRows [] = [] := rfl
  simp only [List.nil_append] at hGuardFrame
  simp only [List.nil_append, hEmpty] at hGuardRows
  rw [List.append_assoc p (guardWord g) s]
  simp only [nativeBlock, chronologicalRows_append_of_identity _ _ hFrame,
    chronologicalRows_append_of_identity _ _ hGuardFrame, hGuardRows, List.foldl_append]

/-- The guard starts at the true prefix block and the following suffix starts
with the guard's terminal block. The only final frame is the suffix frame. -/
theorem guarded_projectiveFold_eq (t : ℝ) (p s : List (Fin 64)) (g : ℕ)
    (hMatrix : chronologicalProduct p = (1 : Mat))
    (hFrame : productPerm p = Equiv.refl (Fin 3)) :
    projectiveFold (1 - 2 * t) (p ++ guardWord g ++ s) =
      (scale (p ++ guardWord g ++ s).length : ℝ) •
        (beatProduct s *
          embedReal ((chronologicalRows s).foldl (BlockCoordinates.step t)
            ((guardRows g).foldl (BlockCoordinates.step t) (nativeBlock t p))) *
          (beatProduct s)ᵀ) := by
  have hGuardMatrix := (guard_history p g hMatrix hFrame).1
  have hBeat : beatProduct (p ++ guardWord g) = 1 := by
    rw [← cast_chronologicalProduct, hGuardMatrix, map_one]
  have hTerminal : beatProduct (p ++ guardWord g ++ s) = beatProduct s := by
    have happ := congrArg castMat (show chronologicalProduct ((p ++ guardWord g) ++ s) =
        chronologicalProduct s * chronologicalProduct (p ++ guardWord g) by
      simp [chronologicalProduct, Klein64NineMatrixSquare.gateProduct, List.prod_append])
    simpa only [map_mul, cast_chronologicalProduct, hBeat, mul_one] using happ
  rw [projectiveFold_eq, hTerminal, nativeBlock_guarded_eq t p s g hFrame]

/-- The scale-free ratio V/U in the R639 phase chart. -/
noncomputable def phaseRatio (a : BlockCoordinates ℝ) : ℝ := (a.u - a.v) / (2 * a.z)

/-- The scale-free relative minus coordinate T/V. -/
noncomputable def relativeMinus (a : BlockCoordinates ℝ) : ℝ := (a.h - a.k) / (a.u - a.v)

/-- The exact multiplier of V/U for each chronological row, at retention c. -/
noncomputable def phaseFactor (c : ℝ) (r : Fin 3) (a : BlockCoordinates ℝ) : ℝ :=
  if r = 2 then c else
    (1 + c) / (2 * c) *
      (1 + (if r = 0 then 1 else -1) * ((1 - c) / (1 + c)) * relativeMinus a)

theorem phaseRatio_step (c : ℝ) (r : Fin 3) (a : BlockCoordinates ℝ)
    (hc : 0 < c) (hz : a.z ≠ 0) (hV : a.u - a.v ≠ 0)
    (hpin : let b := a.pinch ((1 - c) / 2) r; b.u + b.v ≠ 0) :
    phaseRatio (a.step ((1 - c) / 2) r) = phaseFactor c r a * phaseRatio a := by
  let b := a.pinch ((1 - c) / 2) r
  have hcancel : phaseRatio b.square = phaseRatio b := by
    change (b.u ^ 2 + b.z ^ 2 - (b.v ^ 2 + b.z ^ 2)) / (2 * (b.z * (b.u + b.v))) =
      (b.u - b.v) / (2 * b.z)
    rw [show b.u ^ 2 + b.z ^ 2 - (b.v ^ 2 + b.z ^ 2) =
        (b.u + b.v) * (b.u - b.v) by ring,
        show 2 * (b.z * (b.u + b.v)) = (b.u + b.v) * (2 * b.z) by ring]
    exact mul_div_mul_left _ _ hpin
  change phaseRatio b.square = _
  rw [hcancel]
  have hc' : 1 + c ≠ 0 := by positivity
  have hret : 1 - 2 * ((1 - c) / 2) = c := by ring
  have hcz : c * a.z ≠ 0 := mul_ne_zero hc.ne' hz
  fin_cases r <;>
    norm_num [b, BlockCoordinates.pinch, phaseRatio, phaseFactor, relativeMinus, hret] <;>
    field_simp [hc.ne', hc', hz, hV, hcz] <;> ring

/-- The logarithmic phase update obtained from the exact native row multiplier. -/
theorem log_phaseRatio_step (c : ℝ) (r : Fin 3) (a : BlockCoordinates ℝ)
    (hc : 0 < c) (hz : a.z ≠ 0) (hV : a.u - a.v ≠ 0)
    (hpin : let b := a.pinch ((1 - c) / 2) r; b.u + b.v ≠ 0)
    (hf : phaseFactor c r a ≠ 0) :
    Real.log (phaseRatio (a.step ((1 - c) / 2) r)) =
      Real.log (phaseRatio a) + Real.log (phaseFactor c r a) := by
  have hRatio : phaseRatio a ≠ 0 := div_ne_zero hV (mul_ne_zero (by norm_num) hz)
  rw [phaseRatio_step c r a hc hz hV hpin, Real.log_mul hf hRatio, add_comm]

private theorem pinch_phase_domain {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    {a : BlockCoordinates ℝ} (ha : RealBlockInvariant a) (hz : 0 < a.z) (hV : a.v < a.u)
    (r : Fin 3) :
    let b := a.pinch ((1 - c) / 2) r
    RealBlockInvariant b ∧ 0 < b.z ∧ b.v < b.u ∧ 0 < b.u + b.v := by
  let t : ℝ := (1 - c) / 2
  let b := a.pinch t r
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hret : 1 - 2 * t = c := by dsimp [t]; ring
  have hb : RealBlockInvariant b := pinch_invariant ht (hret ▸ hc.le) ha r
  have hbZ : 0 < b.z := by
    fin_cases r <;> norm_num [b, BlockCoordinates.pinch, hret] <;> positivity
  have hpos : 0 < c * (a.u - a.v) := mul_pos hc (sub_pos.mpr hV)
  have hbV : b.v < b.u := by
    apply sub_pos.mp
    fin_cases r
    · have hEq : b.u - b.v = c * (a.u - a.v) + t * aCoord a := by
        norm_num [b, BlockCoordinates.pinch, aCoord, t]
        ring
      rw [hEq]
      exact add_pos_of_pos_of_nonneg hpos (mul_nonneg ht ha.a_nonneg)
    · have hEq : b.u - b.v = c * (a.u - a.v) + t * bCoord a := by
        norm_num [b, BlockCoordinates.pinch, bCoord, t]
        ring
      rw [hEq]
      exact add_pos_of_pos_of_nonneg hpos (mul_nonneg ht ha.b_nonneg)
    · have hEq : b.u - b.v = c * (a.u - a.v) := by
        norm_num [b, BlockCoordinates.pinch, t]
        ring
      rwa [hEq]
  exact ⟨hb, hbZ, hbV, by linarith [hb.v_nonneg]⟩

private theorem phase_domain_foldl {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (rows : List (Fin 3)) {a : BlockCoordinates ℝ}
    (ha : RealBlockInvariant a) (hz : 0 < a.z) (hV : a.v < a.u) :
    let b := rows.foldl (BlockCoordinates.step ((1 - c) / 2)) a
    RealBlockInvariant b ∧ 0 < b.z ∧ b.v < b.u := by
  induction rows generalizing a with
  | nil => exact ⟨ha, hz, hV⟩
  | cons r rows ih =>
    obtain ⟨hb, hbZ, hbV, hbSum⟩ := pinch_phase_domain hc hc₁ ha hz hV r
    refine ih (square_invariant hb) (mul_pos hbZ hbSum) ?_
    apply sub_pos.mp
    change _ ^ 2 + _ ^ 2 - (_ ^ 2 + _ ^ 2) > (0 : ℝ)
    nlinarith only [mul_pos (sub_pos.mpr hbV) hbSum]

/-- The phase update applies at every cut of the fixed-seed model. -/
theorem log_phaseRatio_foldl_snoc {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (rows : List (Fin 3)) (r : Fin 3) :
    let a := rows.foldl (BlockCoordinates.step ((1 - c) / 2)) BlockCoordinates.seed
    Real.log (phaseRatio ((rows ++ [r]).foldl (BlockCoordinates.step ((1 - c) / 2))
        BlockCoordinates.seed)) =
      Real.log (phaseRatio a) + Real.log (phaseFactor c r a) := by
  dsimp only
  rw [List.foldl_append]
  let a := rows.foldl (BlockCoordinates.step ((1 - c) / 2)) BlockCoordinates.seed
  have hSeedZ : 0 < (BlockCoordinates.seed : BlockCoordinates ℝ).z := by
    norm_num [BlockCoordinates.seed]
  have hSeedV : (BlockCoordinates.seed : BlockCoordinates ℝ).v < BlockCoordinates.seed.u := by
    norm_num [BlockCoordinates.seed]
  obtain ⟨ha, hz, hV⟩ := phase_domain_foldl hc hc₁ rows seed_invariant hSeedZ hSeedV
  obtain ⟨_, _, _, hpin⟩ := pinch_phase_domain hc hc₁ ha hz hV r
  have hf : phaseFactor c r a ≠ 0 := by
    obtain ⟨_, hz', hV'⟩ :=
      phase_domain_foldl hc hc₁ (rows ++ [r]) seed_invariant hSeedZ hSeedV
    have hOut : 0 < phaseRatio ((rows ++ [r]).foldl (BlockCoordinates.step ((1 - c) / 2))
        BlockCoordinates.seed) := div_pos (sub_pos.mpr hV') (by positivity)
    rw [List.foldl_append] at hOut
    change 0 < phaseRatio (a.step ((1 - c) / 2) r) at hOut
    intro hzero
    rw [phaseRatio_step c r a hc hz.ne' (sub_ne_zero.mpr hV.ne') hpin.ne', hzero, zero_mul] at hOut
    exact (lt_irrefl 0) hOut
  exact log_phaseRatio_step c r a hc hz.ne' (sub_ne_zero.mpr hV.ne') hpin.ne' hf

theorem seed_phaseRatio :
    phaseRatio (BlockCoordinates.seed : BlockCoordinates ℝ) = 3 / 4 := by
  norm_num [phaseRatio, BlockCoordinates.seed]


end D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase
