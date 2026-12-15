import D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Typed source bindings for the logarithmic phase update and guarded projective fold. -/

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase

open scoped Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw (productPerm)
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory (beatProduct)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows (guardWord guardRows)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap (projectiveFold)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
  (BlockCoordinates)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeProjection
  (basis)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat
open PellLaboratoryDyadicBlockTransport.NativeProjection.Real (embedReal)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.NativeTerminalSign
  (nativeBlock scale)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.RationalLabTransfer
  (Mat castMat chronologicalProduct chronologicalRows)
open private blockMatrix
  from D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private abbrev phaseSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => List (Fin 3)) (fun _ => ℝ)

private def phaseActual : Realization phaseSignature :=
  realize phaseSignature (fun _ c rows =>
    phaseRatio (rows.foldl (BlockCoordinates.step ((1 - c) / 2)) BlockCoordinates.seed))
    (fun e => nomatch e)

private def phaseAtSeed : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => phaseRatio BlockCoordinates.seed) (fun e => nomatch e)

private abbrev phaseArena : Arena where
  signature := phaseSignature
  Law R := ∀ {c : ℝ} (_hc : 0 < c) (_hc₁ : c ≤ 1) (rows : List (Fin 3)) (r : Fin 3),
    let a := rows.foldl (BlockCoordinates.step ((1 - c) / 2)) BlockCoordinates.seed
    Real.log (phaseRatio ((rows ++ [r]).foldl (BlockCoordinates.step ((1 - c) / 2))
        BlockCoordinates.seed)) =
      Real.log (R.readout () c rows) + Real.log (phaseFactor c r a)

private theorem seed_phaseRatio :
    phaseRatio (BlockCoordinates.seed : BlockCoordinates ℝ) = 3 / 4 := by
  norm_num [phaseRatio, BlockCoordinates.seed]

private theorem phaseAtRowTwo :
    phaseActual.readout () (1 / 2) [2] = 3 / 8 := by
  change phaseRatio (BlockCoordinates.step ((1 - (1 / 2 : ℝ)) / 2)
    BlockCoordinates.seed 2) = 3 / 8
  norm_num [phaseRatio, BlockCoordinates.step, BlockCoordinates.pinch, BlockCoordinates.square,
    BlockCoordinates.seed]

private theorem phaseAtSeedFails : ¬ phaseArena.Law phaseAtSeed := by
  intro h
  have actual := log_phaseRatio_foldl_snoc (c := 1 / 2) (by norm_num) (by norm_num) [2] 2
  have altered := h (c := 1 / 2) (by norm_num) (by norm_num) [2] 2
  dsimp only at actual altered
  rw [actual, add_left_inj] at altered
  change Real.log (phaseActual.readout () (1 / 2) [2]) =
    Real.log (phaseRatio BlockCoordinates.seed) at altered
  rw [phaseAtRowTwo, seed_phaseRatio] at altered
  exact (ne_of_lt (Real.log_lt_log (by norm_num) (by norm_num) :
    Real.log (3 / 8) < Real.log (3 / 4))) altered

private theorem phaseDepends : ObservationalDependence phaseSignature phaseActual := by
  intro _
  refine ⟨(1 / 2 : ℝ), [], [2], ?_⟩
  intro h
  rw [phaseAtRowTwo] at h
  change phaseRatio BlockCoordinates.seed = 3 / 8 at h
  rw [seed_phaseRatio] at h
  norm_num at h

/-- Observe the phase ratio at the prefix of the snoc update. -/
def phaseSource : Registration phaseArena (type_of% @log_phaseRatio_foldl_snoc) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@log_phaseRatio_foldl_snoc, phaseAtSeed, phaseAtSeedFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity phaseArena.Law phaseActual
    phaseAtSeed phaseAtSeedFails
  dependence := phaseDepends

def phaseRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@log_phaseRatio_foldl_snoc) (Realization phaseSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase "log_phaseRatio_foldl_snoc")
    "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase.phaseSource
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨phaseSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ c rows =>
    phaseRatio (rows.foldl (BlockCoordinates.step ((1 - c) / 2)) BlockCoordinates.seed))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev guardSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => List (Fin 3))

private def guardActual : Realization guardSignature :=
  realize guardSignature (fun _ _ g => guardRows g) (fun e => nomatch e)

private def guardEmpty : Realization guardSignature :=
  realize guardSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev guardArena : Arena where
  signature := guardSignature
  Law R := ∀ (t : ℝ) (p s : List (Fin 64)) (g : ℕ)
      (_hMatrix : chronologicalProduct p = (1 : Mat))
      (_hFrame : productPerm p = Equiv.refl (Fin 3)),
    projectiveFold (1 - 2 * t) (p ++ guardWord g ++ s) =
      (scale (p ++ guardWord g ++ s).length : ℝ) •
        (beatProduct s *
          embedReal ((chronologicalRows s).foldl (BlockCoordinates.step t)
            ((R.readout () () g).foldl (BlockCoordinates.step t) (nativeBlock t p))) *
          (beatProduct s)ᵀ)

private theorem embedReal_entry (a : BlockCoordinates ℝ) : embedReal a 0 1 = a.z / 2 := by
  norm_num [embedReal, basis, blockMatrix, castMat, RingHom.mapMatrix_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, div_eq_mul_inv, mul_comm]

private theorem guardEmptyFails : ¬ guardArena.Law guardEmpty := by
  intro h
  have actual := guarded_projectiveFold_eq (1 / 2) [] [] 0 rfl rfl
  have altered := h (1 / 2) [] [] 0 rfl rfl
  rw [actual] at altered
  have entry := congrArg (fun m : Matrix (Fin 4) (Fin 4) ℝ => m 0 1) altered
  simp only [beatProduct, List.foldl_nil,
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    embedReal_entry] at entry
  have rows : guardRows 0 = [0, 0, 0, 0, 0, 0] := by decide +kernel
  have wordLength : (guardWord 0).length = 6 := by decide +kernel
  simp only [List.nil_append, List.append_nil, wordLength] at entry
  change (scale 6 : ℝ) * ((List.foldl (BlockCoordinates.step (1 / 2)) (BlockCoordinates.seed :
    BlockCoordinates ℝ) (guardRows 0)).z / 2) = (scale 6 : ℝ) *
      ((BlockCoordinates.seed : BlockCoordinates ℝ).z / 2) at entry
  have guardedZ : (List.foldl (BlockCoordinates.step (1 / 2)) (BlockCoordinates.seed :
    BlockCoordinates ℝ) (guardRows 0)).z = 0 := by
    rw [rows]
    norm_num [BlockCoordinates.step, BlockCoordinates.pinch, BlockCoordinates.square,
      BlockCoordinates.seed]
  rw [guardedZ] at entry
  norm_num [scale, BlockCoordinates.seed] at entry

private theorem guardDepends : ObservationalDependence guardSignature guardActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  change guardRows 0 = guardRows 1 at h
  exact (by decide +kernel : (guardRows 0).length ≠ (guardRows 1).length) (congrArg List.length h)

/-- Observe the exact guard rows that advance the prefix block. -/
def guardSource : Registration guardArena (type_of% @guarded_projectiveFold_eq) where
  actual := guardActual
  bridge := Iff.rfl
  variation := ⟨@guarded_projectiveFold_eq, guardEmpty, guardEmptyFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity guardArena.Law guardActual
    guardEmpty guardEmptyFails
  dependence := guardDepends

def guardRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@guarded_projectiveFold_eq) (Realization guardSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase "guarded_projectiveFold_eq")
    "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase.guardSource
  realizationSource := none
  generated := false
  arena := .source ⟨guardArena⟩
  objectArena := .source ⟨guardArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source guardArena ⟨guardSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize guardSignature (fun _ _ g => guardRows g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedPellPhase
