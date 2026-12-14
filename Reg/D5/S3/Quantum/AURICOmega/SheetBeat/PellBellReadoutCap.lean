import D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Typed registration of the fixed-retention rational Pell Bell bound. -/

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap (normalizedSquare)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.RationalLabTransfer
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap
open private gateTable gate_eq_table from D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open scoped Matrix

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
-- The exact rational witness checks finite matrix products.
set_option maxHeartbeats 4000000

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => List (Fin 64)) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ gs => (laboratoryFold (9 / 10) gs laboratorySeed * laboratoryBell).trace)
    (fun e => nomatch e)

private def doubled : Realization signature :=
  realize signature
    (fun _ _ gs => 2 * (laboratoryFold (9 / 10) gs laboratorySeed * laboratoryBell).trace)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ gs : List (Fin 64), |R.readout () () gs| ≤ 14121 / 5000

private theorem emptyScore :
    (laboratoryFold (9 / 10) [] laboratorySeed * laboratoryBell).trace = 14 / 5 := by
  decide +kernel

private theorem frameZero : frame (0 : Fin 3) = (1 : Mat) := by
  rfl

private theorem conjugatedSeed :
    gate (0 : Fin 64) * laboratorySeed * (gate (0 : Fin 64))ᵀ =
      !![4 / 10, -4 / 10, 2 / 10, -2 / 10;
         -4 / 10, 4 / 10, -2 / 10, 2 / 10;
          2 / 10, -2 / 10, 1 / 10, -1 / 10;
         -2 / 10, 2 / 10, -1 / 10, 1 / 10] := by
  rw [gate_eq_table]
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private def pinchedSeed : Mat :=
  !![4 / 10, -36 / 100, 18 / 100, -18 / 100;
     -36 / 100, 4 / 10, -18 / 100, 18 / 100;
      18 / 100, -18 / 100, 1 / 10, -9 / 100;
     -18 / 100, 18 / 100, -9 / 100, 1 / 10]

private theorem pinchedSeed_eq :
    frameDephase (9 / 10) 0
      (gate (0 : Fin 64) * laboratorySeed * (gate (0 : Fin 64))ᵀ) = pinchedSeed := by
  rw [conjugatedSeed]
  simp only [frameDephase, frameZero, Matrix.transpose_one, one_mul, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem oneGateScore :
    (laboratoryFold (9 / 10) [0] laboratorySeed * laboratoryBell).trace = 720 / 4373 := by
  change (normalizedSquare (frameDephase (9 / 10) 0
    (gate (0 : Fin 64) * laboratorySeed * (gate (0 : Fin 64))ᵀ)) * laboratoryBell).trace = _
  rw [pinchedSeed_eq]
  decide +kernel

private theorem doubledFails : ¬ arena.Law doubled := by
  intro h
  have hnil := h []
  change |2 * (laboratoryFold (9 / 10) [] laboratorySeed * laboratoryBell).trace| ≤
    14121 / 5000 at hnil
  rw [emptyScore] at hnil
  norm_num at hnil

private theorem actualDepends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), [], [0], ?_⟩
  change (laboratoryFold (9 / 10) [] laboratorySeed * laboratoryBell).trace ≠
    (laboratoryFold (9 / 10) [0] laboratorySeed * laboratoryBell).trace
  rw [emptyScore, oneGateScore]
  norm_num

/-- The signed laboratory Bell score of the fixed seed and retention. -/
def source : Registration arena (type_of% @laboratory_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@laboratory_bound, doubled, doubledFails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual doubled doubledFails
  dependence := actualDepends

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@laboratory_bound) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap "laboratory_bound")
    "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ gs => (laboratoryFold (9 / 10) gs laboratorySeed * laboratoryBell).trace)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap
