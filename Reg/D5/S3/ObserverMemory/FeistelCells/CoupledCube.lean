import D5.S3.ObserverMemory.FeistelCells.CoupledCube
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the public words of one cell of the cube at one time. -/

namespace Reg.D5.S3.ObserverMemory.FeistelCells.CoupledCube

open _root_.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open _root_.D5.S3.ObserverMemory.FeistelCells.CoupledCube
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

/-- The world state with every cell `(p, n, u) = (0, 2, 37)`. -/
private def allFirst : Cube := fun _ => cellOfNumbers 0 2 37

private theorem allFirst_mem : allFirst ∈ twinWorlds := fun _ => Or.inl rfl

/-- A world state whose cell `0` has another public word `p` than the cell `1`. -/
private def marked : Cube := fun i => ((fun _ => if i = 0 then 1 else 0), 0, 0)

private abbrev recordSignature := signature (Σ _ : Cube, ℕ) (fun _ => Fin 8)
  (fun _ => Bits 3 × Bits 3)

private def recordActual : Realization recordSignature :=
  realize recordSignature (fun _ p i => output (cubeTick^[p.2] p.1 i)) (fun e => nomatch e)

private def recordRejected : Realization recordSignature :=
  realize recordSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev recordArena : Arena where
  signature := recordSignature
  Law R := twinWorlds.ncard = 2 ^ 8 ∧ ∀ W ∈ twinWorlds, ∀ (t : ℕ) (i : Fin 8),
    R.readout () ⟨W, t⟩ i = (![(0, ![0, 1, 0]), (![0, 1, 0], ![0, 1, 0]), (![0, 1, 0], 0)] :
      ZMod 3 → Bits 3 × Bits 3) (t : ZMod 3)

private theorem record_rejected : ¬ recordArena.Law recordRejected := by
  intro h
  exact absurd (h.2 allFirst allFirst_mem 1 0) (by decide)

private theorem record_dependence : ObservationalDependence recordSignature recordActual := by
  intro i
  cases i
  refine ⟨⟨marked, 0⟩, 0, 1, fun h => ?_⟩
  exact absurd h (by decide)

def recordSource : Registration recordArena (type_of% @twinWorlds_record) where
  actual := recordActual
  bridge := Iff.rfl
  variation := ⟨twinWorlds_record, recordRejected, record_rejected⟩
  sensitivity := sensitivity recordArena.Law recordActual recordRejected record_rejected
  dependence := record_dependence

def recordAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twinWorlds_record) (Realization recordSignature) Unit Unit where
  unitName := .str ``twinWorlds_record "audit"
  realizationName := ``recordSource
  realizationSource := none
  generated := false
  arena := .source ⟨recordArena⟩
  objectArena := .source ⟨recordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recordArena ⟨recordSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recordSignature recordActual.readout recordActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.CoupledCube
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ObserverMemory.FeistelCells.CoupledCube
