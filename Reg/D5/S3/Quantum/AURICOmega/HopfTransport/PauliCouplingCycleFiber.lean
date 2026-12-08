import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber

set_option autoImplicit false
noncomputable section

open Finset
open _root_.D5.S3.TotalVariation.Pinsker (totalVariation)
open _root_.D5.S3.TotalVariation.Metric (total_variation_nonneg)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber

abbrev fiberSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Bool (fun _ => PauliCell → ℝ) (fun _ => ℝ)

def fiberActual : Realization fiberSignature :=
  realize fiberSignature (fun _ reverse base =>
    4 * ∑ s, blockFloor (fixedCycleBlocks reverse) base s) (fun e => nomatch e)

def fiberRejected : Realization fiberSignature :=
  realize fiberSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev fiberArena : Arena where
  signature := fiberSignature
  Law model := ∀ (reverse : Bool) (base : PauliCell → ℝ) (_ : ∀ ij, 0 ≤ base ij)
      (_ : ∑ ij, base ij = 1),
    let diameter := model.readout () reverse base
    let cells := fixedCycleBlocks reverse
    (∀ table, matchesFixedCycle reverse base table → (∑ ij, table ij) = 1) ∧
    (∀ table, matchesFixedCycle reverse base table ↔
      ∃! y : Fin 4 → ℝ, y ∈ MassSimplex (∑ s, blockFloor cells base s) ∧
        table = blockTable cells base y) ∧
    (∀ table, matchesFixedCycle reverse base table →
      blockTable cells table 0 = blockTable cells base 0 ∧
        (∑ s, blockFloor cells table s) = ∑ s, blockFloor cells base s) ∧
    IsGreatest {d : ℝ | ∃ m n, matchesFixedCycle reverse base m ∧
      matchesFixedCycle reverse base n ∧ totalVariation m n = d} diameter

private def pointTable (ij : PauliCell) : ℝ :=
  if ij = (0, 0) then 1 else 0

private theorem point_nonneg (ij : PauliCell) : 0 ≤ pointTable ij := by
  unfold pointTable
  split <;> norm_num

private theorem point_total : ∑ ij, pointTable ij = 1 := by
  simp [pointTable]

private theorem point_floor (reverse : Bool) (s : Fin 4) :
    blockFloor (fixedCycleBlocks reverse) pointTable s = 0 := by
  unfold blockFloor
  apply le_antisymm
  · calc
      _ ≤ pointTable (fixedCycleBlocks reverse (s, 1)) :=
        min'_le _ _ (mem_image.mpr ⟨(1 : Fin 4), mem_univ _, rfl⟩)
      _ = 0 := by simp [fixedCycleBlocks, pointTable]
  · apply le_min'
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact point_nonneg _

private def uniformTable :
    {table : PauliCell → ℝ // (∀ ij, 0 ≤ table ij) ∧ (∑ ij, table ij) = 1} :=
  ⟨fun _ => 1 / 16, fun _ => by norm_num, by norm_num [Fintype.card_prod]⟩

private theorem uniform_floor (reverse : Bool) (s : Fin 4) :
    blockFloor (fixedCycleBlocks reverse) uniformTable.val s = 1 / 16 := by
  simp [blockFloor, uniformTable, image_const univ_nonempty]

private theorem fiberRejectedLaw : ¬ fiberArena.Law fiberRejected := by
  intro h
  obtain ⟨m, n, _, _, hmn⟩ := (h false pointTable point_nonneg point_total).2.2.2.1
  change totalVariation m n = -1 at hmn
  linarith only [hmn, total_variation_nonneg m n]

private theorem fiberDependence : ObservationalDependence fiberSignature fiberActual := by
  intro role
  refine ⟨false, pointTable, uniformTable.val, ?_⟩
  change (4 * ∑ s, blockFloor (fixedCycleBlocks false) pointTable s) ≠
    (4 * ∑ s, blockFloor (fixedCycleBlocks false) uniformTable.val s)
  norm_num [point_floor, uniform_floor, Fin.sum_univ_four]

def fiberSource : Registration fiberArena (type_of% @cyclic_at_record_simplex_diameter) where
  actual := fiberActual
  bridge := Iff.rfl
  variation := ⟨@cyclic_at_record_simplex_diameter, fiberRejected, fiberRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity fiberArena.Law
    fiberActual fiberRejected fiberRejectedLaw
  dependence := fiberDependence

def fiberRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclic_at_record_simplex_diameter) (Realization fiberSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber.fiberUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber.fiberSource
  realizationSource := none
  generated := false
  arena := .source ⟨fiberArena⟩
  objectArena := .source ⟨fiberArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fiberArena ⟨fiberSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fiberSignature (fun _ reverse base =>
    4 * ∑ s, blockFloor (fixedCycleBlocks reverse) base s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber
