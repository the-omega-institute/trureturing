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


open Convexity
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
  (coefficient index observedCycle productSign sign)

abbrev RecordLaw := StdSimplex ℝ (Fin 4)

abbrev CompatibilityParams := Σ _ : Bool, Σ _ : RecordLaw, Σ _ : RecordLaw, RecordLaw

abbrev compatibilitySignature : Signature :=
  Reg.Support.SingleDependentReadout.signature CompatibilityParams
    (fun _ => Fin 3 → ℝ) (fun _ => ℝ)

def compatibilityActual : Realization compatibilitySignature :=
  realize compatibilitySignature (fun _ params g => ∑ s,
    blockFloor (fixedCycleBlocks params.1)
      (fun ij => signedCycleTable params.1 params.2.1.weights params.2.2.1.weights
        params.2.2.2.weights g ij.1 ij.2) s) (fun e => nomatch e)

def compatibilityRejected : Realization compatibilitySignature :=
  realize compatibilitySignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev compatibilityArena : Arena where
  signature := compatibilitySignature
  Law model := ∀ (reverse : Bool) (p r q : RecordLaw) (g : Fin 3 → ℝ),
    let B : PauliCell → ℝ := fun ij =>
      signedCycleTable reverse p.weights r.weights q.weights g ij.1 ij.2
    let ρ := model.readout () ⟨reverse, p, r, q⟩ g
    let realizes := realizesCyclicRecord reverse p.weights r.weights q.weights g
    ((∃ table, realizes table) ↔ 0 ≤ ρ) ∧
    (∀ table, realizes table → (∑ ij, table ij) = 1) ∧
    (0 ≤ ρ → IsGreatest {d : ℝ | ∃ m n, realizes m ∧ realizes n ∧ totalVariation m n = d} (4 * ρ)) ∧
    (∀ k : Fin 6, (∀ a, index k ≠ observedCycle reverse a) →
      coefficient (fun i j => B (i, j)) (index k) = 0)

private def uniformLaw : RecordLaw where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => 1 / 4)
  nonneg := fun _ => by norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    norm_num [Fin.sum_univ_four]

private theorem uniform_weight (i : Fin 4) : uniformLaw.weights i = 1 / 4 := rfl

private theorem compatibility_zero :
    compatibilityActual.readout () ⟨false, uniformLaw, uniformLaw, uniformLaw⟩ 0 = 1 / 4 := by
  change (∑ s, blockFloor (fixedCycleBlocks false)
    (fun ij => signedCycleTable false uniformLaw.weights uniformLaw.weights uniformLaw.weights
      0 ij.1 ij.2) s) = 1 / 4
  have huniform : (fun ij : PauliCell =>
      signedCycleTable false uniformLaw.weights uniformLaw.weights uniformLaw.weights
        0 ij.1 ij.2) = uniformTable.val := by
    funext ij
    norm_num [signedCycleTable, uniform_weight, uniformTable]
  rw [huniform]
  norm_num [uniform_floor, Fin.sum_univ_four]

private def incompatibleReadouts : Fin 3 → ℝ := ![1, 1, -1]

private def oppositeReadoutCell : Fin 4 → PauliCell := ![(3, 0), (2, 2), (1, 3), (0, 1)]

private theorem incompatible_blockFloor (s : Fin 4) :
    blockFloor (fixedCycleBlocks false)
      (fun ij => signedCycleTable false uniformLaw.weights uniformLaw.weights uniformLaw.weights
        incompatibleReadouts ij.1 ij.2) s ≤ -1 / 8 := by
  let table : PauliCell → ℝ := fun ij =>
    signedCycleTable false uniformLaw.weights uniformLaw.weights uniformLaw.weights
      incompatibleReadouts ij.1 ij.2
  have hcell : fixedCycleBlocks false (s, (oppositeReadoutCell s).1) = oppositeReadoutCell s := by
    fin_cases s <;> rfl
  have hentry : table (oppositeReadoutCell s) = -1 / 8 := by
    fin_cases s <;>
      norm_num [table, oppositeReadoutCell, signedCycleTable, uniform_weight,
        incompatibleReadouts, observedCycle, productSign, sign, Fin.sum_univ_three]
  change blockFloor (fixedCycleBlocks false) table s ≤ -1 / 8
  unfold blockFloor
  apply min'_le
  exact mem_image.mpr ⟨(oppositeReadoutCell s).1, mem_univ _, by rwa [hcell]⟩

private theorem compatibility_negative :
    compatibilityActual.readout () ⟨false, uniformLaw, uniformLaw, uniformLaw⟩
      incompatibleReadouts ≤ -1 / 2 := by
  change (∑ s, blockFloor (fixedCycleBlocks false)
    (fun ij => signedCycleTable false uniformLaw.weights uniformLaw.weights uniformLaw.weights
      incompatibleReadouts ij.1 ij.2) s) ≤ -1 / 2
  calc
    _ ≤ ∑ _ : Fin 4, (-1 / 8 : ℝ) := sum_le_sum fun s _ => incompatible_blockFloor s
    _ = -1 / 2 := by norm_num [Fin.sum_univ_four]

private theorem compatibilityRejectedLaw : ¬ compatibilityArena.Law compatibilityRejected := by
  intro h
  have pos : 0 ≤ compatibilityActual.readout () ⟨false, uniformLaw, uniformLaw, uniformLaw⟩ 0 :=
    compatibility_zero.symm ▸ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hfeasible := (cyclic_record_compatibility false uniformLaw uniformLaw uniformLaw 0).1.mpr pos
  have hbad : (0 : ℝ) ≤ -1 := (h false uniformLaw uniformLaw uniformLaw 0).1.mp hfeasible
  norm_num at hbad

private theorem compatibilityDependence :
    ObservationalDependence compatibilitySignature compatibilityActual := by
  intro role
  refine ⟨⟨false, uniformLaw, uniformLaw, uniformLaw⟩, 0, incompatibleReadouts, ?_⟩
  have hzero := compatibility_zero
  have hnegative := compatibility_negative
  intro heq
  change compatibilityActual.readout () ⟨false, uniformLaw, uniformLaw, uniformLaw⟩ 0 =
    compatibilityActual.readout () ⟨false, uniformLaw, uniformLaw, uniformLaw⟩
      incompatibleReadouts at heq
  linarith only [hzero, hnegative, heq]

def compatibilitySource : Registration compatibilityArena (type_of% @cyclic_record_compatibility) where
  actual := compatibilityActual
  bridge := Iff.rfl
  variation := ⟨@cyclic_record_compatibility, compatibilityRejected, compatibilityRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity compatibilityArena.Law
    compatibilityActual compatibilityRejected compatibilityRejectedLaw
  dependence := compatibilityDependence

def compatibilityRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclic_record_compatibility) (Realization compatibilitySignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber.compatibilityUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber.compatibilitySource
  realizationSource := none
  generated := false
  arena := .source ⟨compatibilityArena⟩
  objectArena := .source ⟨compatibilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source compatibilityArena ⟨compatibilitySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compatibilitySignature (fun _ params g => ∑ s,
    blockFloor (fixedCycleBlocks params.1)
      (fun ij => signedCycleTable params.1 params.2.1.weights params.2.2.1.weights
        params.2.2.2.weights g ij.1 ij.2) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber
