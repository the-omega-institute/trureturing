import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingPatternMass

set_option autoImplicit false
noncomputable section

open Finset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber (PauliCell)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingPatternMass
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
  (coefficient observedCycle)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
  (HasMarginals JointTable xorWeight)

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingPatternMass

abbrev PatternParams := Σ _ : Bool, Fin 4

abbrev patternSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature PatternParams (fun _ => JointTable) (fun _ => ℝ)

def patternActual : Realization patternSignature :=
  realize patternSignature (fun _ params base =>
    ∑ r, cellCapacity base (patternCell params.1 params.2 r)) (fun e => nomatch e)

def patternRejected : Realization patternSignature :=
  realize patternSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev patternArena : Arena where
  signature := patternSignature
  Law model := ∀ (rev : Bool) (s : Fin 4) (base : JointTable)
      (_ : ∀ i j, 0 ≤ base i j) (_ : (∑ ij : PauliCell, base ij.1 ij.2) = 1),
    let compatible := fun m : JointTable =>
      HasMarginals (fun i => ∑ j, base i j) (fun j => ∑ i, base i j) m ∧
        ∀ k, xorWeight m k = xorWeight base k
    IsGreatest {d : ℝ | ∃ m, compatible m ∧ patternMass rev s m = d}
      (model.readout () ⟨rev, s⟩ base) ∧
    (∀ m, compatible m →
      4 * patternMass rev s m = 1 +
        ∑ k, (patternSign rev s k : ℝ) * coefficient m (observedCycle rev k))

private def pointTable (j : Fin 4) : JointTable :=
  fun i k => if (i, k) = (0, j) then 1 else 0

private theorem point_nonneg (j i k : Fin 4) : 0 ≤ pointTable j i k := by
  unfold pointTable
  split <;> norm_num

private theorem point_total (j : Fin 4) : (∑ ij : PauliCell, pointTable j ij.1 ij.2) = 1 := by
  simp [pointTable]

private theorem point_unique (j : Fin 4) (m : JointTable)
    (hm : HasMarginals (fun i => ∑ k, pointTable j i k) (fun k => ∑ i, pointTable j i k) m) :
    m = pointTable j := by
  have row (i : Fin 4) : (∑ k, m i k) = if i = 0 then 1 else 0 := by
    rw [hm.2.1]
    by_cases hi : i = 0 <;> simp [pointTable, hi]
  have col (k : Fin 4) : (∑ i, m i k) = if k = j then 1 else 0 := by
    rw [hm.2.2]
    by_cases hk : k = j <;> simp [pointTable, hk]
  have zero_row (i : Fin 4) (hi : i ≠ 0) (k : Fin 4) : m i k = 0 := by
    have h : (∑ k, m i k) = 0 := by simp [row, hi]
    exact (sum_eq_zero_iff_of_nonneg (fun k _ => hm.1 i k)).mp h k (mem_univ k)
  have zero_col (k : Fin 4) (hk : k ≠ j) (i : Fin 4) : m i k = 0 := by
    have h : (∑ i, m i k) = 0 := by simp [col, hk]
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => hm.1 i k)).mp h i (mem_univ i)
  have one_cell : m 0 j = 1 := by
    calc
      m 0 j = ∑ k, m 0 k := by
        symm
        exact sum_eq_single j (fun k _ hk => zero_col k hk 0) (by simp)
      _ = 1 := by simp [row]
  funext i k
  by_cases hi : i = 0
  · subst i
    by_cases hk : k = j
    · subst k
      simpa [pointTable] using one_cell
    · simpa [pointTable, hk] using zero_col k hk 0
  · simpa [pointTable, hi] using zero_row i hi k

private theorem point_pattern (j : Fin 4) :
    patternMass false 1 (pointTable j) = if j = 0 then 1 else 0 := by
  rw [patternMass, Fin.sum_univ_four]
  change pointTable j 0 0 + pointTable j 1 2 + pointTable j 2 3 + pointTable j 3 1 = _
  simp [pointTable, eq_comm]

private theorem point_readout (j : Fin 4) :
    patternActual.readout () ⟨false, 1⟩ (pointTable j) = if j = 0 then 1 else 0 := by
  obtain ⟨m, hm, hmass⟩ :=
    (sharp_pattern_mass false 1 (pointTable j) (point_nonneg j) (point_total j)).1.1
  rw [point_unique j m hm.1, point_pattern] at hmass
  exact hmass.symm

private theorem patternRejectedLaw : ¬ patternArena.Law patternRejected := by
  intro h
  obtain ⟨m, hm, hmass⟩ := (h false 1 (pointTable 0) (point_nonneg 0) (point_total 0)).1.1
  change patternMass false 1 m = 0 at hmass
  rw [point_unique 0 m hm.1, point_pattern] at hmass
  norm_num at hmass

private theorem patternDependence : ObservationalDependence patternSignature patternActual := by
  intro role
  refine ⟨⟨false, 1⟩, pointTable 0, pointTable 1, ?_⟩
  change patternActual.readout () ⟨false, 1⟩ (pointTable 0) ≠
    patternActual.readout () ⟨false, 1⟩ (pointTable 1)
  norm_num [point_readout]

def patternSource : Registration patternArena (type_of% @sharp_pattern_mass) where
  actual := patternActual
  bridge := Iff.rfl
  variation := ⟨@sharp_pattern_mass, patternRejected, patternRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity patternArena.Law
    patternActual patternRejected patternRejectedLaw
  dependence := patternDependence

def patternRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_pattern_mass) (Realization patternSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingPatternMass.patternUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingPatternMass.patternSource
  realizationSource := none
  generated := false
  arena := .source ⟨patternArena⟩
  objectArena := .source ⟨patternArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source patternArena ⟨patternSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize patternSignature
    (fun _ params base => ∑ r, cellCapacity base (patternCell params.1 params.2 r))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingPatternMass
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingPatternMass
