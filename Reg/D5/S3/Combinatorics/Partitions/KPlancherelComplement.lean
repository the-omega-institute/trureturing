import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Partitions.KPlancherelComplement

/-! Source audit of the transition rows in the stationary law. -/

namespace Reg.D5.S3.Combinatorics.Partitions.KPlancherelComplement

open _root_.D5.S3.Combinatorics.Partitions.KPlancherelComplement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ Reduced (fun k => Reduced k → ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ m μ => (sourceTransition m μ : ℝ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law observed := ∀ {k : ℕ}, 0 < k →
    let P := observed.readout () k
    let H := fun m : Reduced k => (sourceCoefficient (liftReduced m) : ℝ)
    let w := fun m => H m * H (complement m)
    let π := fun m => w m / ∑ μ, w μ
    StationaryProbability P π ∧ (∀ ν, StationaryProbability P ν → ν = π) ∧
      (∀ m, π (complement m) = π m)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, total, stationary⟩ := (law (k := 1) (by decide)).1
  have hzero := fun y => (stationary y).symm
  simp only [rejected, realize, mul_zero, Finset.sum_const_zero] at hzero
  simp [hzero] at total

private def emptyTwo : Reduced 2 := fun i => ⟨0, Nat.sub_pos_of_lt i.isLt⟩

private def boxTwo : Reduced 2 :=
  Fin.cases ⟨1, by decide⟩ (fun i => emptyTwo i.succ)

private theorem empty_no_loop : projectedColumns emptyTwo emptyTwo = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have edge := (projectedColumns_iff_labelledMove emptyTwo emptyTwo i).mp hi
  revert edge
  refine Fin.cases ?_ (fun j => ?_) i
  · unfold LabelledMove
    decide
  · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    unfold LabelledMove
    decide

private theorem box_to_empty_pos : 0 < sourceTransition boxTwo emptyTwo := by
  classical
  apply Finset.sum_pos
  · intro i _
    exact div_pos (sourceCoefficient_pos _) (sourceCoefficient_pos _)
  · refine ⟨0, (projectedColumns_iff_labelledMove boxTwo emptyTwo 0).mpr ?_⟩
    unfold LabelledMove
    decide

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨2, boxTwo, emptyTwo, ?_⟩
  intro eqRows
  have e : (sourceTransition boxTwo emptyTwo : ℝ) = (sourceTransition emptyTwo emptyTwo : ℝ) :=
    congrFun eqRows emptyTwo
  have hz : sourceTransition emptyTwo emptyTwo = 0 := by
    simp [sourceTransition, empty_no_loop]
  rw [hz, Rat.cast_zero] at e
  exact (Rat.cast_pos.mpr box_to_empty_pos : (0 : ℝ) < _).ne' e

def family : Registration arena (type_of% (@real_stationary_law)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_stationary_law, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@real_stationary_law) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Partitions.KPlancherelComplement.real_stationary_law.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.KPlancherelComplement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ m μ => (sourceTransition m μ : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.KPlancherelComplement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Partitions.KPlancherelComplement
