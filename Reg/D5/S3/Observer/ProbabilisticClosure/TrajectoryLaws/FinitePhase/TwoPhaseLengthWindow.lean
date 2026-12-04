import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
open _root_.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace PairedWindow

abbrev signature : Signature where
  Params := Σ n : ℕ, Weights n
  State p := Weights p.1 × Weights p.1
  Output _ p := Weights p.1 × Weights p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p w => window p.2 w) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (r : Weights n)
    (hinj : Function.Injective r)
    (hlower : ∀ i, 1/3 ≤ r i) (hupper : ∀ i, r i ≤ 2/5),
    Function.Injective (R.readout () ⟨n,r⟩)

private def witnessRate : Weights 1 := fun _ => 1/3
private def witnessMass : Weights 1 × Weights 1 := (fun _ => 1, 0)
private theorem witnessRate_inj : Function.Injective witnessRate :=
  fun i j _ => Subsingleton.elim i j
private theorem witness_lower : ∀ i, 1/3 ≤ witnessRate i := fun _ => le_rfl
private theorem witness_upper : ∀ i, witnessRate i ≤ 2/5 := by
  intro i
  norm_num [witnessRate]
private theorem witnessMass_ne : witnessMass ≠ 0 := by
  intro h
  have he := congrFun (congrArg Prod.fst h) (0 : Fin 1)
  norm_num [witnessMass] at he

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hi := h witnessRate witnessRate_inj witness_lower witness_upper
  exact witnessMass_ne (hi (a₁ := witnessMass) (a₂ := 0) rfl)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1,witnessRate⟩, witnessMass, 0, ?_⟩
  intro he
  exact witnessMass_ne (window_injective witnessRate witnessRate_inj witness_lower witness_upper he)

def family : Registration arena (type_of% @window_injective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@window_injective, rejected, rejected_law⟩
  sensitivity := ⟨fun i => by
    cases i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j ())).elim, rfl, rejected_law⟩,
    fun e => e.elim⟩
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@window_injective) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow.PairedWindow.unit
  realizationName := `Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow.PairedWindow.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p w => window p.2 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end PairedWindow
end
end Reg.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow

