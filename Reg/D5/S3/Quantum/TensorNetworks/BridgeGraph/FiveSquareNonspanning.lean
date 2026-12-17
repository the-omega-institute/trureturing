import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning
import Reg.Support.SingleDependentReadout

/-! The classification observed through the forced active block count. -/

namespace Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning

open _root_.D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning
open _root_.D5.S3.Quantum.TensorNetworks.BridgeGraph.RectangularBlockPartition (Active)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
noncomputable section
universe u v w

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ n k => n = k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {X : Type u} {Y : Type v} {T : Type w} [Fintype X] [Fintype Y] [Fintype T]
    (_ha : 0 < Fintype.card X) (_hab : Fintype.card X < Fintype.card Y)
    (n : ℕ) (_budget : n ≤ 5),
    (∃ (I : T → Finset X) (J : T → Finset Y),
      (∀ t, (I t).card = (J t).card ∧ (I t).card < Fintype.card X) ∧
      (∀ x y, ∃! t, x ∈ I t ∧ y ∈ J t) ∧ Fintype.card (Active J) = n) ↔
    O.readout () () n 5 ∧ 5 ≤ Fintype.card T ∧ ∃ d : ℕ, 0 < d ∧
      ((Fintype.card X = 5 * d ∧ Fintype.card Y = 6 * d) ∨
       (Fintype.card X = 6 * d ∧ Fintype.card Y = 7 * d))

private theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  have ha : 0 < Fintype.card (ULift.{u} (Fin 5)) := by simp
  have hab : Fintype.card (ULift.{u} (Fin 5)) < Fintype.card (ULift.{v} (Fin 6)) := by simp
  have ht : 5 ≤ Fintype.card (ULift.{w} (Fin 5)) := by simp
  have hc := (nonspanning_iff (T := ULift.{w} (Fin 5)) ha hab 5 (by omega)).mpr
    ⟨rfl, ht, 1, by omega, Or.inl ⟨by simp, by simp⟩⟩
  exact ((h (T := ULift.{w} (Fin 5)) ha hab 5 (by omega)).mp hc).1

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrFun h 0
  have hf : (1 : ℕ) = 0 := Eq.mp he rfl
  omega

def family : Registration arena.{u,v,w} (type_of% @nonspanning_iff.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nonspanning_iff.{u,v,w}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@nonspanning_iff.{u,v,w}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning.nonspanning_iff.information_unit
  realizationName := `Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n k => n = k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning
