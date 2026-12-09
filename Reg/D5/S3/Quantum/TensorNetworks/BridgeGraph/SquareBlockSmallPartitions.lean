import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions
import Reg.Support.SingleDependentReadout

/-! Source observations for the dimension table and the five-by-six lower bound. -/

namespace Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions

open _root_.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section
universe u v w

abbrev tableSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℕ → ℕ → Prop)

def tableActual : Realization tableSignature :=
  realize tableSignature (fun _ _ => BudgetFits) (fun e => nomatch e)

def tableRejected : Realization tableSignature :=
  realize tableSignature (fun _ _ _ _ _ => False) (fun e => nomatch e)

abbrev tableArena : Arena where
  signature := tableSignature
  Law O := ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (k : ℕ) (_hk : 1 ≤ k) (_hfour : k ≤ 4),
    HasPartition.{u,v,w} X Y k ↔ O.readout () () k
      (min (Fintype.card X) (Fintype.card Y)) (max (Fintype.card X) (Fintype.card Y))

private theorem table_rejected_law : ¬ tableArena.{u,v,w}.Law tableRejected := by
  intro law
  have square : BudgetFits 1 1 1 := ⟨1, by decide, Or.inl (by decide)⟩
  have part : HasPartition.{u,v,w} (ULift.{u} (Fin 1)) (ULift.{v} (Fin 1)) 1 :=
    (small_budget_iff 1 (by decide) (by decide)).2 (by simpa using square)
  exact (law 1 (by decide) (by decide)).1 part

private theorem table_dependence : ObservationalDependence tableSignature tableActual := by
  intro i
  cases i
  refine ⟨(), 1, 2, ?_⟩
  intro h
  have hobs := congrFun (congrFun h 1) 2
  have valid : BudgetFits 2 1 2 := ⟨1, by decide, Or.inr (Or.inl (by decide))⟩
  have invalid : ¬ BudgetFits 1 1 2 := by
    rintro ⟨d, hd, h⟩
    omega
  exact invalid (Eq.mpr hobs valid)

def tableFamily : Registration tableArena.{u,v,w} (type_of% @small_budget_iff.{u,v,w}) where
  actual := tableActual
  bridge := Iff.rfl
  variation := ⟨@small_budget_iff.{u,v,w}, tableRejected, table_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    tableArena.Law tableActual tableRejected table_rejected_law
  dependence := table_dependence

def tableRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@small_budget_iff.{u,v,w}) (Realization tableSignature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions.tableUnit
  realizationName :=
    `Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions.tableFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tableArena⟩
  objectArena := .source ⟨tableArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tableArena ⟨tableFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tableSignature (fun _ _ => BudgetFits) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

abbrev exclusionSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

def exclusionActual : Realization exclusionSignature :=
  realize exclusionSignature (fun _ _ m k => m ≤ k) (fun e => nomatch e)

def exclusionRejected : Realization exclusionSignature :=
  realize exclusionSignature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev exclusionArena : Arena where
  signature := exclusionSignature
  Law O := ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (_hX : Fintype.card X = 5) (_hY : Fintype.card Y = 6),
    HasPartition.{u,v,w} X Y 5 ∧
      ∀ k, HasPartition.{u,v,w} X Y k → O.readout () () 5 k

private theorem exclusion_rejected_law : ¬ exclusionArena.{u,v,w}.Law exclusionRejected := by
  intro law
  obtain ⟨part, lower⟩ := law (X := ULift.{u} (Fin 5)) (Y := ULift.{v} (Fin 6))
    (by simp) (by simp)
  exact lower 5 part

private theorem exclusion_dependence :
    ObservationalDependence exclusionSignature exclusionActual := by
  intro i
  cases i
  refine ⟨(), 4, 5, ?_⟩
  intro h
  have hobs := congrFun h 4
  exact (show ¬ (5 : ℕ) ≤ 4 by decide) (Eq.mp hobs (Nat.le_refl 4))

def exclusionFamily : Registration exclusionArena.{u,v,w} (type_of% @minimum_five.{u,v,w}) where
  actual := exclusionActual
  bridge := Iff.rfl
  variation := ⟨@minimum_five.{u,v,w}, exclusionRejected, exclusion_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    exclusionArena.Law exclusionActual exclusionRejected exclusion_rejected_law
  dependence := exclusion_dependence

def exclusionRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@minimum_five.{u,v,w}) (Realization exclusionSignature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions.exclusionUnit
  realizationName :=
    `Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions.exclusionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exclusionArena⟩
  objectArena := .source ⟨exclusionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exclusionArena ⟨exclusionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exclusionSignature (fun _ _ m k => m ≤ k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

abbrev residualArena : Arena where
  signature := tableSignature
  Law O := ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y],
    let a := min (Fintype.card X) (Fintype.card Y)
    let b := max (Fintype.card X) (Fintype.card Y)
    HasPartition.{u,v,w} X Y 5 ↔
      a = b ∨ (a < b ∧ O.readout () () 4 (min a (b - a)) (max a (b - a))) ∨
      (∃ d > 0, (a = 5 * d ∧ b = 6 * d) ∨ (a = 6 * d ∧ b = 7 * d))

private theorem one_by_five_least :
    HasPartition.{u,v,w} (ULift.{u} (Fin 1)) (ULift.{v} (Fin 5)) 5 ∧
      ¬ HasPartition.{u,v,w} (ULift.{u} (Fin 1)) (ULift.{v} (Fin 5)) 4 :=
  (@least_five_iff.{u,v,w} (ULift.{u} (Fin 1)) (ULift.{v} (Fin 5)) _ _ _ _).2
    ⟨1, by decide, Or.inl (by simp)⟩

private theorem residual_rejected_law : ¬ residualArena.{u,v,w}.Law tableRejected := by
  intro law
  have dims := (law (X := ULift.{u} (Fin 1)) (Y := ULift.{v} (Fin 5))).1
    one_by_five_least.{u,v,w}.1
  dsimp [tableRejected] at dims
  simp only [Fintype.card_ulift, Fintype.card_fin] at dims
  rcases dims with he | ⟨_, hfalse⟩ | ⟨d, hd, he⟩
  · omega
  · exact hfalse
  · omega

def residualFamily : Registration residualArena.{u,v,w} (type_of% @budget_five_iff.{u,v,w}) where
  actual := tableActual
  bridge := Iff.rfl
  variation := ⟨@budget_five_iff.{u,v,w}, tableRejected, residual_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    residualArena.Law tableActual tableRejected residual_rejected_law
  dependence := table_dependence

def residualRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@budget_five_iff.{u,v,w}) (Realization tableSignature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions.residualUnit
  realizationName :=
    `Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions.residualFamily
  realizationSource := none
  generated := false
  arena := .source ⟨residualArena⟩
  objectArena := .source ⟨residualArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source residualArena ⟨residualFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tableSignature (fun _ _ => BudgetFits) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


abbrev leastSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def leastActual : Realization leastSignature :=
  realize leastSignature (fun _ _ d => 5 * d) (fun e => nomatch e)

def leastRejected : Realization leastSignature :=
  realize leastSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev leastArena : Arena where
  signature := leastSignature
  Law O := ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y],
    let a := min (Fintype.card X) (Fintype.card Y)
    let b := max (Fintype.card X) (Fintype.card Y)
    (HasPartition.{u,v,w} X Y 5 ∧ ¬ HasPartition.{u,v,w} X Y 4) ↔
      ∃ d : ℕ, 0 < d ∧
        ((a, b) = (d, O.readout () () d) ∨ (a, b) = (2 * d, 7 * d) ∨
         (a, b) = (3 * d, 7 * d) ∨ (a, b) = (3 * d, 8 * d) ∨
         (a, b) = (4 * d, 5 * d) ∨ (a, b) = (4 * d, 7 * d) ∨
         (a, b) = (5 * d, 6 * d) ∨ (a, b) = (5 * d, 7 * d) ∨
         (a, b) = (5 * d, 8 * d) ∨ (a, b) = (6 * d, 7 * d))

private theorem least_rejected_law : ¬ leastArena.{u,v,w}.Law leastRejected := by
  intro law
  obtain ⟨d, hd, dims⟩ :=
    (law (X := ULift.{u} (Fin 1)) (Y := ULift.{v} (Fin 5))).1 one_by_five_least.{u,v,w}
  simp only [Fintype.card_ulift, Fintype.card_fin, min_eq_left (by decide : (1 : ℕ) ≤ 5),
    max_eq_right (by decide : (1 : ℕ) ≤ 5),
    Prod.mk.injEq] at dims
  change (1 = d ∧ 5 = 0) ∨ _ at dims
  omega

def leastFamily : Registration leastArena.{u,v,w} (type_of% @least_five_iff.{u,v,w}) where
  actual := leastActual
  bridge := Iff.rfl
  variation := ⟨@least_five_iff.{u,v,w}, leastRejected, least_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    leastArena.Law leastActual leastRejected least_rejected_law
  dependence := by
    intro i
    refine ⟨(), 1, 2, ?_⟩
    change (5 : ℕ) * 1 ≠ 5 * 2
    decide

def leastRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@least_five_iff.{u,v,w}) (Realization leastSignature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions.leastUnit
  realizationName :=
    `Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions.leastFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leastArena.{u,v,w}⟩
  objectArena := .source ⟨leastArena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leastArena.{u,v,w} ⟨leastFamily.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leastSignature (fun _ _ d => 5 * d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions
