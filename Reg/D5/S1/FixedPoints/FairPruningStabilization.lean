import D5.S1.FixedPoints.FairPruningStabilization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The observations are the greatest common fixed subset and the sharp call count. -/

namespace Reg.D5.S1.FixedPoints.FairPruningStabilization

open _root_.D5.S1.FixedPoints.FairPruningStabilization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

universe u v

private abbrev coreSignature : Signature where
  Params := Σ X : Type u, Σ R : Type v, R → Set X → Set X
  State p := Set p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualCore : Realization coreSignature.{u,v} :=
  realize coreSignature (fun _ p A => core p.2.2 A) (fun e => nomatch e)

private def emptyCore : Realization coreSignature.{u,v} :=
  realize coreSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev coreArena : Arena where
  signature := coreSignature.{u,v}
  Law obs :=
    ∀ {X : Type u} {R : Type v} {U : R → Set X → Set X} {σ : ℕ → R} {A₀ : Set X}
      [Finite X], (∀ r, Monotone (U r)) → (∀ r A, U r A ⊆ A) → Fair σ →
      let C := obs.readout () ⟨X, R, U⟩ A₀
      IsGreatest {A | A ⊆ A₀ ∧ ∀ r, U r A = A} C ∧
      ∃ N, ∀ n, N ≤ n → states U σ A₀ n = C

private theorem empty_core_rejected : ¬ coreArena.{u,v}.Law emptyCore := by
  intro h
  let X := PUnit.{u+1}
  let R := PUnit.{v+1}
  let U : R → Set X → Set X := fun _ A => A
  let σ : ℕ → R := fun _ => PUnit.unit
  have hfair : Fair σ := fun n r => ⟨n, le_rfl, Subsingleton.elim _ r⟩
  have hgreatest := (@h X R U σ Set.univ inferInstance (fun _ => monotone_id)
    (fun _ _ => Set.Subset.rfl) hfair).1
  have hx : PUnit.unit ∈ (Set.univ : Set X) := Set.mem_univ _
  exact hgreatest.2 ⟨Set.Subset.rfl, fun _ => rfl⟩ hx

private theorem core_identity {X : Type u} {R : Type v} (A : Set X) :
    core (fun (_ : R) (S : Set X) => S) A = A := by
  apply Set.Subset.antisymm
  · exact Set.sUnion_subset (fun _ h => h.1)
  · exact Set.subset_sUnion_of_mem ⟨Set.Subset.rfl, fun _ => rfl⟩

def coreFamily :
    Registration coreArena.{u,v} (type_of% (@fair_stabilizes_at_core.{u,v})) where
  actual := actualCore
  bridge := Iff.rfl
  variation := ⟨@fair_stabilizes_at_core.{u,v}, emptyCore, empty_core_rejected⟩
  sensitivity :=
    ⟨fun i => ⟨emptyCore, fun j h => (h (Subsingleton.elim j i)).elim,
      rfl, empty_core_rejected⟩, fun e => nomatch e⟩
  dependence := by
    intro i
    let X := PUnit.{u+1}
    let R := PUnit.{v+1}
    let U : R → Set X → Set X := fun _ A => A
    refine ⟨⟨X, R, U⟩, ∅, Set.univ, ?_⟩
    change core U ∅ ≠ core U Set.univ
    rw [core_identity, core_identity]
    intro h
    have hx : PUnit.unit ∈ (Set.univ : Set X) := Set.mem_univ _
    have hEmpty : PUnit.unit ∈ (∅ : Set X) := h.symm ▸ hx
    exact hEmpty

def coreRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@fair_stabilizes_at_core.{u,v}) (Realization coreSignature.{u,v}) Unit Unit where
  unitName := `D5.S1.FixedPoints.FairPruningStabilization.fair_stabilizes_at_core.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.FairPruningStabilization.coreFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coreArena.{u,v}⟩
  objectArena := .source ⟨coreArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coreArena.{u,v} ⟨coreFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coreSignature (fun _ p A => core p.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.FairPruningStabilization
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev callsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

private def actualCalls : Realization callsSignature :=
  realize callsSignature (fun _ p d => stabilizationCalls p.1 p.2 d) (fun e => nomatch e)

private def zeroCalls : Realization callsSignature :=
  realize callsSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev callsArena : Arena where
  signature := callsSignature
  Law obs := ∀ {m B : ℕ}, 0 < m →
    let calls := obs.readout () ⟨m, B⟩
    ((∃ σ : ℕ → Fin m, Bounded B σ) ↔ m ≤ B) ∧
    (∀ {X : Type u} [Finite X] {U : Fin m → Set X → Set X} {σ : ℕ → Fin m}
      {A₀ : Set X}, (∀ r, Monotone (U r)) → (∀ r A, U r A ⊆ A) → Bounded B σ →
      ∀ n, calls (A₀ \ core U A₀).ncard ≤ n → states U σ A₀ n = core U A₀) ∧
    (m ≤ B → ∀ d, ∃ (U : Fin m → Set (Fin d) → Set (Fin d)) (σ : ℕ → Fin m),
      (∀ r, Monotone (U r)) ∧ (∀ r A, U r A ⊆ A) ∧ Bounded B σ ∧
      core U Set.univ = ∅ ∧ (Set.univ \ core U Set.univ).ncard = d ∧
      ∀ n, states U σ Set.univ n = core U Set.univ ↔ calls d ≤ n) ∧
    (2 ≤ m → ∀ T, ∃ (U : Fin m → Set (Fin 1) → Set (Fin 1)) (σ : ℕ → Fin m),
      (∀ r, Monotone (U r)) ∧ (∀ r A, U r A ⊆ A) ∧ Fair σ ∧
      (Set.univ \ core U Set.univ).ncard = 1 ∧ states U σ Set.univ T ≠ core U Set.univ)

private theorem zero_calls_rejected : ¬ callsArena.{u}.Law zeroCalls := by
  intro h
  let X := PUnit.{u+1}
  let U : Fin 1 → Set X → Set X := fun _ _ => ∅
  let σ : ℕ → Fin 1 := fun _ => 0
  have hbound : Bounded 1 σ := fun n r =>
    ⟨n, le_rfl, Nat.lt_succ_self n, Subsingleton.elim _ r⟩
  have hstart := (h (m := 1) (B := 1) (by omega)).2.1
    (U := U) (σ := σ) (A₀ := Set.univ) (fun _ _ _ _ => Set.Subset.rfl)
    (fun _ _ => Set.empty_subset _) hbound 0 le_rfl
  change Set.univ = core U Set.univ at hstart
  have hempty : core U Set.univ ⊆ ∅ := by
    apply Set.sUnion_subset
    intro A hA
    exact (hA.2 0).ge
  have hx : PUnit.unit ∈ (Set.univ : Set X) := Set.mem_univ _
  exact hempty (hstart ▸ hx)

def callsFamily :
    Registration callsArena.{u} (type_of% (@exact_stabilization_time.{u})) where
  actual := actualCalls
  bridge := Iff.rfl
  variation := ⟨@exact_stabilization_time.{u}, zeroCalls, zero_calls_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    callsArena.{u}.Law actualCalls zeroCalls zero_calls_rejected
  dependence := by
    intro i
    refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
    change stabilizationCalls 1 1 0 ≠ stabilizationCalls 1 1 1
    decide

def callsRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@exact_stabilization_time.{u}) (Realization callsSignature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.FairPruningStabilization.exact_stabilization_time.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.FairPruningStabilization.callsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨callsArena.{u}⟩
  objectArena := .source ⟨callsArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source callsArena.{u} ⟨callsFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize callsSignature (fun _ p d => stabilizationCalls p.1 p.2 d)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.FairPruningStabilization
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.FixedPoints.FairPruningStabilization
