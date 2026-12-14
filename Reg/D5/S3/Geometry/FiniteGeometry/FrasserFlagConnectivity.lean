import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity
import Reg.Support.DependentFamily

/-! The girth observation reads an arbitrary graph on the expanded vertex carrier. -/

namespace Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms
open _root_.D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v

noncomputable section

set_option linter.checkUnivs false in
abbrev girthSignature : Signature where
  Params := Σ P : Type u, Σ B : Type v, Σ _ : P → B → Prop, ℕ
  State p := SimpleGraph (Vertex p.2.2.1 p.2.2.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def girthActual : Realization girthSignature.{u,v} :=
  realize _ (fun _ _ G => G.girth) (fun e => nomatch e)

def girthZero : Realization girthSignature.{u,v} :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev triple : girthSignature.{u,v}.Params :=
  ⟨ULift.{u} (Fin 3), ULift.{v} Unit, fun _ _ => True, 0⟩

private theorem triple_girth :
    (graph triple.{u,v}.2.2.1 triple.{u,v}.2.2.2).girth = 3 :=
  girth_eq_three_of_block ⟨()⟩ ⟨0⟩ ⟨1⟩ ⟨2⟩ trivial trivial trivial
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)

private theorem girth_dependence : ObservationalDependence girthSignature.{u,v} girthActual := by
  intro role
  refine ⟨triple, graph triple.{u,v}.2.2.1 triple.{u,v}.2.2.2, ⊥, ?_⟩
  change (graph triple.{u,v}.2.2.1 triple.{u,v}.2.2.2).girth ≠ (⊥ : SimpleGraph _).girth
  rw [triple_girth.{u,v}, SimpleGraph.girth_bot]
  decide

set_option linter.checkUnivs false in
abbrev girthArena : Arena where
  signature := girthSignature.{u,v}
  Law R := ∀ {P : Type u} {B : Type v} {I : P → B → Prop} {K : ℕ}
    (b : B) (p q r : P), I p b → I q b → I r b → p ≠ q → p ≠ r → q ≠ r →
      R.readout () ⟨P, B, I, K⟩ (graph I K) = 3

private theorem girth_rejected : ¬ girthArena.{u,v}.Law girthZero := by
  intro h
  have hr := h (I := triple.{u,v}.2.2.1) (K := 0) ⟨()⟩ ⟨0⟩ ⟨1⟩ ⟨2⟩ trivial trivial trivial
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  exact Nat.zero_ne_add_one 2 hr

def girthEvidence :
    Registration girthArena.{u,v} (type_of% @girth_eq_three_of_block.{u,v}) where
  actual := girthActual
  bridge := Iff.rfl
  variation := ⟨@girth_eq_three_of_block, girthZero, girth_rejected⟩
  sensitivity :=
    ⟨fun i => ⟨girthZero, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, girth_rejected⟩,
      fun e => nomatch e⟩
  dependence := girth_dependence

def girthRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@girth_eq_three_of_block.{u,v}) (Realization girthSignature.{u,v}) Unit Unit := {
  unitName :=
    `D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity.girth_eq_three_of_block.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity.girthEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨girthArena⟩
  objectArena := .source ⟨girthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source girthArena ⟨girthEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize girthSignature (fun _ _ G => G.girth) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private def fano (p : ULift.{u} (Fin 7)) (b : ULift.{v} (Fin 7)) : Prop :=
  p.down = b.down ∨ p.down = b.down + 1 ∨ p.down = b.down + 3

private instance (p : ULift.{u} (Fin 7)) (b : ULift.{v} (Fin 7)) : Decidable (fano p b) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem fano_join : UniqueJoiningBlock fano.{u,v} := by
  have h : ∀ (p q : ULift.{u} (Fin 7)), p ≠ q →
      ∃ b : ULift.{v} (Fin 7), (fano p b ∧ fano q b) ∧ ∀ c, (fano p c ∧ fano q c) → c = b := by
    decide
  exact h

private theorem fano_block (b : ULift.{v} (Fin 7)) :
    Nat.card {p : ULift.{u} (Fin 7) // fano p b} = 3 := by
  have h : ∀ b : ULift.{v} (Fin 7), Fintype.card {p : ULift.{u} (Fin 7) // fano p b} = 3 := by
    decide
  exact Nat.card_eq_fintype_card.trans (h b)

set_option linter.checkUnivs false in
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility in
abbrev designArena : Arena where
  signature := girthSignature.{u,v}
  Law R := ∀ {P : Type u} {B : Type v} {I : P → B → Prop} {K k : ℕ}
    [Fintype P] [Finite B] [Nonempty P] [DecidableEq (Vertex I K)],
    Nat.card P = Nat.card B → 3 ≤ k → UniqueJoiningBlock I →
    (∀ b : B, Nat.card {p // I p b} = k) → 0 < K →
    vertexConnectivity (graph I K) = k ∧
      IsGreatest {n : ℕ | (graph I K).IsEdgeConnected n} (min (k + K - 1) (k * (k - 1))) ∧
      R.readout () ⟨P, B, I, K⟩ (graph I K) = 3

private theorem design_rejected : ¬ designArena.{u,v}.Law girthZero := by
  classical
  intro h
  have hsym : Nat.card (ULift.{u} (Fin 7)) = Nat.card (ULift.{v} (Fin 7)) := by simp
  have hr := h (I := fano.{u,v}) (K := 1) hsym (by decide) fano_join fano_block (by decide)
  exact Nat.zero_ne_add_one 2 hr.2.2

def designEvidence :
    Registration designArena.{u,v} (type_of% @symmetricDesign_connectivity.{u,v}) where
  actual := girthActual
  bridge := Iff.rfl
  variation := ⟨@symmetricDesign_connectivity, girthZero, design_rejected⟩
  sensitivity :=
    ⟨fun i => ⟨girthZero, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, design_rejected⟩,
      fun e => nomatch e⟩
  dependence := girth_dependence

def designRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@symmetricDesign_connectivity.{u,v}) (Realization girthSignature.{u,v}) Unit Unit := {
  unitName :=
    `D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity.symmetricDesign_connectivity.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity.designEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨designArena⟩
  objectArena := .source ⟨designArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source designArena ⟨designEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize girthSignature (fun _ _ G => G.girth) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private theorem fano_pencil (p : ULift.{u} (Fin 7)) :
    Nat.card {b : ULift.{v} (Fin 7) // fano p b} = 3 := by
  have h : ∀ p : ULift.{u} (Fin 7), Fintype.card {b : ULift.{v} (Fin 7) // fano p b} = 3 := by
    decide
  exact Nat.card_eq_fintype_card.trans (h p)

private theorem fano_meet ⦃b c : ULift.{v} (Fin 7)⦄ (hbc : b ≠ c) :
    ∃ p : ULift.{u} (Fin 7), fano p b ∧ fano p c := by
  have h : ∀ b c : ULift.{v} (Fin 7), b ≠ c →
      ∃ p : ULift.{u} (Fin 7), fano p b ∧ fano p c := by
    decide
  exact h b c hbc

set_option linter.checkUnivs false in
abbrev vertexSignature : Signature where
  Params := Σ P : Type u, Σ B : Type v, Σ I : P → B → Prop, Σ K : ℕ, Σ _ : ℕ,
    Σ _ : Fintype P, DecidableEq (Vertex I K)
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def vertexActual : Realization vertexSignature.{u,v} :=
  realize _ (fun _ p n => decide (n = p.2.2.2.2.1)) (fun e => nomatch e)

def vertexRejected : Realization vertexSignature.{u,v} :=
  realize _ (fun _ _ _ => false) (fun e => nomatch e)

set_option linter.checkUnivs false in
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility in
abbrev vertexArena : Arena where
  signature := vertexSignature.{u,v}
  Law R := ∀ {P : Type u} {B : Type v} {I : P → B → Prop} {K k : ℕ}
    [fp : Fintype P] [Finite B] [Nontrivial P] [de : DecidableEq (Vertex I K)],
    UniqueJoiningBlock I → (∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c) →
    (∀ p, Nat.card {b // I p b} = k) → (∀ b, k ≤ Nat.card {p // I p b}) →
    0 < K → R.readout () ⟨P, B, I, K, k, fp, de⟩ (vertexConnectivity (graph I K)) = true

private theorem vertex_bridge :
    (type_of% @vertexConnectivity_eq.{u,v}) ↔ vertexArena.{u,v}.Law vertexActual := by
  constructor <;> intro h P B I K k fp fb np de hj hm hp hb hk
  · exact decide_eq_true (h hj hm hp hb hk)
  · exact of_decide_eq_true (h hj hm hp hb hk)

private theorem vertex_rejected : ¬ vertexArena.{u,v}.Law vertexRejected := by
  classical
  intro h
  exact Bool.false_ne_true (h (I := fano.{u,v}) (K := 1) fano_join fano_meet fano_pencil
    (fun b => (fano_block b).ge) (by decide))

def vertexEvidence :
    Registration vertexArena.{u,v} (type_of% @vertexConnectivity_eq.{u,v}) where
  actual := vertexActual
  bridge := vertex_bridge
  variation := ⟨vertex_bridge.mp @vertexConnectivity_eq, vertexRejected, vertex_rejected⟩
  sensitivity :=
    ⟨fun i => ⟨vertexRejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, vertex_rejected⟩,
      fun e => nomatch e⟩
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨ULift.{u} (Fin 1), ULift.{v} (Fin 1), fun _ _ => False, 0, 0,
      inferInstance, Classical.decEq _⟩, 0, 1, ?_⟩
    change decide (0 = 0) ≠ decide (1 = 0)
    decide

abbrev edgeSignature : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := Set ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
def edgeActual : Realization edgeSignature :=
  realize _ (fun _ p levels => decide (IsGreatest levels (min (p.2 + p.1 - 1) (p.2 * (p.2 - 1)))))
    (fun e => nomatch e)

def edgeRejected : Realization edgeSignature :=
  realize _ (fun _ _ _ => false) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev edgeArena : Arena where
  signature := edgeSignature
  Law R := ∀ {P : Type u} {B : Type v} {I : P → B → Prop} {K k : ℕ}
    [Finite P] [Finite B] [Nontrivial P],
    UniqueJoiningBlock I → (∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c) →
    (∀ p, Nat.card {b // I p b} = k) → (∀ b, Nat.card {p // I p b} = k) →
    2 ≤ k → 0 < K → R.readout () ⟨K, k⟩ {n : ℕ | (graph I K).IsEdgeConnected n} = true

private theorem edge_bridge :
    (type_of% @edgeConnectivity_eq.{u,v}) ↔ edgeArena.{u,v}.Law edgeActual := by
  classical
  constructor <;> intro h P B I K k fp fb np hj hm hp hb hk hK
  · exact decide_eq_true (h hj hm hp hb hk hK)
  · exact of_decide_eq_true (h hj hm hp hb hk hK)

private theorem edge_rejected : ¬ edgeArena.{u,v}.Law edgeRejected := by
  intro h
  exact Bool.false_ne_true
    (h (I := fano.{u,v}) (K := 1) fano_join fano_meet fano_pencil fano_block (by decide) (by decide))

private theorem edge_dependence : ObservationalDependence edgeSignature edgeActual := by
  classical
  intro _
  refine ⟨⟨1, 3⟩, {3}, ∅, ?_⟩
  change decide (IsGreatest ({3} : Set ℕ) 3) ≠ decide (IsGreatest (∅ : Set ℕ) 3)
  have hpos : IsGreatest ({3} : Set ℕ) 3 := isGreatest_singleton
  have hneg : ¬ IsGreatest (∅ : Set ℕ) 3 := fun h => h.1
  simp [hpos, hneg]

def edgeEvidence :
    Registration edgeArena.{u,v} (type_of% @edgeConnectivity_eq.{u,v}) where
  actual := edgeActual
  bridge := edge_bridge
  variation := ⟨edge_bridge.mp @edgeConnectivity_eq, edgeRejected, edge_rejected⟩
  sensitivity :=
    ⟨fun i => ⟨edgeRejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, edge_rejected⟩,
      fun e => nomatch e⟩
  dependence := edge_dependence
def vertexRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@vertexConnectivity_eq.{u,v}) (Realization vertexSignature.{u,v}) Unit Unit := {
  unitName :=
    `D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity.vertexConnectivity_eq.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity.vertexEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨vertexArena⟩
  objectArena := .source ⟨vertexArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source vertexArena ⟨vertexEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize vertexSignature (fun _ p n => decide (n = p.2.2.2.2.1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

open scoped Classical in
def edgeRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeConnectivity_eq.{u,v}) (Realization edgeSignature) Unit Unit := {
  unitName :=
    `D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity.edgeConnectivity_eq.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity.edgeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨edgeArena⟩
  objectArena := .source ⟨edgeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source edgeArena ⟨edgeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature
    (fun _ p levels => decide (IsGreatest levels (min (p.2 + p.1 - 1) (p.2 * (p.2 - 1)))))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity
    definition := none
    coordinates := #[3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


end
end Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity
