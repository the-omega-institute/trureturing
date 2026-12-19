import D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Colorability as an observation of the graph in the counterexample and the source claim. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron

open SimpleGraph LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kempe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev boolSignature (P : Type 1) (X : P → Type) : Signature where
  Params := P
  State := X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private theorem sensitivity {P : Type 1} {X : P → Type}
    {arena : Arena} (h : arena.signature = boolSignature P X)
    (actual rejected : Realization arena.signature) (hr : ¬ arena.Law rejected) :
    Sensitivity arena actual := by
  have hrole : Subsingleton arena.signature.Role := by rw [h]; infer_instance
  constructor
  · intro i
    refine ⟨rejected, fun j hji => (hji (Subsingleton.elim j i)).elim, ?_, hr⟩
    funext e
    have hempty : IsEmpty arena.signature.Anchor := by rw [h]; infer_instance
    exact isEmptyElim e
  · intro e
    have hempty : IsEmpty arena.signature.Anchor := by rw [h]; infer_instance
    exact isEmptyElim e

private theorem bot_colorable : (⊥ : SimpleGraph (Fin 4)).Colorable 3 :=
  ⟨Coloring.mk (fun _ => 0) (fun h => h.elim)⟩

private theorem top_not_colorable : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  rintro ⟨C⟩
  have hi : Function.Injective C := by
    intro u v he
    by_contra h
    exact C.valid ((top_adj _ _).mpr h) he
  have hh := Fintype.card_le_of_injective C hi
  simp at hh

namespace Witness

abbrev sig := boolSignature Type SimpleGraph

def actual : Realization sig :=
  realize sig (fun _ _ G => @decide (G.Colorable 3) (Classical.propDecidable _))
    (fun e => nomatch e)

def rejected : Realization sig :=
  realize sig (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena := ⟨sig, fun R =>
  ∀ c : ℕ, ∃ (k : ℕ) (_ : 3 ≤ k) (V : Type) (_ : Finite V) (G : SimpleGraph V),
    R.readout () V G = true ∧ ¬ (cycleGraph 4).IsContained G ∧
      ∃ C D : G.Coloring (Fin (k + c)), ¬ Equivalent C D⟩

private theorem bridge : (type_of% counterexample) ↔ arena.Law actual := by
  simp only [actual, realize, decide_eq_true_eq]

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, hd, _⟩ := h 0
  exact Bool.noConfusion hd

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨Fin 4, ⊥, ⊤, ?_⟩
  change @decide _ (Classical.propDecidable ((⊥ : SimpleGraph (Fin 4)).Colorable 3)) ≠
    @decide _ (Classical.propDecidable ((⊤ : SimpleGraph (Fin 4)).Colorable 3))
  intro e
  have he := @decide_eq_true _ (Classical.propDecidable _) bot_colorable
  rw [e] at he
  exact top_not_colorable (@of_decide_eq_true _ (Classical.propDecidable _) he)

def evidence : Registration arena (type_of% counterexample) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp counterexample, rejected, rejected_fails⟩
  sensitivity := sensitivity (arena := arena) rfl actual rejected rejected_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    counterexample (Realization sig) Unit Unit where
  unitName := .str ``counterexample "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ G => @decide (G.Colorable 3) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Witness

namespace SourceClaim

abbrev sig := boolSignature (Σ _ : ℕ, Type) (fun p => SimpleGraph p.2)

def actual : Realization sig :=
  realize sig (fun _ p G => @decide (G.Colorable p.1) (Classical.propDecidable _))
    (fun e => nomatch e)

def rejected : Realization sig :=
  realize sig (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena := ⟨sig, fun R =>
  ¬ ∃ c : ℕ, ∀ (k : ℕ) (V : Type) [Finite V] (G : SimpleGraph V),
    R.readout () ⟨k, V⟩ G = true → ¬ (cycleGraph 4).IsIndContained G →
      ∀ C D : G.Coloring (Fin (k + c)), Equivalent C D⟩

private theorem bridge : (type_of% result) ↔ arena.Law actual := by
  simp only [Claim, actual, realize, decide_eq_true_eq]

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact h ⟨0, fun _ _ _ _ hcolor => Bool.noConfusion hcolor⟩

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨⟨3, Fin 4⟩, ⊥, ⊤, ?_⟩
  change @decide _ (Classical.propDecidable ((⊥ : SimpleGraph (Fin 4)).Colorable 3)) ≠
    @decide _ (Classical.propDecidable ((⊤ : SimpleGraph (Fin 4)).Colorable 3))
  intro e
  have he := @decide_eq_true _ (Classical.propDecidable _) bot_colorable
  rw [e] at he
  exact top_not_colorable (@of_decide_eq_true _ (Classical.propDecidable _) he)

def evidence : Registration arena (type_of% result) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp result, rejected, rejected_fails⟩
  sensitivity := sensitivity (arena := arena) rfl actual rejected rejected_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    result (Realization sig) Unit Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p G => @decide (G.Colorable p.1) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
      name := ``Claim
      path := #["arg"] }
    coordinates := #[1, 2]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SourceClaim

end
end Reg.D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
