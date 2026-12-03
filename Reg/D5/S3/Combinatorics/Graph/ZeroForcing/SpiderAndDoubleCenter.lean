import D5.S3.Combinatorics.Graph.ZeroForcing.SpiderAndDoubleCenter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound tree and leaf-count observations for the comparison trees. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SpiderAndDoubleCenter

open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation (coefficient leafCount)
open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.SpiderConnectedForcing (spider)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

noncomputable section

private theorem unit_sensitivity {A : Arena} (actual rejected : Realization A.signature)
    (h : ¬ A.Law rejected) [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor] :
    Sensitivity A actual := by
  constructor
  · intro i
    refine ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, h⟩
    funext e
    exact isEmptyElim e
  · intro e
    exact isEmptyElim e

abbrev spiderLeavesSignature : Signature where
  Params := Σ p : ℕ, Fin p → ℕ
  State ph := SimpleGraph
    (_root_.D5.S3.Combinatorics.Graph.ZeroForcing.SpiderConnectedForcing.V ph.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def spiderLeavesActual : Realization spiderLeavesSignature :=
  realize spiderLeavesSignature (fun _ _ G => leafCount G) (fun e => nomatch e)

private def spiderLeavesRejected : Realization spiderLeavesSignature :=
  realize spiderLeavesSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev spiderLeavesArena : Arena where
  signature := spiderLeavesSignature
  Law O := ∀ {p : ℕ} (h : Fin p → ℕ), 2 ≤ p → (∀ j, 0 < h j) →
    O.readout () ⟨p, h⟩ (spider h) = p

private theorem spiderLeaves_rejected : ¬ spiderLeavesArena.Law spiderLeavesRejected :=
  fun h => Nat.noConfusion (h (fun _ : Fin 2 => 1) (by decide) (fun _ => by decide))

def spiderLeavesFamily : Registration spiderLeavesArena (type_of% @spider_leafCount) where
  actual := spiderLeavesActual
  bridge := Iff.rfl
  variation := ⟨spider_leafCount, spiderLeavesRejected, spiderLeaves_rejected⟩
  sensitivity := unit_sensitivity (A := spiderLeavesArena) spiderLeavesActual spiderLeavesRejected
    spiderLeaves_rejected
  dependence := by
    intro i
    let h : Fin 2 → ℕ := fun _ => 1
    refine ⟨⟨2, h⟩, spider h, ⊥, ?_⟩
    change leafCount (spider h) ≠ leafCount (⊥ : SimpleGraph _)
    rw [spider_leafCount h (by decide) (fun _ => by decide)]
    have hbot : leafCount (⊥ : SimpleGraph
        (_root_.D5.S3.Combinatorics.Graph.ZeroForcing.SpiderConnectedForcing.V h)) = 0 := by
      haveI : IsEmpty {v : _root_.D5.S3.Combinatorics.Graph.ZeroForcing.SpiderConnectedForcing.V h //
          Nat.card {w // (⊥ : SimpleGraph _).Adj v w} = 1} :=
        ⟨fun v => by simpa [bot_adj] using v.property⟩
      exact Nat.card_of_isEmpty
    rw [hbot]
    decide

def spiderLeavesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spider_leafCount) (Realization spiderLeavesSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction.spider_leafCount.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SpiderAndDoubleCenter.spiderLeavesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spiderLeavesArena⟩
  objectArena := .source ⟨spiderLeavesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spiderLeavesArena ⟨spiderLeavesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spiderLeavesSignature
    (fun _ _ G => leafCount G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.SpiderAndDoubleCenter
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev doubleTreeSignature : Signature where
  Params := Type
  State W := SimpleGraph W
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def doubleTreeActual : Realization doubleTreeSignature :=
  realize doubleTreeSignature (fun _ _ G => @decide G.IsTree (Classical.propDecidable _))
    (fun e => nomatch e)

private def doubleTreeRejected : Realization doubleTreeSignature :=
  realize doubleTreeSignature (fun _ _ _ => false) (fun e => nomatch e)

abbrev doubleTreeArena : Arena where
  signature := doubleTreeSignature
  Law O := ∀ {p n : ℕ}, 4 ≤ p → p + 2 ≤ n →
    ∃ (W : Type) (_ : Fintype W) (U : SimpleGraph W),
      O.readout () W U = true ∧ Fintype.card W = n ∧ leafCount U = p ∧
        coefficient U p = 2 * (p - 2)

private theorem doubleTree_rejected : ¬ doubleTreeArena.Law doubleTreeRejected := by
  intro h
  obtain ⟨W, f, U, htree, _⟩ := h (p := 4) (n := 6) (by decide) (by decide)
  exact Bool.noConfusion htree

def doubleTreeFamily : Registration doubleTreeArena (type_of% @exists_double_center) where
  actual := doubleTreeActual
  bridge := by simp [doubleTreeActual, realize]
  variation := ⟨fun hp hn => by
    obtain ⟨W, f, U, ht, rest⟩ := exists_double_center hp hn
    exact ⟨W, f, U, @decide_eq_true _ (Classical.propDecidable _) ht, rest⟩,
    doubleTreeRejected, doubleTree_rejected⟩
  sensitivity := unit_sensitivity (A := doubleTreeArena) doubleTreeActual doubleTreeRejected
    doubleTree_rejected
  dependence := by
    intro i
    obtain ⟨W, f, U, ht, hW, _, _⟩ :=
      exists_double_center (p := 4) (n := 6) (by decide) (by decide)
    haveI : Nontrivial W := @Fintype.one_lt_card_iff_nontrivial W f |>.mp (by omega)
    refine ⟨W, U, ⊥, ?_⟩
    change @decide U.IsTree (Classical.propDecidable _) ≠
      @decide (⊥ : SimpleGraph W).IsTree (Classical.propDecidable _)
    have hn : ¬ (⊥ : SimpleGraph W).IsTree := fun h => not_connected_bot h.connected
    simp [ht, hn]

def doubleTreeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_double_center) (Realization doubleTreeSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction.exists_double_center.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SpiderAndDoubleCenter.doubleTreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨doubleTreeArena⟩
  objectArena := .source ⟨doubleTreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source doubleTreeArena ⟨doubleTreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize doubleTreeSignature
    (fun _ _ G => @decide G.IsTree (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.SpiderAndDoubleCenter
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SpiderAndDoubleCenter
