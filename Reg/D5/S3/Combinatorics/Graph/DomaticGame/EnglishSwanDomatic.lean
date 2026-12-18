import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
import Lean

open Lean LeanInformationAudit
open D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

-- Reference the existing private game definitions in this scratch-only computation.
private def gameName (suffix : String) : Name :=
  let owner := `D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
  Name.str (Name.num (`_private ++ owner) 0 ++ owner) suffix

open Lean Elab Tactic in
elab "computeTwo" : tactic => do
  let uncolored := mkIdent (gameName "uncolored_empty")
  let winsIn := mkIdent (gameName "WinsIn")
  let empty := mkIdent (gameName "empty")
  let covered := mkIdent (gameName "Covered")
  let place := mkIdent (gameName "place")
  evalTactic (← `(tactic|
    unfold WinsFromStart Wins;
    rw [$uncolored:ident, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin];
    simp only [$winsIn:ident, ULift.forall, ULift.exists, Fin.forall_fin_two, Fin.exists_fin_two, $empty:ident, $covered:ident,
      $place:ident, Function.update, SimpleGraph.top_adj, SimpleGraph.bot_adj];
    simp))

private abbrev k2 : SimpleGraph (ULift.{u} (Fin 2)) := ⊤
private theorem bob_two : WinsFromStart k2 .bob (Fin 2) := by computeTwo
private theorem alice_not_two : ¬ WinsFromStart k2 .alice (Fin 2) := by computeTwo

abbrev Params :=
  Σ V : Type u, Σ _ : DecidableEq V, Σ _ : Fintype V, SimpleGraph V

abbrev signature : Signature.{u+1,0,0,1,0} where
  Params := Params.{u}
  State _ := Player
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Type → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

-- The selected occurrence is the win predicate before its palette is supplied.
def observe (_ : Bool) (p : Params.{u}) (t : Player) : Type → Prop :=
  @WinsFromStart p.1 p.2.1 p.2.2.1 p.2.2.2 t

noncomputable def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

abbrev arena : Arena.{u+1,0,0,1,0} where
  signature := signature
  Law R := ∀ {V : Type u} [de : DecidableEq V] [fv : Fintype V]
    (G : SimpleGraph V) [Nonempty V] {k : ℕ}, 0 < k → ∀ (t : Player),
    R.readout false ⟨V, de, fv, G⟩ t (Fin (k + 1)) →
    R.readout true ⟨V, de, fv, G⟩ t.other (Fin k)

private theorem bridge : (type_of% (@transfer.{u})) ↔ arena.{u}.Law actual.{u} :=
  Iff.rfl

noncomputable def rejected (role : Bool) : Realization signature.{u} :=
  realize signature
    (fun i p t => if i = role then fun _ => i = false else observe i p t)
    (fun e => nomatch e)

private theorem rejected_law (i : Bool) : ¬ arena.{u}.Law (rejected.{u} i) := by
  intro h
  cases i
  · have hy := h (V := ULift.{u} (Fin 2)) k2 (k := 2) (by decide) .bob
    exact alice_not_two (by simpa [rejected, arena, realize, observe, Player.other] using hy)
  · have hy := h (V := ULift.{u} (Fin 2)) k2 (k := 1) (by decide) .bob
    simp [rejected, realize, observe, bob_two] at hy

noncomputable def familyRegistration : Registration arena.{u} (type_of% (@transfer.{u})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp transfer, rejected false, rejected_law false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_law i⟩
      intro j h
      funext p t
      simp [actual, rejected, realize, h]
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} (Fin 2), inferInstance, inferInstance, k2⟩, .alice, .bob, ?_⟩
    intro equal
    have atTwo := congrFun equal (Fin 2)
    exact alice_not_two (Eq.mpr atTwo bob_two)

noncomputable def registration :
    Contract.Registration.{u+1,0,1,0,0,0,u+1,0,0,1,0,0}
      (@transfer.{u}) (Realization signature.{u}) Bool Empty where
  unitName := Lean.Name.str ``transfer "__information_unit"
  realizationName := ``familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
    definition := none
    coordinates := #[0, 3]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace StarterBound

open Lean Elab Term in
elab "domaticLemma " name:str : term =>
  elabTerm (mkIdent (gameName name.getString)) none

private theorem k2_maxima :
    domaticGameNumber k2.{u} .alice = 1 ∧ domaticGameNumber k2.{u} .bob = 2 := by
  have ha := (domaticLemma "domaticGameNumber_wins") k2.{u} Player.alice
  have hb := (domaticLemma "domaticGameNumber_wins") k2.{u} Player.bob
  have ba := (domaticLemma "palette_le_card") k2.{u} ha.1 ha.2
  have bb := (domaticLemma "palette_le_card") k2.{u} hb.1 hb.2
  rw [Fintype.card_ulift, Fintype.card_fin] at ba bb
  have h2 := (domaticLemma "le_domaticGameNumber") k2.{u} (by decide : 0 < 2) bob_two.{u}
  have hne : domaticGameNumber k2.{u} .alice ≠ 2 := by
    intro h
    have hw := ha.2
    rw [h] at hw
    exact alice_not_two.{u} hw
  omega

private abbrev edgeless : SimpleGraph (ULift.{u} (Fin 2)) := ⊥

private theorem edgeless_bob_not_two : ¬ WinsFromStart edgeless .bob (Fin 2) := by
  computeTwo

abbrev Params :=
  Σ V : Type u, Σ _ : DecidableEq V, Fintype V

abbrev signature : Signature.{u+1,u,0,0,0} where
  Params := Params.{u}
  State p := SimpleGraph p.1
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Nonempty p.1 → Player → ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

-- The selected graph-indexed function is applied to the source proof and starter in Law.
noncomputable def observe (_ : Bool) (p : Params.{u}) (G : SimpleGraph p.1) :
    Nonempty p.1 → Player → ℕ :=
  @domaticGameNumber p.1 p.2.1 p.2.2 G

noncomputable def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

abbrev arena : Arena.{u+1,u,0,0,0} where
  signature := signature
  Law R := ∀ {V : Type u} [de : DecidableEq V] [fv : Fintype V]
    (G : SimpleGraph V) [ne : Nonempty V],
    Nat.dist (R.readout false ⟨V, de, fv⟩ G ne .alice)
      (R.readout true ⟨V, de, fv⟩ G ne .bob) ≤ 1

private theorem bridge : (type_of% (@conjecture_3_8.{u})) ↔ arena.{u}.Law actual.{u} :=
  Iff.rfl

noncomputable def rejected (role : Bool) : Realization signature.{u} :=
  realize signature
    (fun i p G ne t => if i = role then observe i p G ne t.other + 2 else observe i p G ne t)
    (fun e => nomatch e)

private theorem rejected_law (i : Bool) : ¬ arena.{u}.Law (rejected.{u} i) := by
  intro h
  have hh := h (V := ULift.{u} (Fin 2)) k2.{u}
  have hA := k2_maxima.{u}.1
  have hB := k2_maxima.{u}.2
  cases i <;> simp [rejected, realize, observe, Player.other, hA, hB, Nat.dist] at hh

noncomputable def familyRegistration :
    Registration arena.{u} (type_of% (@conjecture_3_8.{u})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp conjecture_3_8, rejected false, rejected_law false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_law i⟩
      intro j h
      funext p t
      simp [actual, rejected, realize, h]
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} (Fin 2), inferInstance, inferInstance⟩, k2, edgeless, ?_⟩
    intro equal
    have atBob := congrFun (congrFun equal (inferInstance : Nonempty (ULift.{u} (Fin 2)))) Player.bob
    change domaticGameNumber k2 .bob = domaticGameNumber edgeless .bob at atBob
    rw [k2_maxima.2] at atBob
    have win := ((domaticLemma "domaticGameNumber_wins") edgeless.{u} Player.bob).2
    rw [← atBob] at win
    exact edgeless_bob_not_two win

noncomputable def registration :
    Contract.Registration.{u+1,0,1,0,0,0,u+1,u,0,0,0,0}
      (@conjecture_3_8.{u}) (Realization signature.{u}) Bool Empty where
  unitName := Lean.Name.str ``conjecture_3_8 "__information_unit"
  realizationName := ``familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "fn", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StarterBound

end Reg.D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
