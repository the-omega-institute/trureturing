import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SetFamily.IrredundantExchange
import Reg.Support.DependentFamily

/-! The two laws observe internal-label membership and local replaceability. -/

namespace Reg.D5.S3.Combinatorics.SetFamily.IrredundantExchange

open _root_.D5.S3.Combinatorics.SetFamily.IrredundantExchange
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

universe v e p s

private abbrev signatureFor (P : Type p) (State : P → Type s) : Signature where
  Params := P
  State := State
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private theorem oneRoleSensitivity {P : Type p} {State : P → Type s}
    (law : Realization (signatureFor P State) → Prop)
    (actual rejected : Realization (signatureFor P State)) (h : ¬ law rejected) :
    Sensitivity ⟨signatureFor P State, law⟩ actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, h⟩
    · intro j hne
      exact (hne (Subsingleton.elim _ _)).elim
    · funext a
      exact nomatch a
  · intro a
    exact nomatch a

namespace Internal

abbrev signature :=
  signatureFor (Σ V : Type v, Σ E : Type e, Σ _ : Owners E V, Finset V) (fun p => p.2.1)

open Classical in
def actual : Realization signature.{v, e} :=
  realize signature (fun _ p label => decide (Inside p.2.2.1 p.2.2.2 label)) (fun a => nomatch a)

private def rejected : Realization signature.{v, e} :=
  realize signature (fun _ _ _ => false) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature.{v, e}
  Law R := ∀ {V : Type v} {E : Type e} [Fintype E] (o : Owners E V)
    {B : Finset V} {f : E}, f ∈ internal o B ↔ R.readout () ⟨V, E, o, B⟩ f = true

private abbrev Vertices := ULift.{v} Bool
private abbrev Labels := ULift.{e} Bool

private def owners : Owners Labels.{e} Vertices.{v} := fun f _ => ⟨f.down⟩

private theorem rejected_fails : ¬ arena.{v, e}.Law rejected := by
  intro h
  let B : Finset Vertices.{v} := {⟨false⟩}
  have hi : Inside owners.{v, e} B (⟨false⟩ : Labels.{e}) := by
    intro _
    exact Finset.mem_singleton_self _
  exact Bool.false_ne_true ((h owners (B := B)).mp ((mem_internal owners).mpr hi))

def evidence : Registration arena.{v, e} (type_of% @mem_internal.{v, e}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using @mem_internal,
    rejected, rejected_fails⟩
  sensitivity := oneRoleSensitivity arena.Law actual rejected rejected_fails
  dependence := by
    classical
    intro _
    let B : Finset Vertices.{v} := {⟨false⟩}
    refine ⟨⟨Vertices.{v}, Labels.{e}, owners, B⟩, ⟨false⟩, ⟨true⟩, ?_⟩
    change decide (Inside owners B (⟨false⟩ : Labels.{e})) ≠
      decide (Inside owners B (⟨true⟩ : Labels.{e}))
    intro h
    have hFalse : Inside owners B (⟨false⟩ : Labels.{e}) := fun _ => Finset.mem_singleton_self _
    have hTrue := (of_decide_eq_true (h ▸ decide_eq_true hFalse) :
      Inside owners B (⟨true⟩ : Labels.{e})) false
    have heq := Finset.mem_singleton.mp hTrue
    exact Bool.noConfusion (congrArg ULift.down heq)

open Classical in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_internal.{v, e}) (Realization signature.{v, e}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.SetFamily.IrredundantExchange.Internal.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.IrredundantExchange.Internal.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p label => decide (Inside p.2.2.1 p.2.2.2 label)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.IrredundantExchange
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Internal

namespace Replacement

abbrev signature :=
  signatureFor (Σ V : Type v, Σ E : Type e, Omits E V) (fun p => (p.2.1 → Bool → Prop) → Prop)

open Classical in
def actual : Realization signature.{v, e} :=
  realize signature (fun _ p R => decide (CanReplace p.2.2 R)) (fun a => nomatch a)

private def unchecked : Realization signature.{v, e} :=
  realize signature (fun _ _ _ => true) (fun a => nomatch a)

open Classical in
abbrev arena : Arena where
  signature := signature.{v, e}
  Law obs := ∀ {V : Type v} {E : Type e} [Fintype E] [Fintype V]
      (D : Omits E V) (Realized : (E → Bool → Prop) → Prop),
    Fintype.card E < Fintype.card V →
    (∀ e s, ∃ i, D e s i) →
    (∀ i, ∃ e s, D e s i ∧ ∀ j, D e s j → j = i) →
    obs.readout () ⟨V, E, D⟩ Realized = true →
    ∃ (o : Owners E V) (B : Finset V) (U : E → E → Bool → Prop),
      ((Finset.univ : Finset V) \ B).card + (internal o B).card + 1 = Fintype.card V ∧
      (∀ f, Realized (U f)) ∧
      ExchangeCovers o D U B ∧
      (∀ i ∉ B, ∃ e s, D e s i ∧ (∀ j ∉ B, D e s j → j = i) ∧
        ∀ f, Inside o B f → ¬ U f e s) ∧
      (∀ f, Inside o B f → ∃ e s, U f e s ∧ (∀ i ∉ B, ¬ D e s i) ∧
        ∀ g, Inside o B g → g ≠ f → ¬ U g e s)

private abbrev Vertices := ULift.{v} Bool
private abbrev Labels := ULift.{e} Unit

private def omits : Omits Labels.{e} Vertices.{v} := fun _ b i => i = ⟨b⟩

private theorem unchecked_fails : ¬ arena.{v, e}.Law unchecked := by
  intro h
  have hSize : Fintype.card Labels.{e} < Fintype.card Vertices.{v} := by simp
  have hCover (f : Labels.{e}) (b : Bool) : ∃ i, omits.{v, e} f b i := ⟨⟨b⟩, rfl⟩
  have hPrivate (i : Vertices.{v}) :
      ∃ f b, omits.{v, e} f b i ∧ ∀ j, omits.{v, e} f b j → j = i := by
    cases i with
    | up b => exact ⟨⟨()⟩, b, rfl, fun _ hj => hj⟩
  obtain ⟨_, _, _, _, hImpossible, _⟩ := h omits (fun _ => False) hSize hCover hPrivate rfl
  exact hImpossible ⟨()⟩

def evidence : Registration arena.{v, e} (type_of% @irredundant_exchange.{v, e}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation :=
    ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using @irredundant_exchange,
      unchecked, unchecked_fails⟩
  sensitivity := oneRoleSensitivity arena.Law actual unchecked unchecked_fails
  dependence := by
    classical
    intro _
    refine ⟨⟨Vertices.{v}, Labels.{e}, omits⟩, (fun _ => True), (fun _ => False), ?_⟩
    change decide (CanReplace omits (fun _ => True)) ≠ decide (CanReplace omits (fun _ => False))
    intro h
    have hTrue : CanReplace omits.{v, e} (fun _ => True) := by
      intro f i j hi hj
      refine ⟨fun _ _ => True, trivial, fun _ => trivial, ?_⟩
      intro label b _
      cases b
      · exact Or.inl hi
      · exact Or.inr hj
    have hFalse : CanReplace omits.{v, e} (fun _ => False) :=
      of_decide_eq_true (h ▸ decide_eq_true hTrue)
    obtain ⟨_, hf, _⟩ := hFalse ⟨()⟩ ⟨false⟩ ⟨true⟩ rfl rfl
    exact hf

open Classical in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@irredundant_exchange.{v, e}) (Realization signature.{v, e}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.SetFamily.IrredundantExchange.Replacement.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.IrredundantExchange.Replacement.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p R => decide (CanReplace p.2.2 R))
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.IrredundantExchange
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Replacement

end

end Reg.D5.S3.Combinatorics.SetFamily.IrredundantExchange
