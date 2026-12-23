import D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! Bind the observation family appearing in each locality assertion. -/

namespace Reg.D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation

open _root_.D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation
open _root_.D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality (Local)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
universe u v

abbrev signature : Signature where
  Params := Type u
  State X := X → Set X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ X := X → Set X
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => ∅) (fun e => nomatch e)

private theorem sensitivity (law : Realization signature.{u} → Prop) (hbad : ¬ law rejected) :
    Sensitivity ⟨signature,law⟩ actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, hbad⟩
    · intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let X := ULift.{u} Unit
  let p : X := ⟨()⟩
  refine ⟨X, fun _ => ∅, fun _ => Set.univ, ?_⟩
  intro h
  have he : (∅ : Set X) = Set.univ := congrFun h p
  have hp : p ∈ (∅ : Set X) := he ▸ Set.mem_univ p
  exact hp

private theorem support_univ :
    Support (fun _ : ULift.{u} Unit => (⟨()⟩ : ULift.{v} Unit))
      (fun _ _ => True) (fun _ => Set.univ) := by
  intro i
  exact Or.inr ⟨trivial,fun p _ => ⟨Set.mem_univ p,fun q _ _ => Set.mem_univ q⟩⟩

private theorem no_support_empty :
    ¬ Support (fun _ : ULift.{u} Unit => (⟨()⟩ : ULift.{v} Unit))
      (fun _ _ => True) (fun _ => ∅) := by
  intro h
  let p : ULift.{u} Unit := ⟨()⟩
  let i : ULift.{v} Unit := ⟨()⟩
  rcases h i with ⟨j,_,hj⟩ | ⟨_,hh⟩
  · cases j with
    | up j => cases j; exact hj p rfl
  · exact (hh p rfl).1

abbrev supportArena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} {I : Type v} (b : X → I) (J : I → I → Prop) (N : X → Set X),
    ((∃ T, Local (R.readout () X N) T ∧ Commutes b J T ∧ Extensive T) ↔ Support b J N) ∧
      ((∃! T, Local N T ∧ Commutes b J T ∧ Extensive T ∧
        (∀ x y, (∀ q, x q = true → y q = true) → ∀ p, T x p = true → T y p = true)) ↔
        Support b J N)

private theorem support_rejected : ¬ supportArena.{u,v}.Law rejected := by
  intro h
  obtain ⟨T,hl,hc,he⟩ := (h _ _ _).1.mpr support_univ.{u,v}
  exact no_support_empty.{u,v} ((realizes_iff _ _ _).1.mp ⟨T,hl,hc,he⟩)

def supportFamily : Registration supportArena.{u,v} (type_of% @realizes_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@realizes_iff.{u,v}, rejected, support_rejected⟩
  sensitivity := sensitivity supportArena.Law support_rejected
  dependence := dependence

def supportRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@realizes_iff.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation.realizes_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation.supportFamily
  realizationSource := none
  generated := false
  arena := .source ⟨supportArena⟩
  objectArena := .source ⟨supportArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source supportArena ⟨supportFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev canonicalArena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} {I : Type v} (b : X → I) (J : I → I → Prop) (N : X → Set X),
    (Local (R.readout () X N) (rule b J) ↔ ObservationSupport b J N) ∧
      (Commutes b J (rule b J) ↔ AdmissibleParticipation b J) ∧
      Extensive (rule b J) ∧
      (∀ x y, (∀ q, x q = true → y q = true) → ∀ p, rule b J x p = true → rule b J y p = true) ∧
      (∀ T, (∀ x p, rule b J x p = true → T x p = true) ↔
        Extensive T ∧ ∀ x i, coarse b J x i → full b (T x) i) ∧
      (∀ T, Commutes b J T → Extensive T →
        (∀ x y, (∀ q, x q = true → y q = true) → ∀ p, T x p = true → T y p = true) →
        T = rule b J)

private theorem canonical_rejected : ¬ canonicalArena.{u,v}.Law rejected := by
  intro h
  have hh := h (X := ULift.{u} Unit) (I := ULift.{v} Unit) (fun _ => ⟨()⟩)
    (fun _ _ => True) (fun _ => Set.univ)
  have hl := hh.1.mpr (fun p _ => ⟨Set.mem_univ p,fun q _ _ => Set.mem_univ q⟩)
  have hc := hh.2.1.mpr (fun _ => Or.inr trivial)
  exact no_support_empty.{u,v} ((realizes_iff _ _ _).1.mp ⟨rule _ _,hl,hc,hh.2.2.1⟩)

def canonicalFamily :
    Registration canonicalArena.{u,v} (type_of% @canonical_rule.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_rule.{u,v}, rejected, canonical_rejected⟩
  sensitivity := sensitivity canonicalArena.Law canonical_rejected
  dependence := dependence

def canonicalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_rule.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation.canonical_rule.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation.canonicalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨canonicalArena⟩
  objectArena := .source ⟨canonicalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source canonicalArena ⟨canonicalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation
