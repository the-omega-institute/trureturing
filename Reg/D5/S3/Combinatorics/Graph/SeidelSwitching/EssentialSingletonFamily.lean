import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily

namespace Reg.D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily

open _root_.D5.S3.Combinatorics.Graph.SeidelSwitching.VertexIdentitySwitches
open _root_.D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

set_option autoImplicit false
noncomputable section

abbrev Parameters := Σ V : Type, Σ G : SimpleGraph V,
  Σ v : V, seidelSwitch G {v} ≃g G

abbrev signature : Signature where
  Params := Parameters
  State p := p.1
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature := realize signature
  (fun role p x => Bool.rec
    ((partnerGraph p.2.1).Adj p.2.2.1 x)
    (IsVertexISS p.2.1 (p.2.2.2 x) ∧ p.2.2.2 x ≠ p.2.2.2 p.2.2.1 ∧
      ¬ p.2.1.Adj (p.2.2.2 p.2.2.1) (p.2.2.2 x)) role)
  (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type} {G : SimpleGraph V} {v : V}
    (p : seidelSwitch G {v} ≃g G) (x : V),
    R.readout false ⟨V, G, v, p⟩ x ↔ R.readout true ⟨V, G, v, p⟩ x

def intervention (role : Bool) : Realization signature := realize signature
  (fun j p x => if j = role then ¬ actual.readout j p x else actual.readout j p x)
  (fun e => nomatch e)

theorem intervention_rejected (role : Bool) : ¬ arena.Law (intervention role) := by
  intro h
  let F : SimpleGraph Empty := ⊥
  have hh := h (apexSwitch F) apex
  have ha := partner_transport (apexSwitch F) apex
  cases role <;> simp only [intervention, realize, if_true, if_false,
    Bool.false_eq_true, Bool.true_eq_false] at hh
  all_goals change (_ ↔ _) at ha
  all_goals change (_ ↔ _) at hh
  all_goals dsimp [actual, realize] at hh
  all_goals tauto

theorem dependence : ObservationalDependence signature actual := by
  intro role
  let F : SimpleGraph (Fin 2) := ⊥
  let p := apexSwitch F
  let q : Parameters := ⟨Vertex (Fin 2), construction F, apex, p⟩
  have hp : (partnerGraph (construction F)).Adj apex (a 0) := by
    apply (construction_partners F apex (a 0)).mpr
    exact Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl, by simp [F]⟩))
  have hn : ¬ (partnerGraph (construction F)).Adj apex apex := fun h => h.ne rfl
  have h0 := partner_transport p apex
  have h1 := partner_transport p (a 0)
  refine ⟨q, apex, a 0, ?_⟩
  intro he
  have hh := Iff.of_eq he
  cases role <;> dsimp [actual, realize, q] at hh <;> tauto

def family : Registration arena (type_of% (@partner_transport)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨partner_transport, intervention false, intervention_rejected false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention i, ?_, rfl, intervention_rejected i⟩
      intro j hji
      funext p x
      simp [intervention, realize, hji]
    · intro i
      exact nomatch i
  dependence := dependence

def partner_transport_registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@partner_transport) (type_of% (realize signature
      (fun role p x => Bool.rec
        ((partnerGraph p.2.1).Adj p.2.2.1 x)
        (IsVertexISS p.2.1 (p.2.2.2 x) ∧ p.2.2.2 x ≠ p.2.2.2 p.2.2.1 ∧
          ¬ p.2.1.Adj (p.2.2.2 p.2.2.1) (p.2.2.2 x)) role)
      (fun e => nomatch e))) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily.partner_transport.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun role p x => Bool.rec
      ((partnerGraph p.2.1).Adj p.2.2.1 x)
      (IsVertexISS p.2.1 (p.2.2.2 x) ∧ p.2.2.2 x ≠ p.2.2.2 p.2.2.1 ∧
        ¬ p.2.1.Adj (p.2.2.2 p.2.2.1) (p.2.2.2 x)) role)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }] }

namespace IsomorphismTransport

abbrev Parameters := Σ V : Type, Σ T : Type, Σ G : SimpleGraph V,
  Σ H : SimpleGraph T, G ≃g H

abbrev signature : Signature where
  Params := Parameters
  State p := p.1
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature := realize signature
  (fun role p x => Bool.rec
    (IsVertexISS p.2.2.1 x)
    (IsVertexISS p.2.2.2.1 (p.2.2.2.2 x)) role)
  (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V T : Type} {G : SimpleGraph V} {H : SimpleGraph T}
    (f : G ≃g H) (x : V),
    R.readout false ⟨V, T, G, H, f⟩ x ↔ R.readout true ⟨V, T, G, H, f⟩ x

def intervention (role : Bool) : Realization signature := realize signature
  (fun j p x => if j = role then ¬ actual.readout j p x else actual.readout j p x)
  (fun e => nomatch e)

theorem intervention_rejected (role : Bool) : ¬ arena.Law (intervention role) := by
  intro h
  let G := construction (⊥ : SimpleGraph Empty)
  let f : G ≃g G := Iso.refl
  have hh := h f apex
  have ha := singleton_transport f apex
  cases role <;> simp only [intervention, realize, if_true, if_false,
    Bool.false_eq_true, Bool.true_eq_false] at hh
  all_goals change (_ ↔ _) at ha
  all_goals change (_ ↔ _) at hh
  all_goals dsimp [actual, realize] at hh
  all_goals tauto

theorem dependence : ObservationalDependence signature actual := by
  intro role
  let F : SimpleGraph (Fin 2) := ⊥
  let G := construction F
  let f : G ≃g G := Iso.refl
  let q : Parameters := ⟨Vertex (Fin 2), Vertex (Fin 2), G, G, f⟩
  have hp : IsVertexISS G apex := ⟨apexSwitch F⟩
  have hn : ¬ IsVertexISS G (a 0) := by
    rw [construction_singletons]
    simp [a, b, apex]
  refine ⟨q, apex, a 0, ?_⟩
  intro he
  have hh := Iff.of_eq he
  cases role <;> dsimp [actual, realize, q, f, Iso.refl] at hh <;> tauto

def family : Registration arena (type_of% (@singleton_transport)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨singleton_transport, intervention false, intervention_rejected false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention i, ?_, rfl, intervention_rejected i⟩
      intro j hji
      funext p x
      simp [intervention, realize, hji]
    · intro i
      exact nomatch i
  dependence := dependence

def singleton_transport_registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@singleton_transport) (type_of% (realize signature
      (fun role p x => Bool.rec
        (IsVertexISS p.2.2.1 x)
        (IsVertexISS p.2.2.2.1 (p.2.2.2.2 x)) role)
      (fun e => nomatch e))) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily.singleton_transport.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily.IsomorphismTransport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun role p x => Bool.rec
      (IsVertexISS p.2.2.1 x)
      (IsVertexISS p.2.2.2.1 (p.2.2.2.2 x)) role)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }] }

end IsomorphismTransport

end
end Reg.D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily
