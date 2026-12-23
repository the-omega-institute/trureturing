import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety
import Reg.Support.DependentFamily

namespace Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety
open _root_.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w


-- The semantic relation selected by the registration is actual belief inclusion.
abbrev InclusionLaw (readout : (S : Type u) → Belief S → Belief S → Prop) : Prop :=
  ∀ {S : Type u} {A : Type v} {Y : Type w}
    (step : S → A → S) (obs : S → Y) (K : Belief S) {B C : Belief S},
    readout S B C → greatest step obs K C → greatest step obs K B

private theorem actual_inclusion_law : InclusionLaw.{u,v,w} (fun _ B C => Included B C) :=
  @greatest_downward_closed.{u,v,w}

private theorem greatest_preserves_initial_safety {S : Type u} {A : Type v} {Y : Type w}
    (step : S → A → S) (obs : S → Y) (K B : Belief S)
    (h : greatest step obs K B) : Included B K := by
  obtain ⟨P, hp, hB⟩ := h
  exact (hp B hB).1

private theorem rejected_inclusion_law : ¬ InclusionLaw.{u,v,w} (fun _ _ _ => True) := by
  intro h
  let S := ULift.{u} Unit
  let A := ULift.{v} Unit
  let Y := ULift.{w} Unit
  let step : S → A → S := fun x _ => x
  let obs : S → Y := fun _ => ⟨()⟩
  let K : Belief S := fun _ => False
  have hc : greatest step obs K (fun _ => False) :=
    (greatest_empty_iff_nonempty_action step obs K).mpr ⟨⟨()⟩⟩
  have hb : greatest step obs K (fun _ => True) := h step obs K True.intro hc
  exact greatest_preserves_initial_safety step obs K _ hb ⟨()⟩ True.intro

private theorem inclusion_observational_dependence :
    ∃ (S : Type u) (B C : Belief S),
      (fun D => Included B D) ≠ (fun D => Included C D) := by
  refine ⟨ULift.{u} Unit, (fun _ => True), (fun _ => False), ?_⟩
  intro h
  have heq := congrFun h (fun _ => False)
  have hc : Included (fun _ : ULift.{u} Unit => False) (fun _ => False) :=
    fun _ h => h
  have hb : Included (fun _ : ULift.{u} Unit => True) (fun _ => False) := heq.symm ▸ hc
  exact hb ⟨()⟩ True.intro


abbrev HorizonInclusionLaw (readout : (S : Type u) → Belief S → Belief S → Prop) : Prop :=
  ∀ {S : Type u} {A : Type v} {Y : Type w}
    (step : S → A → S) (obs : S → Y) (K : Belief S) (n : Nat) {B C : Belief S},
    readout S B C → horizon step obs K n C → horizon step obs K n B

private theorem actual_horizon_inclusion_law :
    HorizonInclusionLaw.{u,v,w} (fun _ B C => Included B C) :=
  @horizon_downward_closed.{u,v,w}

private theorem rejected_horizon_inclusion_law :
    ¬ HorizonInclusionLaw.{u,v,w} (fun _ _ _ => True) := by
  intro h
  let S := ULift.{u} Unit
  let A := ULift.{v} Unit
  let Y := ULift.{w} Unit
  let step : S → A → S := fun x _ => x
  let obs : S → Y := fun _ => ⟨()⟩
  let K : Belief S := fun _ => False
  have hc : horizon step obs K 0 (fun _ => False) := fun _ h => h
  have hb : horizon step obs K 0 (fun _ => True) := h step obs K 0 True.intro hc
  exact hb ⟨()⟩ True.intro



namespace GreatestInclusion

abbrev signature : Signature where
  Params := Type u
  State S := Belief S
  Output _ S := Belief S → Prop
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ B C => Included B C) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {S : Type u} {A : Type v} {Y : Type w}
    (step : S → A → S) (obs : S → Y) (K : Belief S) {B C : Belief S},
    R.readout () S B C → greatest step obs K C → greatest step obs K B

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  obtain ⟨S, B, C, h⟩ := inclusion_observational_dependence.{u}
  exact ⟨S, B, C, h⟩

def family : Registration arena.{u,v,w} (type_of% (@greatest_downward_closed.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_inclusion_law.{u,v,w}, rejected, rejected_inclusion_law.{u,v,w}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_inclusion_law.{u,v,w}⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@greatest_downward_closed.{u,v,w}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety.GreatestInclusion.unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety.GreatestInclusion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B C => Included B C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms family
#print axioms registration

end GreatestInclusion

namespace HorizonInclusion

abbrev signature : Signature where
  Params := Type u
  State S := Belief S
  Output _ S := Belief S → Prop
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ B C => Included B C) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {S : Type u} {A : Type v} {Y : Type w}
    (step : S → A → S) (obs : S → Y) (K : Belief S) (n : Nat) {B C : Belief S},
    R.readout () S B C → horizon step obs K n C → horizon step obs K n B

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  obtain ⟨S, B, C, h⟩ := inclusion_observational_dependence.{u}
  exact ⟨S, B, C, h⟩

def family : Registration arena.{u,v,w} (type_of% (@horizon_downward_closed.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_horizon_inclusion_law.{u,v,w}, rejected, rejected_horizon_inclusion_law.{u,v,w}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_horizon_inclusion_law.{u,v,w}⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@horizon_downward_closed.{u,v,w}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety.HorizonInclusion.unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety.HorizonInclusion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B C => Included B C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms family
#print axioms registration

end HorizonInclusion

namespace EmptyAction

abbrev signature : Signature where
  Params := Σ S : Type u, Σ A : Type v, Σ Y : Type w, Σ _step : S → A → S,
    S → Y
  State p := Belief p.1
  Output _ p := Belief p.1 → Prop
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v,w} :=
  realize signature (fun _ p K B => greatest p.2.2.2.1 p.2.2.2.2 K B)
    (fun e => nomatch e)

def rejected : Realization signature.{u,v,w} :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law R := ∀ {S : Type u} {A : Type v} {Y : Type w}
    (step : S → A → S) (obs : S → Y) (K : Belief S),
    R.readout () ⟨S,A,Y,step,obs⟩ K (fun _ => False) ↔ Nonempty A

private theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  let S := ULift.{u} Unit
  let A := ULift.{v} Unit
  let Y := ULift.{w} Unit
  let step : S → A → S := fun x _ => x
  let obs : S → Y := fun _ => ⟨()⟩
  let K : Belief S := fun _ => False
  exact (h step obs K).mpr ⟨⟨()⟩⟩

private theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro i
  cases i
  let S := ULift.{u} Unit
  let A := ULift.{v} Unit
  let Y := ULift.{w} Unit
  let step : S → A → S := fun x _ => x
  let obs : S → Y := fun _ => ⟨()⟩
  refine ⟨⟨S,A,Y,step,obs⟩, (fun _ => False), (fun _ => True), ?_⟩
  change (fun B => greatest step obs (fun _ => False) B) ≠ (fun B => greatest step obs (fun _ => True) B)
  intro h
  have hfull : greatest step obs (fun _ => True) (fun _ => True) := by
    let P : Family S := fun _ => True
    refine ⟨P, ?_, trivial⟩
    intro B hB
    exact ⟨(fun _ _ => trivial), ⟨()⟩, (fun _ _ => trivial), (fun _ _ => trivial)⟩
  have heq := congrFun h (fun _ => True)
  have hbad : greatest step obs (fun _ => False) (fun _ => True) := heq.symm ▸ hfull
  exact greatest_preserves_initial_safety step obs (fun _ => False) (fun _ => True) hbad ⟨()⟩ trivial

def family : Registration arena.{u,v,w} (type_of% (@greatest_empty_iff_nonempty_action.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_empty_iff_nonempty_action.{u,v,w}, rejected, rejected_law.{u,v,w}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law.{u,v,w}⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@greatest_empty_iff_nonempty_action.{u,v,w}) (Realization signature.{u,v,w}) Unit Unit := {
  unitName := `Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety.EmptyAction.unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety.EmptyAction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p K B => greatest p.2.2.2.1 p.2.2.2.2 K B)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety
    definition := none
    coordinates := #[0,1,2,3,4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms family
#print axioms registration

end EmptyAction

abbrev FiniteLaw (readout : (S : Type u) → List S → Nat) : Prop :=
  ∀ {S : Type u} {A : Type v} {Y : Type w}
    (step : S → A → S) (obs : S → Y) (K : Belief S)
    (safeStates : List S), (∀ s, K s → s ∈ safeStates) →
    ∃ n ≤ readout S safeStates, ∀ B,
      greatest step obs K B ↔ horizon step obs K n B

private theorem actual_finite_law : FiniteLaw.{u,v,w} (fun _ xs => beliefBudget xs) :=
  @finite_safe_state_horizon_bound.{u,v,w}

private theorem rejected_finite_law : ¬ FiniteLaw.{u,v,w} (fun _ _ => 1) := by
  intro h
  let S := ULift.{u} Nat
  let A := ULift.{v} Unit
  let Y := ULift.{w} Unit
  let step : S → A → S := fun x _ => ⟨x.down + 1⟩
  let obs : S → Y := fun _ => ⟨()⟩
  let K : Belief S := fun x => x.down < 2
  let B : Belief S := fun x => x.down = 0
  have covers : ∀ s, K s → s ∈ [⟨0⟩, ⟨1⟩] := by
    intro s hs
    obtain ⟨n⟩ := s
    change n < 2 at hs
    have hh : n = 0 ∨ n = 1 := by omega
    rcases hh with h | h <;> subst n <;> simp
  have h0 : horizon step obs K 0 B := by
    intro s hs
    change s.down = 0 at hs
    change s.down < 2
    omega
  have hI : Included (image step (⟨()⟩ : A) B) K := by
    intro s hs
    obtain ⟨t, ht, he⟩ := hs
    change t.down = 0 at ht
    have he' : t.down + 1 = s.down := congrArg ULift.down he
    change s.down < 2
    omega
  have h1 : horizon step obs K 1 B := by
    refine ⟨h0, ⟨()⟩, hI, ?_⟩
    intro y hn s hs
    exact hI s hs.1
  have hg : ¬ greatest step obs K B := by
    intro hgreatest
    obtain ⟨P, hp, hB⟩ := hgreatest
    obtain ⟨_, a, _, hbranches⟩ := hp B hB
    let B1 := branch step obs a (⟨()⟩ : Y) B
    have hB1 : B1 ⟨1⟩ := ⟨⟨⟨0⟩, rfl, rfl⟩, rfl⟩
    have hP1 := hbranches ⟨()⟩ ⟨⟨1⟩, hB1⟩
    obtain ⟨_, a1, ha1, _⟩ := hp B1 hP1
    have hh : K ⟨2⟩ := ha1 ⟨2⟩ ⟨⟨1⟩, hB1, rfl⟩
    exact (by decide : ¬ 2 < 2) hh
  obtain ⟨n, hn, heq⟩ := h step obs K [⟨0⟩, ⟨1⟩] covers
  change n ≤ 1 at hn
  have hcase : n = 0 ∨ n = 1 := by omega
  rcases hcase with hn0 | hn1
  · subst n
    exact hg ((heq B).mpr h0)
  · subst n
    exact hg ((heq B).mpr h1)

private theorem finite_observational_dependence : ∃ (S : Type u) (xs ys : List S), beliefBudget xs ≠ beliefBudget ys := by
  exact ⟨ULift.{u} Unit, [], [⟨()⟩], by decide⟩



namespace FiniteHorizon

abbrev signature : Signature where
  Params := Type u
  State S := List S
  Output _ _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ xs => beliefBudget xs) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {S : Type u} {A : Type v} {Y : Type w}
    (step : S → A → S) (obs : S → Y) (K : Belief S)
    (safeStates : List S), (∀ s, K s → s ∈ safeStates) →
    ∃ n ≤ R.readout () S safeStates, ∀ B,
      greatest step obs K B ↔ horizon step obs K n B

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  obtain ⟨S, xs, ys, h⟩ := finite_observational_dependence.{u}
  exact ⟨S, xs, ys, h⟩

def family : Registration arena.{u,v,w} (type_of% (@finite_safe_state_horizon_bound.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_finite_law.{u,v,w}, rejected, rejected_finite_law.{u,v,w}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_finite_law.{u,v,w}⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@finite_safe_state_horizon_bound.{u,v,w}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety.FiniteHorizon.unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety.FiniteHorizon.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ xs => beliefBudget xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms family
#print axioms registration

end FiniteHorizon

end
end Reg.D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety
