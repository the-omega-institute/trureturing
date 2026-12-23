import D5.S1.Dynamics.ExitCoalgebra
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S1.Dynamics.ExitCoalgebra

open _root_.D5.S1.Dynamics.ExitCoalgebra
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

universe u t s o

noncomputable section

private abbrev signature (P : Type t) (State : P → Type s) (Output : P → Type o) :
    Signature where
  Params := P
  State := State
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := Output
  Anchor := Empty
  finiteAnchor := inferInstance

private theorem sensitivity {P : Type t} {State : P → Type s} {Output : P → Type o}
    (law : Realization (signature P State Output) → Prop)
    (actual rejected : Realization (signature P State Output)) (h : ¬ law rejected) :
    Sensitivity ⟨signature P State Output, law⟩ actual := by
  constructor
  · intro role
    refine ⟨rejected, ?_, ?_, h⟩
    · intro other hne
      exact (hne (Subsingleton.elim _ _)).elim
    · funext a
      exact nomatch a
  · intro a
    exact nomatch a

private abbrev TestExit := PUnit.{u+1}

private abbrev outSignature : Signature :=
  signature (Type u) Final (fun A => A ⊕ Final A)

private def outActual : Realization outSignature :=
  realize outSignature (fun _ A s => out (A := A) s) (fun e => nomatch e)

private def outContinue : Realization outSignature :=
  realize outSignature (fun _ _ s => Sum.inr s) (fun e => nomatch e)

private def forceExit (A : Type u) (s : Final A) : A ⊕ Final A := by
  classical
  exact if h : Nonempty A then Sum.inl (Classical.choice h) else Sum.inr s

private def outExit : Realization outSignature :=
  realize outSignature (fun _ A s => forceExit A s) (fun e => nomatch e)

private theorem out_dependence : ObservationalDependence outSignature.{u} outActual := by
  intro role
  obtain ⟨x, hx⟩ := (out_bijective (A := TestExit.{u})).2 (Sum.inl PUnit.unit)
  refine ⟨TestExit.{u}, x, spine TestExit.{u}, ?_⟩
  intro h
  change out x = out (spine TestExit.{u}) at h
  rw [hx, out_spine] at h
  cases h

private abbrev finalArena : Arena where
  signature := outSignature.{u}
  Law O := ∀ {A X : Type u} (step : X → A ⊕ X),
    ∃! f : X → Final A, ∀ x, O.readout () A (f x) = Sum.map id f (step x)

private theorem final_erasure_rejected : ¬ finalArena.{u}.Law outContinue := by
  intro bad
  let step : TestExit.{u} → TestExit.{u} ⊕ TestExit.{u} := fun _ => Sum.inl PUnit.unit
  obtain ⟨f, hf, _⟩ := bad step
  have h := hf PUnit.unit
  change Sum.inr (f PUnit.unit) = Sum.inl PUnit.unit at h
  cases h

def finalFamily : Registration finalArena.{u} (type_of% @final_universal.{u}) where
  actual := outActual
  bridge := Iff.rfl
  variation := ⟨@final_universal.{u}, outContinue, final_erasure_rejected⟩
  sensitivity := sensitivity finalArena.Law outActual outContinue final_erasure_rejected
  dependence := out_dependence

def finalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@final_universal.{u}) (Realization outSignature.{u}) (Type u) Unit where
  unitName := `D5.S1.Dynamics.ExitCoalgebra.final_universal.audit
  realizationName := `Reg.D5.S1.Dynamics.ExitCoalgebra.finalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨finalArena⟩
  objectArena := .source ⟨finalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source finalArena ⟨finalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outSignature (fun _ A s => out (A := A) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.ExitCoalgebra
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev uniqueSpineArena : Arena where
  signature := outSignature.{u}
  Law O := ∀ {A : Type u}, ∃! x : Final A, O.readout () A x = Sum.inr x

private theorem unique_spine_erasure_rejected : ¬ uniqueSpineArena.{u}.Law outContinue := by
  intro bad
  obtain ⟨x, hx⟩ := (out_bijective (A := TestExit.{u})).2 (Sum.inl PUnit.unit)
  obtain ⟨_, _, unique⟩ := @bad TestExit.{u}
  have hEq : x = spine TestExit.{u} := (unique x rfl).trans ((unique (spine TestExit.{u}) rfl).symm)
  have h := congrArg out hEq
  rw [hx, out_spine] at h
  cases h

def uniqueSpineFamily : Registration uniqueSpineArena.{u} (type_of% @unique_spine.{u}) where
  actual := outActual
  bridge := Iff.rfl
  variation := ⟨@unique_spine.{u}, outContinue, unique_spine_erasure_rejected⟩
  sensitivity := sensitivity uniqueSpineArena.Law outActual outContinue unique_spine_erasure_rejected
  dependence := out_dependence

def uniqueSpineAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unique_spine.{u}) (Realization outSignature.{u}) (Type u) Unit where
  unitName := `D5.S1.Dynamics.ExitCoalgebra.unique_spine.audit
  realizationName := `Reg.D5.S1.Dynamics.ExitCoalgebra.uniqueSpineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨uniqueSpineArena⟩
  objectArena := .source ⟨uniqueSpineArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source uniqueSpineArena ⟨uniqueSpineFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outSignature (fun _ A s => out (A := A) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.ExitCoalgebra
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev outBijectiveArena : Arena where
  signature := outSignature.{u}
  Law O := ∀ {A : Type u}, Function.Bijective (O.readout () A)

private theorem out_bijective_erasure_rejected : ¬ outBijectiveArena.{u}.Law outContinue := by
  intro bad
  obtain ⟨x, hx⟩ := (@bad TestExit.{u}).2 (Sum.inl PUnit.unit)
  change Sum.inr x = Sum.inl PUnit.unit at hx
  cases hx

def outBijectiveFamily : Registration outBijectiveArena.{u} (type_of% @out_bijective.{u}) where
  actual := outActual
  bridge := Iff.rfl
  variation := ⟨@out_bijective.{u}, outContinue, out_bijective_erasure_rejected⟩
  sensitivity := sensitivity outBijectiveArena.Law outActual outContinue
    out_bijective_erasure_rejected
  dependence := out_dependence

def outBijectiveAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@out_bijective.{u}) (Realization outSignature.{u}) (Type u) Unit where
  unitName := `D5.S1.Dynamics.ExitCoalgebra.out_bijective.audit
  realizationName := `Reg.D5.S1.Dynamics.ExitCoalgebra.outBijectiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨outBijectiveArena⟩
  objectArena := .source ⟨outBijectiveArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source outBijectiveArena ⟨outBijectiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outSignature (fun _ A s => out (A := A) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.ExitCoalgebra
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev outSpineArena : Arena where
  signature := outSignature.{u}
  Law O := ∀ {A : Type u}, O.readout () A (spine A) = Sum.inr (spine A)

private theorem out_spine_erasure_rejected : ¬ outSpineArena.{u}.Law outExit := by
  intro bad
  have h := @bad TestExit.{u}
  change forceExit TestExit.{u} (spine TestExit.{u}) = Sum.inr (spine TestExit.{u}) at h
  simp [forceExit] at h

def outSpineFamily : Registration outSpineArena.{u} (type_of% @out_spine.{u}) where
  actual := outActual
  bridge := Iff.rfl
  variation := ⟨@out_spine.{u}, outExit, out_spine_erasure_rejected⟩
  sensitivity := sensitivity outSpineArena.Law outActual outExit out_spine_erasure_rejected
  dependence := out_dependence

def outSpineAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@out_spine.{u}) (Realization outSignature.{u}) (Type u) Unit where
  unitName := `D5.S1.Dynamics.ExitCoalgebra.out_spine.audit
  realizationName := `Reg.D5.S1.Dynamics.ExitCoalgebra.outSpineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨outSpineArena⟩
  objectArena := .source ⟨outSpineArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source outSpineArena ⟨outSpineFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outSignature (fun _ A s => out (A := A) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.ExitCoalgebra
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev spineInspectArena : Arena where
  signature := outSignature.{u}
  Law O := ∀ {A : Type u} (n : Nat), inspect (O.readout () A) n (spine A) = none

private theorem spine_inspect_erasure_rejected : ¬ spineInspectArena.{u}.Law outExit := by
  intro bad
  have h := @bad TestExit.{u} 1
  change inspect (forceExit TestExit.{u}) 1 (spine TestExit.{u}) = none at h
  have hs : Nonempty TestExit.{u} := ⟨PUnit.unit⟩
  simp [inspect, forceExit, hs] at h

def spineInspectFamily : Registration spineInspectArena.{u} (type_of% @spine_inspect.{u}) where
  actual := outActual
  bridge := Iff.rfl
  variation := ⟨@spine_inspect.{u}, outExit, spine_inspect_erasure_rejected⟩
  sensitivity := sensitivity spineInspectArena.Law outActual outExit spine_inspect_erasure_rejected
  dependence := out_dependence

def spineInspectAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spine_inspect.{u}) (Realization outSignature.{u}) (Type u) Unit where
  unitName := `D5.S1.Dynamics.ExitCoalgebra.spine_inspect.audit
  realizationName := `Reg.D5.S1.Dynamics.ExitCoalgebra.spineInspectFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spineInspectArena⟩
  objectArena := .source ⟨spineInspectArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source spineInspectArena ⟨spineInspectFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outSignature (fun _ A s => out (A := A) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.ExitCoalgebra
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev countdownSignature : Signature :=
  signature (Type u) (fun A => A × Nat) (fun A => A ⊕ (A × Nat))

private def countdownActual : Realization countdownSignature :=
  realize countdownSignature (fun _ A s => countdown A s) (fun e => nomatch e)

private def countdownContinue : Realization countdownSignature :=
  realize countdownSignature (fun _ _ s => Sum.inr s) (fun e => nomatch e)

private theorem countdown_dependence : ObservationalDependence countdownSignature.{u} countdownActual := by
  intro role
  refine ⟨TestExit.{u}, (PUnit.unit, 0), (PUnit.unit, 1), ?_⟩
  intro h
  change Sum.inl PUnit.unit = Sum.inr (PUnit.unit, 0) at h
  cases h

private abbrev missingMorphismArena : Arena where
  signature := countdownSignature.{u}
  Law O := ∀ {A : Type u},
    ¬ ∃ f : PUnit.{u+1} → A × Nat, ∀ x, O.readout () A (f x) = Sum.inr (f x)

private theorem missing_morphism_erasure_rejected : ¬ missingMorphismArena.{u}.Law countdownContinue := by
  intro bad
  exact (@bad TestExit.{u}) ⟨fun _ => (PUnit.unit, 0), fun _ => rfl⟩

def missingMorphismFamily : Registration missingMorphismArena.{u}
    (type_of% @countdown_missing_singleton_morphism.{u}) where
  actual := countdownActual
  bridge := Iff.rfl
  variation := ⟨@countdown_missing_singleton_morphism.{u}, countdownContinue,
    missing_morphism_erasure_rejected⟩
  sensitivity := sensitivity missingMorphismArena.Law countdownActual countdownContinue
    missing_morphism_erasure_rejected
  dependence := countdown_dependence

def missingMorphismAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@countdown_missing_singleton_morphism.{u}) (Realization countdownSignature.{u}) (Type u) Unit where
  unitName := `D5.S1.Dynamics.ExitCoalgebra.countdown_missing_singleton_morphism.audit
  realizationName := `Reg.D5.S1.Dynamics.ExitCoalgebra.missingMorphismFamily
  realizationSource := none
  generated := false
  arena := .source ⟨missingMorphismArena⟩
  objectArena := .source ⟨missingMorphismArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source missingMorphismArena ⟨missingMorphismFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countdownSignature (fun _ A s => countdown A s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.ExitCoalgebra
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev countdownNoSpineArena : Arena where
  signature := countdownSignature.{u}
  Law O := ∀ {A : Type u}, ¬ ∃ x : A × Nat, O.readout () A x = Sum.inr x

private theorem countdown_no_spine_erasure_rejected : ¬ countdownNoSpineArena.{u}.Law countdownContinue := by
  intro bad
  exact (@bad TestExit.{u}) ⟨(PUnit.unit, 0), rfl⟩

def countdownNoSpineFamily : Registration countdownNoSpineArena.{u} (type_of% @countdown_no_spine.{u}) where
  actual := countdownActual
  bridge := Iff.rfl
  variation := ⟨@countdown_no_spine.{u}, countdownContinue, countdown_no_spine_erasure_rejected⟩
  sensitivity := sensitivity countdownNoSpineArena.Law countdownActual countdownContinue
    countdown_no_spine_erasure_rejected
  dependence := countdown_dependence

def countdownNoSpineAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@countdown_no_spine.{u}) (Realization countdownSignature.{u}) (Type u) Unit where
  unitName := `D5.S1.Dynamics.ExitCoalgebra.countdown_no_spine.audit
  realizationName := `Reg.D5.S1.Dynamics.ExitCoalgebra.countdownNoSpineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countdownNoSpineArena⟩
  objectArena := .source ⟨countdownNoSpineArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source countdownNoSpineArena ⟨countdownNoSpineFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countdownSignature (fun _ A s => countdown A s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.ExitCoalgebra
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


-- A structural decision procedure keeps the threshold check inside Lean.
private def thresholdDecision : (steps fuel : Nat) → Decidable (steps < fuel)
  | 0, 0 => isFalse (Nat.not_lt_zero 0)
  | 0, fuel + 1 => isTrue (Nat.zero_lt_succ fuel)
  | steps + 1, 0 => isFalse (Nat.not_lt_zero (steps + 1))
  | steps + 1, fuel + 1 =>
    match thresholdDecision steps fuel with
    | isTrue h => isTrue (Nat.succ_lt_succ h)
    | isFalse h => isFalse fun h' => h (Nat.lt_of_succ_lt_succ h')

private theorem same_threshold {A : Type u} (a : A) (steps fuel : Nat) :
    @ite (Option A) (steps < fuel) (thresholdDecision steps fuel) (some a) none =
      (if steps < fuel then some a else none) := by
  exact congrArg (fun d => @ite (Option A) (steps < fuel) d (some a) none)
    (Subsingleton.elim _ _)

private abbrev countdownInspectSignature : Signature :=
  signature (Σ _ : Type u, Nat) (fun p => p.1 × Nat) (fun p => Option p.1)

private def countdownInspectActual : Realization countdownInspectSignature :=
  realize countdownInspectSignature
    (fun _ p s => inspect (countdown p.1) p.2 s) (fun e => nomatch e)

private def countdownInspectErased : Realization countdownInspectSignature :=
  realize countdownInspectSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev countdownInspectArena : Arena where
  signature := countdownInspectSignature.{u}
  Law O := ∀ {A : Type u} (a : A) (steps fuel : Nat),
    O.readout () ⟨A, fuel⟩ (a, steps) =
      @ite (Option A) (steps < fuel) (thresholdDecision steps fuel) (some a) none

private theorem countdown_inspect_erasure_rejected :
    ¬ countdownInspectArena.{u}.Law countdownInspectErased := by
  intro bad
  have h := @bad TestExit.{u} PUnit.unit 0 1
  change (none : Option TestExit.{u}) = some PUnit.unit at h
  cases h

private theorem countdown_inspect_dependence :
    ObservationalDependence countdownInspectSignature.{u} countdownInspectActual := by
  intro role
  refine ⟨⟨TestExit.{u}, 1⟩, (PUnit.unit, 0), (PUnit.unit, 1), ?_⟩
  intro h
  change some PUnit.unit = (none : Option TestExit.{u}) at h
  cases h

def countdownInspectFamily : Registration countdownInspectArena.{u}
    (type_of% @countdown_inspect.{u}) where
  actual := countdownInspectActual
  bridge := by
    simp only [countdownInspectActual, realize, same_threshold]
  variation := ⟨by
    simpa only [countdownInspectArena, countdownInspectActual, realize, same_threshold] using
      @countdown_inspect.{u}, countdownInspectErased, countdown_inspect_erasure_rejected⟩
  sensitivity := sensitivity countdownInspectArena.Law countdownInspectActual countdownInspectErased
    countdown_inspect_erasure_rejected
  dependence := countdown_inspect_dependence

def countdownInspectAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@countdown_inspect.{u}) (Realization countdownInspectSignature.{u}) (Type u) Unit where
  unitName := `D5.S1.Dynamics.ExitCoalgebra.countdown_inspect.audit
  realizationName := `Reg.D5.S1.Dynamics.ExitCoalgebra.countdownInspectFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countdownInspectArena⟩
  objectArena := .source ⟨countdownInspectArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source countdownInspectArena ⟨countdownInspectFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countdownInspectSignature
    (fun _ p s => inspect (countdown p.1) p.2 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.ExitCoalgebra
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Dynamics.ExitCoalgebra
