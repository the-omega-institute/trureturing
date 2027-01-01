import D5.S0.Computability.HalfDuplex.Compatibility
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Readouts for local plan realization, transposition and three-round correctness. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S0.Computability.HalfDuplex.Compatibility.ValidIffRealizable

open _root_.D5.S0.Computability.HalfDuplex
open _root_.D5.S0.Computability.HalfDuplex.Three
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Type
    (fun (Z : Type) => Plan Z)
    (fun (Z : Type) => Plan Z)

private def actual : Realization signature :=
  realize signature
    (fun (_ : Unit) (Z : Type) (a : Plan Z) => a)
    (fun (e : Empty) => nomatch e)

/-- Preserve arbitrary answers while making the sender's next action
depend on an unrecorded incoming bit. -/
private def invalidate {Z : Type} (a : Plan Z) : Plan Z where
  action := .send false
  last := fun (i : Bool) => .send i
  answer := a.answer

private theorem invalidate_not_valid {Z : Type} (a : Plan Z) :
    ¬ Valid (invalidate a) := by
  intro hv
  have he : HalfDuplexAction.send false = HalfDuplexAction.send true :=
    (hv.1 false rfl false true).1
  have hb : false = true := HalfDuplexAction.send.inj he
  cases hb

private def erased : Realization signature :=
  realize signature
    (fun (_ : Unit) (Z : Type) (a : Plan Z) => invalidate a)
    (fun (e : Empty) => nomatch e)

private def constant {Z : Type} (z : Z) : Plan Z where
  action := .send false
  last := fun (_ : Bool) => .send false
  answer := fun (_ _ : Bool) => z

private theorem dependence :
    ObservationalDependence signature actual := by
  intro role
  refine ⟨Unit, constant (), invalidate (constant ()), ?_⟩
  change (constant () : Plan Unit) ≠ invalidate (constant ())
  intro he
  have hl : HalfDuplexAction.send false = HalfDuplexAction.send true :=
    congrArg (fun (a : Plan Unit) => a.last true) he
  have hb : false = true := HalfDuplexAction.send.inj hl
  cases hb

/-- Observe `a` only inside `Valid`; exact realization retains the original plan. -/
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {Z : Type} (a : Plan Z) (e : HalfDuplexEvent),
      Valid (R.readout () Z a) ↔
        ∃ (act : List HalfDuplexEvent → HalfDuplexAction)
          (out : List HalfDuplexEvent → Z),
          actualLocalPlan act out e = a

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hr :
      ∃ (act : List HalfDuplexEvent → HalfDuplexAction)
        (out : List HalfDuplexEvent → Unit),
        actualLocalPlan act out (.sent false) = constant () :=
    ⟨fun (_ : List HalfDuplexEvent) => HalfDuplexAction.send false,
      fun (_ : List HalfDuplexEvent) => (), rfl⟩
  have hv : Valid (invalidate (constant ())) :=
    (law (constant ()) (.sent false)).mpr hr
  exact invalidate_not_valid (constant ()) hv

def sourceRegistration :
    Registration arena (type_of% @valid_iff_realizable) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@valid_iff_realizable, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@valid_iff_realizable) (Realization signature) Unit Unit where
  unitName := .str ``valid_iff_realizable "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun (_ : Unit) (Z : Type) (a : Plan Z) => a)
    (fun (e : Empty) => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.Compatibility
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Z, a, e; then Iff's left operand and Valid's plan argument.
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.HalfDuplex.Compatibility.ValidIffRealizable

namespace Reg.D5.S0.Computability.HalfDuplex.Compatibility.SoundActual

open _root_.D5.S0.Computability.HalfDuplex
open _root_.D5.S0.Computability.HalfDuplex.Three
open _root_.D5.S0.Computability.HalfDuplex.Three.FirstViewGraph
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev Parameters : Type 1 :=
  Σ (X : Type) (Y : Type) (Z : Type), HalfDuplexProtocol X Y Z

private abbrev FunctionAt (p : Parameters) : Type :=
  p.1 → p.2.1 → p.2.2.1

private abbrev signature : Signature.{1, 0, 0, 0, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Parameters FunctionAt FunctionAt

private def actual : Realization signature :=
  realize signature
    (fun (_role : Unit) (p : Parameters) (f : FunctionAt p) => f)
    (fun (e : Empty) => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun (_role : Unit) (p : Parameters) (_f : FunctionAt p)
      (_x : p.1) (_y : p.2.1) => p.2.2.2.aliceOut [])
    (fun (e : Empty) => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law (R : Realization signature) :=
    ∀ {X Y Z : Type} {P : HalfDuplexProtocol X Y Z}
      {f : X → Y → Z}
      (_h : CorrectAt P (R.readout () ⟨X, Y, Z, P⟩ f) 3),
      Sound (ReachableEdge P) (label f) (planA P) (planB P) ∧
        (∀ (x : FirstView X), Valid (planA P x)) ∧
        (∀ (y : FirstView Y), Valid (planB P y))

private def projection (x : Bool) (_y : Unit) : Bool := x

-- The first sent bit varies with x; both output maps are constant false.
private def witness : HalfDuplexProtocol Bool Unit Bool where
  aliceAct := fun (_events : List HalfDuplexEvent) (x : Bool) => .send x
  bobAct := fun (_events : List HalfDuplexEvent) (_y : Unit) => .receive
  aliceOut := fun (_events : List HalfDuplexEvent) => false
  bobOut := fun (_events : List HalfDuplexEvent) => false

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hc :
      CorrectAt witness
        (erased.readout () ⟨Bool, Unit, Bool, witness⟩ projection) 3 := by
    intro x y adv
    exact ⟨rfl, rfl⟩
  have hs :
      Sound (ReachableEdge witness) (label projection)
        (planA witness) (planB witness) :=
    (law (P := witness) (f := projection) hc).1
  have hr :
      ReachableEdge witness
        (true, HalfDuplexEvent.sent true)
        ((), HalfDuplexEvent.received true) :=
    ⟨(false, false), rfl⟩
  have bad : (false : Bool) = true :=
    (hs (true, HalfDuplexEvent.sent true)
      ((), HalfDuplexEvent.received true) hr
      false false false false).1
  cases bad

-- Two constant function witnesses inhabit the same dependent fiber.
private theorem dependence : ObservationalDependence signature actual := by
  intro _role
  refine ⟨⟨Bool, Unit, Bool, witness⟩,
    (fun (_x : Bool) (_y : Unit) => false),
    (fun (_x : Bool) (_y : Unit) => true), ?_⟩
  change
    (fun (_x : Bool) (_y : Unit) => false) ≠
      (fun (_x : Bool) (_y : Unit) => true)
  intro heq
  have bad : (false : Bool) = true :=
    congrFun (congrFun heq false) ()
  cases bad

def sourceRegistration :
    Registration arena (type_of% @sound_actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sound_actual, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sound_actual) (Realization signature) Unit Unit where
  unitName := .str ``sound_actual "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun (_role : Unit) (p : Parameters) (f : FunctionAt p) => f)
    (fun (e : Empty) => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.Compatibility
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      -- X, Y, Z, P, f: descend five bodies to the h binder.
      -- Its domain is CorrectAt P f 3; fn / arg selects only f.
      path := #[
        "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.HalfDuplex.Compatibility.SoundActual

namespace Reg.D5.S0.Computability.HalfDuplex.Compatibility.SoundFlip

open _root_.D5.S0.Computability.HalfDuplex
open _root_.D5.S0.Computability.HalfDuplex.Three
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev Parameters : Type 1 :=
  Σ _ : Type, Type

private abbrev signature : Signature.{1, 0, 0, 0, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Parameters
    (fun (p : Parameters) => p.1 → Plan p.2)
    (fun (p : Parameters) => p.1 → Plan p.2)

private def actual : Realization signature :=
  realize signature
    (fun (_ : Unit) (p : Parameters) (B : p.1 → Plan p.2) => B)
    (fun e => nomatch e)

-- On transposition, lose the first received bit by always reading the true branch.
private def erased : Realization signature :=
  realize signature
    (fun (_ : Unit) (p : Parameters) (B : p.1 → Plan p.2) (y : p.1) =>
      { B y with answer := fun _ j => (B y).answer true j })
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law ρ :=
    ∀ {X Y Z : Type} {R : X → Y → Prop} {f : X → Y → Z}
      {A : X → Plan Z} {B : Y → Plan Z} (_h : Sound R f A B),
      Sound (fun y x => R x y) (fun y x => f x y) (ρ.readout () ⟨Y, Z⟩ B) A

private def sender (_ : Unit) : Plan Bool where
  action := .send false
  last := fun _ => .send false
  answer := fun _ _ => false

private def listener (_ : Unit) : Plan Bool where
  action := .receive
  last := fun _ => .receive
  answer := fun i _ => i

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Unit, Bool⟩, sender, listener, ?_⟩
  change sender ≠ listener
  intro he
  have h : false = true :=
    congrArg (fun (a : Plan Bool) => a.answer true true) (congrFun he ())
  cases h

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have good : Sound (fun (_ _ : Unit) => True) (fun _ _ => false) sender listener := by
    intro x y _ r s t u
    exact ⟨rfl, rfl⟩
  have bad : false = true :=
    (law (R := fun (_ _ : Unit) => True) (f := fun _ _ => false)
      (A := sender) (B := listener) good () () True.intro false false false false).1.symm
  cases bad

def sourceRegistration :
    Registration arena (type_of% @sound_flip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sound_flip, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sound_flip) (Realization signature) Unit Unit where
  unitName := .str ``sound_flip "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun (_ : Unit) (p : Parameters) (B : p.1 → Plan p.2) => B)
    (fun (e : Empty) => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.Compatibility
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      -- Observe B only in the conclusion, where it now occupies the first plan slot.
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.HalfDuplex.Compatibility.SoundFlip

namespace Reg.D5.S0.Computability.HalfDuplex.Compatibility.CorrectAtIffSoundActual

open _root_.D5.S0.Computability.HalfDuplex
open _root_.D5.S0.Computability.HalfDuplex.Three
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private def constantFirst {X Y Z : Type}
    (P : HalfDuplexProtocol X Y Z) : HalfDuplexProtocol X Y Z where
  aliceAct := fun (events : List HalfDuplexEvent) (x : X) =>
    match events with
    | [] => .send false
    | _ :: _ => P.aliceAct events x
  bobAct := fun (events : List HalfDuplexEvent) (y : Y) =>
    match events with
    | [] => .send false
    | _ :: _ => P.bobAct events y
  aliceOut := P.aliceOut
  bobOut := P.bobOut

private abbrev Parameters : Type 1 :=
  Σ _ : Type, Σ _ : Type, Type

private abbrev signature : Signature.{1, 0, 0, 0, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Parameters
    (fun (T : Parameters) =>
      HalfDuplexProtocol T.1 T.2.1 T.2.2)
    (fun (T : Parameters) =>
      HalfDuplexProtocol T.1 T.2.1 T.2.2)

private def actual : Realization signature :=
  realize signature
    (fun (_ : Unit) (T : Parameters)
      (P : HalfDuplexProtocol T.1 T.2.1 T.2.2) => P)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun (_ : Unit) (T : Parameters)
      (P : HalfDuplexProtocol T.1 T.2.1 T.2.2) => constantFirst P)
    (fun e => nomatch e)

private def projection (x : Bool) (_ : Unit) : Bool := x

private def firstBit : List HalfDuplexEvent → Bool
  | [] => false
  | .sent b :: _ => b
  | .received b :: _ => b

private def witness : HalfDuplexProtocol Bool Unit Bool where
  aliceAct := fun (_ : List HalfDuplexEvent) (x : Bool) => .send x
  bobAct := fun (_ : List HalfDuplexEvent) (_ : Unit) => .receive
  aliceOut := firstBit
  bobOut := firstBit

private theorem witness_correct : CorrectAt witness projection 3 := by
  intro x y adv
  cases x <;> exact ⟨rfl, rfl⟩

private theorem witness_incorrect :
    ¬ CorrectAt (constantFirst witness) projection 3 := by
  intro correct
  have h :=
    (correct true () (fun (_ : ℕ) => (false, false))).1
  change (false : Bool) = true at h
  cases h

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Bool, Unit, Bool⟩, witness, constantFirst witness, ?_⟩
  change witness ≠ constantFirst witness
  intro h
  exact witness_incorrect (h ▸ witness_correct)

private abbrev arena : Arena where
  signature := signature
  Law (R : Realization signature) :=
    ∀ {X Y Z : Type} {P : HalfDuplexProtocol X Y Z}
      {f : X → Y → Z},
      CorrectAt (R.readout () ⟨X, Y, Z⟩ P) f 3 ↔
        Sound (FirstViewGraph.ReachableEdge P)
          (FirstViewGraph.label f) (planA P) (planB P)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hs :
      Sound (FirstViewGraph.ReachableEdge witness)
        (FirstViewGraph.label projection)
        (planA witness) (planB witness) :=
    (sound_actual witness_correct).1
  have hc : CorrectAt (constantFirst witness) projection 3 :=
    (law (P := witness) (f := projection)).mpr hs
  exact witness_incorrect hc

def sourceRegistration :
    Registration arena (type_of% @correctAt_iff_sound_actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@correctAt_iff_sound_actual, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@correctAt_iff_sound_actual) (Realization signature) Unit Unit where
  unitName := .str ``correctAt_iff_sound_actual "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun (_ : Unit) (T : Parameters)
      (P : HalfDuplexProtocol T.1 T.2.1 T.2.2) => P)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.Compatibility
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      -- Binders: X, Y, Z, P, f; P has index 3.
      -- Iff's left operand: fn / arg.
      -- P in CorrectAt P f 3: fn / fn / arg.
      path := #[
        "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.HalfDuplex.Compatibility.CorrectAtIffSoundActual

end
