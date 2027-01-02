import D5.S0.Computability.HalfDuplex.SenderRigidity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S0.Computability.HalfDuplex.SenderRigidity.SenderRigidityExactOfLocalConditions

open _root_.D5.S0.Computability.HalfDuplex
open _root_.D5.S0.Computability.HalfDuplex.Three
open _root_.D5.S0.Computability.HalfDuplex.Three.RuleOne
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev Parameters : Type 1 :=
  Σ (_ : Type), Type

private abbrev signature : Signature.{1, 0, 0, 0, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Parameters
    (fun (p : Parameters) => p.1 → Plan p.2)
    (fun (p : Parameters) => p.1 → Plan p.2)

private def actual : Realization signature :=
  realize signature
    (fun (_role : Unit) (p : Parameters)
      (B : p.1 → Plan p.2) => B)
    (fun (e : Empty) => nomatch e)

private def eraseLast {Z : Type} (a : Plan Z) : Plan Z :=
  { a with last := fun (_i : Bool) => .receive }

private def erased : Realization signature :=
  realize signature
    (fun (_role : Unit) (p : Parameters)
      (B : p.1 → Plan p.2) (y : p.1) => eraseLast (B y))
    (fun (e : Empty) => nomatch e)

/-- Read B only in the conclusion; preserve every local hypothesis. -/
private abbrev arena : Arena where
  signature := signature
  Law (ρ : Realization signature) :=
    ∀ {X Y Z : Type}
      {R : X → Y → Prop} {f : X → Y → Z}
      {A : X → Plan Z} {B : Y → Plan Z}
      {x : X} {t : Bool}
      (_hrow : ∀ y : Y, R x y → Edge (A x) (B y) (f x y))
      (_hshared : ∀ (x' : X) (y : Y),
        Matches (A x').action t → R x y → R x' y →
          (B y).answer (wire (A x').action t)
          (wire ((A x').last (wire (B y).action false)) false) = f x' y)
      (_hlast : ∀ i : Bool, (A x).last i = (A x).last false)
      (_hfirst : ∀ y : Y, R x y →
        (A x).answer (wire (B y).action false) = (A x).answer false)
      (_hfinal : ∀ b : Bool, (A x).last false = .send b →
        ∀ d : Bool, (A x).answer false d = (A x).answer false false)
      (_hv : V R f A x t),
      SenderRigidity R f A (ρ.readout () ⟨Y, Z⟩ B) x t

private def projection (_x : Unit) (y : Bool) : Bool := y

private def sender (_x : Unit) : Plan Bool where
  action := .send false
  last := fun (_i : Bool) => .receive
  answer := fun (_i j : Bool) => j

private def neighbor (y : Bool) : Plan Bool where
  action := .receive
  last := fun (_i : Bool) => .send y
  answer := fun (_i _j : Bool) => y

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _role
  refine ⟨⟨Bool, Bool⟩, neighbor,
    (fun (y : Bool) => eraseLast (neighbor y)), ?_⟩
  change neighbor ≠ (fun (y : Bool) => eraseLast (neighbor y))
  intro heq
  have bad : HalfDuplexAction.send false = HalfDuplexAction.receive :=
    congrArg (fun (B : Bool → Plan Bool) => (B false).last false) heq
  cases bad

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hrow :
      ∀ y : Bool, True → Edge (sender ()) (neighbor y) (projection () y) := by
    intro y _hxy r s d e
    exact ⟨rfl, rfl⟩
  have hshared :
      ∀ (x' : Unit) (y : Bool),
        Matches (sender x').action false → True → True →
          (neighbor y).answer (wire (sender x').action false)
            (wire ((sender x').last (wire (neighbor y).action false)) false) =
              projection x' y := by
    intro x' y _hm _hxy _hxy'
    rfl
  have hlast :
      ∀ i : Bool, (sender ()).last i = (sender ()).last false := by
    intro i
    rfl
  have hfirst :
      ∀ y : Bool, True →
        (sender ()).answer (wire (neighbor y).action false) =
          (sender ()).answer false := by
    intro y _hxy
    rfl
  have hfinal :
      ∀ b : Bool, (sender ()).last false = .send b →
        ∀ d : Bool,
          (sender ()).answer false d = (sender ()).answer false false := by
    intro b hb
    change HalfDuplexAction.receive = HalfDuplexAction.send b at hb
    cases hb
  have hv :
      V (fun (_x : Unit) (_y : Bool) => True)
        projection sender () false := by
    refine ⟨rfl, false, true, True.intro, True.intro, ?_⟩
    intro heq
    cases heq
  obtain ⟨_, _, _, _, _, hn, _⟩ :=
    law
      (X := Unit) (Y := Bool) (Z := Bool)
      (R := fun (_x : Unit) (_y : Bool) => True)
      (f := projection) (A := sender) (B := neighbor)
      (x := ()) (t := false)
      hrow hshared hlast hfirst hfinal hv
  obtain ⟨b, hb⟩ := (hn false True.intro).1
  change HalfDuplexAction.receive = HalfDuplexAction.send b at hb
  cases hb

def sourceRegistration :
    Registration arena
      (type_of% @sender_rigidity_exact_of_local_conditions) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@sender_rigidity_exact_of_local_conditions, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sender_rigidity_exact_of_local_conditions)
      (Realization signature) Unit Unit where
  unitName :=
    .str ``sender_rigidity_exact_of_local_conditions "__information_unit"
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
    (fun (_role : Unit) (p : Parameters)
      (B : p.1 → Plan p.2) => B)
    (fun (e : Empty) => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.SenderRigidity
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      -- Outer telescope, indexed from zero:
      -- X, Y, Z, R, f, A, B, x, t,
      -- hrow, hshared, hlast, hfirst, hfinal, hv.
      -- Fifteen bodies reach SenderRigidity R f A B x t.
      -- Two fn steps remove t and x; arg selects B.
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "fn", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.HalfDuplex.SenderRigidity.SenderRigidityExactOfLocalConditions

end
