import D5.S0.Computability.HalfDuplex.FirstActions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Information readouts for the first-action reduction and its protocol transformations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S0.Computability.HalfDuplex.FirstActions

open _root_.D5.S0.Computability.HalfDuplex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private def projection (x : Bool) (_ : Unit) : Bool := x

private theorem one_bit : ClassicalComputes projection 1 :=
  ⟨.alice id (fun b => .leaf b), Nat.le_refl 1, fun _ _ => rfl⟩

private theorem no_bit : ¬ HalfDuplexComputes projection 0 := by
  rintro ⟨P, correct⟩
  have h₀ : P.aliceOut [] = false :=
    (correct false () (fun _ => (false, false))).1
  have h₁ : P.aliceOut [] = true :=
    (correct true () (fun _ => (false, false))).1
  cases h₀.symm.trans h₁

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun (_ : Unit) => Nat) (fun (_ : Unit) => Nat)

private def actual : Realization signature :=
  realize signature
    (fun (_ : Unit) (_ : Unit) (rounds : Nat) => rounds)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun (_ : Unit) (_ : Unit) (_rounds : Nat) => 0)
    (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : Nat) ≠ 1
  decide

namespace FeasibleThroughTwo

-- Observe only the right-hand budget; retain the original bound on n.
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {X Y Z : Type} (f : X → Y → Z) (n : ℕ) (_hn : n ≤ 2),
      HalfDuplexComputes f n ↔
        ClassicalComputes f (R.readout () () n)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hh : HalfDuplexComputes projection 1 :=
    (feasible_through_two projection 1 (by decide)).mpr one_bit
  have hc : ClassicalComputes projection 0 :=
    (law projection 1 (by decide)).mp hh
  exact no_bit (classical_translates_halfDuplex hc)

def sourceRegistration :
    Registration arena (type_of% @feasible_through_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_through_two, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@feasible_through_two) (Realization signature) Unit Unit where
  unitName := .str ``feasible_through_two "__information_unit"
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
    (fun (_ : Unit) (_ : Unit) (rounds : Nat) => rounds)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.FirstActions
    definition := none
    coordinates := #[]
    readouts := #[{
      -- X, Y, Z, f, n, hn: six bodies; n is binder 4.
      -- Then Iff's right operand, followed by its budget argument.
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FeasibleThroughTwo

namespace ReducedStartCharacterization

-- Observe only the right-hand budget; retain the original bound on n.
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {X Y Z : Type} (f : X → Y → Z) (n : ℕ) (_hn : n ≤ 3),
      ClassicalComputes f n ↔
        ReducedStart f (R.readout () () n)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hr : ReducedStart projection 0 :=
    (law projection 1 (by decide)).mp one_bit
  have hc : ClassicalComputes projection 0 :=
    (classical_iff_reduced_start projection 0 (by decide)).mpr hr
  exact no_bit (classical_translates_halfDuplex hc)

def sourceRegistration :
    Registration arena (type_of% @classical_iff_reduced_start) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classical_iff_reduced_start, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@classical_iff_reduced_start) (Realization signature) Unit Unit where
  unitName := .str ``classical_iff_reduced_start "__information_unit"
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
    (fun (_ : Unit) (_ : Unit) (rounds : Nat) => rounds)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.FirstActions
    definition := none
    coordinates := #[]
    readouts := #[{
      -- X, Y, Z, f, n, hn: six bodies; n is binder 4.
      -- Then Iff's right operand, followed by its budget argument.
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReducedStartCharacterization

namespace GlobalOfLocal

/-- The premise retains `n`; only the conclusion observes its readout. -/
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {X Y Z : Type} (P : HalfDuplexProtocol X Y Z)
      (A : X → List HalfDuplexEvent → Z)
      (B : Y → List HalfDuplexEvent → Z)
      {f : X → Y → Z} {n : ℕ}
      (_h : ∀ (x : X) (y : Y) (adv : ℕ → Bool × Bool),
        A x (halfDuplexRun P x y adv n).1 = f x y ∧
          B y (halfDuplexRun P x y adv n).2 = f x y),
      HalfDuplexComputes f (R.readout () () n)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨P, correct⟩ := classical_translates_halfDuplex one_bit
  exact no_bit
    (law P
      (fun (_ : Bool) (t : List HalfDuplexEvent) => P.aliceOut t)
      (fun (_ : Unit) (t : List HalfDuplexEvent) => P.bobOut t)
      (f := projection) (n := 1) correct)

/-- Identity readout recovers the complete source telescope definitionally. -/
def sourceRegistration :
    Registration arena (type_of% @global_of_local) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@global_of_local, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@global_of_local) (Realization signature) Unit Unit where
  unitName := .str ``global_of_local "__information_unit"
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
    (fun (_ : Unit) (_ : Unit) (rounds : Nat) => rounds)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.FirstActions
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Binders: X, Y, Z, P, A, B, f, n, h.
      -- Select only the final argument of the conclusion.
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GlobalOfLocal

namespace CorrectAtFlip

private theorem projection_witness :
    ∃ P : HalfDuplexProtocol Bool Unit Bool,
      CorrectAt P projection 1 ∧
        ¬ CorrectAt (flip P)
          (fun (y : Unit) (x : Bool) => projection x y) 0 := by
  obtain ⟨P, correct⟩ := classical_translates_halfDuplex one_bit
  refine ⟨P, correct, ?_⟩
  intro flipped
  have h₀ : (flip P).aliceOut [] = false :=
    (flipped () false (fun (_ : ℕ) => (false, false))).1
  have h₁ : (flip P).aliceOut [] = true :=
    (flipped () true (fun (_ : ℕ) => (false, false))).1
  cases h₀.symm.trans h₁

private abbrev arena : Arena where
  signature := signature
  Law (R : Realization signature) :=
    ∀ {X Y Z : Type} {P : HalfDuplexProtocol X Y Z}
      {f : X → Y → Z} {n : ℕ} (_h : CorrectAt P f n),
      CorrectAt (_root_.D5.S0.Computability.HalfDuplex.flip P)
        (fun (y : Y) (x : X) => f x y) (R.readout () () n)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨P, correct, incorrect⟩ := projection_witness
  exact incorrect (law (P := P) (f := projection) (n := 1) correct)

/-- Identity observation preserves the complete source telescope.
Only the concluding round count is observed. -/
def sourceRegistration :
    Registration arena (type_of% @CorrectAt.flip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@CorrectAt.flip, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@CorrectAt.flip) (Realization signature) Unit Unit where
  unitName := .str ``CorrectAt.flip "__information_unit"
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
    (fun (_ : Unit) (_ : Unit) (rounds : Nat) => rounds)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.FirstActions
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Seven binders: X, Y, Z, P, f, n, h.
      -- Select only the final argument of the concluding CorrectAt.
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CorrectAtFlip

namespace ClassicalSplit

private theorem eval_eq_of_depth_zero
    {X Y Z : Type} (P : ClassicalProtocol X Y Z)
    (hP : P.depth ≤ 0) (x x' : X) (y y' : Y) :
    P.eval x y = P.eval x' y' := by
  cases P with
  | leaf z => rfl
  | alice send next => simp [ClassicalProtocol.depth] at hP
  | bob send next => simp [ClassicalProtocol.depth] at hP

private theorem child_depth_zero
    {X Y Z : Type} (next : Bool → ClassicalProtocol X Y Z)
    (h : max (next false).depth (next true).depth + 1 ≤ 1)
    (b : Bool) :
    (next b).depth ≤ 0 := by
  have hb :
      (next b).depth ≤ max (next false).depth (next true).depth := by
    cases b with
    | false => exact le_max_left _ _
    | true => exact le_max_right _ _
  omega

private theorem xor_no_depth_one :
    ¬ ClassicalComputes Bool.xor 1 := by
  rintro ⟨P, hP, correct⟩
  cases P with
  | leaf z =>
      have bad : false = true :=
        (correct false false).symm.trans (correct false true)
      cases bad
  | alice send next =>
      have hz : (next (send false)).depth ≤ 0 :=
        child_depth_zero next hP (send false)
      have he :
          (next (send false)).eval false false =
            (next (send false)).eval false true :=
        eval_eq_of_depth_zero (next (send false)) hz
          false false false true
      have bad : false = true :=
        (correct false false).symm.trans
          (he.trans (correct false true))
      cases bad
  | bob send next =>
      have hz : (next (send false)).depth ≤ 0 :=
        child_depth_zero next hP (send false)
      have he :
          (next (send false)).eval false false =
            (next (send false)).eval true false :=
        eval_eq_of_depth_zero (next (send false)) hz
          false true false false
      have bad : false = true :=
        (correct false false).symm.trans
          (he.trans (correct true false))
      cases bad

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {X Y Z : Type} {f : X → Y → Z} {n : ℕ}
      (root : X → Bool)
      (p : Bool → X → Prop)
      (_cover : ∀ (x : X), p (root x) x)
      (_pieces : ∀ (b : Bool),
        ClassicalComputes
          (fun (x : {x : X // p b x}) (y : Y) => f x.val y) n),
      ClassicalComputes f (R.readout () () n + 1)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have pieces : ∀ (b : Bool),
      ClassicalComputes
        (fun (x : {x : Bool // x = b}) (y : Bool) =>
          Bool.xor x.val y) 1 := by
    intro b
    refine ⟨.bob
      (fun (y : Bool) => Bool.xor b y)
      (fun (z : Bool) => .leaf z), Nat.le_refl 1, ?_⟩
    intro x y
    change Bool.xor b y = Bool.xor x.val y
    rw [x.property]
  have hc : ClassicalComputes Bool.xor 1 :=
    law (f := Bool.xor) (n := 1)
      (fun (x : Bool) => x)
      (fun (b x : Bool) => x = b)
      (fun (x : Bool) => rfl)
      pieces
  exact xor_no_depth_one hc

/-- Only the concluding occurrence of `n` is observed. -/
def sourceRegistration :
    Registration arena (type_of% @classical_split) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classical_split, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@classical_split) (Realization signature) Unit Unit where
  unitName := .str ``classical_split "__information_unit"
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
    (fun (_ : Unit) (_ : Unit) (rounds : Nat) => rounds)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.FirstActions
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Nine binders, then the left operand of the concluding `n + 1`.
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClassicalSplit

namespace RunNextViews

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {X Y Z : Type} (P : HalfDuplexProtocol X Y Z)
      (x : X) (y : Y) (adv : ℕ → Bool × Bool) (n : ℕ)
      {A B : List HalfDuplexEvent}
      (_h : halfDuplexRun P x y adv n = (A, B)),
      halfDuplexRun P x y adv (R.readout () () n + 1) =
        (A ++ [localEvent (P.aliceAct A x)
          (wire (P.bobAct B y) (adv n).1)],
         B ++ [localEvent (P.bobAct B y)
          (wire (P.aliceAct A x) (adv n).2)])

private def silent : HalfDuplexProtocol Unit Unit Unit where
  aliceAct := fun (_ : List HalfDuplexEvent) (_ : Unit) => .receive
  bobAct := fun (_ : List HalfDuplexEvent) (_ : Unit) => .receive
  aliceOut := fun (_ : List HalfDuplexEvent) => ()
  bobOut := fun (_ : List HalfDuplexEvent) => ()

/-
Counterexample: n = 1, constant adversary (false, false),
A = B = [received false]. The premise holds definitionally.
Erasure makes the concluding run have length 1, while each
asserted extended history has length 2.
-/
private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have he := law silent () () (fun (_ : ℕ) => (false, false)) 1
    (A := [.received false]) (B := [.received false]) (by rfl)
  have hlength := congrArg
    (fun (views : List HalfDuplexEvent × List HalfDuplexEvent) =>
      views.1.length) he
  change (1 : ℕ) = 2 at hlength
  exact (by decide : (1 : ℕ) ≠ 2) hlength

def sourceRegistration :
    Registration arena (type_of% @run_next_views) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_next_views, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@run_next_views) (Realization signature) Unit Unit where
  unitName := .str ``run_next_views "__information_unit"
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
    (fun (_ : Unit) (_ : Unit) (n : Nat) => n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.FirstActions
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Eleven binders, then:
      -- equality's left side: fn / arg
      -- run's time argument: arg
      -- addition's left operand: fn / arg
      path := #[
        "body", "body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunNextViews

namespace Transpose

private theorem flipped_no_bit :
    ¬ ClassicalComputes
      (fun (y : Unit) (x : Bool) => projection x y) 0 := by
  intro hc
  obtain ⟨P, correct⟩ := classical_translates_halfDuplex hc
  have h₀ : P.aliceOut [] = false :=
    (correct () false (fun (_ : Nat) => (false, false))).1
  have h₁ : P.aliceOut [] = true :=
    (correct () true (fun (_ : Nat) => (false, false))).1
  cases h₀.symm.trans h₁

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {X Y Z : Type} {f : X → Y → Z} {h : Nat}
      (_hc : ClassicalComputes f h),
      ClassicalComputes
        (fun (y : Y) (x : X) => f x y) (R.readout () () h)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad : ClassicalComputes
      (fun (y : Unit) (x : Bool) => projection x y) 0 :=
    law (f := projection) (h := 1) one_bit
  exact flipped_no_bit bad

/-- Identity readout gives the complete, unchanged source proposition. -/
def sourceRegistration :
    Registration arena (type_of% @classicalComputes_flip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classicalComputes_flip, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@classicalComputes_flip) (Realization signature) Unit Unit where
  unitName := .str ``classicalComputes_flip "__information_unit"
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
    (fun (_ : Unit) (_ : Unit) (h : Nat) => h)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.FirstActions
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Six telescope bodies, then the conclusion's final argument.
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Transpose

namespace EventActionRound

private abbrev actionSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun (_ : Unit) => HalfDuplexAction)
    (fun (_ : Unit) => HalfDuplexAction)

private def actionActual : Realization actionSignature :=
  realize actionSignature
    (fun (_ : Unit) (_ : Unit) (a : HalfDuplexAction) => a)
    (fun e => nomatch e)

private def actionErased : Realization actionSignature :=
  realize actionSignature
    (fun (_ : Unit) (_ : Unit) (_a : HalfDuplexAction) =>
      HalfDuplexAction.receive)
    (fun e => nomatch e)

private theorem actionDependence : ObservationalDependence actionSignature actionActual := by
  intro _
  refine ⟨(), HalfDuplexAction.send false, HalfDuplexAction.receive, ?_⟩
  change HalfDuplexAction.send false ≠ HalfDuplexAction.receive
  intro h
  cases h

private abbrev arena : Arena where
  signature := actionSignature
  Law R :=
    ∀ (a b : HalfDuplexAction) (u : Bool × Bool),
      eventAction (halfDuplexRound a b u).1 = R.readout () () a ∧
        eventAction (halfDuplexRound a b u).2 = b

private theorem erased_fails : ¬ arena.Law actionErased := by
  intro law
  have h := (law (.send false) .receive (false, false)).1
  change HalfDuplexAction.send false = HalfDuplexAction.receive at h
  cases h

def sourceRegistration :
    Registration arena (type_of% @eventAction_round) where
  actual := actionActual
  bridge := Iff.rfl
  variation := ⟨@eventAction_round, actionErased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actionActual actionErased erased_fails
  dependence := actionDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@eventAction_round) (Realization actionSignature) Unit Unit where
  unitName := .str ``eventAction_round "__information_unit"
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
  readout := some (realize actionSignature
    (fun (_ : Unit) (_ : Unit) (a : HalfDuplexAction) => a)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.FirstActions
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Under a, b, u: left conjunct, then the equality's right operand.
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EventActionRound

end Reg.D5.S0.Computability.HalfDuplex.FirstActions
