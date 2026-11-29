module
prelude
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.Int

/-! Omega original.

Finite replay gives an explicit decoder for archive costs that are constant on
each archive fiber.
-/

noncomputable section

namespace Omega.Computability

open Omega

/-- Replay recorded action and reading pairs from one start. A mismatch or
    illegal action returns no cost. A legal matching run returns its total. -/
@[expose] public def replayArchiveClock {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (archive : List (PProd Action Reading))
    (initial : State) : Option Int :=
  List.rec (motive := fun _ => State → Option Int)
    (fun _ => Option.some Int.zero)
    (fun entry _ suffix state =>
      Option.casesOn (motive := fun _ => Option Int) (step state entry.fst)
        Option.none (fun next =>
          Bool.rec (motive := fun _ => Option Int) Option.none
            (Option.map (cost state entry.fst).add (suffix next.fst))
            (sameReading next.snd entry.snd)))
    archive initial

/-- Look up an original start state by its zero-based position. -/
@[expose] public def archiveStartAt {A : Type u} (starts : List A) (index : Nat) : Option A :=
  List.rec (motive := fun _ => Nat → Option A)
    (fun _ => Option.none)
    (fun head _ lookup offset =>
      Nat.rec (motive := fun _ => Option A) (Option.some head) (fun prior _ => lookup prior) offset) starts index

/-- Use the last successful replay in the indexed set of allowed starts. -/
@[expose] public def recoverFiniteArchive {Archive : Type u} {Cost : Type v}
    (replay : Archive → Nat → Option Cost) (starts : Nat) (archive : Archive) : Option Cost :=
  Nat.rec (motive := fun _ => Option Cost) Option.none
    (fun index earlier =>
      Option.casesOn (motive := fun _ => Option Cost) (replay archive index) earlier Option.some)
    starts

private theorem none_not_some {Cost : Type u} (cost : Cost)
    (h : Eq (Option.none : Option Cost) (Option.some cost)) : False :=
  Eq.subst (motive := fun value =>
    Option.casesOn (motive := fun _ => Prop) value True (fun _ => False)) h True.intro

/-- The recorded observations are admitted by a deterministic execution and
    its accumulated cost is the requested total. -/
@[expose] public def archiveHasClock {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (archive : List (PProd Action Reading)) (initial : State) (total : Int) : Prop :=
  List.rec (motive := fun _ => State → Int → Prop)
    (fun _ total => Eq total Int.zero)
    (fun entry _ rest state total =>
      Exists (fun next : PProd State Reading =>
        And (Eq (step state entry.fst) (Option.some next))
          (And (Eq next.snd entry.snd) (Exists (fun suffix =>
            And (rest next.fst suffix) (Eq total ((cost state entry.fst).add suffix)))))))
    archive initial total

private theorem mapped_cost_iff (base total : Int) (suffix : Option Int) :
    Iff (Eq (Option.map base.add suffix) (Option.some total))
      (Exists (fun value => And (Eq suffix (Option.some value)) (Eq total (base.add value)))) :=
  Option.casesOn (motive := fun result =>
    Iff (Eq (Option.map base.add result) (Option.some total))
      (Exists (fun value => And (Eq result (Option.some value)) (Eq total (base.add value))))) suffix
    (Iff.intro (fun h => False.elim (none_not_some total h))
      (fun h => h.elim (fun value evidence => False.elim (none_not_some value evidence.left))))
    (fun actual => Iff.intro
      (fun h => Exists.intro actual (And.intro rfl
        (congrArg (fun o : Option Int => o.getD total) h.symm)))
      (fun h => h.elim (fun value evidence =>
        have same := congrArg (fun o : Option Int => o.getD value) evidence.left
        congrArg Option.some
          ((congrArg base.add same).trans evidence.right.symm))))

private theorem continue_after_reading_iff {Reading : Type u} (sameReading : Reading → Reading → Bool)
    (sound : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (actual expected : Reading) (base total : Int) (suffix : Option Int) :
    Iff
      (Eq (Bool.rec (motive := fun _ => Option Int) Option.none
        (Option.map base.add suffix) (sameReading actual expected)) (Option.some total))
      (And (Eq actual expected)
        (Exists (fun value => And (Eq suffix (Option.some value)) (Eq total (base.add value))))) :=
  let accepted := fun bit =>
    Eq (Bool.rec (motive := fun _ => Option Int) Option.none (Option.map base.add suffix) bit)
      (Option.some total)
  let expectedResult := And (Eq actual expected)
    (Exists (fun value => And (Eq suffix (Option.some value)) (Eq total (base.add value))))
  Bool.rec (motive := fun bit => Eq (sameReading actual expected) bit →
    Iff (accepted bit) expectedResult)
    (fun no => Iff.intro
      (fun impossible => False.elim (none_not_some total impossible))
      (fun h => False.elim (Eq.subst
        (motive := Bool.rec (motive := fun _ => Prop) True False)
        (no.symm.trans ((sound actual expected).mpr h.left)) True.intro)))
    (fun yes => Iff.intro
      (fun evidence => And.intro ((sound actual expected).mp yes)
        ((mapped_cost_iff base total suffix).mp evidence))
      (fun evidence => (mapped_cost_iff base total suffix).mpr evidence.right))
    (sameReading actual expected) rfl

private theorem replay_step_iff {State : Type u} {Reading : Type v}
    (sameReading : Reading → Reading → Bool)
    (sound : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (expected : Reading) (base total : Int) (suffix : State → Option Int)
    (result : Option (PProd State Reading)) :
    let runSuffix := fun (next : PProd State Reading) =>
      Bool.rec (motive := fun _ => Option Int) Option.none
        (Option.map base.add (suffix next.fst)) (sameReading next.snd expected)
    Iff (Eq (Option.casesOn (motive := fun _ => Option Int) result Option.none runSuffix)
      (Option.some total))
      (Exists (fun next : PProd State Reading =>
        And (Eq result (Option.some next))
          (And (Eq next.snd expected) (Exists (fun value =>
            And (Eq (suffix next.fst) (Option.some value)) (Eq total (base.add value))))))) :=
  let runSuffix := fun (next : PProd State Reading) =>
    Bool.rec (motive := fun _ => Option Int) Option.none
      (Option.map base.add (suffix next.fst)) (sameReading next.snd expected)
  let compatible := fun (next : PProd State Reading) => And (Eq next.snd expected)
    (Exists (fun value => And (Eq (suffix next.fst) (Option.some value)) (Eq total (base.add value))))
  Option.casesOn (motive := fun result =>
    Iff (Eq (Option.casesOn (motive := fun _ => Option Int) result Option.none runSuffix) (Option.some total))
      (Exists (fun next : PProd State Reading => And (Eq result (Option.some next)) (compatible next))))
    result
    (Iff.intro (fun evidence => False.elim (none_not_some total evidence))
      (fun h => h.elim (fun next evidence => False.elim (none_not_some next evidence.left))))
    (fun actual =>
      have h := continue_after_reading_iff sameReading sound actual.snd expected base total (suffix actual.fst)
      Iff.intro
        (fun evidence => Exists.intro actual (And.intro rfl (h.mp evidence)))
        (fun evidence => evidence.elim (fun witness good =>
          have equal : Eq actual witness := congrArg (fun someCandidate : Option (PProd State Reading) =>
            someCandidate.getD actual) good.left
          h.mpr (Eq.subst (motive := compatible) equal.symm good.right))))

/-- A replay returns the requested integer exactly on a legal run with the
    recorded readings and accumulated cost. -/
public theorem replayArchiveClock_correct_iff {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool)
    (sound : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (archive : List (PProd Action Reading)) (state : State) (total : Int) :
    Iff (Eq (replayArchiveClock step cost sameReading archive state) (Option.some total))
      (archiveHasClock step cost archive state total) :=
  List.rec (motive := fun entries => ∀ initial total,
    Iff (Eq (replayArchiveClock step cost sameReading entries initial) (Option.some total))
      (archiveHasClock step cost entries initial total))
    (fun _ total => Iff.intro
      (fun h => congrArg (fun x : Option Int => x.getD total) h.symm)
      (fun h => congrArg Option.some h.symm))
    (fun entry rest ih initial total =>
      have stepLaw := replay_step_iff sameReading sound entry.snd (cost initial entry.fst) total
        (replayArchiveClock step cost sameReading rest) (step initial entry.fst)
      Iff.intro
        (fun evidence => (stepLaw.mp evidence).elim (fun next good =>
          Exists.intro next (And.intro good.left (And.intro good.right.left
            (good.right.right.elim (fun suffix consistent =>
              Exists.intro suffix (And.intro ((ih next.fst suffix).mp consistent.left) consistent.right)))))))
        (fun evidence => stepLaw.mpr (evidence.elim (fun next good =>
          Exists.intro next (And.intro good.left (And.intro good.right.left
            (good.right.right.elim (fun suffix consistent =>
              Exists.intro suffix (And.intro ((ih next.fst suffix).mpr consistent.left) consistent.right)))))))))
    archive state total

private theorem correct_at_archive {Archive : Type u} {Cost : Type v}
    (replay : Archive → Nat → Option Cost) (archive : Archive) (starts : Nat) :
    let Correct := fun bound =>
      ∀ index cost, Nat.lt index bound → Eq (replay archive index) (Option.some cost) →
        Eq (recoverFiniteArchive replay bound archive) (Option.some cost)
    let Agrees := fun bound =>
      ∀ i j x y, Nat.lt i bound → Nat.lt j bound →
        Eq (replay archive i) (Option.some x) → Eq (replay archive j) (Option.some y) → Eq x y
    Agrees starts → Correct starts :=
  Nat.rec
    (motive := fun bound =>
      (∀ i j x y, Nat.lt i bound → Nat.lt j bound →
        Eq (replay archive i) (Option.some x) → Eq (replay archive j) (Option.some y) → Eq x y) →
      ∀ index cost, Nat.lt index bound → Eq (replay archive index) (Option.some cost) →
        Eq (recoverFiniteArchive replay bound archive) (Option.some cost))
    (fun _ index _ invalid _ => False.elim (Nat.not_succ_le_zero index invalid))
    (fun previous ih agrees index cost lt feasible =>
      let last := replay archive previous
      let earlier := recoverFiniteArchive replay previous archive
      have asksEarlier : Nat.lt index previous →
          Eq earlier (Option.some cost) :=
        fun ltEarly => ih
          (fun a b x y ha hb => agrees a b x y (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
          index cost ltEarly feasible
      have differsAtLast (missing : Eq last Option.none) (sameIndex : Nat.le previous index) : False :=
        let equalIndex := Nat.le_antisymm (Nat.le_of_succ_le_succ lt) sameIndex
        none_not_some cost
          (missing.symm.trans ((congrArg (replay archive) equalIndex.symm).trans feasible))
      Option.casesOn (motive := fun choice => Eq last choice →
        Eq (Option.casesOn (motive := fun _ => Option Cost) choice earlier Option.some) (Option.some cost))
        last
        (fun none => (Omega.Arithmetic.le_or_lt previous index).elim
          (fun sameIndex => False.elim (differsAtLast none sameIndex)) asksEarlier)
        (fun value some => congrArg Option.some
          (agrees previous index value cost (Nat.le_refl previous.succ) lt some feasible))
        rfl)
    starts

/-- The explicit finite replay decoder recovers every compatible clock exactly
    when all successful replays of each archive agree. -/
public theorem recoverFiniteArchive_correct_iff {Archive : Type u} {Cost : Type v}
    (replay : Archive → Nat → Option Cost) (starts : Nat) :
    Iff
      (∀ archive index cost, Nat.lt index starts → Eq (replay archive index) (Option.some cost) →
        Eq (recoverFiniteArchive replay starts archive) (Option.some cost))
      (∀ archive i j x y, Nat.lt i starts → Nat.lt j starts →
        Eq (replay archive i) (Option.some x) → Eq (replay archive j) (Option.some y) → Eq x y) :=
  Iff.intro
    (fun correct archive i j x y hi hj hx hy =>
      congrArg (fun value : Option Cost => value.getD x)
        ((correct archive i x hi hx).symm.trans (correct archive j y hj hy)))
    (fun agreed archive => correct_at_archive replay archive starts (agreed archive))

end Omega.Computability
