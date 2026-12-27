/- GID: D5/S0/Computability/WordNetwork/BiTagPhasePrimitives
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagPhasePrimitives
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count continuing moves and represent synchronized bi-tag configurations. -/

import D5.S0.Computability.WordNetwork.Simulation
import D5.S0.Computability.BinaryMachine.TapeEquiv
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagPhases

open BiTagInput

abbrev Configuration := Complexity.Config biTagReference

/-- Follow exactly the requested number of continuing transitions. This
fails if a halting instruction is encountered within those transitions. -/
def afterMoves : Nat → Configuration → Option Configuration
  | 0, c => some c
  | n + 1, c =>
    match Complexity.step biTagReference c with
    | .inl _ => none
    | .inr next => afterMoves n next

theorem afterMoves_add {m n : Nat} {c middle last : Configuration}
    (first : afterMoves m c = some middle) (second : afterMoves n middle = some last) :
    afterMoves (m + n) c = some last := by
  induction m generalizing c with
  | zero =>
    have heq : c = middle := Option.some.inj first
    subst c
    simpa using second
  | succ m ih =>
    cases hs : Complexity.step biTagReference c with
    | inl result => simp [afterMoves, hs] at first
    | inr next =>
      rw [Nat.succ_add, afterMoves, hs]
      exact ih (by simpa [afterMoves, hs] using first)

/-- Every successful counted continuation leaves later observations unchanged
when used as a prefix of a run. -/
theorem run_after_moves {n : Nat} {c next : Configuration} (fuel : Nat)
    (h : afterMoves n c = some next) :
    Complexity.run biTagReference (n + fuel) c = Complexity.run biTagReference fuel next := by
  induction n generalizing c with
  | zero =>
    have hc : c = next := Option.some.inj h
    subst c
    simp
  | succ n ih =>
    rw [Nat.succ_add, Complexity.run_succ]
    cases hs : Complexity.step biTagReference c with
    | inl result => simp [afterMoves, hs] at h
    | inr nextState => exact ih (by simpa [afterMoves, hs] using h)

/-- A certified prefix of continuing moves cannot already have halted. -/
theorem run_none_before {n fuel : Nat} {c next : Configuration}
    (h : afterMoves n c = some next) (le : fuel ≤ n) :
    Complexity.run biTagReference fuel c = none := by
  have completes : Complexity.run biTagReference n c = none := by
    simpa [Complexity.run] using (run_after_moves 0 h)
  cases hv : Complexity.run biTagReference fuel c with
  | none => rfl
  | some observation =>
    have hall := Complexity.run_add biTagReference fuel (n - fuel) c observation hv
    rw [Nat.add_sub_of_le le, completes] at hall
    cases hall

def ConfigEquivalent (a b : Configuration) : Prop :=
  a.state = b.state ∧ a.tape.Equivalent b.tape

private theorem step_equivalent {a b c : Configuration}
    (h : ConfigEquivalent a b) (hs : Complexity.step biTagReference a = .inr c) :
    ∃ d, Complexity.step biTagReference b = .inr d ∧ ConfigEquivalent c d := by
  rcases a with ⟨qa, ta⟩
  rcases b with ⟨qb, tb⟩
  rcases h with ⟨same, tape⟩
  change qa = qb at same
  subst qb
  change ta.Equivalent tb at tape
  simp only [Complexity.step] at hs ⊢
  rw [← tape.read]
  cases op : biTagReference.code qa ta.read with
  | halt flag => simp [op] at hs
  | step letter direction next =>
    simp only [op, Sum.inr.injEq] at hs
    subst c
    exact ⟨⟨next, (tb.write letter).move direction⟩, rfl, rfl, (tape.write letter).move direction⟩

/-- The same finite continuing path exists on equivalent tapes. Each
configuration agrees at every tape offset, regardless of exterior blanks. -/
theorem afterMoves_equivalent {n : Nat} {a b c : Configuration}
    (h : ConfigEquivalent a b) (run : afterMoves n a = some c) :
    ∃ d, afterMoves n b = some d ∧ ConfigEquivalent c d := by
  induction n generalizing a b with
  | zero =>
    have eq : a = c := Option.some.inj run
    subst a
    exact ⟨b, rfl, h⟩
  | succ n ih =>
    cases step : Complexity.step biTagReference a with
    | inl result => simp [afterMoves, step] at run
    | inr a' =>
      have rest : afterMoves n a' = some c := by simpa only [afterMoves, step] using run
      obtain ⟨b', hstep, same⟩ := step_equivalent h step
      obtain ⟨d, hr, reply⟩ := ih same rest
      exact ⟨d, by simpa only [afterMoves, hstep] using hr, reply⟩

/-- A letter on the left of the source tag is ordinary or still has the
extended second-letter encoding. Either form denotes the same letter. -/
def beforeBlock {q : Nat} (h : Nat) (letter : Fin q × Bool) : List Complexity.Symbol :=
  if letter.2 then List.replicate (8 * h * q + 8 * letter.1.val + 5) b ++ [sep]
  else aData letter.1

def synchronizedConfig {q h : Nat} (p : Input q h)
    (before : List (Fin q × Bool)) (spacers : Nat) : Configuration :=
  ⟨biTagReference.start,
    ⟨(productionTape p ++ List.replicate (2 * spacers) g).reverse,
      before.flatMap (beforeBlock h) ++ eData q p.tag ++ p.afterTag.flatMap aData ++ [b]⟩⟩

/-- A synchronized tape carries the original production table and an even
spacer. The prefix before the tag may contain extended letters. The suffix
after the tag uses the ordinary encoding. -/
def Synchronized {q h : Nat} (p : Input q h) (c : Configuration) : Prop :=
  ∃ before spacers, before.map Prod.fst = p.beforeTag ∧
    ConfigEquivalent c (synchronizedConfig p before spacers)

/-- The actual loader gives a synchronized tape using ordinary letter blocks. -/
theorem load_synchronized {q h : Nat} (p : Input q h) : Synchronized p (load p) := by
  refine ⟨p.beforeTag.map (fun a => (a, false)), p.spacerBlocks, ?_, ?_⟩
  · simp [List.map_map, Function.comp_def]
  · have ordinary (letters : List (Fin q)) :
        (letters.map (fun a => (a, false))).flatMap (beforeBlock h) = letters.flatMap aData := by
      induction letters with
      | nil => rfl
      | cons a tail ih => simp [beforeBlock, ih]
    have eq : load p = synchronizedConfig p (p.beforeTag.map fun a => (a, false)) p.spacerBlocks := by
      simp only [load, synchronizedConfig, dataTape, ordinary]
    rw [← eq]
    exact ⟨rfl, Complexity.Tape.Equivalent.refl _⟩


end D5.S0.Computability.WordNetwork.BiTagPhases
