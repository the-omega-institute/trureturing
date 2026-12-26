/- GID: D5/S0/Computability/WordNetwork/BiTagPhases
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagPhases
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count marked-symbol indexing and parity-based restoration for the literal six-state bi-tag table. -/

import D5.S0.Computability.WordNetwork.Simulation
import Lean.Elab.Tactic.Omega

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

/-- In u1, the leftward indexing pass changes the consecutive green
symbols to binary zero and stops scanning the next boundary cell. -/
theorem index_left (n : Nat) (boundary : Complexity.Symbol)
    (left right : List Complexity.Symbol) :
    afterMoves (n + 1) ⟨0, ⟨List.replicate n g ++ boundary :: left, g :: right⟩⟩ =
      some ⟨0, ⟨left, boundary :: (List.replicate (n + 1) b ++ right)⟩⟩ := by
  induction n generalizing right with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (a := g), List.replicate_succ' (a := b), List.append_assoc]
    exact ih (b :: right)

/-- In u2, each zero is marked green while scanning right. The next cell
after the run is left for the instruction selection at the boundary. -/
theorem index_right (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves n ⟨1, ⟨left, List.replicate n b ++ right⟩⟩ =
      some ⟨1, ⟨List.replicate n g ++ left, right⟩⟩ := by
  induction n generalizing left with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (a := b), List.replicate_succ' (a := g), List.append_assoc]
    exact ih (g :: left)

/-- Consume one data bit against the next separator after a green block.
The returning pass changes the traversed block back to green and the
separator records the used index as a blank. -/
theorem index_one_divider (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves (2 * n + 3) ⟨0, ⟨List.replicate n g ++ sep :: left, b :: right⟩⟩ =
      some ⟨0, ⟨g :: (List.replicate n g ++ .blank :: left), right⟩⟩ := by
  cases n with
  | zero => rfl
  | succ n =>
    have start :
        afterMoves 1 ⟨0, ⟨List.replicate (n + 1) g ++ sep :: left, b :: right⟩⟩ =
          some ⟨0, ⟨List.replicate n g ++ sep :: left, g :: g :: right⟩⟩ := rfl
    have across := index_left n sep left (g :: right)
    have turn :
        afterMoves 1 ⟨0, ⟨left, sep :: (List.replicate (n + 1) b ++ g :: right)⟩⟩ =
          some ⟨1, ⟨.blank :: left, List.replicate (n + 1) b ++ g :: right⟩⟩ := rfl
    have back := index_right (n + 1) (.blank :: left) (g :: right)
    have done :
        afterMoves 1 ⟨1, ⟨List.replicate (n + 1) g ++ .blank :: left, g :: right⟩⟩ =
          some ⟨0, ⟨g :: (List.replicate (n + 1) g ++ .blank :: left), right⟩⟩ := rfl
    have trace := afterMoves_add start
      (afterMoves_add across (afterMoves_add turn (afterMoves_add back done)))
    have time : 1 + (n + 1 + (1 + (n + 1 + 1))) = 2 * (n + 1) + 3 := by omega
    simpa only [time] using trace

/-- Each pair of zeros restores two green symbols and returns from
the u5/u6 alternation to u5. -/
theorem restore_pairs (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves (n * 2) ⟨4, ⟨left, List.replicate (n * 2) b ++ right⟩⟩ =
      some ⟨4, ⟨List.replicate (n * 2) g ++ left, right⟩⟩ := by
  induction n generalizing left with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul]
    have expandRight :
        List.replicate (n * 2 + 2) b ++ right = b :: b :: (List.replicate (n * 2) b ++ right) := by
      rfl
    have expandLeft :
        List.replicate (n * 2 + 2) g ++ left = List.replicate (n * 2) g ++ g :: g :: left := by
      rw [← List.replicate_append_replicate, List.append_assoc]
      rfl
    rw [expandRight, expandLeft, Nat.add_comm (n * 2) 2]
    have two : afterMoves 2 ⟨4, ⟨left, b :: b :: (List.replicate (n * 2) b ++ right)⟩⟩ =
        some ⟨4, ⟨g :: g :: left, List.replicate (n * 2) b ++ right⟩⟩ := rfl
    exact afterMoves_add two (ih (g :: g :: left))

/-- After an odd zero block, restoration recognizes the delimiter in u6
and places the head one cell to its right in u1. -/
theorem restore_delimiter (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves (n * 2 + 2) ⟨4, ⟨left, List.replicate (n * 2) b ++ b :: sep :: right⟩⟩ =
      some ⟨0, ⟨g :: g :: (List.replicate (n * 2) g ++ left), right⟩⟩ := by
  have tail : afterMoves 2 ⟨4, ⟨List.replicate (n * 2) g ++ left, b :: sep :: right⟩⟩ =
      some ⟨0, ⟨g :: g :: (List.replicate (n * 2) g ++ left), right⟩⟩ := rfl
  exact afterMoves_add (restore_pairs n left (b :: sep :: right)) tail

private def evenBlocks (bit : Complexity.Symbol) (ns : List Nat)
    (right : List Complexity.Symbol) : List Complexity.Symbol :=
  match ns with
  | [] => right
  | n :: rest => List.replicate (n * 2) bit ++ sep :: evenBlocks bit rest right

private def restoredLeft (ns : List Nat) (left : List Complexity.Symbol) :
    List Complexity.Symbol :=
  match ns with
  | [] => left
  | n :: rest => restoredLeft rest (sep :: (List.replicate (n * 2) g ++ left))

private def evenFuel : List Nat → Nat
  | [] => 0
  | n :: rest => n * 2 + 1 + evenFuel rest

private theorem restore_even (ns : List Nat) (left right : List Complexity.Symbol) :
    afterMoves (evenFuel ns) ⟨4, ⟨left, evenBlocks b ns right⟩⟩ =
      some ⟨4, ⟨restoredLeft ns left, right⟩⟩ := by
  induction ns generalizing left with
  | nil => rfl
  | cons n ns ih =>
    have through := restore_pairs n left (sep :: evenBlocks b ns right)
    have divider :
        afterMoves 1 ⟨4, ⟨List.replicate (n * 2) g ++ left, sep :: evenBlocks b ns right⟩⟩ =
          some ⟨4, ⟨sep :: (List.replicate (n * 2) g ++ left), evenBlocks b ns right⟩⟩ := rfl
    exact afterMoves_add (afterMoves_add through divider)
      (ih (sep :: (List.replicate (n * 2) g ++ left)))

/-- An arbitrary list of even production blocks is restored before the
odd delimiter switches the actual table back to u1. -/
theorem restore_production_prefix (ns : List Nat) (n : Nat)
    (left right : List Complexity.Symbol) :
    afterMoves (evenFuel ns + (n * 2 + 2))
        ⟨4, ⟨left, evenBlocks b ns (List.replicate (n * 2) b ++ b :: sep :: right)⟩⟩ =
      some ⟨0, ⟨g :: g :: (List.replicate (n * 2) g ++ restoredLeft ns left), right⟩⟩ :=
  afterMoves_add (restore_even _ _ _) (restore_delimiter _ _ _)

private def printLeftStart (symbols left : List Complexity.Symbol) (boundary : Complexity.Symbol)
    (right : List Complexity.Symbol) : Configuration :=
  match symbols with
  | [] => ⟨2, ⟨left, boundary :: right⟩⟩
  | a :: rest => ⟨2, ⟨rest ++ boundary :: left, a :: right⟩⟩

private def printLeftLetter : Complexity.Symbol → Complexity.Symbol
  | .blank => sep
  | _ => b

/-- The u3 leftward pass restores temporarily blank delimiters and marks
the green bits. Its next instruction observes the first boundary cell. -/
theorem print_left_prefix (symbols left : List Complexity.Symbol) (boundary : Complexity.Symbol)
    (right : List Complexity.Symbol)
    (scannable : ∀ a ∈ symbols, a = g ∨ a = .blank) :
    afterMoves symbols.length (printLeftStart symbols left boundary right) =
      some ⟨2, ⟨left, boundary :: (symbols.reverse.map printLeftLetter ++ right)⟩⟩ := by
  induction symbols generalizing right with
  | nil => rfl
  | cons a rest ih =>
    have next : Complexity.step biTagReference (printLeftStart (a :: rest) left boundary right) =
        .inr (printLeftStart rest left boundary (printLeftLetter a :: right)) := by
      have ha := scannable a (by simp)
      rcases ha with rfl | rfl <;> cases rest <;> rfl
    rw [List.length_cons, afterMoves, next]
    have tail := ih (printLeftLetter a :: right)
      (fun x hx => scannable x (List.mem_cons_of_mem a hx))
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using tail

/-- The special second-letter length has residue five, but it is
strictly below the genuine terminal marker even for the largest letter. -/
theorem special_letter_lt_terminal {q h : Nat} (a : Fin q) :
    8 * h * q + 8 * a.val + 5 < 8 * q * (h + 1) + 5 := by
  have hlt := a.isLt
  have hmul : 8 * h * q = 8 * q * h := by
    simp only [Nat.mul_assoc, Nat.mul_comm h q]
  have expand : 8 * q * (h + 1) = 8 * q * h + 8 * q := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hmul, expand]
  omega

end D5.S0.Computability.WordNetwork.BiTagPhases
