/- GID: D5/S0/Computability/WordNetwork/HeadReadLatency
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/HeadReadLatency
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A distant input cell cannot affect an earlier single-head termination decision. -/

import D5.S0.Rewriting.TypedSKCheckNetwork
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.HeadReadLatency

private def cell (words : List Word) (i : Nat) : Word := words[i]?.getD 0

private theorem scan_cell (t : Tape) : t.scan = cell t.right 0 := by
  change t.right.headD 0 = cell t.right 0
  cases t.right <;> rfl

private theorem cell_tail (words : List Word) (i : Nat) :
    cell words.tail i = cell words (i + 1) := by
  cases words <;> rfl

private theorem cell_zero (w : Word) (words : List Word) :
    cell (w :: words) 0 = w := rfl

private theorem cell_succ (w : Word) (words : List Word) (i : Nat) :
    cell (w :: words) (i + 1) = cell words i := rfl

/-- The same control state and the same symbols strictly closer than the given
distance. Relative to the head, left index zero has distance one and
right index zero has distance zero. The unrepresented exterior is blank. -/
structure Agree (distance : Nat) (a b : Config) : Prop where
  state : a.state = b.state
  left : ∀ i, i + 1 < distance → cell a.tape.left i = cell b.tape.left i
  right : ∀ i, i < distance → cell a.tape.right i = cell b.tape.right i

private theorem Agree.restrict {distance smaller : Nat} {a b : Config}
    (h : Agree distance a b) (bound : smaller ≤ distance) : Agree smaller a b :=
  ⟨h.state, fun i hi => h.left i (by omega), fun i hi => h.right i (by omega)⟩

private theorem update_agree {distance : Nat} {a b : Config}
    (same : Agree (distance + 1) a b) (written : Fin 4) (move : Direction) (q : Word) :
    Agree distance ⟨q, a.tape.update written move⟩ ⟨q, b.tape.update written move⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    cases move with
    | stay => exact same.left i (by omega)
    | left =>
      simp only [Tape.update, cell_tail]
      exact same.left (i + 1) (by omega)
    | right =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [Tape.update, cell_succ]
        exact same.left i (by omega)
  · intro i hi
    cases move with
    | stay =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [Tape.update, cell_succ, cell_tail]
        exact same.right (i + 1) (by omega)
    | left =>
      cases i with
      | zero =>
        change a.tape.left.headD 0 = b.tape.left.headD 0
        exact (scan_cell ⟨[], a.tape.left⟩).trans
          ((same.left 0 (by omega)).trans (scan_cell ⟨[], b.tape.left⟩).symm)
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [Tape.update, cell_succ, cell_tail]
          exact same.right (i + 1) (by omega)
    | right =>
      simp only [Tape.update, cell_tail]
      exact same.right (i + 1) (by omega)

/-- The externally sampled termination port keeps the halt decision, fault,
or exhaustion. The complete terminal tape is unavailable through this port. -/
def observation {states : Nat} (p : Program states) (fuel : Nat) (c : Config) :
    Option (Fault ⊕ Bool) :=
  (run p fuel c).map (Sum.map id Prod.fst)

/-- At most the first fuel scans can affect the termination port. In particular,
a first differing cell at distance d cannot affect the first d ticks. -/
theorem observation_eq {states : Nat} (p : Program states) (fuel : Nat) (a b : Config)
    (same : Agree fuel a b) : observation p fuel a = observation p fuel b := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨q, a⟩
    rcases b with ⟨other, b⟩
    have state : q = other := same.state
    subst other
    have scan : a.scan = b.scan :=
      (scan_cell a).trans ((same.right 0 (by omega)).trans (scan_cell b).symm)
    by_cases stateValid : q.val < states
    · by_cases symbolValid : b.scan.val < 4
      · simp only [observation, run, tick, scan, stateValid, symbolValid, dite_true]
        cases p.rom[q.val][b.scan.val] with
        | halt answer => rfl
        | move write direction next =>
          exact ih _ _ (update_agree same write direction
            ⟨next.val, Nat.lt_of_lt_of_le next.isLt p.fits⟩)
      · simp [observation, run, tick, scan, stateValid, symbolValid]
    · simp [observation, run, tick, stateValid]

private theorem terminal_unique {states : Nat} (p : Program states) (f g : Nat)
    (c : Config) (a b : Fault ⊕ Bool)
    (first : observation p f c = some a) (second : observation p g c = some b) : a = b := by
  induction f generalizing g c with
  | zero => cases first
  | succ f ih =>
    cases g with
    | zero => cases second
    | succ g =>
      cases step : tick p c with
      | next c' =>
        exact ih g c' (by simpa only [observation, run, step] using first)
          (by simpa only [observation, run, step] using second)
      | halt decision tape =>
        simp only [observation, run, step, Option.map_some, Option.some.injEq] at first second
        exact first.symm.trans second
      | invalid fault =>
        simp only [observation, run, step, Option.map_some, Option.some.injEq] at first second
        exact first.symm.trans second

open _root_.D5.S0.Rewriting.TypedSK (Ty Term)
open _root_.D5.S0.Rewriting.TypedSKCodec (Bits Token putToken putTokens tyTokens termTokens contextTokens encodeInput
  checkInput checkInput_encodeInput)
open _root_.D5.S0.Rewriting.TypedSKCheckNetwork (network checker_network_total)

private def sampleContext (n : Nat) : List Ty :=
  [.arr (.atom 0) (.atom 0), .atom 0, .atom n]

/-- Two variable lookups followed by application, with a typeable result. -/
def acceptedInput (n : Nat) : Bits := encodeInput (sampleContext n) (.app (.var 0) (.var 1))

/-- The same context and the opposite lookup order, applying an atom as a function. -/
def rejectedInput (n : Nat) : Bits := encodeInput (sampleContext n) (.app (.var 1) (.var 0))

private def commonPrefix (n : Nat) : Bits :=
  [true, true, false, false, false, false] ++ List.replicate n true ++
  [false, true, true, true, false, false, false, false, true, true, true,
   false, false, false, false, false, false, false, false, false, false, true,
   true, true, true, false, true, false]

private theorem prefix_length (n : Nat) : (commonPrefix n).length = n + 34 := by
  simp [commonPrefix] <;> omega

private theorem atom_code (n : Nat) (tail : Bits) :
    putToken (.atom n) tail =
      false :: false :: false :: (List.replicate n true ++ false :: tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false :: false :: false :: true :: (putToken (.atom n) tail).drop 3 = _
    rw [ih]
    rfl

private theorem accepted_prefix (n : Nat) :
    acceptedInput n = commonPrefix n ++ [false, false, true, false, true, false, true, false, true] := by
  simp only [acceptedInput, encodeInput, sampleContext, contextTokens, termTokens, tyTokens,
    List.nil_append, List.cons_append, List.append_assoc, putTokens]
  rw [atom_code n]
  simp only [putToken, commonPrefix, List.nil_append, List.cons_append, List.append_assoc] <;> rfl

private theorem rejected_prefix (n : Nat) :
    rejectedInput n = commonPrefix n ++ [true, false, false, true, false, false, true, false, true] := by
  simp only [rejectedInput, encodeInput, sampleContext, contextTokens, termTokens, tyTokens,
    List.nil_append, List.cons_append, List.append_assoc, putTokens]
  rw [atom_code n]
  simp only [putToken, commonPrefix, List.nil_append, List.cons_append, List.append_assoc] <;> rfl

private theorem cell_prefix (common first second : List Word) (i : Nat) (h : i < common.length) :
    cell (common ++ first) i = cell (common ++ second) i := by
  induction common generalizing i with
  | nil => simp at h
  | cons w common ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

private theorem initial_agree (n : Nat) :
    Agree (n + 34) (initial network (acceptedInput n)) (initial network (rejectedInput n)) := by
  rw [accepted_prefix, rejected_prefix]
  refine ⟨rfl, fun _ _ => rfl, ?_⟩
  intro i hi
  simp only [initial, List.map_append]
  apply cell_prefix
  simpa only [List.length_map, prefix_length] using hi

private theorem checker_answers (n : Nat) :
    (∃ fuel, observation network fuel (initial network (acceptedInput n)) = some (.inr true)) ∧
    (∃ fuel, observation network fuel (initial network (rejectedInput n)) = some (.inr false)) := by
  have accepted : checkInput (acceptedInput n) = .accepted (.atom 0) := by
    rw [acceptedInput, checkInput_encodeInput]
    rfl
  have rejected : checkInput (rejectedInput n) = .rejected := by
    rw [rejectedInput, checkInput_encodeInput]
    rfl
  constructor
  · obtain ⟨_, fuel, _, _, _, _, h, _, _⟩ := checker_network_total (acceptedInput n)
    rw [accepted] at h
    exact ⟨fuel, by simp [observation, h]⟩
  · obtain ⟨_, fuel, _, _, _, _, h, _, _⟩ := checker_network_total (rejectedInput n)
    rw [rejected] at h
    exact ⟨fuel, by simp [observation, h]⟩

/-- Each input of this equal-length family needs at least input length minus
eight physical ticks, counting the terminal scan. The first differing cell
is nine cells before the end when measured from raw index zero. -/
theorem checker_tail_latency (n : Nat) :
    (acceptedInput n).length = n + 43 ∧ (rejectedInput n).length = n + 43 ∧
    (acceptedInput n)[n + 34]? = some false ∧ (rejectedInput n)[n + 34]? = some true ∧
    Agree (n + 34) (initial network (acceptedInput n)) (initial network (rejectedInput n)) ∧
    (∃ fuel, observation network fuel (initial network (acceptedInput n)) = some (.inr true)) ∧
    (∃ fuel, observation network fuel (initial network (rejectedInput n)) = some (.inr false)) ∧
    (∀ fuel, fuel ≤ n + 34 →
      observation network fuel (initial network (acceptedInput n)) = none ∧
      observation network fuel (initial network (rejectedInput n)) = none) := by
  obtain ⟨first, second⟩ := checker_answers n
  refine ⟨?_, ?_, ?_, ?_, initial_agree n, first, second, ?_⟩
  · simp [accepted_prefix, prefix_length]
  · simp [rejected_prefix, prefix_length]
  · rw [accepted_prefix, List.getElem?_append_right (by simp [prefix_length]), prefix_length]
    simp
  · rw [rejected_prefix, List.getElem?_append_right (by simp [prefix_length]), prefix_length]
    simp
  · intro fuel bound
    let a := initial network (acceptedInput n)
    let b := initial network (rejectedInput n)
    have equal := observation_eq network fuel a b ((initial_agree n).restrict bound)
    change observation network fuel a = none ∧ observation network fuel b = none
    cases ha : observation network fuel a with
    | none => exact ⟨rfl, equal.symm.trans ha⟩
    | some result =>
      obtain ⟨fa, first⟩ := first
      obtain ⟨fb, second⟩ := second
      have hb : observation network fuel b = some result := equal.symm.trans ha
      have same := (terminal_unique network fuel fa a result _ ha first).symm.trans
        (terminal_unique network fuel fb b result _ hb second)
      exact False.elim (Bool.noConfusion (Sum.inr.inj same))

end D5.S0.Computability.WordNetwork.HeadReadLatency
