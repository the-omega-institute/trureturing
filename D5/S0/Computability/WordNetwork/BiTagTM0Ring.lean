/- GID: D5/S0/Computability/WordNetwork/BiTagTM0Ring
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.TuringMachine.PostTuringMachine]
   utility: none
   digest: Explicit finite tables for clockwise simulation of TM0 tape operations. -/

import D5.S0.Computability.WordNetwork.BiTagClockwise
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S0.Computability.WordNetwork.BiTagTM0Ring

open Turing

/-- A finite representative of the two blank-extended sides of a TM0 tape.
Both lists start at the nearest neighbor. -/
structure TapeLists (Γ : Type) where
  left : List Γ
  head : Γ
  right : List Γ

def TapeLists.load (blank : Γ) : List Γ → TapeLists Γ
  | [] => ⟨[], blank, []⟩
  | a :: rest => ⟨[], a, rest⟩

def TapeLists.denote [Inhabited Γ] (t : TapeLists Γ) : Turing.Tape Γ :=
  ⟨t.head, ListBlank.mk t.left, ListBlank.mk t.right⟩

def TapeLists.act (blank : Γ) (t : TapeLists Γ) : TM0.Stmt Γ → TapeLists Γ
  | .write a => { t with head := a }
  | .move .left =>
    match t.left with
    | [] => ⟨[], blank, t.head :: t.right⟩
    | a :: rest => ⟨rest, a, t.head :: t.right⟩
  | .move .right =>
    match t.right with
    | [] => ⟨t.head :: t.left, blank, []⟩
    | a :: rest => ⟨t.head :: t.left, a, rest⟩

private theorem denote_load [Inhabited Γ] (input : List Γ) :
    (TapeLists.load default input).denote = Turing.Tape.mk₁ input := by
  cases input <;>
    simp [TapeLists.load, TapeLists.denote, Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk']

private theorem denote_act [Inhabited Γ] (t : TapeLists Γ) (s : TM0.Stmt Γ) :
    (t.act default s).denote = match s with
      | .write a => t.denote.write a
      | .move d => t.denote.move d := by
  rcases t with ⟨left, head, right⟩
  cases s with
  | write a => rfl
  | move dir =>
    cases dir
    · cases left <;> simp [TapeLists.act, TapeLists.denote, Turing.Tape.move]
    · cases right <;> simp [TapeLists.act, TapeLists.denote, Turing.Tape.move]

abbrev Source (Γ Q : Type) := Q → Γ → Option (Q × TM0.Stmt Γ)

inductive Plain (Γ : Type) where
  | cell (value : Γ)
  | leftEdge
  | rightEdge

inductive Letter (Γ : Type) where
  | plain (value : Plain Γ)
  | head (value : Γ)
  | output (value : Γ)
  | hole

/-- The carrying phase delays the ordinary letters by one cell until
it returns to the unique hole. -/
inductive Worker (Γ Q : Type) where
  | scan (state : Q)
  | markRight (state : Q)
  | carry (state : Q) (pending : Plain Γ)
  | dead

inductive Instruction (Γ Q : Type) where
  | one (a : Letter Γ) (next : Option (Worker Γ Q))
  | two (a b : Letter Γ) (next : Option (Worker Γ Q))

/-- Each line writes one or two letters, then advances clockwise. The
only instruction with no next worker emits an output marker. -/
def instruction (blank : Γ) (M : Source Γ Q) :
    Worker Γ Q → Letter Γ → Instruction Γ Q
  | .scan q, .head a =>
    match M q a with
    | none => .one (.output a) none
    | some (q', .write b) => .one (.head b) (some (.scan q'))
    | some (q', .move .right) => .one (.plain (.cell a)) (some (.markRight q'))
    | some (q', .move .left) => .one .hole (some (.carry q' (.cell a)))
  | .scan q, .plain a => .one (.plain a) (some (.scan q))
  | .markRight q, .plain (.cell a) => .one (.head a) (some (.scan q))
  | .markRight q, .plain .rightEdge =>
    .two (.head blank) (.plain .rightEdge) (some (.scan q))
  | .carry q pending, .plain a => .one (.plain pending) (some (.carry q a))
  | .carry q (.cell a), .hole => .one (.head a) (some (.scan q))
  | .carry q .leftEdge, .hole =>
    .two (.plain .leftEdge) (.head blank) (some (.scan q))
  | _, a => .one a (some .dead)

private def plainRepr : Plain Γ ≃ Γ ⊕ (Fin 1 ⊕ Fin 1) where
  toFun
    | .cell a => .inl a
    | .leftEdge => .inr (.inl 0)
    | .rightEdge => .inr (.inr 0)
  invFun
    | .inl a => .cell a
    | .inr (.inl _) => .leftEdge
    | .inr (.inr _) => .rightEdge
  left_inv p := by cases p <;> rfl
  right_inv p := by
    rcases p with a | (i | i)
    · rfl
    · rw [Subsingleton.elim i 0] <;> rfl
    · rw [Subsingleton.elim i 0] <;> rfl

private def letterRepr : Letter Γ ≃ Plain Γ ⊕ (Γ ⊕ (Γ ⊕ Fin 1)) where
  toFun
    | .plain p => .inl p
    | .head a => .inr (.inl a)
    | .output a => .inr (.inr (.inl a))
    | .hole => .inr (.inr (.inr 0))
  invFun
    | .inl p => .plain p
    | .inr (.inl a) => .head a
    | .inr (.inr (.inl a)) => .output a
    | .inr (.inr (.inr _)) => .hole
  left_inv a := by cases a <;> rfl
  right_inv a := by
    rcases a with p | (a | (a | i))
    · rfl
    · rfl
    · rfl
    · rw [Subsingleton.elim i 0] <;> rfl

private def workerRepr : Worker Γ Q ≃ (Q × (Fin 1 ⊕ (Fin 1 ⊕ Plain Γ))) ⊕ Fin 1 where
  toFun
    | .scan q => .inl (q, .inl 0)
    | .markRight q => .inl (q, .inr (.inl 0))
    | .carry q a => .inl (q, .inr (.inr a))
    | .dead => .inr 0
  invFun
    | .inl (q, .inl _) => .scan q
    | .inl (q, .inr (.inl _)) => .markRight q
    | .inl (q, .inr (.inr a)) => .carry q a
    | .inr _ => .dead
  left_inv w := by cases w <;> rfl
  right_inv w := by
    rcases w with ⟨q, i | (i | p)⟩ | i
    · rw [Subsingleton.elim i 0] <;> rfl
    · rw [Subsingleton.elim i 0] <;> rfl
    · rfl
    · rw [Subsingleton.elim i 0] <;> rfl

private def plainIndex (g : Nat) : Plain (Fin g) ≃ Fin (g + (1 + 1)) :=
  plainRepr.trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

def letters (g : Nat) : Nat := (g + (1 + 1)) + (g + (g + 1))

/-- The numbering uses explicit sums and products of finite indices. -/
def letterIndex (g : Nat) : Letter (Fin g) ≃ Fin (letters g) :=
  letterRepr.trans ((Equiv.sumCongr (plainIndex g)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv)

def controls (g k : Nat) : Nat := k * (1 + (1 + (g + (1 + 1))))

def workerIndex (g k : Nat) : Worker (Fin g) (Fin k) ≃ Fin (controls g k + 1) :=
  workerRepr.trans ((Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl _)
      ((Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr (Equiv.refl _) (plainIndex g)).trans finSumFinEquiv)).trans
          finSumFinEquiv)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv)

def stateIndex (g k : Nat) : Option (Worker (Fin g) (Fin k)) → Fin (controls g k + 2)
  | none => BiTagClockwise.terminal (controls g k)
  | some w => (workerIndex g k w).castSucc

private def compileInstruction {g k : Nat} :
    Instruction (Fin g) (Fin k) → BiTagInput.Production (letters g) (controls g k + 2)
  | .one a next => .one (letterIndex g a) (stateIndex g k next)
  | .two a b next => .two (letterIndex g a) (letterIndex g b) (stateIndex g k next)

/-- One actual BiTagClockwise table for any numbered finite TM0 alphabet
and numbered finite control. The blank can have any index. -/
def table {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k)) :
    BiTagClockwise.Table (letters g) (controls g k) :=
  fun w a => compileInstruction
    (instruction blank M ((workerIndex g k).symm w) ((letterIndex g).symm a))

/-- Transport a TM0 table using supplied executable numberings. Moves keep
their direction and writes use the supplied alphabet index. -/
def numberSource {g k : Nat} (alphabet : Γ ≃ Fin g) (states : Q ≃ Fin k)
    (M : Source Γ Q) : Source (Fin g) (Fin k) :=
  fun q a => (M (states.symm q) (alphabet.symm a)).map fun (q', op) =>
    (states q', match op with
      | .move d => .move d
      | .write b => .write (alphabet b))

def compile {g k : Nat} (alphabet : Γ ≃ Fin g) (states : Q ≃ Fin k)
    (blank : Γ) (M : Source Γ Q) : BiTagClockwise.Table (letters g) (controls g k) :=
  table (alphabet blank) (numberSource alphabet states M)

private def cells (xs : List Γ) : List (Plain Γ) := xs.map Plain.cell
private def ordinary (xs : List (Plain Γ)) : List (Letter Γ) := xs.map Letter.plain

private def neighbors (t : TapeLists Γ) : List (Plain Γ) :=
  cells t.right ++ [.rightEdge, .leftEdge] ++ cells t.left.reverse

def encodeConfig {g k : Nat} (q : Fin k) (t : TapeLists (Fin g)) :
    BiTagClockwise.Config (letters g) (controls g k) :=
  ⟨stateIndex g k (some (.scan q)), letterIndex g (.head t.head),
    (ordinary (neighbors t)).map (letterIndex g)⟩

/-- Initial values depend only on the tape input and the source start state. -/
def load {g k : Nat} (blank : Fin g) (start : Fin k) (input : List (Fin g)) :
    BiTagClockwise.Config (letters g) (controls g k) :=
  encodeConfig start (TapeLists.load blank input)

abbrev Ring (Γ Q : Type) := Option (Worker Γ Q) × List (Letter Γ)

def sync (q : Q) (t : TapeLists Γ) : Ring Γ Q :=
  (some (.scan q), .head t.head :: ordinary (neighbors t))

def encodeRing {g k : Nat} :
    Ring (Fin g) (Fin k) → Option (BiTagClockwise.Config (letters g) (controls g k))
  | (_, []) => none
  | (w, a :: rest) => some ⟨stateIndex g k w, letterIndex g a, rest.map (letterIndex g)⟩

private theorem encode_sync {g k : Nat} (q : Fin k) (t : TapeLists (Fin g)) :
    encodeRing (sync q t) = some (encodeConfig q t) :=
  rfl

def tick (blank : Γ) (M : Source Γ Q) : Ring Γ Q → Option (Ring Γ Q)
  | (some w, a :: rest) =>
    match instruction blank M w a with
    | .one a next => some (next, rest ++ [a])
    | .two a b next => some (next, rest ++ [a, b])
  | _ => none

/-- Numbering gives exactly the same instruction in the executable table. -/
private theorem tick_table {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k))
    (w : Worker (Fin g) (Fin k)) (a : Letter (Fin g)) (rest : List (Letter (Fin g))) :
    (tick blank M (some w, a :: rest)).bind encodeRing =
      some (BiTagClockwise.execute (rest.map (letterIndex g))
        (table blank M (workerIndex g k w) (letterIndex g a))) := by
  simp only [tick, table, Equiv.symm_apply_apply]
  cases instruction blank M w a <;> cases rest <;>
    simp only [compileInstruction, List.cons_append, Option.bind_some, encodeRing, List.map_cons,
      List.map_append, List.map_nil] <;> rfl

def ticks (blank : Γ) (M : Source Γ Q) : Nat → Ring Γ Q → Option (Ring Γ Q)
  | 0, r => some r
  | n + 1, r => (tick blank M r).bind (ticks blank M n)

private theorem ticks_add (blank : Γ) (M : Source Γ Q) (a b : Nat) (r : Ring Γ Q) :
    ticks blank M (a + b) r = (ticks blank M a r).bind (ticks blank M b) := by
  induction a generalizing r with
  | zero => rw [Nat.zero_add, ticks, Option.bind_some]
  | succ a ih =>
    rw [Nat.succ_add, ticks, ticks]
    cases h : tick blank M r <;> simp [ih]

private theorem after_ticks {blank : Γ} {M : Source Γ Q} {a b : Nat} {r s u : Ring Γ Q}
    (first : ticks blank M a r = some s) (second : ticks blank M b s = some u) :
    ticks blank M (a + b) r = some u := by
  rw [ticks_add, first]
  exact second

private theorem seek (blank : Γ) (M : Source Γ Q) (q : Q)
    (pending : List (Plain Γ)) (a : Γ) (seen : List (Letter Γ)) :
    ticks blank M pending.length (some (.scan q), ordinary pending ++ .head a :: seen) =
      some (some (.scan q), .head a :: (seen ++ ordinary pending)) := by
  induction pending generalizing seen with
  | nil => simp [ticks, ordinary]
  | cons p pending ih =>
    have rotated : (ordinary pending ++ .head a :: seen) ++ [.plain p] =
        ordinary pending ++ .head a :: (seen ++ [.plain p]) :=
      List.append_assoc (ordinary pending) (.head a :: seen) [.plain p]
    have joined : (seen ++ [.plain p]) ++ ordinary pending =
        seen ++ .plain p :: ordinary pending :=
      List.append_assoc seen [.plain p] (ordinary pending)
    change (some (some (.scan q), (ordinary pending ++ .head a :: seen) ++ [.plain p])).bind
      (ticks blank M pending.length) =
        some (some (.scan q), .head a :: (seen ++ .plain p :: ordinary pending))
    rw [Option.bind_some, rotated, ← joined]
    exact ih (seen ++ [.plain p])

private theorem carry_to_hole (blank : Γ) (M : Source Γ Q) (q : Q)
    (pending : List (Plain Γ)) (prev last : Plain Γ) (seen : List (Letter Γ)) :
    ticks blank M (pending.length + 1)
        (some (.carry q prev), ordinary pending ++ .plain last :: .hole :: seen) =
      some (some (.carry q last), .hole :: (seen ++ .plain prev :: ordinary pending)) := by
  induction pending generalizing prev seen with
  | nil => rfl
  | cons p pending ih =>
    have rotated : (ordinary pending ++ .plain last :: .hole :: seen) ++ [.plain prev] =
        ordinary pending ++ .plain last :: .hole :: (seen ++ [.plain prev]) :=
      List.append_assoc (ordinary pending) (.plain last :: .hole :: seen) [.plain prev]
    have joined : (seen ++ [.plain prev]) ++ ordinary (p :: pending) =
        seen ++ .plain prev :: ordinary (p :: pending) :=
      List.append_assoc seen [.plain prev] (ordinary (p :: pending))
    change (some (some (.carry q p),
      (ordinary pending ++ .plain last :: .hole :: seen) ++ [.plain prev])).bind
        (ticks blank M (pending.length + 1)) =
          some (some (.carry q last), .hole :: (seen ++ .plain prev :: ordinary (p :: pending)))
    rw [Option.bind_some, rotated, ← joined]
    exact ih p (seen ++ [.plain prev])

/-- In the empty-right case the boundary is advanced and the new blank
head is inserted immediately before it. -/
private theorem move_right_empty (blank : Γ) (M : Source Γ Q) (q q' : Q) (left : List Γ)
    (a : Γ) (h : M q a = some (q', .move .right)) :
    ticks blank M (2 + (cells (a :: left).reverse).length + 1)
      (sync q ⟨left, a, []⟩) = some (sync q' ⟨a :: left, blank, []⟩) := by
  let pending : List (Plain Γ) := .leftEdge :: cells (a :: left).reverse
  have start : ticks blank M 2 (sync q ⟨left, a, []⟩) =
      some (some (.scan q'), ordinary pending ++ [.head blank, .plain .rightEdge]) := by
    simp [ticks, tick, sync, neighbors, cells, ordinary, instruction, h, pending,
      List.reverse_cons, List.map_append, List.append_assoc]
  have resumed := after_ticks start
    (seek blank M q' pending blank [.plain .rightEdge])
  simpa [pending, sync, neighbors, cells, ordinary, List.map_append, List.append_assoc,
    Nat.add_assoc] using resumed

private theorem move_right_cell (blank : Γ) (M : Source Γ Q) (q q' : Q) (left : List Γ)
    (a b : Γ) (right : List Γ) (h : M q a = some (q', .move .right)) :
    ticks blank M (left.length + right.length + 5) (sync q ⟨left, a, b :: right⟩) =
      some (sync q' ⟨a :: left, b, right⟩) := by
  let pending := neighbors (⟨a :: left, b, right⟩ : TapeLists Γ)
  have start : ticks blank M 2 (sync q ⟨left, a, b :: right⟩) =
      some (some (.scan q'), ordinary pending ++ [.head b]) := by
    simp [ticks, tick, sync, neighbors, cells, ordinary, instruction, h, pending,
      List.reverse_cons, List.map_append, List.append_assoc]
  have count : 2 + pending.length = left.length + right.length + 5 := by
    simp only [pending, neighbors, cells, List.length_append, List.length_map,
      List.length_reverse, List.length_cons, List.length_nil]
    omega
  simpa only [count, sync, pending, List.nil_append] using
    after_ticks start (seek blank M q' pending b [])

/-- In the empty-left case the old left boundary is the final carried
value. Closing the hole inserts a blank immediately after that boundary. -/
private theorem move_left_empty_count (blank : Γ) (M : Source Γ Q) (q q' : Q) (right : List Γ)
    (a : Γ) (h : M q a = some (q', .move .left)) :
    ticks blank M (2 * right.length + 7) (sync q ⟨[], a, right⟩) =
      some (sync q' ⟨[], blank, a :: right⟩) := by
  let pending := cells right ++ [Plain.rightEdge]
  have start : ticks blank M 1 (sync q ⟨[], a, right⟩) =
      some (some (.carry q' (.cell a)), ordinary pending ++ [.plain .leftEdge, .hole]) := by
    simp [ticks, tick, sync, neighbors, cells, ordinary, instruction, h, pending,
      List.map_append, List.append_assoc]
  have shifted := carry_to_hole blank M q' pending (.cell a) .leftEdge []
  let resumed := neighbors (⟨[], blank, a :: right⟩ : TapeLists Γ)
  have close : ticks blank M 1 (some (.carry q' .leftEdge),
      .hole :: .plain (.cell a) :: ordinary pending) =
      some (some (.scan q'), ordinary resumed ++ [.head blank]) := by
    simp [ticks, tick, instruction, ordinary, resumed, neighbors, cells, pending,
      List.map_append, List.append_assoc]
  have shifted' : ticks blank M (pending.length + 1)
      (some (.carry q' (.cell a)), ordinary pending ++ [.plain .leftEdge, .hole]) =
      some (some (.carry q' .leftEdge), .hole :: .plain (.cell a) :: ordinary pending) := by
    simpa using shifted
  have count : ((1 + (pending.length + 1)) + 1) + resumed.length = 2 * right.length + 7 := by
    simp only [pending, resumed, neighbors, cells, List.length_append, List.length_map,
      List.length_reverse, List.length_cons, List.length_nil]
    omega
  simpa only [count, sync, resumed, List.nil_append] using
    after_ticks (after_ticks (after_ticks start shifted') close) (seek blank M q' resumed blank [])

example (blank : Γ) (M : Source Γ Q) (q q' : Q) (right : List Γ)
    (a : Γ) (h : M q a = some (q', .move .left)) :
    ∃ n > 0, ticks blank M n (sync q ⟨[], a, right⟩) =
      some (sync q' ⟨[], blank, a :: right⟩) :=
  ⟨_, by omega, move_left_empty_count blank M q q' right a h⟩

private theorem move_left_cell (blank : Γ) (M : Source Γ Q) (q q' : Q) (left : List Γ)
    (a b : Γ) (right : List Γ) (h : M q a = some (q', .move .left)) :
    ticks blank M (2 * (left.length + right.length + 4)) (sync q ⟨b :: left, a, right⟩) =
      some (sync q' ⟨left, b, a :: right⟩) := by
  let pending := neighbors (⟨left, a, right⟩ : TapeLists Γ)
  have start : ticks blank M 1 (sync q ⟨b :: left, a, right⟩) =
      some (some (.carry q' (.cell a)), ordinary pending ++ [.plain (.cell b), .hole]) := by
    simp [ticks, tick, sync, neighbors, cells, ordinary, instruction, h, pending,
      List.reverse_cons, List.map_append, List.append_assoc]
  have shifted : ticks blank M (pending.length + 1)
      (some (.carry q' (.cell a)), ordinary pending ++ [.plain (.cell b), .hole]) =
      some (some (.carry q' (.cell b)), .hole :: .plain (.cell a) :: ordinary pending) := by
    simpa using carry_to_hole blank M q' pending (.cell a) (.cell b) []
  let resumed := neighbors (⟨left, b, a :: right⟩ : TapeLists Γ)
  have close : ticks blank M 1 (some (.carry q' (.cell b)),
      .hole :: .plain (.cell a) :: ordinary pending) =
      some (some (.scan q'), ordinary resumed ++ [.head b]) := by
    simp [ticks, tick, instruction, ordinary, resumed, neighbors, cells, pending,
      List.map_append, List.append_assoc]
  have count : ((1 + (pending.length + 1)) + 1) + resumed.length =
      2 * (left.length + right.length + 4) := by
    simp only [pending, resumed, neighbors, cells, List.length_append, List.length_map,
      List.length_reverse, List.length_cons, List.length_nil]
    omega
  simpa only [count, sync, resumed, List.nil_append] using
    after_ticks (after_ticks (after_ticks start shifted) close) (seek blank M q' resumed b [])

/-- One native instruction takes at most twice the input ring length
plus one clockwise turn, including array-end extensions. -/
theorem resume_step_budget (blank : Γ) (M : Source Γ Q) (q q' : Q) (t : TapeLists Γ)
    (s : TM0.Stmt Γ) (h : M q t.head = some (q', s)) :
    ∃ n, 0 < n ∧ n ≤ 2 * (t.left.length + t.right.length + 3) + 1 ∧
      ticks blank M n (sync q t) = some (sync q' (t.act blank s)) := by
  rcases t with ⟨left, a, right⟩
  cases s with
  | write b =>
    let pending := neighbors (⟨left, b, right⟩ : TapeLists Γ)
    have start : ticks blank M 1 (sync q ⟨left, a, right⟩) =
        some (some (.scan q'), ordinary pending ++ [.head b]) := by
      simp [ticks, tick, sync, neighbors, instruction, pending, h]
    refine ⟨1 + pending.length, by omega, ?_, ?_⟩
    · simp only [pending, neighbors, cells, List.length_append, List.length_map,
        List.length_reverse, List.length_cons, List.length_nil]
      omega
    · simpa [sync, TapeLists.act, pending] using after_ticks start (seek blank M q' pending b [])
  | move d =>
    cases d with
    | left =>
      cases left with
      | nil =>
        exact ⟨_, by omega, by simp only [List.length_nil]; omega,
          move_left_empty_count blank M q q' right a h⟩
      | cons b l =>
        exact ⟨_, by omega, by simp only [List.length_cons]; omega,
          move_left_cell blank M q q' l a b right h⟩
    | right =>
      cases right with
      | nil =>
        exact ⟨_, by omega, by
          simp only [cells, List.length_map, List.length_reverse, List.length_cons, List.length_nil]
          omega, move_right_empty blank M q q' left a h⟩
      | cons b r =>
        exact ⟨_, by omega, by simp only [List.length_cons]; omega,
          move_right_cell blank M q q' left a b r h⟩

/-- Every continuing TM0 step has a positive clockwise segment to its exact
successor. A terminal state within that segment would prevent completion. -/
private theorem resume_step (blank : Γ) (M : Source Γ Q) (q q' : Q) (t : TapeLists Γ)
    (s : TM0.Stmt Γ) (h : M q t.head = some (q', s)) :
    ∃ n > 0, ticks blank M n (sync q t) = some (sync q' (t.act blank s)) := by
  obtain ⟨n, positive, _, run⟩ := resume_step_budget blank M q q' t s h
  exact ⟨n, positive, run⟩

def haltedRing (t : TapeLists Γ) : List (Letter Γ) :=
  ordinary (neighbors t) ++ [.output t.head]

private theorem halt_emits (blank : Γ) (M : Source Γ Q) (q : Q) (t : TapeLists Γ)
    (h : M q t.head = none) :
    tick blank M (sync q t) = some (none, haltedRing t) := by
  simp [tick, sync, instruction, haltedRing, h]

def TapeLists.cells (t : TapeLists Γ) : Nat := t.left.length + t.right.length + 1

private theorem tape_cells_after (blank : Γ) (t : TapeLists Γ) (op : TM0.Stmt Γ) :
    (t.act blank op).cells ≤ t.cells + 1 := by
  rcases t with ⟨left, a, right⟩
  cases op with
  | write b => simp [TapeLists.act, TapeLists.cells]
  | move dir =>
    cases dir <;> cases left <;> cases right <;>
      simp only [TapeLists.act, TapeLists.cells, List.length_nil, List.length_cons] <;> omega

/-- Each counted native step is a real move or write. The zero case
performs the final observation without changing the tape. -/
def NativeHalt (blank : Γ) (M : Source Γ Q) : Nat → Q → TapeLists Γ → TapeLists Γ → Prop
  | 0, q, tape, out => M q tape.head = none ∧ out = tape
  | steps + 1, q, tape, out =>
    ∃ next op, M q tape.head = some (next, op) ∧
      NativeHalt blank M steps next (tape.act blank op) out

/-- After `m` native instructions the explicit tape has grown by at
most `m` cells. The final observation costs one more clockwise turn. -/
private theorem native_halt_budget (blank : Γ) (M : Source Γ Q) (steps : Nat)
    (q : Q) (tape out : TapeLists Γ) (run : NativeHalt blank M steps q tape out) :
    out.cells ≤ tape.cells + steps ∧
    ∃ turns, 0 < turns ∧ turns ≤ steps * (2 * (tape.cells + steps + 2) + 1) + 1 ∧
      ticks blank M turns (sync q tape) = some (none, haltedRing out) := by
  induction steps generalizing q tape out with
  | zero =>
    obtain ⟨halt, same⟩ := run
    subst out
    refine ⟨by simp, 1, by decide, by simp, ?_⟩
    rw [ticks, halt_emits blank M q tape halt, Option.bind_some, ticks]
  | succ steps ih =>
    obtain ⟨next, op, first, rest⟩ := run
    have size := tape_cells_after blank tape op
    obtain ⟨outSize, turns, turnsPositive, turnsBound, continued⟩ :=
      ih next (tape.act blank op) out rest
    obtain ⟨start, startPositive, startBound, started⟩ :=
      resume_step_budget blank M q next tape op first
    refine ⟨by omega, start + turns, by omega, ?_, after_ticks started continued⟩
    have allowance : 2 * ((tape.act blank op).cells + steps + 2) + 1 ≤
        2 * (tape.cells + (steps + 1) + 2) + 1 := by omega
    have remaining := Nat.mul_le_mul_left steps allowance
    have firstBound : start ≤ 2 * (tape.cells + (steps + 1) + 2) + 1 := by
      unfold TapeLists.cells
      omega
    rw [Nat.succ_mul]
    omega

private def readCells : List (Letter Γ) → Option (List Γ)
  | [] => some []
  | .plain (.cell a) :: rest => (readCells rest).map (a :: ·)
  | _ => none

private def splitEdges : List (Letter Γ) → Option (List Γ × List Γ)
  | .plain .leftEdge :: .plain .rightEdge :: rest =>
    (readCells rest).map ([], ·)
  | .plain (.cell a) :: rest => (splitEdges rest).map fun (l, r) => (a :: l, r)
  | _ => none

/-- The output marker identifies the final head. From the right of the marker
in the reversed ring, read the nearest-first left side, the two boundaries,
then the farthest-first right side. -/
def decodeOutput (ring : List (Letter Γ)) : Option (TapeLists Γ) :=
  match ring.reverse with
  | .output a :: rest => (splitEdges rest).map fun (l, r) => ⟨l, a, r.reverse⟩
  | _ => none

private theorem readCells_cells (xs : List Γ) :
    readCells (ordinary (cells xs)) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (readCells (ordinary (cells xs))).map (a :: ·) = _
    rw [ih] <;> rfl

private theorem splitEdges_cells (l r : List Γ) :
    splitEdges (ordinary (cells l ++ [.leftEdge, .rightEdge] ++ cells r)) = some (l, r) := by
  induction l with
  | nil =>
    change (readCells (ordinary (cells r))).map ([], ·) = _
    rw [readCells_cells] <;> rfl
  | cons a l ih =>
    change (splitEdges (ordinary (cells l ++ [.leftEdge, .rightEdge] ++ cells r))).map
      (fun (xs, ys) => (a :: xs, ys)) = _
    rw [ih] <;> rfl

theorem decode_halt (t : TapeLists Γ) : decodeOutput (haltedRing t) = some t := by
  rcases t with ⟨l, a, r⟩
  have reverseOrdinary (xs : List (Plain Γ)) : (ordinary xs).reverse = ordinary xs.reverse := by
    simp [ordinary, List.map_reverse]
  have reverseCells (xs : List Γ) : (cells xs).reverse = cells xs.reverse := by
    simp [cells, List.map_reverse]
  have rotated :
      (haltedRing (⟨l, a, r⟩ : TapeLists Γ)).reverse =
        .output a :: ordinary (cells l ++ [.leftEdge, .rightEdge] ++ cells r.reverse) := by
    simp [haltedRing, neighbors, reverseOrdinary, reverseCells, List.reverse_append,
      List.append_assoc]
  rw [decodeOutput, rotated]
  change (splitEdges (ordinary (cells l ++ [.leftEdge, .rightEdge] ++ cells r.reverse))).map
    (fun (left, right) => (⟨left, a, right.reverse⟩ : TapeLists Γ)) = some ⟨l, a, r⟩
  rw [splitEdges_cells]
  simp

/-- A marked ring obtainable from a synchronized halted tape determines
exactly one pair of finite sides and one head value. -/
example (t u : TapeLists Γ) : haltedRing t = haltedRing u ↔ t = u := by
  constructor
  · intro h
    have decoded := congrArg decodeOutput h
    rw [decode_halt, decode_halt] at decoded
    exact Option.some.inj decoded
  · rintro rfl
    rfl

/-- The numbered interface observes only the marked final ring, after
checking that its control is the terminal tag. -/
def decodeClockwise {g k : Nat} (c : BiTagClockwise.Config (letters g) (controls g k)) :
    Option (TapeLists (Fin g)) :=
  if c.state = BiTagClockwise.terminal (controls g k) then
    decodeOutput (c.ring.map (letterIndex g).symm)
  else none

private theorem decode_numbered_halt {g k : Nat} (t : TapeLists (Fin g))
    {c : BiTagClockwise.Config (letters g) (controls g k)}
    (encoded : encodeRing (none, haltedRing t) = some c) :
    decodeClockwise c = some t := by
  cases hr : haltedRing t with
  | nil => simp [encodeRing, hr] at encoded
  | cons a rest =>
    rw [hr] at encoded
    change some ⟨stateIndex g k none, letterIndex g a, rest.map (letterIndex g)⟩ = some c
      at encoded
    have same := Option.some.inj encoded
    subst c
    have mapped : ((a :: rest).map (letterIndex g)).map (letterIndex g).symm = a :: rest := by
      rw [List.map_map]
      have inverse : (letterIndex g).symm ∘ letterIndex g = id := by
        funext x
        exact (letterIndex g).symm_apply_apply x
      rw [inverse, List.map_id]
    let final : BiTagClockwise.Config (letters g) (controls g k) :=
      ⟨stateIndex g k none, letterIndex g a, rest.map (letterIndex g)⟩
    have terminal : final.state = BiTagClockwise.terminal (controls g k) := rfl
    have observed : final.ring.map (letterIndex g).symm = a :: rest := mapped
    change decodeClockwise final = _
    rw [decodeClockwise, ite_eq_left terminal, observed, ← hr]
    exact decode_halt t

/-- Source termination with exact finite representatives of the tape. -/
inductive Halts (blank : Γ) (M : Source Γ Q) : Q → TapeLists Γ → TapeLists Γ → Prop
  | here {q t} : M q t.head = none → Halts blank M q t t
  | next {q q' t u s} : M q t.head = some (q', s) →
    Halts blank M q' (t.act blank s) u → Halts blank M q t u

private theorem stopped_before {blank : Γ} {M : Source Γ Q} {r s : Ring Γ Q}
    {ring : List (Letter Γ)} {fuel spent : Nat}
    (halt : ticks blank M fuel r = some (none, ring))
    (later : ticks blank M spent r = some s) :
    spent ≤ fuel := by
  by_contra h
  have positive : spent - fuel = (spent - fuel - 1) + 1 := by omega
  have split : spent = fuel + (spent - fuel) := by omega
  rw [split, ticks_add, halt, positive] at later
  cases later

private theorem terminal_sound {blank : Γ} {M : Source Γ Q} (fuel : Nat)
    (q : Q) (t : TapeLists Γ) (ring : List (Letter Γ))
    (run : ticks blank M fuel (sync q t) = some (none, ring)) :
    ∃ u, Halts blank M q t u ∧ ring = haltedRing u := by
  induction fuel using Nat.strongRecOn generalizing q t with
  | ind fuel ih =>
    cases hs : M q t.head with
    | none =>
      cases fuel with
      | zero => simp [ticks, sync] at run
      | succ fuel =>
        rw [ticks, halt_emits blank M q t hs] at run
        cases fuel with
        | zero => exact ⟨t, .here hs, (congrArg Prod.snd (Option.some.inj run)).symm⟩
        | succ fuel => cases run
    | some next =>
      rcases next with ⟨q', s⟩
      obtain ⟨spent, positive, segment⟩ := resume_step blank M q q' t s hs
      have fits := stopped_before run segment
      have split : fuel = spent + (fuel - spent) := by omega
      have tail : ticks blank M (fuel - spent) (sync q' (t.act blank s)) =
          some (none, ring) := by
        rw [split, ticks_add, segment] at run
        exact run
      obtain ⟨u, halt, output⟩ := ih (fuel - spent) (by omega) q' (t.act blank s) tail
      exact ⟨u, .next hs halt, output⟩

private theorem terminal_complete {blank : Γ} {M : Source Γ Q} {q : Q} {t u : TapeLists Γ}
    (halt : Halts blank M q t u) :
    ∃ fuel, ticks blank M fuel (sync q t) = some (none, haltedRing u) := by
  induction halt with
  | here h =>
    refine ⟨1, ?_⟩
    rw [ticks, halt_emits blank M _ _ h, Option.bind_some, ticks]
  | next h _ ih =>
    obtain ⟨fuel, tail⟩ := ih
    obtain ⟨spent, _, first⟩ := resume_step blank M _ _ _ _ h
    exact ⟨spent + fuel, after_ticks first tail⟩

/-- The reached terminal ring encodes the same output head and both tape
sides. The equivalence also excludes extra terminal runs. -/
private theorem terminal_iff (blank : Γ) (M : Source Γ Q) (q : Q) (t : TapeLists Γ)
    (ring : List (Letter Γ)) :
    (∃ fuel, ticks blank M fuel (sync q t) = some (none, ring)) ↔
      ∃ u, Halts blank M q t u ∧ ring = haltedRing u := by
  constructor
  · rintro ⟨fuel, run⟩
    exact terminal_sound fuel q t ring run
  · rintro ⟨u, halt, rfl⟩
    exact terminal_complete halt

private theorem charge_pos {g k : Nat} (c : BiTagClockwise.Config (letters g) (controls g k))
    (op : BiTagInput.Production (letters g) (controls g k + 2)) :
    0 < BiTagClockwise.charge c op := by
  have length : 0 < c.ring.length := by simp [BiTagClockwise.Config.ring]
  unfold BiTagClockwise.charge
  omega

private theorem table_run_sound {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k))
    (fuel : Nat) (r : Ring (Fin g) (Fin k))
    {c out : BiTagClockwise.Config (letters g) (controls g k)}
    (encoded : encodeRing r = some c)
    (run : BiTagClockwise.runClockwise (table blank M) fuel c = some out) :
    ∃ spent ring, ticks blank M spent r = some (none, ring) ∧
      encodeRing (none, ring) = some out := by
  induction fuel using Nat.strongRecOn generalizing r c with
  | ind fuel ih =>
    cases fuel with
    | zero => rw [BiTagClockwise.runClockwise] at run; cases run
    | succ fuel =>
      rcases r with ⟨w, ring⟩
      cases ring with
      | nil => simp [encodeRing] at encoded
      | cons a rest =>
        cases w with
        | none =>
          have same : c = ⟨stateIndex g k none, letterIndex g a, rest.map (letterIndex g)⟩ :=
            (Option.some.inj encoded).symm
          subst c
          have terminal : ¬ (stateIndex g k none).val < controls g k + 1 := by
            simp [stateIndex, BiTagClockwise.terminal]
          rw [BiTagClockwise.runClockwise, dif_neg terminal] at run
          have same := Option.some.inj run
          subst out
          exact ⟨0, a :: rest, rfl, rfl⟩
        | some w =>
          let input : BiTagClockwise.Config (letters g) (controls g k) :=
            ⟨stateIndex g k (some w), letterIndex g a, rest.map (letterIndex g)⟩
          have same : c = input := (Option.some.inj encoded).symm
          subst c
          let op := table blank M (workerIndex g k w) (letterIndex g a)
          let spent := BiTagClockwise.charge input op
          have working : input.state.val < controls g k + 1 := (workerIndex g k w).isLt
          rw [BiTagClockwise.runClockwise, dif_pos working] at run
          change (if spent ≤ fuel + 1 then
            BiTagClockwise.runClockwise (table blank M) (fuel + 1 - spent)
              (BiTagClockwise.execute input.tail op) else none) = some out at run
          by_cases fits : spent ≤ fuel + 1
          · rw [if_pos fits] at run
            have step := tick_table blank M w a rest
            cases first : tick blank M (some w, a :: rest) with
            | none => simp [first] at step
            | some next =>
              rw [first] at step
              have nextEncoded : encodeRing next = some (BiTagClockwise.execute input.tail op) :=
                step
              have positive : 0 < spent := charge_pos input op
              obtain ⟨n, ring, tail, final⟩ := ih (fuel + 1 - spent) (by omega)
                next nextEncoded run
              refine ⟨n + 1, ring, ?_, final⟩
              rw [ticks, first]
              exact tail
          · rw [if_neg fits] at run
            cases run

private theorem tick_length (blank : Γ) (M : Source Γ Q) (r next : Ring Γ Q)
    (h : tick blank M r = some next) : next.2.length ≤ r.2.length + 1 := by
  rcases r with ⟨worker, ring⟩
  cases worker with
  | none => simp [tick] at h
  | some state =>
    cases ring with
    | nil => simp [tick] at h
    | cons a rest =>
      cases found : instruction blank M state a with
      | one b state' =>
        simp only [tick, found, Option.some.injEq] at h
        subst next
        change (rest ++ [b]).length ≤ (a :: rest).length + 1
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      | two b c state' =>
        simp only [tick, found, Option.some.injEq] at h
        subst next
        change (rest ++ [b, c]).length ≤ (a :: rest).length + 1
        simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem charge_bound {q n : Nat} (c : BiTagClockwise.Config q n)
    (op : BiTagInput.Production q (n + 2)) :
    BiTagClockwise.charge c op ≤ c.ring.length + 2 := by
  cases op with
  | one a state =>
    change c.ring.length + 1 ≤ c.ring.length + 2
    omega
  | two a b state => exact Nat.le_refl _

private theorem table_run_complete {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k))
    (steps : Nat) (r : Ring (Fin g) (Fin k)) (ring : List (Letter (Fin g)))
    {c : BiTagClockwise.Config (letters g) (controls g k)}
    (encoded : encodeRing r = some c) (run : ticks blank M steps r = some (none, ring)) :
    ∃ fuel out, fuel ≤ steps * (r.2.length + steps + 2) + 1 ∧
      BiTagClockwise.runClockwise (table blank M) fuel c = some out ∧
      encodeRing (none, ring) = some out := by
  induction steps generalizing r c with
  | zero =>
    have state : r = (none, ring) := Option.some.inj run
    subst r
    cases ring with
    | nil => simp [encodeRing] at encoded
    | cons a rest =>
      have same : c = ⟨stateIndex g k none, letterIndex g a, rest.map (letterIndex g)⟩ :=
        (Option.some.inj encoded).symm
      subst c
      refine ⟨1, _, by simp, ?_, rfl⟩
      have terminal : ¬ (stateIndex g k none).val < controls g k + 1 := by
        simp [stateIndex, BiTagClockwise.terminal]
      rw [BiTagClockwise.runClockwise, dif_neg terminal]
  | succ steps ih =>
    rcases r with ⟨w, lettersOnRing⟩
    cases lettersOnRing with
    | nil => simp [encodeRing] at encoded
    | cons a rest =>
      cases w with
      | none => cases run
      | some w =>
        let input : BiTagClockwise.Config (letters g) (controls g k) :=
          ⟨stateIndex g k (some w), letterIndex g a, rest.map (letterIndex g)⟩
        have same : c = input := (Option.some.inj encoded).symm
        subst c
        let op := table blank M (workerIndex g k w) (letterIndex g a)
        let spent := BiTagClockwise.charge input op
        have step := tick_table blank M w a rest
        cases first : tick blank M (some w, a :: rest) with
        | none => simp [ticks, first] at run
        | some next =>
          rw [first] at step
          have nextEncoded : encodeRing next = some (BiTagClockwise.execute input.tail op) := step
          rw [ticks, first] at run
          obtain ⟨fuel, out, bound, tail, final⟩ := ih next nextEncoded run
          have positive : 0 < spent := charge_pos input op
          let prior := spent + fuel - 1
          have split : spent + fuel = prior + 1 := by dsimp [prior]; omega
          have fits : spent ≤ prior + 1 := by omega
          have working : input.state.val < controls g k + 1 := (workerIndex g k w).isLt
          refine ⟨prior + 1, out, ?_, ?_, final⟩
          · have growth : next.2.length ≤ (a :: rest).length + 1 :=
              tick_length blank M (some w, a :: rest) next first
            have each := charge_bound input op
            have length : input.ring.length = (a :: rest).length := by
              simp [input, BiTagClockwise.Config.ring]
            rw [length] at each
            have mat : next.2.length + steps + 2 ≤
                (a :: rest).length + (steps + 1) + 2 := by omega
            have upper := Nat.mul_le_mul_left steps mat
            change prior + 1 ≤ (steps + 1) * ((a :: rest).length + (steps + 1) + 2) + 1
            rw [← split, Nat.succ_mul]
            omega
          · rw [BiTagClockwise.runClockwise, dif_pos working]
            change (if spent ≤ prior + 1 then
              BiTagClockwise.runClockwise (table blank M) (prior + 1 - spent)
                (BiTagClockwise.execute input.tail op) else none) = some out
            rw [if_pos fits, ← split, Nat.add_sub_cancel_left]
            exact tail

/-- Every actual terminal ring decodes to a native stopping tape. -/
theorem table_halt_output {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k))
    (q : Fin k) (t : TapeLists (Fin g)) (fuel : Nat)
    (out : BiTagClockwise.Config (letters g) (controls g k))
    (run : BiTagClockwise.runClockwise (table blank M) fuel (encodeConfig q t) = some out) :
    ∃ u, Halts blank M q t u ∧ decodeClockwise out = some u := by
  obtain ⟨spent, ring, ticksRun, encoded⟩ :=
    table_run_sound blank M fuel (sync q t) (encode_sync q t) run
  obtain ⟨u, halt, final⟩ := (terminal_iff blank M q t ring).mp ⟨spent, ticksRun⟩
  rw [final] at encoded
  exact ⟨u, halt, decode_numbered_halt u encoded⟩

/-- The actual charged clockwise runner reaches the numbered terminal ring
exactly when the TM0 source halts, with the same finite tape representative. -/
theorem table_halts_iff {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k))
    (q : Fin k) (t : TapeLists (Fin g)) (u : TapeLists (Fin g)) :
    (∃ fuel out, BiTagClockwise.runClockwise (table blank M) fuel (encodeConfig q t) = some out ∧
      decodeClockwise out = some u) ↔ Halts blank M q t u := by
  constructor
  · rintro ⟨fuel, out, run, observed⟩
    obtain ⟨v, halt, decoded⟩ := table_halt_output blank M q t fuel out run
    have same := Option.some.inj (observed.symm.trans decoded)
    subst u
    exact halt
  · intro halt
    obtain ⟨spent, ticksRun⟩ := (terminal_iff blank M q t (haltedRing u)).mpr ⟨u, halt, rfl⟩
    obtain ⟨fuel, out, _, run, encoded⟩ :=
      table_run_complete blank M spent (sync q t) (haltedRing u) (encode_sync q t) ticksRun
    exact ⟨fuel, out, run, decode_numbered_halt u encoded⟩

/-- A counted native terminating run gives an explicit bi-tag fuel bound.
The final unit pays for reading the terminal tag. -/
theorem table_halt_budget {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k))
    (steps : Nat) (q : Fin k) (t u : TapeLists (Fin g))
    (run : NativeHalt blank M steps q t u) :
    let turns := steps * (2 * (t.cells + steps + 2) + 1) + 1
    ∃ fuel out, fuel ≤ turns * (t.cells + turns + 4) + 1 ∧
      BiTagClockwise.runClockwise (table blank M) fuel (encodeConfig q t) = some out ∧
      decodeClockwise out = some u := by
  obtain ⟨_, turns, _, turnsBound, ended⟩ := native_halt_budget blank M steps q t u run
  obtain ⟨fuel, out, fuelBound, evaluated, encoded⟩ :=
    table_run_complete blank M turns (sync q t) (haltedRing u) (encode_sync q t) ended
  refine ⟨fuel, out, ?_, evaluated, decode_numbered_halt u encoded⟩
  have size : (sync q t).2.length = t.cells + 2 := by
    simp only [sync, ordinary, neighbors, cells, TapeLists.cells, List.length_cons,
      List.length_map, List.length_reverse, List.length_append, List.length_nil]
    omega
  have overhead := Nat.mul_le_mul turnsBound (show (sync q t).2.length + turns + 2 ≤
      t.cells + (steps * (2 * (t.cells + steps + 2) + 1) + 1) + 4 by rw [size]; omega)
  omega

private def tapeStep (blank : Γ) (M : Source Γ Q) : Q × TapeLists Γ → Option (Q × TapeLists Γ)
  | (q, t) => (M q t.head).map fun (q', s) => (q', t.act blank s)

private theorem halts_eval (blank : Γ) (M : Source Γ Q) (q : Q) (t u : TapeLists Γ) :
    Halts blank M q t u ↔
      ∃ q', (q', u) ∈ StateTransition.eval (tapeStep blank M) (q, t) := by
  constructor
  · intro halt
    induction halt with
    | here h =>
      exact ⟨_, StateTransition.mem_eval.mpr ⟨.refl, by simp [tapeStep, h]⟩⟩
    | next h _ ih =>
      obtain ⟨last, terminal⟩ := ih
      obtain ⟨reached, stops⟩ := StateTransition.mem_eval.mp terminal
      exact ⟨last, StateTransition.mem_eval.mpr
        ⟨.head (by simp [tapeStep, h]) reached, stops⟩⟩
  · rintro ⟨q', terminal⟩
    let motive (c : Q × TapeLists Γ) : Prop := Halts blank M c.1 c.2 u
    change motive (q, t)
    apply StateTransition.evalInduction (C := motive) terminal
    rintro ⟨state, tape⟩ answer ih
    cases start : M state tape.head with
    | none =>
      have same : (q', u) = (state, tape) := Part.mem_unique answer
        (StateTransition.mem_eval.mpr ⟨.refl, by simp [tapeStep, start]⟩)
      have equal : u = tape := congrArg Prod.snd same
      change Halts blank M state tape u
      rw [equal]
      exact .here start
    | some step =>
      rcases step with ⟨next, op⟩
      exact .next start (ih (next, tape.act blank op) (by simp [tapeStep, start]))

private def toTM0 [Inhabited Γ] (c : Q × TapeLists Γ) : TM0.Cfg Γ Q :=
  ⟨c.1, c.2.denote⟩

private theorem denote_respects [Inhabited Γ] [Inhabited Q] (M : Source Γ Q) :
    StateTransition.Respects (tapeStep default M) (TM0.step M)
      (fun c d => toTM0 c = d) := by
  apply StateTransition.fun_respects.mpr
  rintro ⟨q, tape⟩
  cases found : M q tape.head with
  | none =>
    simp only [tapeStep, found, Option.map_none, StateTransition.FRespects]
    change (M q tape.head).map _ = none
    rw [found] <;> rfl
  | some next =>
    rcases next with ⟨q', op⟩
    simp only [tapeStep, found, Option.map_some, StateTransition.FRespects]
    apply Relation.TransGen.single
    have head : tape.denote.head = tape.head := rfl
    change TM0.step M ⟨q, tape.denote⟩ = some ⟨q', (tape.act default op).denote⟩
    rw [denote_act]
    simp only [TM0.step, head, found, Option.map_some] <;> cases op <;> rfl

/-- Observe exactly Mathlib's inclusive right tape through the finite
clockwise runner, in both directions and with finite fuel quantified. -/
private theorem table_eval_iff [Inhabited (Fin g)] [Inhabited (Fin k)]
    (M : Source (Fin g) (Fin k)) (input : List (Fin g)) (right : ListBlank (Fin g)) :
    right ∈ TM0.eval M input ↔
      ∃ fuel out t,
        BiTagClockwise.runClockwise (table default M) fuel (load default default input) = some out ∧
        decodeClockwise out = some t ∧ right = ListBlank.mk (t.head :: t.right) := by
  let t₀ := TapeLists.load (default : Fin g) input
  have initial : TM0.init input = toTM0 ((default : Fin k), t₀) := by
    change TM0.Cfg.mk default (Turing.Tape.mk₁ input) =
      TM0.Cfg.mk default (TapeLists.load default input).denote
    rw [denote_load]
  have observed : TM0.eval M input =
      (fun c : Fin k × TapeLists (Fin g) => ListBlank.mk (c.2.head :: c.2.right)) <$>
        StateTransition.eval (tapeStep default M) (default, t₀) := by
    change (StateTransition.eval (TM0.step M) (TM0.init input)).map
      (fun c => c.Tape.right₀) = _
    rw [initial, StateTransition.tr_eval' _ _ _ (denote_respects M)]
    simp only [Part.map_eq_map, Part.map_map, toTM0, Turing.Tape.right₀, TapeLists.denote,
      ListBlank.cons_mk, Function.comp_def] <;> rfl
  rw [observed, Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨⟨q, t⟩, answer, equal⟩
    have halts := (halts_eval default M default t₀ t).mpr ⟨q, answer⟩
    obtain ⟨fuel, out, run, decoded⟩ := (table_halts_iff default M default t₀ t).mpr halts
    exact ⟨fuel, out, t, run, decoded, equal.symm⟩
  · rintro ⟨fuel, out, t, run, decoded, rfl⟩
    have halts := (table_halts_iff default M default t₀ t).mp ⟨fuel, out, run, decoded⟩
    obtain ⟨q, answer⟩ := (halts_eval default M default t₀ t).mp halts
    exact ⟨(q, t), answer, rfl⟩

/-- With the specified bi-tag step rules, the complete inclusive right
observation is preserved by the source-data reduction. -/
theorem source_eval_iff [Inhabited (Fin g)] [Inhabited (Fin k)]
    (M : Source (Fin g) (Fin k)) (input : List (Fin g)) (right : ListBlank (Fin g))
    {step : BiTagClockwise.SourceStep (letters g) (controls g k)}
    (rules : BiTagClockwise.Rules (table default M) step) :
    right ∈ TM0.eval M input ↔ ∃ fuel t,
      ((BiTagClockwise.runSource step fuel
          (BiTagClockwise.encode (table default M) (load default default input))).bind
        BiTagClockwise.decodeHalt).bind decodeClockwise = some t ∧
      right = ListBlank.mk (t.head :: t.right) := by
  rw [table_eval_iff M input right]
  constructor
  · rintro ⟨fuel, out, t, run, decoded, output⟩
    refine ⟨fuel, t, ?_, output⟩
    rw [(BiTagClockwise.run_encode rules fuel (load default default input)).2, run]
    exact decoded
  · rintro ⟨fuel, t, run, output⟩
    rw [(BiTagClockwise.run_encode rules fuel (load default default input)).2] at run
    cases found : BiTagClockwise.runClockwise (table default M) fuel (load default default input) with
    | none => simp [found] at run
    | some out =>
      have decoded : decodeClockwise out = some t := by simpa [found] using run
      exact ⟨fuel, out, t, by first | rfl | exact found, decoded, output⟩

end D5.S0.Computability.WordNetwork.BiTagTM0Ring
