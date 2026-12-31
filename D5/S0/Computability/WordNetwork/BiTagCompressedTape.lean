/- GID: D5/S0/Computability/WordNetwork/BiTagCompressedTape
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagCompressedTape
   mirror-E: none(waiver:finite-run-tape-semantics)
   anchors: []
   utility: none
   digest: A finite tape stored in nonempty repeated runs has the same complete execution. -/

module

public import D5.S0.Computability.WordNetwork.Simulation

set_option autoImplicit false

@[expose] public section

namespace D5.S0.Computability.WordNetwork.BiTagCompressedTape

/-- A nonempty run names its word and counts repetitions after the first. -/
structure Run where
  word : Word
  extra : Nat

abbrev Side := List Run

namespace Side

def expand : Side → List Word
  | [] => []
  | ⟨word, extra⟩ :: rest => List.replicate (extra + 1) word ++ expand rest

def size : Side → Nat
  | [] => 0
  | ⟨_, extra⟩ :: rest => extra + 1 + size rest

def headD (side : Side) (fallback : Word) : Word :=
  match side with
  | [] => fallback
  | first :: _ => first.word

def tail : Side → Side
  | [] => []
  | ⟨_, 0⟩ :: rest => rest
  | ⟨word, extra + 1⟩ :: rest => ⟨word, extra⟩ :: rest

def cons (word : Word) : Side → Side
  | [] => [⟨word, 0⟩]
  | first :: rest =>
    if first.word = word then ⟨word, first.extra + 1⟩ :: rest
    else ⟨word, 0⟩ :: first :: rest

private theorem expand_size (side : Side) : (expand side).length = size side := by
  induction side with
  | nil => rfl
  | cons first rest ih => cases first; simp [expand, size, ih]

private theorem expand_headD (side : Side) (fallback : Word) :
    (expand side).headD fallback = headD side fallback := by
  cases side with
  | nil => rfl
  | cons first rest => cases first; rfl

private theorem expand_tail (side : Side) : expand (tail side) = (expand side).tail := by
  cases side with
  | nil => rfl
  | cons first rest => cases first with | mk word extra => cases extra <;> rfl

private theorem expand_cons (word : Word) (side : Side) :
    expand (cons word side) = word :: expand side := by
  cases side with
  | nil => rfl
  | cons first rest =>
    obtain ⟨old, extra⟩ := first
    by_cases same : old = word
    · subst old
      change expand (if word = word then ⟨word, extra + 1⟩ :: rest else _) = _
      rw [ite_eq_left rfl]
      rfl
    · change expand (if old = word then ⟨word, extra + 1⟩ :: rest else _) = _
      rw [ite_eq_right same]
      rfl

protected def replicate (word : Word) : Nat → Side
  | 0 => []
  | n + 1 => [⟨word, n⟩]

private theorem expand_repeat (word : Word) (n : Nat) :
    expand (Side.replicate word n) = List.replicate n word := by
  cases n <;> simp [Side.replicate, expand]

private theorem expand_append (left right : Side) :
    expand (left ++ right) = expand left ++ expand right := by
  induction left with
  | nil => rfl
  | cons first rest ih => cases first; simp [expand, ih, List.append_assoc]

private theorem expand_reverse (side : Side) : expand side.reverse = (expand side).reverse := by
  induction side with
  | nil => rfl
  | cons first rest ih =>
    cases first
    simp [List.reverse_cons, expand_append, ih, expand, List.reverse_append]

private theorem expand_intercalate (sep : Side) (blocks : List Side) :
    expand (sep.intercalate blocks) = (expand sep).intercalate (blocks.map expand) := by
  induction blocks with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons next tail => simp only [List.intercalate_cons_cons, List.map_cons, expand_append, ih]

private theorem expand_flatMap {α : Type} (f : α → Side) (xs : List α) :
    expand (xs.flatMap f) = xs.flatMap (fun x => expand (f x)) := by
  induction xs with
  | nil => rfl
  | cons first rest ih => simp [List.flatMap_cons, expand_append, ih]

end Side

structure RunTape where
  left : Side
  right : Side

namespace RunTape

def expand (t : RunTape) : Tape := ⟨Side.expand t.left, Side.expand t.right⟩

def scan (t : RunTape) : Word := Side.headD t.right 0

def update (t : RunTape) (symbol : Fin 4) (dir : Direction) : RunTape :=
  let written := Fin.castLE (show 4 ≤ 4096 by decide) symbol
  match dir with
  | .stay => ⟨t.left, Side.cons written (Side.tail t.right)⟩
  | .left => ⟨Side.tail t.left, Side.cons (Side.headD t.left 0) (Side.cons written (Side.tail t.right))⟩
  | .right => ⟨Side.cons written t.left, Side.tail t.right⟩

private theorem expand_scan (t : RunTape) : t.expand.scan = t.scan :=
  Side.expand_headD _ _

private theorem expand_update (t : RunTape) (s : Fin 4) (d : Direction) :
    (t.update s d).expand = t.expand.update s d := by
  cases d <;> simp only [update, expand, Tape.update, Side.expand_headD, Side.expand_tail, Side.expand_cons]

end RunTape

structure RunConfig where
  state : Word
  tape : RunTape

def RunConfig.expand (c : RunConfig) : Config := ⟨c.state, c.tape.expand⟩

inductive RunOutcome where
  | next (c : RunConfig)
  | halt (decision : Bool) (tape : RunTape)
  | invalid (fault : Fault)

def RunOutcome.expand : RunOutcome → Outcome
  | .next c => .next c.expand
  | .halt b t => .halt b t.expand
  | .invalid f => .invalid f

/-- Apply the same ROM to the current state and the exact near-head word. -/
def tick {states : Nat} (p : Program states) (c : RunConfig) : RunOutcome :=
  if hq : c.state.val < states then
    if hs : c.tape.scan.val < 4 then
      match p.rom[c.state.val][c.tape.scan.val] with
      | .halt b => .halt b c.tape
      | .move s d q =>
        .next ⟨⟨q.val, Nat.lt_of_lt_of_le q.isLt p.fits⟩, c.tape.update s d⟩
    else .invalid .symbol
  else .invalid .state

theorem expand_tick {states : Nat} (p : Program states) (c : RunConfig) :
    (tick p c).expand = WordNetwork.tick p c.expand := by
  unfold tick WordNetwork.tick
  simp only [RunConfig.expand, RunTape.expand_scan]
  split
  · rename_i hq
    split
    · rename_i hs
      cases p.rom[c.state.val][c.tape.scan.val] <;>
        simp only [RunOutcome.expand, RunConfig.expand, RunTape.expand_update]
    · rfl
  · rfl

def run {states : Nat} (p : Program states) (fuel : Nat) (c : RunConfig) :
    Option (Fault ⊕ (Bool × RunTape)) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match tick p c with
    | .next next => run p n next
    | .halt b t => some (.inr (b, t))
    | .invalid f => some (.inl f)

/-- At each finite budget the fault or complete terminal observation agrees. -/
theorem expand_run {states : Nat} (p : Program states) (fuel : Nat) (c : RunConfig) :
    (run p fuel c).map (Sum.map id (fun out => (out.1, out.2.expand))) =
      WordNetwork.run p fuel c.expand := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [run, WordNetwork.run, ← expand_tick]
    cases step : tick p c with
    | next c' => exact ih c'
    | halt b t => rfl
    | invalid f => rfl

namespace Loader

def aRule {q : Nat} (a : Fin q) : Side :=
  Side.replicate 3 5 ++ Side.replicate 2 (12 * a.val + 2) ++ Side.replicate 3 1

def actionRule {q h : Nat} (production : BiTagInput.Production q h) : Side :=
  let tagPrefix (tag : Fin h) :=
    Side.replicate 2 ((if tag.val + 1 = h then 12 * q + 8 else 0) + 12 * q * (tag.val + 1))
  match production with
  | .one a tag =>
    Side.replicate 3 4 ++ tagPrefix tag ++ Side.replicate 3 2 ++
      Side.replicate 2 (12 * a.val + 2) ++ Side.replicate 3 1
  | .two a₁ a₂ tag =>
    Side.replicate 3 2 ++ tagPrefix tag ++ Side.replicate 3 2 ++
      Side.replicate 2 (12 * h * q + 12 * a₂.val + 8) ++ Side.replicate 3 2 ++
      Side.replicate 2 (12 * a₁.val + 2) ++ Side.replicate 3 1

def aData {q : Nat} (a : Fin q) : Side :=
  Side.replicate 1 (8 * a.val + 3) ++ Side.replicate 3 1

def eData (q : Nat) {h : Nat} (e : Fin h) : Side :=
  if e.val + 1 = h then Side.replicate 1 (8 * q * (h + 1) + 5) ++ Side.replicate 3 1
  else Side.replicate 1 (8 * q * (e.val + 1))

private theorem expand_aRule {q : Nat} (a : Fin q) :
    Side.expand (aRule a) = (BiTagInput.aRule a).map encodeCell := by
  simp only [aRule, BiTagInput.aRule, Side.expand_append, Side.expand_repeat,
    List.map_append, List.map_replicate, List.map_cons, List.map_nil]
  rfl

private theorem expand_actionRule {q h : Nat} (production : BiTagInput.Production q h) :
    Side.expand (actionRule production) = (BiTagInput.actionRule production).map encodeCell := by
  cases production <;>
    (simp only [actionRule, BiTagInput.actionRule, Side.expand_append, Side.expand_repeat,
      List.map_append, List.map_replicate, List.map_cons, List.map_nil]; rfl)

private theorem expand_aData {q : Nat} (a : Fin q) :
    Side.expand (aData a) = (BiTagInput.aData a).map encodeCell := by
  simp only [aData, BiTagInput.aData, Side.expand_append, Side.expand_repeat,
    List.map_append, List.map_replicate, List.map_cons, List.map_nil]
  rfl

private theorem expand_eData {q h : Nat} (e : Fin h) :
    Side.expand (eData q e) = (BiTagInput.eData q e).map encodeCell := by
  unfold eData BiTagInput.eData
  split <;>
    (simp only [Side.expand_append, Side.expand_repeat, List.map_append, List.map_replicate,
      List.map_cons, List.map_nil]; rfl)

private theorem map_intercalate {α β : Type} (f : α → β) (sep : List α)
    (xs : List (List α)) :
    (sep.intercalate xs).map f = (sep.map f).intercalate (xs.map (List.map f)) := by
  induction xs with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons next tail => simp only [List.intercalate_cons_cons, List.map_cons, List.map_append, ih]

def productionSide {q h : Nat} (p : BiTagInput.Input q h) : Side :=
  let letters := (List.finRange q).reverse
  let aRules := (Side.replicate 3 2).intercalate (letters.map aRule) ++ Side.replicate 3 3
  let mixed := (List.finRange (h - 1)).reverse.flatMap fun tag =>
    letters.map fun letter => actionRule (p.productions tag letter)
  let middle := if mixed.isEmpty then [] else
    (Side.replicate 3 1).intercalate mixed ++ Side.replicate 3 2
  [⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 1⟩] ++ aRules ++ middle ++ aRules

private theorem isEmpty_pair_map {α β γ δ : Type} (f : α → β → γ) (g : α → β → δ)
    (outer : List α) (inner : List β) :
    (outer.flatMap fun a => inner.map (f a)).isEmpty =
      (outer.flatMap fun a => inner.map (g a)).isEmpty := by
  cases inner with
  | nil =>
    induction outer with
    | nil => rfl
    | cons a as ih => simpa only [List.flatMap_cons, List.map_nil, List.nil_append] using ih
  | cons b bs => cases outer <;> rfl

private theorem expand_productionSide {q h : Nat} (p : BiTagInput.Input q h) :
    Side.expand (productionSide p) = (BiTagInput.productionTape p).map encodeCell := by
  unfold productionSide BiTagInput.productionTape
  dsimp only
  have emptySame := isEmpty_pair_map
    (fun tag a => actionRule (p.productions tag a))
    (fun tag a => BiTagInput.actionRule (p.productions tag a))
    (List.finRange (h - 1)).reverse (List.finRange q).reverse
  rw [← emptySame]
  -- Empty mixed tables omit the surrounding separators in both encodings.
  split
  ·
    simp only [Side.expand_append, Side.expand_intercalate, Side.expand_repeat,
      List.map_append, map_intercalate, List.map_map, Function.comp_def,
      expand_aRule]
    rfl
  ·
    simp only [Side.expand_append, Side.expand_intercalate, Side.expand_repeat,
      List.map_append, map_intercalate, List.map_map, Function.comp_def,
      expand_aRule, expand_actionRule, List.map_flatMap]
    rfl

def dataSide {q h : Nat} (p : BiTagInput.Input q h) : Side :=
  p.beforeTag.flatMap aData ++ eData q p.tag ++ p.afterTag.flatMap aData ++ Side.replicate 1 1

private theorem expand_dataSide {q h : Nat} (p : BiTagInput.Input q h) :
    Side.expand (dataSide p) = (BiTagInput.dataTape p).map encodeCell := by
  simp only [dataSide, BiTagInput.dataTape, Side.expand_append, Side.expand_repeat,
    Side.expand_flatMap, expand_aData, expand_eData, List.map_append, List.map_flatMap]
  rfl

end Loader

/-- Construct the original two-sided tape using one run for each constant block. -/
def load {q h : Nat} (p : BiTagInput.Input q h) : RunConfig :=
  ⟨⟨biTagReference.start.val, Nat.lt_of_lt_of_le biTagReference.start.isLt (by decide)⟩,
    ⟨(Loader.productionSide p ++ Side.replicate 2 (2 * p.spacerBlocks)).reverse,
      Loader.dataSide p⟩⟩

/-- Expanding the runs recovers the original bi-tag loader with every explicit cell. -/
theorem expand_load {q h : Nat} (p : BiTagInput.Input q h) :
    (load p).expand = encodeConfig biTagReference (by decide) (BiTagInput.load p) := by
  simp only [load, RunConfig.expand, RunTape.expand, encodeConfig, BiTagInput.load, encodeTape,
    Side.expand_reverse, Side.expand_append, Side.expand_repeat, Loader.expand_productionSide,
    Loader.expand_dataSide, List.map_reverse, List.map_append, List.map_replicate]
  rfl

end D5.S0.Computability.WordNetwork.BiTagCompressedTape
