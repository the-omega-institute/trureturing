/- GID: D5/S0/Rewriting/TypedSKFrame
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual SK packet stream selects the leftmost outermost step and restores the original codec. -/

import D5.S0.Rewriting.TypedSKCodec
import D5.S0.Rewriting.TypedSKNormalization
import D5.S0.Rewriting.TypedSKLocate
import D5.S0.Rewriting.TypedSKTokenTurn

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKFrame

open TypedSK (Ty Term)
open TypedSK.Normalization (step? step_none_iff)
open TypedSKCodec (Token putToken putTokens tyTokens termTokens contextTokens encodeInput)
open TypedSKRootRewrite (Subtree Redex entry outputWord slots)
open TypedSKPostfixLabels (Passive Form traversal label)
open TypedSKLocate (TypeTree TermTree Request Selected whole locate)
open TypedSKTokenTurn (Packet turn)
open Complexity.StackMachine (Word Registers run runInput)

/-- Obtain each packet from the codec's own writer. -/
def packet (t : Token) : Word := putToken t []

def blocks (ts : List Token) : List Word := ts.map packet

private theorem atomBits (n : Nat) (tail : Word) :
    putToken (.atom n) tail = false :: false :: false :: (List.replicate n true ++ false :: tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (fun xs : Word => false :: false :: false :: true :: xs)
      (congrArg (List.drop 3) ih)

private theorem variableBits (n : Nat) (tail : Word) :
    putToken (.var n) tail = false :: true :: false :: (List.replicate n true ++ false :: tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (fun xs : Word => false :: true :: false :: true :: xs)
      (congrArg (List.drop 3) ih)

private theorem writer (t : Token) (tail : Word) : putToken t tail = packet t ++ tail := by
  cases t with
  | atom n => simp only [packet, atomBits, List.cons_append, List.append_assoc, List.nil_append]
  | var n => simp only [packet, variableBits, List.cons_append, List.append_assoc, List.nil_append]
  | _ => rfl

private theorem flatten (ts : List Token) : (blocks ts).flatten = putTokens ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change packet t ++ (blocks ts).flatten = putToken t (putTokens ts)
    rw [ih, writer]

private theorem valid (ts : List Token) : ∀ w ∈ blocks ts, Packet w := by
  intro w hw
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
  cases t with
  | atom n => rw [packet, atomBits]; exact .unary false n
  | var n => rw [packet, variableBits]; exact .unary true n
  | arrow => exact .plain false false true (.inr rfl)
  | k => exact .plain false true true (.inr rfl)
  | s => exact .plain true false false (.inl rfl)
  | app => exact .plain true false true (.inl rfl)
  | emptyContext => exact .plain true true false (.inl rfl)
  | addAssumption => exact .plain true true true (.inl rfl)

private theorem passiveAppend {xs ys : List Word}
    (hx : ∀ w ∈ xs, Passive w) (hy : ∀ w ∈ ys, Passive w) :
    ∀ w ∈ xs ++ ys, Passive w := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact hx w h
  · exact hy w h

private theorem passiveOne {w : Word} (h : Passive w) : ∀ v ∈ [w], Passive v := by
  intro v hv
  rw [List.mem_singleton.mp hv]
  exact h

private theorem typePackets (a : Ty) : ∀ w ∈ blocks (tyTokens a), Passive w := by
  induction a with
  | atom n =>
    change ∀ w ∈ [packet (.atom n)], Passive w
    apply passiveOne
    rw [packet, atomBits]
    exact .atom n
  | arr a b ha hb =>
    simp only [tyTokens, blocks, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    exact passiveAppend ha (passiveAppend hb (passiveOne .arrow))

private theorem contextPackets (Γ : List Ty) : ∀ w ∈ blocks (contextTokens Γ), Passive w := by
  induction Γ with
  | nil => exact passiveOne .emptyContext
  | cons a Γ ih =>
    simp only [contextTokens, blocks, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc]
    exact passiveAppend ih (passiveAppend (typePackets a) (passiveOne .extend))

private theorem termPackets (t : Term) : Form t (blocks (termTokens t)) := by
  induction t with
  | var n =>
    change Form (.var n) [packet (.var n)]
    rw [packet, variableBits]
    exact .var n
  | k a b =>
    simp only [termTokens, blocks, List.map_append, List.map_cons, List.map_nil]
    exact .k a b _ (passiveAppend (typePackets a) (typePackets b))
  | s a b c =>
    simp only [termTokens, blocks, List.map_append, List.map_cons, List.map_nil]
    exact .s a b c _ (passiveAppend (passiveAppend (typePackets a) (typePackets b))
      (typePackets c))
  | app f x hf hx =>
    simp only [termTokens, blocks, List.map_append, List.map_cons, List.map_nil]
    exact .app hf hx

private def typeTree : (a : Ty) → {w : Subtree // TypeTree a w}
  | .atom n => ⟨_, .atom n⟩
  | .arr a b => ⟨_, .arr (typeTree a).property (typeTree b).property⟩

private def termTree : (t : Term) → {w : Subtree // TermTree t w}
  | .var n => ⟨_, .var n⟩
  | .k a b => ⟨_, .k (typeTree a).property (typeTree b).property⟩
  | .s a b c => ⟨_, .s (typeTree a).property (typeTree b).property (typeTree c).property⟩
  | .app f x => ⟨_, .app (termTree f).property (termTree x).property⟩

private theorem reverseSingleton (t : Token) : (blocks [t]).reverse.flatten = packet t := by
  simp only [blocks, List.map_cons, List.map_nil, List.reverse_singleton, List.flatten_cons,
    List.flatten_nil, List.append_nil]

private theorem typeOrder {a : Ty} {w : Subtree} (h : TypeTree a w) :
    (blocks (tyTokens a)).reverse.flatten = w.bits := by
  induction h with
  | atom n => rw [tyTokens, reverseSingleton, packet, atomBits] <;> rfl
  | arr _ _ ih₁ ih₂ =>
    simp only [tyTokens, blocks, List.map_append, List.reverse_append, List.flatten_append,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.flatten_cons,
      List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc,
      TypedSKLocate.pair] at *
    rw [ih₁, ih₂] <;> rfl

private theorem termOrder {t : Term} {w : Subtree} (h : TermTree t w) :
    (blocks (termTokens t)).reverse.flatten = w.bits := by
  induction h with
  | var n => rw [termTokens, reverseSingleton, packet, variableBits] <;> rfl
  | k ha hb =>
    have ia := typeOrder ha
    have ib := typeOrder hb
    simp only [termTokens, blocks, List.map_append, List.reverse_append, List.flatten_append,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.flatten_cons,
      List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc,
      TypedSKLocate.pair] at *
    rw [ia, ib] <;> rfl
  | s ha hb hc =>
    have ia := typeOrder ha
    have ib := typeOrder hb
    have ic := typeOrder hc
    simp only [termTokens, blocks, List.map_append, List.reverse_append, List.flatten_append,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.flatten_cons,
      List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc,
      TypedSKLocate.triple] at *
    rw [ia, ib, ic] <;> rfl
  | app _ _ ihf ihx =>
    simp only [termTokens, blocks, List.map_append, List.reverse_append, List.flatten_append,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.flatten_cons,
      List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc,
      TypedSKLocate.application, TypedSKLocate.pair] at *
    rw [ihf, ihx] <;> rfl

/-- The packet and reverse-tree evidence is supplied by the same token stream. -/
def request (Γ : List Ty) (t : Term) : Request where
  input := ⟨t, blocks (contextTokens Γ), blocks (termTokens t),
    contextPackets Γ, termPackets t⟩
  termTree := (termTree t).val
  shape := (termTree t).property
  order := termOrder (termTree t).property

def stream (Γ : List Ty) (t : Term) : List Word :=
  blocks (contextTokens Γ ++ termTokens t)

def reversed (Γ : List Ty) (t : Term) : Word := (stream Γ t).reverse.flatten

private theorem requestStream (Γ : List Ty) (t : Term) :
    (request Γ t).input.context ++ (request Γ t).input.packets = stream Γ t := by
  simp only [request, stream, blocks, List.map_append]

private theorem bytes (Γ : List Ty) (t : Term) :
    (request Γ t).input.bytes = encodeInput Γ t := by
  change (blocks (contextTokens Γ) ++ blocks (termTokens t)).flatten = _
  simpa only [blocks, List.map_append, encodeInput] using
    flatten (contextTokens Γ ++ termTokens t)

private theorem reversedFrame (Γ : List Ty) (t : Term) :
    reversed Γ t = (request Γ t).termTree.bits ++ (request Γ t).input.context.reverse.flatten := by
  rw [reversed, ← requestStream Γ t, List.reverse_append, List.flatten_append, (request Γ t).order]

private theorem complete (Γ : List Ty) (t : Term) :
    (label t).red = true ↔ ∃ u, TypedSK.Step t u :=
  (TypedSKPostfixLabels.traversal_run 0 (request Γ t).input).2

private theorem isNormal (Γ : List Ty) (t : Term) (h : (label t).red = false) :
    step? t = none := by
  apply (step_none_iff t).mpr
  intro u hu
  have bad := (complete Γ t).mpr ⟨u, hu⟩
  rw [h] at bad
  cases bad

/-- Unfold the actual strategy at a nonsaturated head. This also handles
open applications and applications whose function is itself reducible. -/
private theorem belowRoot (f x : Term) (h : TypedSKPostfixLabels.saturated (label f).head = false) :
    step? (.app f x) = match step? f with
      | some g => some (.app g x)
      | none => (step? x).map (Term.app f) := by
  cases f with
  | var | k | s => rfl
  | app g y =>
    cases g with
    | var | s => rfl
    | k => cases h
    | app v z =>
      cases v with
      | var | k | app => rfl
      | s => cases h

private theorem selected (Γ : List Ty) {t u : Term} (h : Selected t u) :
    step? t = some u := by
  induction h with
  | k | s => rfl
  | left root _ ih => rw [belowRoot _ _ root, ih] <;> rfl
  | right root normal _ ih => rw [belowRoot _ _ root, isNormal Γ _ normal, ih] <;> rfl

/-- A successful location has the exact input frame and the exact frame of
the unique selected successor. The normal branch retains the whole stream. -/
def Decides (Γ : List Ty) (t : Term) (b : Bool) (r : Registers 4) : Prop :=
  match step? t with
  | none => b = false ∧ r = slots (reversed Γ t) [] [] [] []
  | some u => b = true ∧ ∃ redex, whole redex = reversed Γ t ∧
      r = (entry redex).registers ∧ outputWord redex = reversed Γ u

private theorem exactChoice (Γ : List Ty) (t : Term) {b : Bool} {r : Registers 4}
    (out : TypedSKLocate.Output (request Γ t) b r) : Decides Γ t b r := by
  unfold Decides
  rcases out with ⟨hb, hn, hr⟩ | ⟨hb, redex, ⟨before, u, w, pick, tree, after⟩, hr⟩
  · rw [isNormal Γ t hn]
    exact ⟨hb, by simpa only [requestStream Γ t, reversed] using hr⟩
  · have chosen : step? t = some u := selected Γ pick
    rw [chosen]
    refine ⟨hb, redex, ?_, hr, ?_⟩
    · rw [before, List.nil_append, reversedFrame] <;> rfl
    · rw [after, List.nil_append]
      change w.bits ++ (blocks (contextTokens Γ)).reverse.flatten = reversed Γ u
      rw [← termOrder tree]
      simp only [reversed, stream, blocks, List.map_append, List.reverse_append, List.flatten_append]

/-- These are observations of the three finite components. The step
function only appears in the mathematical specification of the result. -/
structure Trace where
  labels : Nat → Option (Bool × Registers 4)
  position : Nat → Option (Bool × Registers 4)
  restoration : Nat → Option (Bool × Registers 2)

def observe (Γ : List Ty) (t : Term) : Trace where
  labels fuel := runInput traversal fuel (encodeInput Γ t)
  position fuel := run locate fuel (TypedSKLocate.start (request Γ t))
  restoration fuel := runInput turn fuel (reversed Γ t)

def scanTime (Γ : List Ty) (t : Term) : Nat :=
  TypedSKPostfixLabels.cost (request Γ t).input

def restoreTime (Γ : List Ty) (t : Term) : Nat :=
  6 * (reversed Γ t).length + 4

def Correct (Γ : List Ty) (t : Term) (trace : Trace) : Prop :=
  (∀ fuel, trace.labels fuel =
    if scanTime Γ t ≤ fuel then some (true, (TypedSKLocate.start (request Γ t)).registers)
    else none) ∧
  (∃ n, 0 < n ∧ ∃ b r, Decides Γ t b r ∧ ∀ fuel,
    trace.position fuel = if n ≤ fuel then some (b, r) else none) ∧
  (∀ fuel, trace.restoration fuel =
    if restoreTime Γ t ≤ fuel then some (true, TypedSKTokenTurn.slots (encodeInput Γ t) [] [])
    else none)

/-- The codec, the leftmost outermost strategy and the three physical
interfaces agree for every context and term, without a typing assumption. -/
theorem frame_run (Γ : List Ty) (t : Term) : Correct Γ t (observe Γ t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fuel
    have scan := (TypedSKPostfixLabels.traversal_run fuel (request Γ t).input).1
    rw [bytes] at scan
    exact scan
  · obtain ⟨n, pos, atFuel⟩ := TypedSKLocate.locate_run (request Γ t)
    obtain ⟨b, r, out, atTime⟩ := atFuel n
    rw [ite_eq_left (Nat.le_refl _)] at atTime
    refine ⟨n, pos, b, r, exactChoice Γ t out, ?_⟩
    intro fuel
    obtain ⟨b', r', _, runAt⟩ := atFuel fuel
    change run locate fuel (TypedSKLocate.start (request Γ t)) = _
    split
    · rename_i enough
      rw [ite_eq_left enough] at runAt
      exact runAt.trans (congrArg some (Complexity.StackMachine.run_deterministic locate _ runAt atTime))
    · rename_i small
      rw [ite_eq_right small] at runAt
      exact runAt
  · intro fuel
    have packets : ∀ w ∈ (stream Γ t).reverse, Packet w :=
      fun w hw => valid _ w (List.mem_reverse.mp hw)
    have restored := TypedSKTokenTurn.turn_run (stream Γ t).reverse packets fuel
    rw [List.reverse_reverse] at restored
    unfold stream at restored
    rw [flatten] at restored
    exact restored

end D5.S0.Rewriting.TypedSKFrame
