/- GID: D5/S0/Rewriting/TypedSKProofEvidence
   generality: G
   mirror-B: D5/B/S0/Rewriting/TypedSKProofEvidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First-discovery proof records compute annotated SK terms and replay budgets. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Find
import D5.S0.Rewriting.TypedSKExecutableAcceptance
import D5.S0.Rewriting.TypedSKProofSearch

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Rewriting.TypedSKProofEvidence

open TypedSK (Ty Term HasType infer)
open TypedSK.Ty
open TypedSKProofSearch (Entry State formulas project trace)
open TypedSKCodec (Bits encodeInput encodeResult decodeInput)
open TypedSKProofAcceptance (Evidence readRun replay_iff)
open TypedSKExecutableAcceptance (checkingTarget normalizingTarget accept accepted_iff_type)
open D5.S0.Computability
open private Marked marked_iff mem_project rule? introReady elimReady sift sift_mem
  discard saturate from D5.S0.Rewriting.TypedSKProofSearch
open private readOutcome from D5.S0.Rewriting.TypedSKProofAcceptance

private def position (a : Ty) : List Ty → Option Nat
  | [] => none
  | b :: Γ => if a = b then some 0 else (position a Γ).map Nat.succ

private theorem position_complete {a : Ty} {Γ : List Ty} (h : a ∈ Γ) :
    ∃ i, position a Γ = some i ∧ Γ[i]? = some a := by
  induction Γ with
  | nil => simp at h
  | cons b Γ ih =>
    by_cases same : a = b
    · subst b
      exact ⟨0, by simp [position], rfl⟩
    · obtain ⟨i, found, typed⟩ := ih (List.mem_cons.mp h |>.resolve_left same)
      exact ⟨i + 1, by simp [position, same, found], by simpa using typed⟩

/-- Transport a term by the types at its variable positions. The destination
occurrence is the first matching position, including when types repeat. -/
private def reindex (source target : List Ty) : Term → Option Term
  | .var i => do
    let a ← source[i]?
    return .var (← position a target)
  | .k a b => some (.k a b)
  | .s a b c => some (.s a b c)
  | .app f x => do
    return .app (← reindex source target f) (← reindex source target x)

private theorem reindex_complete {source target : List Ty}
    (subset : source ⊆ target) {t : Term} {a : Ty}
    (typed : HasType source t a) :
    ∃ u, reindex source target t = some u ∧ HasType target u a := by
  induction typed with
  | var h =>
    have member := List.mem_iff_getElem?.mpr ⟨_, h⟩
    obtain ⟨i, found, ok⟩ := position_complete (subset member)
    exact ⟨.var i, by simp [reindex, h, found], .var ok⟩
  | k a b => exact ⟨.k a b, rfl, .k a b⟩
  | s a b c => exact ⟨.s a b c, rfl, .s a b c⟩
  | app _ _ hf hx =>
    obtain ⟨f, ef, tf⟩ := hf
    obtain ⟨x, ex, tx⟩ := hx
    exact ⟨.app f x, by simp [reindex, ef, ex], .app tf tx⟩

/-- Remove slot zero from the context. In the application case, the recursive
results retain the types needed to instantiate S. -/
private def abstractHead (Γ : List Ty) (a : Ty) : Term → Option (Ty × Term)
  | .var 0 => some (a, TypedSK.identity a)
  | .var (i + 1) => do
    let b ← Γ[i]?
    return (b, .app (.k b a) (.var i))
  | .k b c => some (arr b (arr c b), .app (.k (arr b (arr c b)) a) (.k b c))
  | .s b c d =>
    let sType := arr (arr b (arr c d)) (arr (arr b c) (arr b d))
    some (sType, .app (.k sType a) (.s b c d))
  | .app f x => do
    let (functionType, f') ← abstractHead Γ a f
    let (argumentType, x') ← abstractHead Γ a x
    match functionType with
    | .atom _ => none
    | .arr domain result =>
      if domain = argumentType then
        some (result, .app (.app (.s a domain result) f') x')
      else none

private theorem abstractHead_complete (Γ : List Ty) (a : Ty) (t : Term) :
    ∀ b, infer (a :: Γ) t = some b →
      ∃ u, abstractHead Γ a t = some (b, u) ∧ HasType Γ u (arr a b) := by
  induction t with
  | var i =>
    intro b h
    cases i with
    | zero =>
      have eq : a = b := by simpa [infer] using h
      subst b
      refine ⟨TypedSK.identity a, rfl, (TypedSK.infer_iff _ _ _).mp ?_⟩
      simp [TypedSK.identity, infer]
    | succ i =>
      have h' : Γ[i]? = some b := by simpa [infer] using h
      exact ⟨_, by simp [abstractHead, h'], .app (.k b a) (.var h')⟩
  | k x y =>
    intro b h
    have eq : arr x (arr y x) = b := by simpa [infer] using h
    subst b
    exact ⟨_, rfl, .app (.k _ a) (.k x y)⟩
  | s x y z =>
    intro b h
    have eq : arr (arr x (arr y z)) (arr (arr x y) (arr x z)) = b := by
      simpa [infer] using h
    subst b
    exact ⟨_, rfl, .app (.k _ a) (.s x y z)⟩
  | app f x ihf ihx =>
    intro b h
    cases hf : infer (a :: Γ) f with
    | none => simp [infer, hf] at h
    | some functionType =>
      cases functionType with
      | atom n => simp [infer, hf] at h
      | arr domain result =>
        cases hx : infer (a :: Γ) x with
        | none => simp [infer, hf, hx] at h
        | some actual =>
          by_cases same : domain = actual
          · subst actual
            have eq : result = b := by simpa [infer, hf, hx] using h
            subst b
            obtain ⟨f', ef, uf⟩ := ihf (arr domain result) hf
            obtain ⟨x', ex, ux⟩ := ihx domain hx
            exact ⟨_, by simp [abstractHead, ef, ex],
              .app (.app (.s a domain result) uf) ux⟩
          · simp [infer, hf, hx, Ne.symm same] at h

private abbrev TermTable := List (State × Term)

private def lookup : TermTable → State → Option Term
  | [], _ => none
  | (s, t) :: table, target => if s = target then some t else lookup table target

private def TableSound (table : TermTable) : Prop :=
  ∀ s t, (s, t) ∈ table → HasType s.1 t s.2

private theorem lookup_complete {table : TermTable} {s : State}
    (sound : TableSound table) (h : s ∈ table.map Prod.fst) :
    ∃ t, lookup table s = some t ∧ HasType s.1 t s.2 := by
  induction table with
  | nil => simp at h
  | cons entry table ih =>
    rcases entry with ⟨key, t⟩
    by_cases eq : key = s
    · subst key
      exact ⟨t, by simp [lookup], sound s t (by simp)⟩
    · have tail : s ∈ table.map Prod.fst := by
        simpa [Ne.symm eq] using h
      obtain ⟨v, found, typed⟩ := ih
        (fun key v mem => sound key v (List.mem_cons_of_mem _ mem)) tail
      exact ⟨v, by simp [lookup, eq, found], typed⟩

private def recover (u : List Ty) (table : TermTable) (entry : Entry) : Option Term := do
  let ((Γ, a), rule) := entry
  match rule with
  | .hyp => return .var (← position a Γ)
  | .intro =>
    match a with
    | .atom _ => none
    | .arr domain result => do
      let extended := domain :: Γ
      let canonical := project u extended
      let premise ← lookup table (canonical, result)
      let lifted ← reindex canonical extended premise
      let (inferred, abstracted) ← abstractHead Γ domain lifted
      if inferred = result then some abstracted else none
  | .elim domain => do
    return .app (← lookup table (Γ, arr domain a)) (← lookup table (Γ, domain))

private theorem recover_complete {u : List Ty} {entries : List Entry} {table : TermTable}
    (keys : entries.map Prod.fst ⊆ table.map Prod.fst) (sound : TableSound table)
    (entry : Entry)
    (choice : rule? u entries entry.1 = some entry.2) :
    ∃ t, recover u table entry = some t ∧ HasType entry.1.1 t entry.1.2 := by
  rcases entry with ⟨⟨Γ, a⟩, rule⟩
  have stored {s : State} (h : Marked entries s) :
      ∃ t, lookup table s = some t ∧ HasType s.1 t s.2 :=
    lookup_complete sound (keys h)
  by_cases hyp : a ∈ Γ
  · have eq : TypedSKProofSearch.Rule.hyp = rule := by simpa [rule?, hyp] using choice
    subst rule
    obtain ⟨i, found, typed⟩ := position_complete hyp
    exact ⟨.var i, by simp [recover, found], .var typed⟩
  · by_cases introduction : introReady u entries (Γ, a) = true
    · have eq : TypedSKProofSearch.Rule.intro = rule := by
        simpa [rule?, hyp, introduction] using choice
      subst rule
      cases a with
      | atom n => simp [introReady] at introduction
      | arr domain result =>
        have marked : Marked entries (project u (domain :: Γ), result) :=
          marked_iff.mp (by simpa [introReady] using introduction)
        obtain ⟨t, found, typed⟩ := stored marked
        have subset : project u (domain :: Γ) ⊆ domain :: Γ :=
          fun {_ : Ty} h => (mem_project.mp h).2
        obtain ⟨lifted, el, tl⟩ := reindex_complete subset typed
        obtain ⟨resultTerm, er, tr⟩ :=
          abstractHead_complete Γ domain lifted result ((TypedSK.infer_iff _ _ _).mpr tl)
        exact ⟨resultTerm, by simp [recover, found, el, er], tr⟩
    · cases pick : u.find? (elimReady entries (Γ, a)) with
      | none => simp [rule?, hyp, introduction, pick] at choice
      | some domain =>
        have eq : TypedSKProofSearch.Rule.elim domain = rule := by
          simpa [rule?, hyp, introduction, pick] using choice
        subst rule
        have applicable : elimReady entries (Γ, a) domain = true := List.find?_some pick
        have both : Marked entries (Γ, arr domain a) ∧ Marked entries (Γ, domain) := by
          simpa only [elimReady, Bool.and_eq_true, marked_iff] using applicable
        obtain ⟨f, ef, hf⟩ := stored both.1
        obtain ⟨x, ex, hx⟩ := stored both.2
        exact ⟨.app f x, by simp [recover, ef, ex], .app hf hx⟩

/-- P1 records newer rounds before older rounds. Recursion visits the tail
first, so each node reads only terms already constructed. -/
private def replay (u : List Ty) : List Entry → Option TermTable
  | [] => some []
  | entry :: older => do
    let table ← replay u older
    let t ← recover u table entry
    return (entry.1, t) :: table

private def Replayable (u : List Ty) (entries : List Entry) : Prop :=
  ∃ table, replay u entries = some table ∧ TableSound table ∧
    table.map Prod.fst = entries.map Prod.fst

private theorem replay_prepend {u : List Ty} {old : List Entry}
    (base : Replayable u old) (fresh : List Entry)
    (rule : ∀ e ∈ fresh, rule? u old e.1 = some e.2) :
    Replayable u (fresh ++ old) := by
  induction fresh with
  | nil => exact base
  | cons e tail ih =>
    obtain ⟨table, prev, sound, keys⟩ := ih (fun item mem =>
      rule item (List.mem_cons_of_mem _ mem))
    have subset : old.map Prod.fst ⊆ table.map Prod.fst := by
      intro s mem
      rw [keys, List.map_append]
      exact List.mem_append_right _ mem
    obtain ⟨t, found, typed⟩ := recover_complete subset sound e
      (rule e List.mem_cons_self)
    refine ⟨(e.1, t) :: table, ?_, ?_, ?_⟩
    · simp [replay, prev, found]
    · intro s v mem
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        exact typed
      · exact sound s v mem
    · simp [keys]

private theorem saturate_replayable (u : List Ty) (fuel : Nat)
    (pending : List State) (entries : List Entry) (base : Replayable u entries) :
    Replayable u (saturate u fuel pending entries) := by
  induction fuel generalizing pending entries with
  | zero => exact base
  | succ fuel ih =>
    cases picked : sift u entries pending with
    | nil => simpa [saturate, picked] using base
    | cons e tail =>
      have fresh : Replayable u ((e :: tail) ++ entries) :=
        replay_prepend base (e :: tail) (fun entry h =>
          (sift_mem (u := u) (table := entries) (pending := pending)
            (by simpa [picked] using h)).2)
      simpa only [saturate, picked] using
        ih (discard (e :: tail) pending) ((e :: tail) ++ entries) fresh

private theorem trace_replayable (Γ : List Ty) (a : Ty) :
    Replayable (formulas Γ a) (trace Γ a) := by
  unfold trace
  apply saturate_replayable
  exact ⟨[], rfl, by simp [TableSound], rfl⟩

/-- Recover the root at its original positions and check its inferred type. -/
def extractTerm (Γ : List Ty) (a : Ty) : Option Term := do
  let u := formulas Γ a
  let table ← replay u (trace Γ a)
  let canonical := project u Γ
  let t ← lookup table (canonical, a)
  let term ← reindex canonical Γ t
  if infer Γ term = some a then some term else none

theorem extractTerm_typed (Γ : List Ty) (a : Ty) (t : Term)
    (h : extractTerm Γ a = some t) : HasType Γ t a := by
  unfold extractTerm at h
  cases ht : replay (formulas Γ a) (trace Γ a) with
  | none => simp [ht] at h
  | some table =>
    cases hr : lookup table (project (formulas Γ a) Γ, a) with
    | none => simp [ht, hr] at h
    | some root =>
      cases hi : reindex (project (formulas Γ a) Γ) Γ root with
      | none => simp [ht, hr, hi] at h
      | some term =>
        by_cases typed : infer Γ term = some a
        · have same : term = t := by simpa [ht, hr, hi, typed] using h
          subst t
          exact (TypedSK.infer_iff Γ term a).mp typed
        · simp [ht, hr, hi, typed] at h

/-- Successful P1 search computes a checked witness in the original context. -/
theorem extractTerm_iff_search (Γ : List Ty) (a : Ty) :
    (∃ t, extractTerm Γ a = some t) ↔ TypedSKProofSearch.search Γ a = true := by
  constructor
  · rintro ⟨t, found⟩
    apply (TypedSKProofSearch.search_iff_derives Γ a).mpr
    exact (TypedSK.derives_iff Γ a).mpr
      ⟨t, (TypedSK.infer_iff Γ t a).mpr (extractTerm_typed Γ a t found)⟩
  · intro yes
    let u := formulas Γ a
    have marked : Marked (trace Γ a) (project u Γ, a) := marked_iff.mp yes
    obtain ⟨table, er, sound, keys⟩ := trace_replayable Γ a
    have present : (project u Γ, a) ∈ table.map Prod.fst := by
      rw [keys]
      exact marked
    obtain ⟨root, found, typed⟩ := lookup_complete sound present
    have subset : project u Γ ⊆ Γ := fun {_ : Ty} h => (mem_project.mp h).2
    obtain ⟨term, ei, ht⟩ := reindex_complete subset typed
    have inferred := (TypedSK.infer_iff Γ term a).mpr ht
    exact ⟨term, by simp [extractTerm, u, er, found, ei, inferred]⟩

open WordNetwork (Program Config Fault Tape tick run)

private abbrev MachineResult := Fault ⊕ (Bool × Tape)

private abbrev Stops {states : Nat} (p : Program states) (c : Config) : Prop :=
  ∃ fuel, (run p fuel c).isSome = true

private def FirstStop {states : Nat} (p : Program states) (c : Config) :=
  {res : Nat × MachineResult //
    run p res.1 c = some res.2 ∧ ∀ fuel < res.1, run p fuel c = none}

private theorem next_stops {states : Nat} {p : Program states} {c next : Config}
    (step : tick p c = .next next) (stops : Stops p c) : Stops p next := by
  obtain ⟨fuel, done⟩ := stops
  cases fuel with
  | zero => simp [run] at done
  | succ fuel =>
    exact ⟨fuel, by simpa [run, step] using done⟩

private theorem next_measure {states : Nat} {p : Program states} {c next : Config}
    (step : tick p c = .next next) (stops : Stops p c) (nextStops : Stops p next) :
    Nat.find nextStops < Nat.find stops := by
  have hit := Nat.find_spec stops
  cases fuel : Nat.find stops with
  | zero => simp [fuel, run] at hit
  | succ fuel =>
    have hn : (run p fuel next).isSome = true := by simpa [fuel, run, step] using hit
    exact Nat.lt_succ_of_le (Nat.find_min' nextStops hn)

/-- Follow the selected transitions once. The decrease proof only uses the
existence of a stopping budget. It does not compute a bound before the run. -/
private def firstStop {states : Nat} (p : Program states) (c : Config)
    (stops : Stops p c) : FirstStop p c :=
  match step : tick p c with
  | .next next =>
    let recResult := firstStop p next (next_stops step stops)
    ⟨(recResult.val.1 + 1, recResult.val.2),
      by simpa [run, step] using recResult.property.1,
      by
        intro fuel small
        cases fuel with
        | zero => rfl
        | succ n =>
          exact (show run p (n + 1) c = none by
            simpa [run, step] using recResult.property.2 n (Nat.lt_of_succ_lt_succ small))⟩
  | .halt b tape =>
    ⟨(1, .inr (b, tape)), by simp [run, step],
      by intro fuel small; have eq : fuel = 0 := by omega; subst fuel; rfl⟩
  | .invalid e =>
    ⟨(1, .inl e), by simp [run, step],
      by intro fuel small; have eq : fuel = 0 := by omega; subst fuel; rfl⟩
termination_by Nat.find stops
decreasing_by exact next_measure step stops _

private theorem run_preserves_stop {states : Nat} (p : Program states)
    {fuel extra : Nat} {c : Config} {out : MachineResult}
    (done : run p fuel c = some out) : run p (fuel + extra) c = some out := by
  induction fuel generalizing c with
  | zero => simp [run] at done
  | succ n ih =>
    rw [Nat.succ_add, run]
    cases step : tick p c with
    | next next => exact ih (by simpa [run, step] using done)
    | halt b tape => simpa [run, step] using done
    | invalid fault => simpa [run, step] using done

private theorem first_outcome {states : Nat} {p : Program states} {c : Config}
    (first : FirstStop p c) {fuel : Nat} {out : MachineResult}
    (done : run p fuel c = some out) : first.val.2 = out := by
  have le : first.val.1 ≤ fuel := by
    by_contra notLe
    have none := first.property.2 fuel (Nat.lt_of_not_ge notLe)
    rw [none] at done
    cases done
  have agree := run_preserves_stop p (extra := fuel - first.val.1) first.property.1
  rw [Nat.add_sub_of_le le, done] at agree
  exact (Option.some.inj agree).symm

private theorem both_stop {Γ : List Ty} {t : Term} {a : Ty}
    (typed : HasType Γ t a) :
    Stops checkingTarget.program (checkingTarget.initial (encodeInput Γ t)) ∧
      Stops normalizingTarget.program (normalizingTarget.initial (encodeInput Γ t)) := by
  obtain ⟨e, accepted⟩ := (accepted_iff_type Γ t a).mpr typed
  have read := (replay_iff checkingTarget normalizingTarget Γ t a e).mp accepted
  constructor
  · refine ⟨e.checkingFuel, ?_⟩
    have observed := read.1
    unfold readRun at observed
    cases h : run checkingTarget.program e.checkingFuel
        (checkingTarget.initial (encodeInput Γ t)) with
    | none => simp [h, readOutcome] at observed
    | some r => rfl
  · refine ⟨e.evaluationFuel, ?_⟩
    have observed := read.2
    unfold readRun at observed
    cases h : run normalizingTarget.program e.evaluationFuel
        (normalizingTarget.initial (encodeInput Γ t)) with
    | none => simp [h, readOutcome] at observed
    | some r => rfl

private def checkStop {Γ : List Ty} {t : Term} {a : Ty} (typed : HasType Γ t a) :=
  firstStop checkingTarget.program (checkingTarget.initial (encodeInput Γ t)) (both_stop typed).1

private def evalStop {Γ : List Ty} {t : Term} {a : Ty} (typed : HasType Γ t a) :=
  firstStop normalizingTarget.program (normalizingTarget.initial (encodeInput Γ t)) (both_stop typed).2

/-- Extract both original budgets and the returned normal frame from the two
actual L3 machines. The type proof witnesses termination of each machine. -/
def buildEvidence (Γ : List Ty) (t : Term) (a : Ty) (typed : HasType Γ t a) :
    Option Evidence := do
  let checked := (checkStop typed).val
  match readOutcome (some checked.2) with
  | .ok (true, bits) =>
    if bits = encodeResult (.accepted a) then
      let evaluated := (evalStop typed).val
      match readOutcome (some evaluated.2) with
      | .ok (true, bits) => do
        let (original, normal) ← decodeInput bits
        if original = Γ then some ⟨checked.1, evaluated.1, normal⟩ else none
      | _ => none
    else none
  | _ => none

private theorem first_read {states : Nat} (machine : TypedSKProofAcceptance.Target states)
    (input : Bits) (first : FirstStop machine.program (machine.initial input))
    (fuel : Nat) (payload : Bool × Bits)
    (observed : readRun machine fuel input = .ok payload) :
    readOutcome (some first.val.2) = .ok payload := by
  unfold readRun at observed
  cases h : run machine.program fuel (machine.initial input) with
  | none => simp [h, readOutcome] at observed
  | some result =>
    rw [first_outcome first h]
    simpa [h] using observed

private theorem read_first_budget {states : Nat} (machine : TypedSKProofAcceptance.Target states)
    (input : Bits) (first : FirstStop machine.program (machine.initial input)) :
    readRun machine first.val.1 input = readOutcome (some first.val.2) := by
  unfold readRun
  rw [first.property.1]

private theorem buildEvidence_spec (Γ : List Ty) (t : Term) (a : Ty) (typed : HasType Γ t a) :
    ∃ e, buildEvidence Γ t a typed = some e ∧ accept Γ t a e = .ok () ∧
      (∀ fuel < e.checkingFuel,
        readRun checkingTarget fuel (encodeInput Γ t) = .error .fuel) ∧
      (∀ fuel < e.evaluationFuel,
        readRun normalizingTarget fuel (encodeInput Γ t) = .error .fuel) := by
  obtain ⟨original, accepted⟩ := (accepted_iff_type Γ t a).mpr typed
  have read := (replay_iff checkingTarget normalizingTarget Γ t a original).mp accepted
  have checked := first_read checkingTarget (encodeInput Γ t) (checkStop typed) _ _ read.1
  have evaluated := first_read normalizingTarget (encodeInput Γ t) (evalStop typed) _ _ read.2
  let e : Evidence := ⟨(checkStop typed).val.1, (evalStop typed).val.1, original.normal⟩
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · simp [buildEvidence, checked, evaluated, TypedSKCodec.decodeInput_encodeInput, e]
  · apply (replay_iff checkingTarget normalizingTarget Γ t a e).mpr
    exact ⟨(read_first_budget _ _ _).trans checked, (read_first_budget _ _ _).trans evaluated⟩
  · intro fuel tooSmall
    unfold readRun
    rw [(checkStop typed).property.2 fuel tooSmall]
    rfl
  · intro fuel tooSmall
    unfold readRun
    rw [(evalStop typed).property.2 fuel tooSmall]
    rfl

/-- A successful search returns the annotated term and the original L3 submission. -/
def extract (Γ : List Ty) (a : Ty) : Option (Term × Evidence) :=
  match h : extractTerm Γ a with
  | none => none
  | some t => (buildEvidence Γ t a (extractTerm_typed Γ a t h)).map fun e => (t, e)

theorem extract_valid (Γ : List Ty) (a : Ty) (t : Term) (e : Evidence)
    (h : extract Γ a = some (t, e)) :
    accept Γ t a e = .ok () ∧
      (∀ fuel < e.checkingFuel, readRun checkingTarget fuel (encodeInput Γ t) = .error .fuel) ∧
      (∀ fuel < e.evaluationFuel, readRun normalizingTarget fuel (encodeInput Γ t) = .error .fuel) := by
  unfold extract at h
  cases extracted : extractTerm Γ a with
  | none => simp [extracted] at h
  | some term =>
    obtain ⟨e', obtained, approved, needCheck, needEval⟩ :=
      buildEvidence_spec Γ term a (extractTerm_typed Γ a term extracted)
    have same : (term, e') = (t, e) := by simpa [extracted, obtained] using h
    cases same
    exact ⟨approved, needCheck, needEval⟩

theorem extract_iff_search (Γ : List Ty) (a : Ty) :
    (∃ result, extract Γ a = some result) ↔ TypedSKProofSearch.search Γ a = true := by
  constructor
  · rintro ⟨⟨t, e⟩, found⟩
    have typed := (TypedSKExecutableAcceptance.accept_sound Γ t a e
      (extract_valid Γ a t e found).1).1
    exact (TypedSKProofSearch.search_iff_derives Γ a).mpr
      ((TypedSK.derives_iff Γ a).mpr ⟨t, (TypedSK.infer_iff Γ t a).mpr typed⟩)
  · intro yes
    obtain ⟨t, term⟩ := (extractTerm_iff_search Γ a).mpr yes
    obtain ⟨e, obtained, _, _, _⟩ :=
      buildEvidence_spec Γ t a (extractTerm_typed Γ a t term)
    exact ⟨(t, e), by simp [extract, term, obtained]⟩

private def A := atom 0
private def B := atom 1
private def C := atom 2

example : (extractTerm [] (arr A A)).bind (infer []) = some (arr A A) := by decide
example : (extractTerm [] (arr A (arr B A))).bind (infer []) = some (arr A (arr B A)) :=
  by decide
example : (extractTerm [B, A, A] A).map
    (fun t => match t with | .var i => i | _ => 0) = some 1 := by decide
example : (extractTerm [arr A B, A] B).bind (infer [arr A B, A]) = some B := by decide
example : (extractTerm [] A).isNone = true := by decide

#guard (extractTerm [] (arr (arr A B) (arr (arr B C) (arr A C)))).isSome

end D5.S0.Rewriting.TypedSKProofEvidence
