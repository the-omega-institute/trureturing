/- GID: D5/S0/Rewriting/TypedSKCodec
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKCodec
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/Rewriting/TypedSKCodec.checkInput_encodeInput; instance=D5/S0/Rewriting/TypedSKCodec.closedIdentityInput
   digest: A framed binary syntax for annotated SK and a postfix checker with an explicit stack. -/

import D5.S0.Rewriting.TypedSK
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKCodec

open TypedSK

abbrev Bits := List Bool

/-- The two variable-width payloads encode naturals without a word-size limit. -/
inductive Token where
  | atom (name : Nat)
  | arrow
  | var (index : Nat)
  | k
  | s
  | app
  | emptyContext
  | addAssumption

private def putNat : Nat → Bits → Bits
  | 0, tail => false :: tail
  | n + 1, tail => true :: putNat n tail

private def readNat : Bits → Option (Nat × Bits)
  | [] => none
  | false :: tail => some (0, tail)
  | true :: tail => (readNat tail).map fun (n, rest) => (n + 1, rest)

private theorem readNat_putNat (n : Nat) (tail : Bits) :
    readNat (putNat n tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [putNat, readNat, ih]

private theorem readNat_sound {input : Bits} {n : Nat} {tail : Bits}
    (h : readNat input = some (n, tail)) : input = putNat n tail := by
  induction input generalizing n tail with
  | nil => simp [readNat] at h
  | cons b input ih =>
    cases b with
    | false =>
      have eq : (0, input) = (n, tail) := Option.some.inj h
      cases eq
      rfl
    | true =>
      cases hn : readNat input with
      | none => simp [readNat, hn] at h
      | some pair =>
        obtain ⟨m, rest⟩ := pair
        have eq : (m + 1, rest) = (n, tail) := by
          apply Option.some.inj
          simpa [readNat, hn] using h
        cases eq
        rw [ih hn]
        rfl

/-- Prepend a complete token packet, preserving the caller's tail. -/
def putToken : Token → Bits → Bits
  | .atom n, r => false :: false :: false :: putNat n r
  | .arrow, r => false :: false :: true :: r
  | .var n, r => false :: true :: false :: putNat n r
  | .k, r => false :: true :: true :: r
  | .s, r => true :: false :: false :: r
  | .app, r => true :: false :: true :: r
  | .emptyContext, r => true :: true :: false :: r
  | .addAssumption, r => true :: true :: true :: r

private def readToken : Bits → Option (Token × Bits)
  | false :: false :: false :: r => (readNat r).map fun (n, tail) => (.atom n, tail)
  | false :: false :: true :: r => some (.arrow, r)
  | false :: true :: false :: r => (readNat r).map fun (n, tail) => (.var n, tail)
  | false :: true :: true :: r => some (.k, r)
  | true :: false :: false :: r => some (.s, r)
  | true :: false :: true :: r => some (.app, r)
  | true :: true :: false :: r => some (.emptyContext, r)
  | true :: true :: true :: r => some (.addAssumption, r)
  | _ => none

private theorem readToken_sound {input : Bits} {t : Token} {tail : Bits}
    (h : readToken input = some (t, tail)) : input = putToken t tail := by
  rcases input with _ | ⟨a, input⟩
  · simp [readToken] at h
  rcases input with _ | ⟨b, input⟩
  · simp [readToken] at h
  rcases input with _ | ⟨c, input⟩
  · simp [readToken] at h
  cases a <;> cases b <;> cases c <;> simp only [readToken] at h
  all_goals
    first
    | have eq := Option.some.inj h
      cases eq
      rfl
    | cases hn : readNat input with
      | none => simp [hn] at h
      | some pair =>
        obtain ⟨n, rest⟩ := pair
        simp only [hn, Option.map_some, Option.some.injEq] at h
        cases h
        rw [readNat_sound hn]
        rfl

/-- Serialize a sequence of complete token packets in order. -/
def putTokens : List Token → Bits
  | [] => []
  | t :: ts => putToken t (putTokens ts)

/-- Fuel bounds the number of token headers. Reading each unary payload consumes bits. -/
private def readTokens : Nat → Bits → Option (List Token)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, b :: r => do
    let (token, tail) ← readToken (b :: r)
    let tokens ← readTokens n tail
    pure (token :: tokens)

private theorem length_putToken (t : Token) (tail : Bits) :
    tail.length + 1 ≤ (putToken t tail).length := by
  have natLength (n : Nat) : tail.length ≤ (putNat n tail).length := by
    induction n with
    | zero => simp [putNat]
    | succ n ih =>
      simp only [putNat, List.length_cons]
      omega
  cases t <;> simp only [putToken, List.length_cons] <;> try omega
  all_goals
    rename_i n
    have h := natLength n
    omega

private theorem length_putTokens (ts : List Token) :
    ts.length ≤ (putTokens ts).length := by
  induction ts with
  | nil => simp [putTokens]
  | cons t ts ih =>
    have h := length_putToken t (putTokens ts)
    simp only [List.length_cons, putTokens]
    omega

private theorem readTokens_cons (n : Nat) (t : Token) (tail : Bits) :
    readTokens (n + 1) (putToken t tail) =
      (readTokens n tail).map (fun ts => t :: ts) := by
  cases t <;> cases h : readTokens n tail <;>
    simp [putToken, readTokens, readToken, readNat_putNat, Option.map, h]

private theorem readTokens_putTokens (ts : List Token) (fuel : Nat)
    (enough : ts.length ≤ fuel) : readTokens fuel (putTokens ts) = some ts := by
  induction ts generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons t ts ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      rw [putTokens, readTokens_cons, ih n (Nat.le_of_succ_le_succ enough)]
      rfl

private theorem readTokens_sound {fuel : Nat} {input : Bits} {ts : List Token}
    (h : readTokens fuel input = some ts) : input = putTokens ts := by
  induction fuel generalizing input ts with
  | zero =>
    cases input with
    | nil =>
      have eq : [] = ts := Option.some.inj h
      cases eq
      rfl
    | cons _ _ => simp [readTokens] at h
  | succ n ih =>
    cases input with
    | nil =>
      have eq : [] = ts := Option.some.inj h
      cases eq
      rfl
    | cons b input =>
      cases ht : readToken (b :: input) with
      | none => simp [readTokens, ht] at h
      | some pair =>
        obtain ⟨t, tail⟩ := pair
        cases hs : readTokens n tail with
        | none => simp [readTokens, ht, hs] at h
        | some tokens =>
          have eq : t :: tokens = ts := by simpa [readTokens, ht, hs] using h
          cases eq
          rw [readToken_sound ht, ih hs]
          rfl

/-- The type frame in postfix order. -/
def tyTokens : Ty → List Token
  | .atom name => [.atom name]
  | .arr a b => tyTokens a ++ tyTokens b ++ [.arrow]

/-- The annotated term frame in postfix order. -/
def termTokens : Term → List Token
  | .var i => [.var i]
  | .k a b => tyTokens a ++ tyTokens b ++ [.k]
  | .s a b c => tyTokens a ++ tyTokens b ++ tyTokens c ++ [.s]
  | .app f x => termTokens f ++ termTokens x ++ [.app]

/-- The context frame restores the original variable positions on decoding. -/
def contextTokens : List Ty → List Token
  | [] => [.emptyContext]
  | a :: Γ => contextTokens Γ ++ tyTokens a ++ [.addAssumption]

private inductive Frame where
  | type (ty : Ty)
  | term (t : Term)
  | context (types : List Ty)

private def build : Token → List Frame → Option (List Frame)
  | .atom n, stack => some (.type (.atom n) :: stack)
  | .arrow, .type b :: .type a :: stack => some (.type (.arr a b) :: stack)
  | .var i, stack => some (.term (.var i) :: stack)
  | .k, .type b :: .type a :: stack => some (.term (.k a b) :: stack)
  | .s, .type c :: .type b :: .type a :: stack => some (.term (.s a b c) :: stack)
  | .app, .term x :: .term f :: stack => some (.term (.app f x) :: stack)
  | .emptyContext, stack => some (.context [] :: stack)
  | .addAssumption, .type a :: .context Γ :: stack => some (.context (a :: Γ) :: stack)
  | _, _ => none

private def buildAll : List Token → List Frame → Option (List Frame)
  | [], stack => some stack
  | t :: ts, stack => (build t stack).bind (buildAll ts)

private theorem buildAll_append (a b : List Token) (stack : List Frame) :
    buildAll (a ++ b) stack = (buildAll a stack).bind (buildAll b) := by
  induction a generalizing stack with
  | nil => rfl
  | cons t a ih =>
    simp only [List.cons_append, buildAll]
    cases h : build t stack with
    | none => rfl
    | some next => exact ih next

private theorem buildType (a : Ty) (stack : List Frame) :
    buildAll (tyTokens a) stack = some (.type a :: stack) := by
  induction a generalizing stack with
  | atom n => rfl
  | arr a b ha hb => simp [tyTokens, buildAll_append, ha, hb, buildAll, build]

private theorem buildTerm (t : Term) (stack : List Frame) :
    buildAll (termTokens t) stack = some (.term t :: stack) := by
  induction t generalizing stack with
  | var i => rfl
  | k a b => simp [termTokens, buildAll_append, buildType, buildAll, build]
  | s a b c => simp [termTokens, buildAll_append, buildType, buildAll, build]
  | app f x hf hx => simp [termTokens, buildAll_append, hf, hx, buildAll, build]

private theorem buildContext (Γ : List Ty) (stack : List Frame) :
    buildAll (contextTokens Γ) stack = some (.context Γ :: stack) := by
  induction Γ generalizing stack with
  | nil => rfl
  | cons a Γ ih => simp [contextTokens, buildAll_append, ih, buildType, buildAll, build]

private def frameTokens : Frame → List Token
  | .type a => tyTokens a
  | .term t => termTokens t
  | .context Γ => contextTokens Γ

private def stackTokens : List Frame → List Token
  | [] => []
  | frame :: stack => stackTokens stack ++ frameTokens frame

private theorem build_sound {t : Token} {stack next : List Frame}
    (h : build t stack = some next) : stackTokens next = stackTokens stack ++ [t] := by
  cases t <;> simp only [build] at h <;> (try split at h) <;> try contradiction
  all_goals
    have eq := Option.some.inj h
    cases eq
    simp [stackTokens, frameTokens, tyTokens, termTokens, contextTokens, List.append_assoc]

private theorem buildAll_sound {ts : List Token} {stack next : List Frame}
    (h : buildAll ts stack = some next) : stackTokens next = stackTokens stack ++ ts := by
  induction ts generalizing stack with
  | nil =>
    have eq : stack = next := Option.some.inj h
    cases eq
    simp
  | cons t ts ih =>
    cases hb : build t stack with
    | none => simp [buildAll, hb] at h
    | some intermediate =>
      have hn : buildAll ts intermediate = some next := by simpa [buildAll, hb] using h
      rw [ih hn, build_sound hb]
      simp [List.append_assoc]

/-- The bit stream carries only the context and annotated syntax. -/
def encodeInput (Γ : List Ty) (t : Term) : Bits :=
  putTokens (contextTokens Γ ++ termTokens t)

/-- Read all tokens and require the complete context and term framing. -/
def decodeInput (input : Bits) : Option (List Ty × Term) := do
  let tokens ← readTokens input.length input
  match buildAll tokens [] with
  | some [.term t, .context Γ] => some (Γ, t)
  | _ => none

/-- The parser recovers the full context and term, including unbounded indices. -/
theorem decodeInput_encodeInput (Γ : List Ty) (t : Term) :
    decodeInput (encodeInput Γ t) = some (Γ, t) := by
  let tokens := contextTokens Γ ++ termTokens t
  change (readTokens (putTokens tokens).length (putTokens tokens)).bind (fun tokens =>
    match buildAll tokens [] with
    | some [.term term, .context context] => some (context, term)
    | _ => none) = _
  rw [readTokens_putTokens _ _ (length_putTokens tokens)]
  simp [tokens, buildAll_append, buildContext, buildTerm]

/-- A successful parse consumes precisely the canonical input encoding. -/
theorem decodeInput_exact (input : Bits) (Γ : List Ty) (t : Term) :
    decodeInput input = some (Γ, t) ↔ input = encodeInput Γ t := by
  constructor
  · intro h
    unfold decodeInput at h
    cases ht : readTokens input.length input with
    | none => simp [ht] at h
    | some tokens =>
      rw [ht] at h
      change (match buildAll tokens [] with
        | some [.term term, .context context] => some (context, term)
        | _ => none) = some (Γ, t) at h
      split at h
      next tm ctx hb =>
        have eq : (ctx, tm) = (Γ, t) := Option.some.inj h
        cases eq
        have hcanon := buildAll_sound hb
        simp only [stackTokens, frameTokens, List.nil_append] at hcanon
        rw [readTokens_sound ht, ← hcanon]
        rfl
      next => contradiction
  · rintro rfl
    exact decodeInput_encodeInput Γ t

/-- The separate checker expects postfix instructions and carries a stack of types. -/
inductive CheckInstruction where
  | lookup (index : Nat)
  | push (ty : Ty)
  | apply

private def checkInstructions : Term → List CheckInstruction
  | .var i => [.lookup i]
  | .k a b => [.push (.arr a (.arr b a))]
  | .s a b c => [.push (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c)))]
  | .app f x => checkInstructions f ++ checkInstructions x ++ [.apply]

private def checkInstruction (Γ : List Ty) : CheckInstruction → List Ty → Option (List Ty)
  | .lookup i, stack => (Γ[i]?).map fun a => a :: stack
  | .push a, stack => some (a :: stack)
  | .apply, a :: .arr domain codomain :: stack =>
    if domain = a then some (codomain :: stack) else none
  | .apply, _ => none

private def execute (Γ : List Ty) : List CheckInstruction → List Ty → Option (List Ty)
  | [], stack => some stack
  | op :: rest, stack => (checkInstruction Γ op stack).bind (execute Γ rest)

private theorem execute_append (Γ : List Ty) (xs ys : List CheckInstruction) (stack : List Ty) :
    execute Γ (xs ++ ys) stack = (execute Γ xs stack).bind (execute Γ ys) := by
  induction xs generalizing stack with
  | nil => rfl
  | cons op xs ih =>
    simp only [List.cons_append, execute]
    cases h : checkInstruction Γ op stack with
    | none => rfl
    | some next => exact ih next

private theorem execute_term (Γ : List Ty) (t : Term) (stack : List Ty) :
    execute Γ (checkInstructions t) stack = (infer Γ t).map (fun a => a :: stack) := by
  induction t generalizing stack with
  | var i => cases h : Γ[i]? <;> simp [checkInstructions, checkInstruction, execute, infer, h]
  | k a b => rfl
  | s a b c => rfl
  | app f x hf hx =>
    simp only [checkInstructions, execute_append, hf, infer]
    cases h₁ : infer Γ f with
    | none => rfl
    | some ty =>
      cases h₂ : infer Γ x with
      | none => simp [hx, h₂]
      | some a =>
        cases ty with
        | atom n => simp [hx, h₂, execute, checkInstruction]
        | arr b c => by_cases h : b = a <;> simp [hx, h₂, execute, checkInstruction, h]

/-- A valid syntax that fails type checking is distinct from malformed input. -/
inductive Result where
  | malformed
  | rejected
  | accepted (ty : Ty)
  deriving DecidableEq

/-- Checking consumes a finite instruction list. Exhausting it gives the type stack. -/
def check (Γ : List Ty) (t : Term) : Result :=
  match execute Γ (checkInstructions t) [] with
  | some [a] => .accepted a
  | _ => .rejected

theorem check_eq_infer (Γ : List Ty) (t : Term) :
    check Γ t = match infer Γ t with
      | none => .rejected
      | some a => .accepted a := by
  simp only [check, execute_term]
  cases infer Γ t <;> rfl

def checkInput (input : Bits) : Result :=
  match decodeInput input with
  | none => .malformed
  | some (Γ, t) => check Γ t

theorem checkInput_encodeInput (Γ : List Ty) (t : Term) :
    checkInput (encodeInput Γ t) = match infer Γ t with
      | none => .rejected
      | some a => .accepted a := by
  simp only [checkInput, decodeInput_encodeInput, check_eq_infer]

/-- Two distinguished status words and a type-tagged payload. -/
def encodeResult : Result → Bits
  | .malformed => [false, false]
  | .rejected => [false, true]
  | .accepted a => true :: putTokens (tyTokens a)

/-- Parse the result using the type syntax alone. -/
def decodeResult : Bits → Option Result
  | [false, false] => some .malformed
  | [false, true] => some .rejected
  | true :: payload => do
    let tokens ← readTokens payload.length payload
    match buildAll tokens [] with
    | some [.type a] => some (.accepted a)
    | _ => none
  | _ => none

theorem decodeResult_encodeResult (result : Result) :
    decodeResult (encodeResult result) = some result := by
  cases result with
  | malformed => rfl
  | rejected => rfl
  | accepted a =>
    simp [encodeResult, decodeResult, readTokens_putTokens _ _ (length_putTokens (tyTokens a)),
      buildType]

/-- Any decoded result uses exactly the corresponding status and payload format. -/
theorem decodeResult_exact (output : Bits) (result : Result) :
    decodeResult output = some result ↔ output = encodeResult result := by
  constructor
  · intro h
    unfold decodeResult at h
    split at h
    · cases Option.some.inj h
      rfl
    · cases Option.some.inj h
      rfl
    · rename_i payload
      cases ht : readTokens payload.length payload with
      | none => simp [ht] at h
      | some tokens =>
        rw [ht] at h
        change (match buildAll tokens [] with
          | some [.type a] => some (.accepted a)
          | _ => none) = some result at h
        split at h
        next ty hb =>
          cases Option.some.inj h
          have hcanon := buildAll_sound hb
          simp only [stackTokens, frameTokens, List.nil_append] at hcanon
          rw [readTokens_sound ht, ← hcanon]
          rfl
        next => contradiction
    · contradiction
  · rintro rfl
    exact decodeResult_encodeResult result

private abbrev baseType := Ty.atom 0

/-- The first concrete consumer checks the full annotation of the closed
identity combinator at the first atomic type. -/
def closedIdentityInput : Bits := encodeInput [] closedIdentity

example : checkInput closedIdentityInput = .accepted (.arr baseType baseType) ∧
    HasType [] closedIdentity (.arr baseType baseType) := by
  have checked : checkInput closedIdentityInput = .accepted (.arr baseType baseType) := rfl
  have agrees := checkInput_encodeInput [] closedIdentity
  change checkInput closedIdentityInput = _ at agrees
  rw [checked] at agrees
  refine ⟨checked, (infer_iff _ _ _).mp ?_⟩
  cases observed : infer [] closedIdentity with
  | none => simp [observed] at agrees
  | some ty =>
    simp only [observed, Result.accepted.injEq] at agrees
    exact congrArg some agrees.symm

example : checkInput (encodeInput [] (identity (.arr baseType baseType))) =
    .accepted (.arr (.arr baseType baseType) (.arr baseType baseType)) := rfl

example : checkInput (encodeInput []
      (.app (.app (.s baseType (.arr baseType baseType) baseType)
        (.k baseType (.arr baseType baseType))) (.k baseType (.arr baseType baseType)))) =
    .rejected := rfl

example : checkInput (encodeInput [baseType] (.app (.var 0) (.var 0))) =
    .rejected := rfl

example : checkInput (encodeInput [] (.var 4096)) = .rejected := by
  rw [checkInput_encodeInput]
  rfl

example : checkInput [true, true] = .malformed := rfl

example : checkInput (encodeInput [] (.var 0) ++ [false]) = .malformed := rfl

end D5.S0.Rewriting.TypedSKCodec
