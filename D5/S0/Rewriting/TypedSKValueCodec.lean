/- GID: D5/S0/Rewriting/TypedSKValueCodec
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKValueCodec
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Pairing]
   utility: none
   digest: Length/value frames preserve raw bits, fuel and complete readouts. -/

import D5.S0.Computability.PhysicalDivider.WordArithmetic
import D5.S0.Rewriting.TypedSKProofAcceptance
import Mathlib.Computability.PartrecCode

/-! Length/value frames preserve arbitrary bitstrings, source fuel and complete readouts. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKValueCodec

open TypedSKCodec (Bits)
open TypedSKProofAcceptance (ReadError)
open Lax51Proofs.RamToTM
  (bitsValue fixedBits fixedBits_length bitsValue_fixedBits fixedBits_bitsValue)

abbrev RunResult := Except ReadError (Bool × Bits)

private abbrev RunView := Fin 4 ⊕ (Bool × Bits)

private def runResultEquiv : RunResult ≃ RunView where
  toFun
    | .error .fuel => .inl 0
    | .error (.fault .state) => .inl 1
    | .error (.fault .symbol) => .inl 2
    | .error .unreadableTape => .inl 3
    | .ok result => .inr result
  invFun
    | .inl tag =>
      match tag.val with
      | 0 => .error .fuel
      | 1 => .error (.fault .state)
      | 2 => .error (.fault .symbol)
      | _ => .error .unreadableTape
    | .inr result => .ok result
  left_inv r := by
    cases r with
    | error e => cases e with
      | fuel => rfl
      | fault reason => cases reason <;> rfl
      | unreadableTape => rfl
    | ok result => rfl
  right_inv v := by
    cases v with
    | inl tag =>
      rcases tag with ⟨tag, bound⟩
      rcases tag with _ | _ | _ | _ | tag
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    | inr result => rfl

/-- The result type has a finite error coordinate and an unbounded decision payload. -/
instance runResultPrimcodable : Primcodable RunResult :=
  Primcodable.ofEquiv RunView runResultEquiv

/-- The first bit is least significant. The original width is part of the code. -/
def bitCode (bits : Bits) : Nat := Nat.pair bits.length (bitsValue bits)

def bitDecode (code : Nat) : Option Bits :=
  let p := code.unpair
  if p.2 < 2 ^ p.1 then some (fixedBits p.1 p.2) else none

private theorem bitsValue_bound (bits : Bits) : bitsValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
      cases b <;>
        simp only [bitsValue, Nat.bit_val, Bool.toNat_false, Bool.toNat_true,
          List.length_cons, Nat.pow_succ] <;> omega

private theorem bitDecode_bitCode (bits : Bits) : bitDecode (bitCode bits) = some bits := by
  simp [bitDecode, bitCode, bitsValue_bound, fixedBits_bitsValue]

/-- Successful decoding characterizes the exact code of the returned word. -/
theorem bitDecode_exact (code : Nat) (bits : Bits) :
    bitDecode code = some bits ↔ code = bitCode bits := by
  constructor
  · intro h
    dsimp only [bitDecode] at h
    split at h
    next fit =>
      have same := Option.some.inj h
      subst bits
      simp only [bitCode, fixedBits_length, bitsValue_fixedBits, Nat.mod_eq_of_lt fit,
        Nat.pair_unpair]
    next => contradiction
  · rintro rfl
    exact bitDecode_bitCode bits

-- Injectivity follows from the round trip.
example : Function.Injective bitCode := by
  intro a b h
  have decoded := congrArg bitDecode h
  simpa only [bitDecode_bitCode, Option.some.injEq] using decoded

/-- A numeric input carries the original raw word and source fuel. -/
def packInput (input : Bits × Nat) : Nat := Nat.pair (bitCode input.1) input.2

def unpackInput (code : Nat) : Option (Bits × Nat) :=
  let p := code.unpair
  (bitDecode p.1).map fun bits => (bits, p.2)

/-- The numerical interface recovers both fields for every encoded input,
and every successful decode is an encoding of precisely those fields. -/
theorem unpackInput_exact (code : Nat) (input : Bits × Nat) :
    unpackInput code = some input ↔ code = packInput input := by
  constructor
  · intro h
    cases decoded : bitDecode code.unpair.1 with
    | none => simp [unpackInput, decoded] at h
    | some bits =>
      have same : (bits, code.unpair.2) = input := by simpa [unpackInput, decoded] using h
      subst input
      rw [packInput, ← (bitDecode_exact _ _).mp decoded, Nat.pair_unpair]
  · rintro rfl
    rcases input with ⟨bits, fuel⟩
    simp [unpackInput, packInput, bitDecode_bitCode]

/-- Error tags have an empty payload. A decision carries every returned bit. -/
def runFields : RunResult → Nat × Bits
  | .error .fuel => (0, [])
  | .error (.fault .state) => (1, [])
  | .error (.fault .symbol) => (2, [])
  | .error .unreadableTape => (3, [])
  | .ok (false, bits) => (4, bits)
  | .ok (true, bits) => (5, bits)


/-- Encode the fields produced by the source observation. -/
def packRunFrame (frame : Nat × Bits) : Nat := Nat.pair frame.1 (bitCode frame.2)

def packRun (result : RunResult) : Nat := packRunFrame (runFields result)

private def readFields (tag payload : Nat) : Option RunResult :=
  match tag with
  | 0 => if payload = 0 then some (.error .fuel) else none
  | 1 => if payload = 0 then some (.error (.fault .state)) else none
  | 2 => if payload = 0 then some (.error (.fault .symbol)) else none
  | 3 => if payload = 0 then some (.error .unreadableTape) else none
  | 4 => (bitDecode payload).map (fun bits => .ok (false, bits))
  | 5 => (bitDecode payload).map (fun bits => .ok (true, bits))
  | _ => none

def unpackRun (code : Nat) : Option RunResult :=
  let p := code.unpair
  readFields p.1 p.2

private theorem readFields_roundtrip (r : RunResult) :
    readFields (runFields r).1 (bitCode (runFields r).2) = some r := by
  rcases r with err | ⟨b, bits⟩
  · cases err with
    | fuel => rfl
    | fault reason => cases reason <;> rfl
    | unreadableTape => rfl
  · cases b <;> simp [runFields, readFields, bitDecode_bitCode]

private theorem readFields_sound {tag payload : Nat} {r : RunResult}
    (h : readFields tag payload = some r) :
    (tag, payload) = ((runFields r).1, bitCode (runFields r).2) := by
  rcases tag with _ | _ | _ | _ | _ | _ | tag <;> simp only [readFields] at h
  all_goals
    first
    | contradiction
    | (split at h
       next hzero =>
         have same := Option.some.inj h
         subst r
         simp [runFields, hzero, bitCode, bitsValue, Nat.pair]
       next => contradiction)
    | (cases hb : bitDecode payload with
       | none => simp [hb] at h
       | some bits =>
         simp only [hb, Option.map_some] at h
         have same := Option.some.inj h
         subst r
         simp [runFields, (bitDecode_exact _ _).mp hb])

/-- A result code is canonical exactly when the complete source result can
be read back from it. This includes both fault reasons and both decisions. -/
theorem unpackRun_exact (code : Nat) (result : RunResult) :
    unpackRun code = some result ↔ code = packRun result := by
  constructor
  · intro h
    change readFields code.unpair.1 code.unpair.2 = some result at h
    have fields := readFields_sound h
    calc
      code = Nat.pair code.unpair.1 code.unpair.2 := (Nat.pair_unpair code).symm
      _ = Nat.pair (runFields result).1 (bitCode (runFields result).2) := by
        rw [congrArg Prod.fst fields, congrArg Prod.snd fields]
      _ = packRun result := rfl
  · rintro rfl
    simp [unpackRun, packRun, packRunFrame, readFields_roundtrip]

-- The exact decoder law also gives injectivity of the full result frame.
example : Function.Injective packRun := by
  intro a b h
  have decoded := congrArg unpackRun h
  have da : unpackRun (packRun a) = some a :=
    (unpackRun_exact _ _).mpr rfl
  have db : unpackRun (packRun b) = some b :=
    (unpackRun_exact _ _).mpr rfl
  rw [da, db] at decoded
  exact Option.some.inj decoded

/-- Bounds on the bit value and on the two successive pairings. -/
theorem packInput_bound (input : Bits × Nat) :
    let width := input.1.length
    let value := bitsValue input.1
    value < 2 ^ width ∧ bitCode input.1 < (max width value + 1) ^ 2 ∧
      packInput input < (max (bitCode input.1) input.2 + 1) ^ 2 :=
  ⟨bitsValue_bound _, Nat.pair_lt_max_add_one_sq _ _, Nat.pair_lt_max_add_one_sq _ _⟩

private theorem bitCode_primrec : Primrec bitCode := by
  have digit : Primrec₂ Nat.bit :=
    (Primrec.nat_add.comp (Primrec.nat_double.comp Primrec.snd)
      ((Primrec.dom_bool Bool.toNat).comp Primrec.fst)).to₂.of_eq fun b n => by
        rw [Nat.bit_val]
  have step : Primrec₂ (fun (_ : Bits) (p : Bool × Nat) => Nat.bit p.1 p.2) :=
    digit.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right)
  have fold : Primrec (fun bits : Bits => bits.foldr Nat.bit 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) step
  have value : Primrec bitsValue := fold.of_eq fun bits => by
    induction bits with
    | nil => rfl
    | cons b bits ih => exact congrArg (Nat.bit b) ih
  exact Primrec₂.natPair.comp Primrec.list_length value

private def peel (state : Nat × Bits) : Nat × Bits :=
  (state.1.div2, state.1.bodd :: state.2)

private theorem peel_bits (width value : Nat) (suffix : Bits) :
    ((peel^[width]) (value, suffix)).2 = (fixedBits width value).reverse ++ suffix := by
  induction width generalizing value suffix with
  | zero => rfl
  | succ width ih =>
    rw [Function.iterate_succ_apply, peel, ih]
    simp [fixedBits, List.reverse_cons, List.append_assoc]

private theorem fixedBits_primrec : Primrec₂ fixedBits := by
  have step : Primrec peel :=
    (Primrec.nat_div2.comp Primrec.fst).pair
      (Primrec.list_cons.comp (Primrec.nat_bodd.comp Primrec.fst) Primrec.snd)
  have run := Primrec.nat_iterate
    (Primrec.fst : Primrec (@Prod.fst Nat Nat))
    (Primrec.snd.pair (Primrec.const ([] : Bits))) (step.comp₂ Primrec₂.right)
  exact (Primrec.list_reverse.comp (Primrec.snd.comp run)).to₂.of_eq fun width value => by
    rw [peel_bits]
    simp

private theorem bitDecode_primrec : Primrec bitDecode := by
  have pow : Primrec (fun n : Nat => (2 : Nat) ^ n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have width := Primrec.fst.comp Primrec.unpair
  have value := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.nat_lt.comp value (pow.comp width))
    (Primrec.option_some_iff.2 (fixedBits_primrec.comp width value)) (Primrec.const none)

/-- The two input directions are primitive recursive with Mathlib's typed
encodings. The numeric run fields use the same pairing and bit codec. -/
theorem input_codec_primrec : Primrec packInput ∧ Primrec unpackInput :=
  ⟨Primrec₂.natPair.comp (bitCode_primrec.comp Primrec.fst) Primrec.snd,
    Primrec.option_map (bitDecode_primrec.comp (Primrec.fst.comp Primrec.unpair))
      ((Primrec.snd).pair
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).to₂⟩

/-- The numeric fields exported to the compiled checker and normalizer use
this actual result-packing function. -/
theorem packRunFrame_primrec : Primrec packRunFrame :=
  Primrec₂.natPair.comp Primrec.fst (bitCode_primrec.comp Primrec.snd)

private def runViewFields (view : RunView) : Nat × Bits :=
  view.casesOn (fun tag => (tag.val, []))
    (fun result => (bif result.1 then 5 else 4, result.2))

private theorem packRun_primrec : Primrec packRun := by
  have viewFields : Primrec runViewFields := by
    have tag : Primrec (fun result : Bool × Bits => bif result.1 then 5 else 4) :=
      (Primrec.dom_bool (fun b => bif b then (5 : Nat) else 4)).comp Primrec.fst
    exact Primrec.sumCasesOn Primrec.id
      ((Primrec.fin_val.comp Primrec.snd).pair (Primrec.const ([] : Bits))).to₂
      ((tag.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)).to₂
  have fields : Primrec runFields :=
    (viewFields.comp (Primrec.of_equiv (e := runResultEquiv))).of_eq fun result => by
      cases result with
      | error e => cases e with
        | fuel => rfl
        | fault reason => cases reason <;> rfl
        | unreadableTape => rfl
      | ok result =>
        obtain ⟨decision, bits⟩ := result
        cases decision <;> rfl
  exact packRunFrame_primrec.comp fields

private def readRunView (frame : Nat × Nat) : Option RunView :=
  if frame = (0, 0) then some (.inl 0)
  else if frame = (1, 0) then some (.inl 1)
  else if frame = (2, 0) then some (.inl 2)
  else if frame = (3, 0) then some (.inl 3)
  else if frame.1 = 4 then (bitDecode frame.2).map (fun bits => .inr (false, bits))
  else if frame.1 = 5 then (bitDecode frame.2).map (fun bits => .inr (true, bits))
  else none

private theorem readRunView_primrec : Primrec readRunView := by
  have errorFrame (tag : Nat) : PrimrecPred (fun frame : Nat × Nat => frame = (tag, 0)) :=
    Primrec.eq.comp Primrec.id (Primrec.const (tag, 0))
  have error (tag : Fin 4) : Primrec (fun _ : Nat × Nat => some (Sum.inl tag : RunView)) :=
    Primrec.const _
  have decisions (decision : Bool) : Primrec (fun frame : Nat × Nat =>
      (bitDecode frame.2).map (fun bits => (Sum.inr (decision, bits) : RunView))) :=
    Primrec.option_map (bitDecode_primrec.comp Primrec.snd)
      (Primrec.sumInr.comp ((Primrec.const decision).pair Primrec.snd)).to₂
  exact Primrec.ite (errorFrame 0) (error 0) <|
    Primrec.ite (errorFrame 1) (error 1) <|
    Primrec.ite (errorFrame 2) (error 2) <|
    Primrec.ite (errorFrame 3) (error 3) <|
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 4)) (decisions false) <|
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 5)) (decisions true)
      (Primrec.const none)

private theorem readRunView_exact (tag payload : Nat) :
    (readRunView (tag, payload)).map runResultEquiv.symm = readFields tag payload := by
  rcases tag with _ | _ | _ | _ | _ | _ | tag
  · by_cases zero : payload = 0 <;> simp [readRunView, readFields, runResultEquiv, Equiv.symm, zero]
  · by_cases zero : payload = 0 <;> simp [readRunView, readFields, runResultEquiv, Equiv.symm, zero]
  · by_cases zero : payload = 0 <;> simp [readRunView, readFields, runResultEquiv, Equiv.symm, zero]
  · by_cases zero : payload = 0 <;> simp [readRunView, readFields, runResultEquiv, Equiv.symm, zero]
  · cases decoded : bitDecode payload <;>
      simp [readRunView, readFields, runResultEquiv, Equiv.symm, decoded]
  · cases decoded : bitDecode payload <;>
      simp [readRunView, readFields, runResultEquiv, Equiv.symm, decoded]
  · simp [readRunView, readFields]

private theorem unpackRun_primrec : Primrec unpackRun :=
  ((Primrec.option_map₁ (Primrec.of_equiv_symm (e := runResultEquiv))).comp
    (readRunView_primrec.comp Primrec.unpair)).of_eq fun code => by
      change (readRunView code.unpair).map runResultEquiv.symm =
        readFields code.unpair.1 code.unpair.2
      exact readRunView_exact code.unpair.1 code.unpair.2

/-- The existing wire codec is primitive recursive on both the full source result
and the optional result of checking an arbitrary numeric frame. -/
theorem run_codec_primrec : Primrec packRun ∧ Primrec unpackRun :=
  ⟨packRun_primrec, unpackRun_primrec⟩

-- Boundary examples for the typed codec, including the distinction between
-- an empty raw payload and an invalid length/value frame.
example : [bitCode [], bitCode [false], bitCode [false, false],
    bitCode [false, true], bitCode [true]] = [0, 2, 6, 8, 3] := by decide

example : bitDecode (Nat.pair 0 1) = none := by decide
example : unpackInput (Nat.pair (Nat.pair 2 4) 0) = none := by
  simp [unpackInput, bitDecode, Nat.unpair_pair, show ¬ (4 : Nat) < 2 ^ 2 by decide]
example : unpackRun (Nat.pair 0 1) = none := rfl
example : unpackRun (Nat.pair 4 (Nat.pair 0 1)) = none := by
  simp [unpackRun, readFields, bitDecode, Nat.unpair_pair]
example : unpackRun (Nat.pair 6 0) = none := by
  simp [unpackRun, readFields, Nat.unpair_pair]
example : unpackRun (Nat.pair 4 0) = some (.ok (false, [])) := by
  simp [unpackRun, readFields, bitDecode, Nat.unpair_pair, Nat.unpair_zero, fixedBits]
example : packRun (.ok (false, [false, false])) = 40 := by decide
example : packRun (.ok (false, [false, true])) = 68 := by decide
example : packRun (.ok (true, [false, true])) = 69 := by decide
example : [packRun (.error .fuel), packRun (.error (.fault .state)),
    packRun (.error (.fault .symbol)), packRun (.error .unreadableTape),
    packRun (.ok (false, [])), packRun (.ok (true, []))] = [0, 2, 6, 12, 20, 30] := by decide

end D5.S0.Rewriting.TypedSKValueCodec
