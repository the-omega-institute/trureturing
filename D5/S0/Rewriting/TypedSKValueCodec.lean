/- GID: D5/S0/Rewriting/TypedSKValueCodec
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKValueCodec
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Pairing]
   utility: none
   digest: Length/value frames preserve raw bits, fuel and complete readouts. -/

module

public import D5.S0.Computability.PhysicalDivider.WordArithmetic
public import D5.S0.Rewriting.TypedSKProofAcceptance
public import Mathlib.Computability.PartrecCode

/-! Length/value frames preserve arbitrary bitstrings, source fuel and complete readouts. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKValueCodec

open TypedSKCodec (Bits)
open TypedSKProofAcceptance (ReadError)
open Lax51Proofs.RamToTM
  (bitsValue fixedBits fixedBits_length bitsValue_fixedBits fixedBits_bitsValue)

abbrev RunResult := Except ReadError (Bool × Bits)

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

/-- The length/value frame is injective. -/
theorem bitCode_injective : Function.Injective bitCode := by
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

/-- Tagged result frames are injective. -/
theorem packRun_injective : Function.Injective packRun := by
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

end D5.S0.Rewriting.TypedSKValueCodec
