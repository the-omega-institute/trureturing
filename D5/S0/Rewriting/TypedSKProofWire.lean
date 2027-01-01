/- GID: D5/S0/Rewriting/TypedSKProofWire
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKProofWire
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Pairing]
   utility: kind=checker; basis=terminal=gid:D5/S0/Rewriting/TypedSKProofWire.decode_exact; instance=D5/S0/Rewriting/TypedSKProofWire.decode
   digest: A numerical positive certificate is recovered exactly for the original typed SK proof-search request. -/

import D5.S0.Rewriting.TypedSKGoalCodec

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKProofWire

open TypedSK (Ty Term)
open TypedSKCodec (decodeInput encodeInput decodeInput_exact)
open TypedSKProofAcceptance (Evidence)
open TypedSKValueCodec (bitCode bitDecode bitDecode_exact)

private def termCode (t : Term) : Nat :=
  bitCode (encodeInput [] t)

private def readTerm (code : Nat) : Option Term :=
  (bitDecode code).bind fun bits =>
    match decodeInput bits with
    | some ([], t) => some t
    | _ => none

private theorem readTerm_exact (code : Nat) (t : Term) :
    readTerm code = some t ↔ code = termCode t := by
  constructor
  · intro read
    simp only [readTerm, Option.bind_eq_some_iff] at read
    obtain ⟨bits, framed, decoded⟩ := read
    split at decoded
    next parsed parsedFrame =>
      cases decoded
      rw [(bitDecode_exact _ _).mp framed, (decodeInput_exact _ _ _).mp parsedFrame]
      rfl
    next => contradiction
  · rintro rfl
    simp only [readTerm, termCode, (bitDecode_exact _ _).mpr rfl,
      Option.bind_some, TypedSKCodec.decodeInput_encodeInput]

private def body (t : Term) (e : Evidence) : Nat :=
  Nat.pair (termCode t) (Nat.pair (termCode e.normal) (Nat.pair e.checkingFuel e.evaluationFuel))

private def readBody (code : Nat) : Option (Term × Evidence) :=
  let term := code.unpair.1
  let normalAndFuels := code.unpair.2
  let normal := normalAndFuels.unpair.1
  let fuels := normalAndFuels.unpair.2
  (readTerm term).bind fun t =>
    (readTerm normal).map fun nf => (t, ⟨fuels.unpair.1, fuels.unpair.2, nf⟩)

private theorem readBody_exact (code : Nat) (t : Term) (e : Evidence) :
    readBody code = some (t, e) ↔ code = body t e := by
  constructor
  · intro h
    simp only [readBody, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨term, parsed, ⟨normal, parsedNormal, equal⟩⟩ := h
    cases equal
    rw [body, ← (readTerm_exact _ _).mp parsed, ← (readTerm_exact _ _).mp parsedNormal]
    simp only [Nat.pair_unpair]
  · rintro rfl
    cases e
    simp only [readBody, body, Nat.unpair_pair, (readTerm_exact _ _).mpr rfl,
      Option.bind_some, Option.map_some]

/-- Tag zero identifies the positive payload. The original request code precedes the tag. -/
def encode (Γ : List Ty) (a : Ty) (t : Term) (e : Evidence) : Nat :=
  Nat.pair (TypedSKGoalCodec.encode Γ a) (Nat.pair 0 (body t e))

/-- The caller supplies the original request. Only an exact request code and positive tag
allow the payload to be passed to the independent verifier. -/
def decode (Γ : List Ty) (a : Ty) (code : Nat) : Option (Term × Evidence) :=
  let request := code.unpair.1
  let tagged := code.unpair.2
  if request = TypedSKGoalCodec.encode Γ a ∧ tagged.unpair.1 = 0 then
    readBody tagged.unpair.2
  else none

/-- Decoding preserves the annotated term, normal form and both budgets, with exact request binding. -/
theorem decode_exact (Γ : List Ty) (a : Ty) (code : Nat) (t : Term) (e : Evidence) :
    decode Γ a code = some (t, e) ↔ code = encode Γ a t e := by
  constructor
  · intro h
    simp only [decode] at h
    split at h
    next matched =>
      obtain ⟨request, tag⟩ := matched
      have payload := (readBody_exact _ _ _).mp h
      rw [encode, ← request, ← tag, ← payload, Nat.pair_unpair, Nat.pair_unpair]
    next => contradiction
  · rintro rfl
    simp only [decode, encode, Nat.unpair_pair, and_self, ite_true,
      (readBody_exact _ _ _).mpr rfl]

private def A : Ty := .atom 0
private def B : Ty := .atom 1
private def sample : Evidence := ⟨11, 12, .var 1⟩

example : decode [B, A, A] A (encode [B, A, A] A (.var 1) sample) = some (.var 1, sample) :=
  (decode_exact _ _ _ _ _).mpr rfl
example : (decode [B, A] A (encode [B, A, A] A (.var 1) sample)).isNone = true := by
  simp only [decode, encode, Nat.unpair_pair]; decide
example : (decode [B, A, A] B (encode [B, A, A] A (.var 1) sample)).isNone = true := by
  simp only [decode, encode, Nat.unpair_pair]; decide
example : (decode [B, A, A] A
    (Nat.pair (TypedSKGoalCodec.encode [B, A, A] A) (Nat.pair 1 (body (.var 1) sample)))).isNone =
    true := by simp [decode]

end D5.S0.Rewriting.TypedSKProofWire
