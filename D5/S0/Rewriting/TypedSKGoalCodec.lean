/- GID: D5/S0/Rewriting/TypedSKGoalCodec
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKGoalCodec
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/Rewriting/TypedSKGoalCodec.decode_exact; instance=D5/S0/Rewriting/TypedSKGoalCodec.decode
   digest: A numerical proof-search request decodes to precisely the goal and the original ordered context. -/

import D5.S0.Rewriting.TypedSKValueCodec

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKGoalCodec

open TypedSK (Ty)
open TypedSKCodec (Bits Result encodeResult decodeResult decodeResult_exact)
open TypedSKValueCodec (bitCode bitDecode bitDecode_exact)

/-- A zero continuation bit ends a field. Each payload bit is preceded by one. -/
private def field (bits rest : Bits) : Bits :=
  match bits with
  | [] => false :: rest
  | b :: bs => true :: b :: field bs rest

private def readField : Bits → Option (Bits × Bits)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (readField rest).map fun (bs, suffix) => (b :: bs, suffix)
  | _ => none

private theorem readField_exact (bits payload rest : Bits) :
    readField bits = some (payload, rest) ↔ bits = field payload rest := by
  constructor
  · induction bits using readField.induct generalizing payload rest with
    | case1 suffix =>
      intro h
      cases h
      rfl
    | case2 b bits ih =>
      intro h
      simp only [readField, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs, suffix⟩, found, result⟩ := h
      cases result
      rw [ih bs suffix found]
      rfl
    | case3 bits malformed notPair =>
      cases bits with
      | nil => simp [readField]
      | cons b bits =>
        cases b with
        | false => exact (malformed bits rfl).elim
        | true =>
          cases bits with
          | nil => simp [readField]
          | cons a tail => exact (notPair a tail rfl).elim
  · rintro rfl
    induction payload with
    | nil => rfl
    | cons b bs ih => simp [field, readField, ih]

private theorem rest_lt_field (payload rest : Bits) :
    rest.length < (field payload rest).length := by
  induction payload with
  | nil => simp [field]
  | cons b bs ih => exact Nat.lt_trans ih (Nat.lt_succ_of_le (Nat.le_succ _))

private def typeField (a : Ty) (rest : Bits) : Bits :=
  field (encodeResult (.accepted a)) rest

private def readType (bits : Bits) : Option (Ty × Bits) := do
  let (payload, rest) ← readField bits
  match decodeResult payload with
  | some (.accepted a) => some (a, rest)
  | _ => none

private theorem readType_exact (bits : Bits) (a : Ty) (rest : Bits) :
    readType bits = some (a, rest) ↔ bits = typeField a rest := by
  constructor
  · intro h
    unfold readType at h
    cases parsed : readField bits with
    | none => simp [parsed] at h
    | some frame =>
      obtain ⟨payload, suffix⟩ := frame
      rw [parsed] at h
      change (match decodeResult payload with
        | some (.accepted t) => some (t, suffix)
        | _ => none) = some (a, rest) at h
      split at h
      next t decoded =>
        cases h
        rw [(readField_exact _ _ _).mp parsed, (decodeResult_exact _ _).mp decoded]
        rfl
      next => contradiction
  · rintro rfl
    simp [readType, typeField, (readField_exact _ _ _).mpr rfl,
      TypedSKCodec.decodeResult_encodeResult]

private def contextFields (Γ : List Ty) : Bits :=
  Γ.foldr typeField []

private def readContext : Nat → Bits → Option (List Ty)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
    (readType (b :: bs)).bind fun (a, rest) => (readContext fuel rest).map (a :: ·)

private theorem readContext_sound (fuel : Nat) (bits : Bits) (Γ : List Ty)
    (h : readContext fuel bits = some Γ) : bits = contextFields Γ := by
  induction fuel generalizing bits Γ with
  | zero =>
    cases bits with
    | nil =>
      change some [] = some Γ at h
      cases h
      rfl
    | cons b bs =>
      change none = some Γ at h
      contradiction
  | succ fuel ih =>
    cases bits with
    | nil =>
      change some [] = some Γ at h
      cases h
      rfl
    | cons b bs =>
      simp only [readContext, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨a, rest⟩, typed, ⟨tail, decoded, result⟩⟩ := h
      cases result
      change readContext fuel rest = some tail at decoded
      rw [(readType_exact _ _ _).mp typed, ih _ _ decoded]
      rfl

private theorem readContext_complete (Γ : List Ty) (fuel : Nat)
    (enough : (contextFields Γ).length ≤ fuel) :
    readContext fuel (contextFields Γ) = some Γ := by
  induction Γ generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons a Γ ih =>
    have decrease : (contextFields Γ).length < (contextFields (a :: Γ)).length :=
      rest_lt_field _ _
    have width : ∃ b bs, contextFields (a :: Γ) = b :: bs := by
      cases h : contextFields (a :: Γ) with
      | nil => simp [h] at decrease
      | cons b bs => exact ⟨b, bs, rfl⟩
    obtain ⟨b, bs, parsed⟩ := width
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le decrease enough)).elim
    | succ fuel =>
      have typed : readType (contextFields (a :: Γ)) = some (a, contextFields Γ) :=
        (readType_exact _ _ _).mpr rfl
      rw [parsed] at typed
      rw [parsed, readContext, typed, Option.bind_some]
      exact congrArg (Option.map (a :: ·)) (ih fuel (Nat.lt_succ_iff.mp
        (Nat.lt_of_lt_of_le decrease enough)))

/-- The goal comes first. The remaining fields list assumptions in their original order. -/
def encode (Γ : List Ty) (a : Ty) : Nat :=
  bitCode (typeField a (contextFields Γ))

/-- Decode the entire input, rejecting malformed type, bit or context frames. -/
def decode (input : Nat) : Option (List Ty × Ty) :=
  (bitDecode input).bind fun bits =>
  (readType bits).bind fun (a, rest) =>
  (readContext rest.length rest).map fun Γ => (Γ, a)

/-- Successful decoding is exact, including the order and multiplicity of hypotheses. -/
theorem decode_exact (input : Nat) (Γ : List Ty) (a : Ty) :
    decode input = some (Γ, a) ↔ input = encode Γ a := by
  constructor
  · intro h
    simp only [decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨bits, frame, ⟨⟨goal, rest⟩, typed, ⟨ctx, context, result⟩⟩⟩ := h
    cases result
    change readContext rest.length rest = some Γ at context
    rw [(bitDecode_exact _ _).mp frame, (readType_exact _ _ _).mp typed,
      readContext_sound _ _ _ context]
    rfl
  · rintro rfl
    have framed : bitDecode (encode Γ a) = some (typeField a (contextFields Γ)) :=
      (bitDecode_exact _ _).mpr rfl
    have typed : readType (typeField a (contextFields Γ)) = some (a, contextFields Γ) :=
      (readType_exact _ _ _).mpr rfl
    simp only [decode, framed, Option.bind_some, typed, readContext_complete _ _ (Nat.le_refl _),
      Option.map_some]

private def A : Ty := .atom 0
private def B : Ty := .atom 1

example : decode (encode [] (.arr A A)) = some ([], .arr A A) :=
  (decode_exact _ _ _).mpr rfl
example : decode (encode [] A) = some ([], A) := (decode_exact _ _ _).mpr rfl
example : decode (encode [B, A, A] A) = some ([B, A, A], A) :=
  (decode_exact _ _ _).mpr rfl
example : encode [] A = 117660 := by decide
example : encode [] (.arr A A) = 195468780430250 := by decide
example : decode 0 = none := by decide
example : decode (bitCode (typeField A [true])) = none := by
  have framed : bitDecode (bitCode (typeField A [true])) = some (typeField A [true]) :=
    (bitDecode_exact _ _).mpr rfl
  have typed : readType (typeField A [true]) = some (A, [true]) :=
    (readType_exact _ _ _).mpr rfl
  rw [decode, framed, Option.bind_some, typed]
  rfl

end D5.S0.Rewriting.TypedSKGoalCodec
