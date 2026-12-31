/- GID: D5/S0/Computability/DescriptionComplexity/ControllerDescription
   generality: G
   mirror-B: D5/B/S0/Computability/DescriptionComplexity/ControllerDescription
   mirror-E: none(waiver:semantic-table-description)
   anchors: []
   utility: none
   digest: Independently specified finite table entries have a sharp prefix description capacity. -/

import Mathlib.Algebra.BigOperators.Fin

/-! Exact description capacity for the full product of legal table entries. -/

namespace D5.S0.Computability.DescriptionComplexity.ControllerDescription

set_option autoImplicit false

abbrev Behavior (keys choices : Nat) := Fin keys → Fin choices
abbrev Bits := List (Fin 2)

/-- A deterministic description of every table, with no prefix ambiguity
between different tables. A fixed dictionary gives the meanings of the indices. -/
structure Description (keys choices width : Nat) where
  encode : Behavior keys choices → Bits
  decode : Bits → Option (Behavior keys choices)
  roundtrip : ∀ table, decode (encode table) = some table
  bounded : ∀ table, (encode table).length ≤ width
  prefixUnique : ∀ a b, encode a <+: encode b → a = b

private def padded (word : Bits) (width : Nat) : Bits :=
  word ++ List.replicate (width - word.length) 0

private theorem padded_length (word : Bits) (width : Nat) (h : word.length ≤ width) :
    (padded word width).length = width := by
  simp [padded, Nat.add_sub_of_le h]

private def paddedWord {keys choices width : Nat} (d : Description keys choices width)
    (table : Behavior keys choices) : Fin width → Fin 2 :=
  fun i => (padded (d.encode table) width)[i.val]'
    (by rw [padded_length _ _ (d.bounded table)]; exact i.isLt)

private theorem paddedWord_injective {keys choices width : Nat}
    (d : Description keys choices width) : Function.Injective (paddedWord d) := by
  intro a b h
  have ha := padded_length (d.encode a) width (d.bounded a)
  have hb := padded_length (d.encode b) width (d.bounded b)
  have he : padded (d.encode a) width = padded (d.encode b) width := by
    apply List.ext_getElem (ha.trans hb.symm)
    intro i ia ib
    have hi : i < width := ha ▸ ia
    exact congrFun h ⟨i, hi⟩
  have pa : d.encode a <+: padded (d.encode a) width := List.prefix_append _ _
  have pb : d.encode b <+: padded (d.encode b) width := List.prefix_append _ _
  rw [← he] at pb
  exact (List.prefix_or_prefix_of_prefix pa pb).elim (d.prefixUnique a b)
    (fun hba => (d.prefixUnique b a hba).symm)

private def encodeOrdinal {keys choices width : Nat} (fits : choices ^ keys ≤ 2 ^ width)
    (table : Behavior keys choices) : Bits :=
  List.ofFn (finFunctionFinEquiv.symm (Fin.castLE fits (finFunctionFinEquiv table)))

/-- Read an exact length frame and reject the ranks outside the full table family. -/
private def decodeOrdinal (keys choices width : Nat) (word : Bits) :
    Option (Behavior keys choices) :=
  if h : word.length = width then
    let rank := finFunctionFinEquiv (fun i : Fin width => word[i.val]'(h ▸ i.isLt))
    if valid : rank.val < choices ^ keys then
      some (finFunctionFinEquiv.symm ⟨rank.val, valid⟩)
    else none
  else none

private theorem ordinal_roundtrip {keys choices width : Nat}
    (fits : choices ^ keys ≤ 2 ^ width) (table : Behavior keys choices) :
    decodeOrdinal keys choices width (encodeOrdinal fits table) = some table := by
  unfold encodeOrdinal decodeOrdinal
  split
  next hw =>
    have words :
        (fun i : Fin width =>
          (List.ofFn (finFunctionFinEquiv.symm
            (Fin.castLE fits (finFunctionFinEquiv table))))[i.val]'(hw.symm ▸ i.isLt)) =
        finFunctionFinEquiv.symm (Fin.castLE fits (finFunctionFinEquiv table)) := by
      funext i
      simp
    rw [words, Equiv.apply_symm_apply]
    change (if valid : (finFunctionFinEquiv table).val < choices ^ keys then
      some (finFunctionFinEquiv.symm ⟨(finFunctionFinEquiv table).val, valid⟩) else none) =
      some table
    rw [dite_eq_left (finFunctionFinEquiv table).isLt]
    exact congrArg some (finFunctionFinEquiv.symm_apply_apply table)
  next hw => exact False.elim (hw List.length_ofFn)

/-- The executable fixed-frame description of a complete table by its
ordinal. Encode and decode share the same dictionary sizes and budget. -/
def ordinalDescription {keys choices width : Nat}
    (fits : choices ^ keys ≤ 2 ^ width) : Description keys choices width where
  encode := encodeOrdinal fits
  decode := decodeOrdinal keys choices width
  roundtrip := ordinal_roundtrip fits
  bounded := fun _ => by simp [encodeOrdinal]
  prefixUnique := by
    intro a b hp
    obtain ⟨tail, htail⟩ := hp
    have len := congrArg List.length htail
    simp only [encodeOrdinal, List.length_ofFn, List.length_append] at len
    have nil : tail = [] := List.length_eq_zero_iff.mp (by omega)
    have same : encodeOrdinal fits a = encodeOrdinal fits b := by
      simpa [nil] using htail
    have decoded := congrArg (decodeOrdinal keys choices width) same
    rw [ordinal_roundtrip, ordinal_roundtrip] at decoded
    exact Option.some.inj decoded

/-- The exact worst-case budget for a finite table with independent legal choices.
Dictionaries and width are supplied to the decoder. This counts the bits of the
resulting description, including every bit read by that decoder. -/
theorem prefix_description_capacity (keys choices width : Nat) :
    Nonempty (Description keys choices width) ↔ choices ^ keys ≤ 2 ^ width := by
  constructor
  · rintro ⟨d⟩
    have card := Fintype.card_le_of_injective (paddedWord d) (paddedWord_injective d)
    simpa [Fintype.card_fun] using card
  · exact fun fits => ⟨ordinalDescription fits⟩

end D5.S0.Computability.DescriptionComplexity.ControllerDescription
