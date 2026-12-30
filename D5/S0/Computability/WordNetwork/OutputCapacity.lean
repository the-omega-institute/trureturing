/- GID: D5/S0/Computability/WordNetwork/OutputCapacity
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/OutputCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounded word tapes have an exact configuration count and a tight canonical bit-output bound. -/

module

public import D5.S0.Computability.WordNetwork.Simulation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace D5.S0.Computability.WordNetwork.OutputCapacity

open scoped BigOperators

/-- Legal explicit word tapes of at most the given number of cells. -/
abbrev BoundedTape (capacity : Nat) :=
  {t : Tape // t.Valid ∧ t.size ≤ capacity}

/-- Count the stored symbols and one choice of split for every possible length. -/
def tapeCount (capacity : Nat) : Nat :=
  ∑ length : Fin (capacity + 1), (length.val + 1) * 4 ^ length.val

private abbrev SourceTape (capacity : Nat) :=
  {t : Complexity.Tape // t.size ≤ capacity}

private abbrev Joined (capacity : Nat) :=
  {cells : List Complexity.Symbol // cells.length ≤ capacity}

private abbrev Indexed (capacity : Nat) :=
  Σ length : Fin (capacity + 1), Fin (length.val + 1) × (Fin length.val → Complexity.Symbol)

private def symbolEquiv : Complexity.Symbol ≃ Fin 4 where
  toFun := symbolCode
  invFun := symbolOfCode
  left_inv := by
    intro s
    cases s with
    | blank | sep => rfl
    | bit b => cases b <;> rfl
  right_inv := by decide +kernel

private instance : Fintype Complexity.Symbol :=
  Fintype.ofEquiv (Fin 4) symbolEquiv.symm

private theorem encoded_size (t : Complexity.Tape) :
    (encodeTape t).size = t.size := by
  simp [encodeTape, Tape.size, Complexity.Tape.size]

private theorem legal_encoding (cells : List Word) (legal : ∀ w ∈ cells, w.val < 4) :
    ∃ source : List Complexity.Symbol, source.map encodeCell = cells := by
  induction cells with
  | nil => exact ⟨[], rfl⟩
  | cons w cells ih =>
    have hw := legal w (by simp)
    obtain ⟨source, hsource⟩ := ih (fun x hx => legal x (List.mem_cons_of_mem w hx))
    let digit : Fin 4 := ⟨w.val, hw⟩
    have roundtrip := symbolEquiv.apply_symm_apply digit
    have encoded : encodeCell (symbolOfCode digit) = w := by
      apply Fin.ext
      change (symbolEquiv (symbolEquiv.symm digit)).val = digit.val
      exact congrArg (fun v : Fin 4 => v.val) roundtrip
    exact ⟨symbolOfCode digit :: source, by simp only [List.map_cons, encoded, hsource]⟩

private noncomputable def wordEquiv (capacity : Nat) :
    SourceTape capacity ≃ BoundedTape capacity :=
  Equiv.ofBijective
    (fun t => ⟨encodeTape t.val, by
      constructor
      · constructor <;> intro w hw <;>
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hw <;> exact (symbolCode s).isLt
      · rw [encoded_size]
        exact t.property⟩)
    ⟨by
      intro a b same
      apply Subtype.ext
      have tapes : encodeTape a.val = encodeTape b.val := congrArg Subtype.val same
      simpa only [decode_encode_tape, Option.some.injEq] using congrArg decodeTape tapes,
     by
      intro t
      obtain ⟨left, hl⟩ := legal_encoding t.val.left t.property.1.1
      obtain ⟨right, hr⟩ := legal_encoding t.val.right t.property.1.2
      let source : Complexity.Tape := ⟨left, right⟩
      have encode : encodeTape source = t.val := by
        cases t with
        | mk tape ht =>
          cases tape
          simp only [encodeTape, source, hl, hr]
      have fits : source.size ≤ capacity := by
        rw [← encoded_size, encode]
        exact t.property.2
      exact ⟨⟨source, fits⟩, Subtype.ext encode⟩⟩

private def splitEquiv (capacity : Nat) :
    SourceTape capacity ≃ Σ joined : Joined capacity, Fin (joined.val.length + 1) where
  toFun t :=
    ⟨⟨t.val.left ++ t.val.right, by
       simpa only [List.length_append, Complexity.Tape.size] using t.property⟩,
      ⟨t.val.left.length, by simp only [List.length_append]; omega⟩⟩
  invFun p :=
    ⟨⟨p.1.val.take p.2.val, p.1.val.drop p.2.val⟩, by
      simpa only [Complexity.Tape.size, ← List.length_append, List.take_append_drop]
        using p.1.property⟩
  left_inv := by
    intro t
    apply Subtype.ext
    rcases t with ⟨⟨left, right⟩, _⟩
    change Complexity.Tape.mk ((left ++ right).take left.length)
      ((left ++ right).drop left.length) = ⟨left, right⟩
    rw [List.take_left, List.drop_left]
  right_inv := by
    rintro ⟨⟨cells, fit⟩, split⟩
    apply Sigma.ext
    · exact Subtype.ext (List.take_append_drop split.val cells)
    · apply (Fin.heq_ext_iff (congrArg (fun xs : List Complexity.Symbol =>
          xs.length + 1) (List.take_append_drop split.val cells))).2
      exact List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt_succ split.isLt))

private abbrev Rows (capacity : Nat) :=
  Σ length : Fin (capacity + 1), Fin length.val → Complexity.Symbol

private def finiteLength (capacity : Nat) :
    {tuple : Σ length : Nat, Fin length → Complexity.Symbol // tuple.1 ≤ capacity} ≃
      Rows capacity where
  toFun t := ⟨⟨t.val.1, Nat.lt_succ_of_le t.property⟩, t.val.2⟩
  invFun t := ⟨⟨t.1.val, t.2⟩, Nat.le_of_lt_succ t.1.isLt⟩
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

private def joinedRows (capacity : Nat) : Joined capacity ≃ Rows capacity :=
  (Equiv.subtypeEquiv List.equivSigmaTuple (fun _ => Iff.rfl)).trans (finiteLength capacity)

private def rowsIndex (capacity : Nat) :
    (Σ row : Rows capacity, Fin (row.1.val + 1)) ≃ Indexed capacity where
  toFun row := ⟨row.1.1, row.2, row.1.2⟩
  invFun index := ⟨⟨index.1, index.2.2⟩, index.2.1⟩
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨_, _, _⟩; rfl

private noncomputable def tapeIndex (capacity : Nat) : BoundedTape capacity ≃ Indexed capacity :=
  (wordEquiv capacity).symm.trans <|
    (splitEquiv capacity).trans <|
      (Equiv.sigmaCongr (joinedRows capacity) (fun _ => Equiv.refl _)).trans (rowsIndex capacity)

/-- The exact count includes all stored blanks and every split, including a head
over the implicit blank when the right list is empty. -/
theorem bounded_tape_card (capacity : Nat) :
    Nat.card (BoundedTape capacity) = tapeCount capacity := by
  have symbolCount : Fintype.card Complexity.Symbol = 4 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr symbolEquiv
  rw [Nat.card_congr (tapeIndex capacity), Nat.card_eq_fintype_card]
  simp only [Indexed, tapeCount, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, symbolCount]

/-- Distinct required values force distinct terminal observations. The optional
label counts only data the decoder can actually read alongside the bounded tape. -/
theorem faithful_capacity {Label Output : Type} [Finite Label]
    (capacity count : Nat) (terminal : Fin count → Label × BoundedTape capacity)
    (read : Label × BoundedTape capacity → Option Output) (value : Fin count → Output)
    (distinct : Function.Injective value)
    (correct : ∀ i, read (terminal i) = some (value i)) :
    Nat.card (Set.range terminal) = count ∧ count ≤ Nat.card Label * tapeCount capacity := by
  have separated : Function.Injective terminal := by
    intro i j same
    apply distinct
    exact Option.some.inj ((correct i).symm.trans ((congrArg read same).trans (correct j)))
  let finiteTapes : Finite (BoundedTape capacity) := Finite.of_equiv _ (tapeIndex capacity).symm
  have bound := Nat.card_le_card_of_injective terminal separated
  rw [Nat.card_prod, bounded_tape_card, Nat.card_fin] at bound
  refine ⟨?_, bound⟩
  simpa only [Nat.card_fin] using Nat.card_range_of_injective separated

private theorem bitPrefix (xs : List Bool) : Complexity.Tape.bits (xs.map Complexity.Symbol.bit) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (List.cons b) ih

/-- A canonical bit-prefix family of length n fits a capacity limit exactly
when that limit permits n explicit cells. The input layout attains the bound. -/
theorem canonical_bit_capacity (length capacity : Nat) :
    (∀ bits : Fin length → Bool, ∃ tape : Complexity.Tape,
      tape.output = List.ofFn bits ∧ tape.size ≤ capacity) ↔ length ≤ capacity := by
  constructor
  · intro correct
    obtain ⟨tape, displayed, fits⟩ := correct (fun _ => false)
    have width := tape.output_length_le
    rw [displayed, List.length_ofFn] at width
    exact width.trans fits
  · intro fits bits
    refine ⟨Complexity.Tape.ofInput (List.ofFn bits), bitPrefix (List.ofFn bits), ?_⟩
    simpa only [Complexity.Tape.size_ofInput, List.length_ofFn] using fits

end D5.S0.Computability.WordNetwork.OutputCapacity
