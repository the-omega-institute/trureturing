/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramPrefixOrders
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Factorial orders of the blocks preceding the marked block. -/

import D5.S3.Combinatorics.Partitions.SaganSundaramCarrierCount
import Mathlib.Data.Fintype.Perm

/-! Enumeration of orders of the blocks other than the block containing the distinguished label. -/

open Finset
open scoped BigOperators

namespace SaganMobius.CutChain

variable {α : Type*} [DecidableEq α] [Fintype α] {d : ℕ} {p : Finset α} {a : α}

/-- The actual part containing the marked label. -/
def markedPart (q : Divisible d p) (ha : a ∈ p) : q.val.parts :=
  ⟨q.val.part a, q.val.part_mem.mpr ha⟩

/-- Order the unmarked blocks by consecutive indices. The marked block is appended last. -/
def Orders (q : Divisible d p) (ha : a ∈ p) :=
  Fin (q.val.parts.card - 1) ≃ {b : q.val.parts // b ≠ markedPart q ha}

noncomputable instance (q : Divisible d p) (ha : a ∈ p) : Fintype (Orders q ha) :=
  inferInstanceAs (Fintype (_ ≃ _))

omit [Fintype α] in
private theorem card_orders (q : Divisible d p) (ha : a ∈ p) :
    Fintype.card (Orders q ha) = (q.val.parts.card - 1).factorial := by
  classical
  have h : Fintype.card {b : q.val.parts // b ≠ markedPart q ha} = q.val.parts.card - 1 := by
    have hc := Fintype.card_congr (Equiv.optionSubtypeNe (markedPart q ha))
    rw [Fintype.card_option, Fintype.card_coe] at hc
    omega
  let e := (Fintype.equivFinOfCardEq h).symm
  change Fintype.card (Fin (q.val.parts.card - 1) ≃
    {b : q.val.parts // b ≠ markedPart q ha}) = _
  rw [Fintype.card_equiv e, Fintype.card_fin]

/-- The weighted prefix bridge follows from recovering all nonfinal block indices from the
proper prefix unions, with exactly one cut per nonfinal block. -/
theorem prefix_value_of_orders (ha : a ∈ p) (hd : d ∣ p.card)
    (e : LastBlock d p a ≃ Σ q : Divisible d p, Orders q ha)
    (hcuts : ∀ x : LastBlock d p a, (cuts x.val).card = (e x).1.val.parts.card - 1) :
    LastBlock.signedSum d p a = Divisible.number ⟨a, ha⟩ hd := by
  classical
  have hp : p.Nonempty := ⟨a, ha⟩
  rw [Divisible.number_eq_sum (d := d) (s := p) hp hd, LastBlock.signedSum]
  calc
    _ = ∑ z : (Σ q : Divisible d p, Orders q ha), -((-1 : ℤ) ^ (z.1.val.parts.card - 1)) := by
      apply Fintype.sum_equiv e
      intro x
      change (-1 : ℤ) ^ ((cuts x.val).card + if p.Nonempty then 1 else 0) = _
      simp [hp, hcuts x, pow_succ]
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro q _
      change (∑ _y : Orders q ha, -((-1 : ℤ) ^ (q.val.parts.card - 1))) = _
      rw [sum_const, card_univ, card_orders, nsmul_eq_mul]
      unfold Insertion.weight
      ring

/-- The remaining prefix identification is an equivalence preserving the number of cuts. -/
def PrefixEncoding (d : ℕ) {p : Finset α} {a : α} (ha : a ∈ p) :=
  {e : LastBlock d p a ≃ Σ q : Divisible d p, Orders q ha //
    ∀ x : LastBlock d p a, (cuts x.val).card = (e x).1.val.parts.card - 1}

/-- The poset on the standard carrier of size dm, with the empty convention built in. -/
noncomputable def orderedNumber (d m : ℕ) : ℤ :=
  number d (univ : Finset (Fin (d * m)))

/-- The standard unordered Möbius number at positive size. The zero value is unused. -/
noncomputable def unorderedNumber (d m : ℕ) : ℤ :=
  if h : 0 < d * m then
    Divisible.number (d := d)
      (show (univ : Finset (Fin (d * m))).Nonempty from ⟨⟨0, h⟩, mem_univ _⟩)
      (by simp)
  else 0

/-- The source recurrence with both open identifications expressed as hypotheses. -/
theorem standard_recurrence_of_encodings {d m : ℕ} (hd : 0 < d) (_hm : 0 < m)
    (a : Fin (d * m))
    (encode : ∀ t : LeftCarrier d (univ : Finset (Fin (d * m))) a,
      PrefixEncoding d t.property.1)
    (leftRelabel : ∀ t : LeftCarrier d (univ : Finset (Fin (d * m))) a,
      Divisible.number (show t.val.Nonempty from ⟨a, t.property.1⟩) t.property.2.2 =
        unorderedNumber d (t.val.card / d))
    (rightRelabel : ∀ t : LeftCarrier d (univ : Finset (Fin (d * m))) a,
      number d (univ \ t.val) = orderedNumber d (m - t.val.card / d)) :
    orderedNumber d m =
      ∑ j ∈ Icc 1 m, ((d * m - 1).choose (d * j - 1) : ℤ) *
        unorderedNumber d j * orderedNumber d (m - j) := by
  change number d (univ : Finset (Fin (d * m))) = _
  refine recurrence_of_carrier_values (m := m) (mem_univ a) hd (by simp)
    (unorderedNumber d) (orderedNumber d) ?_ rightRelabel
  intro t
  refine (prefix_value_of_orders t.property.1 t.property.2.2
    (encode t).val (encode t).property).trans (leftRelabel t)

end SaganMobius.CutChain
