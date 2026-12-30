/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRegularPrices
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grouped regular pair price is a sum over ordinary axes. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateCore
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisMembershipMasks
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix
import Batteries.Tactic.OpenPrivate



/-! The grouped regular pair price is a sum over ordinary axes. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenRegularPrice

open SevenPackedGroup (decode)
-- The original bridge is private in a frozen module. Reuse its checked proof without renaming it.
open private ordinaryAxes value regular_groups_as_axis_sum from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalRowFiber IntervalGroupedScore MembershipParityFill
open GroupedRounding.OneExceptionOptima GroupedRounding.SixAxisAbsolutePairOptima

/-- The ordinary axes used by the dimension-independent frozen pair-price bridge. -/
abbrev regularAxes {k : ℕ} (M : Finset (Finset (Fin k))) (ex : ↥(groups M)) : Finset (Fin k) :=
  ordinaryAxes M ex


theorem mem_regularAxes {k : ℕ} (M : Finset (Finset (Fin k))) (ex : ↥(groups M)) (i : Fin k) :
    i ∈ regularAxes M ex ↔ mask M i ≠ ex.val := by
  change i ∈ univ.filter (fun a => mask M a ≠ ex.val) ↔ _
  simp

theorem pop_eq_card : ∀ a : Fin 128, popFast a.val = (decode a.val).card := by
  decide +kernel

theorem intersection_mask (a b : Fin 128) :
    decode (a.val &&& b.val) = decode a.val ∩ decode b.val := by
  ext g
  simp [decode, Bool.and_eq_true]

theorem complement_union_mask (a b : Fin 128) :
    decode (127 ^^^ (a.val ||| b.val)) = (decode a.val ∪ decode b.val)ᶜ := by
  ext g
  have bit : (127 : Nat).testBit g.val = true := by
    exact (Nat.testBit_two_pow_sub_one 7 g.val).trans (decide_eq_true g.isLt)
  simp [decode, bit]

theorem regular_axis_formula {m : ℕ}
    (M : Finset (Finset (Fin 7))) (rows : Fin (m + 1) → ↥M)
    (ex : ↥(groups M)) (r : ℕ) (regular a b : Fin 128) (i j : Fin (m + 1))
    (axes_eq : decode regular = regularAxes M ex)
    (ai : decode a = (rows i).val) (bj : decode b = (rows j).val) :
    (∑ g : {g : ↥(groups M) // g ≠ ex},
      ((axesAt M g.val.val).card : ℤ) * value r (groupMember rows i g.val)
        (groupMember rows j g.val)) =
    (popFast (regular.val &&& a.val &&& b.val) : ℤ) * r -
      (popFast (regular.val &&& (127 ^^^ (a.val ||| b.val))) : ℤ) := by
  have b₁ : regular.val &&& a.val &&& b.val < 128 := Nat.and_le_right.trans_lt b.isLt
  have b₂ : regular.val &&& (127 ^^^ (a.val ||| b.val)) < 128 :=
    Nat.and_le_left.trans_lt regular.isLt
  have b₃ : regular.val &&& a.val < 128 := Nat.and_le_left.trans_lt regular.isLt
  have b₄ : (127 ^^^ (a.val ||| b.val)) < 128 :=
    Nat.xor_lt_two_pow (n := 7) (by decide) (Nat.or_lt_two_pow a.isLt b.isLt)
  have card₁ : popFast (regular.val &&& a.val &&& b.val) =
      ((regularAxes M ex ∩ (rows i).val) ∩ (rows j).val).card := by
    rw [pop_eq_card ⟨_, b₁⟩, intersection_mask ⟨_, b₃⟩ b, intersection_mask regular a,
      axes_eq, ai, bj]
  have card₂ : popFast (regular.val &&& (127 ^^^ (a.val ||| b.val))) =
      (regularAxes M ex ∩ ((rows i).val ∪ (rows j).val)ᶜ).card := by
    rw [pop_eq_card ⟨_, b₂⟩, intersection_mask regular ⟨_, b₄⟩, complement_union_mask a b,
      axes_eq, ai, bj]
  rw [regular_groups_as_axis_sum M rows r ex i j, card₁, card₂]
  let reg := regularAxes M ex
  have part₁ : (reg ∩ (rows i).val) ∩ (rows j).val =
      reg.filter (fun axis => axis ∈ (rows i).val ∧ axis ∈ (rows j).val) := by
    ext axis
    simp
  have part₂ : reg ∩ ((rows i).val ∪ (rows j).val)ᶜ =
      reg.filter (fun axis => axis ∉ (rows i).val ∧ axis ∉ (rows j).val) := by
    ext axis
    simp
  change _ = (((reg ∩ (rows i).val) ∩ (rows j).val).card : ℤ) * r -
    ((reg ∩ ((rows i).val ∪ (rows j).val)ᶜ).card : ℤ)
  rw [part₁, part₂]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro axis _
  by_cases ai' : axis ∈ (rows i).val <;> by_cases bj' : axis ∈ (rows j).val <;>
    simp [value, ai', bj']

theorem regular_price_exact {m : Nat}
    (M : Finset (Finset (Fin 7))) (rows : Fin (m+1) → ↥M)
    (ex : ↥(groups M)) (r : Nat) (regular a b : Fin 128) (i j : Fin (m+1))
    (axesEq : decode regular.val = regularAxes M ex)
    (left : decode a.val = (rows i).val) (right : decode b.val = (rows j).val) :
    regularPrice M rows r ex i j = (popFast (regular.val &&& a.val &&& b.val) : ℤ) * r -
      (popFast (regular.val &&& (127 ^^^ (a.val ||| b.val))) : ℤ) := by
  exact regular_axis_formula M rows ex r regular a b i j axesEq left right

theorem slope_count_bound (ordinary a b : Fin 128)
    (smaller : popFast ordinary.val ≤ 6) :
    popFast (ordinary.val &&& a.val &&& b.val) +
      popFast (ordinary.val &&& (127 ^^^ (a.val ||| b.val))) ≤ 6 := by
  have ab : (ordinary.val &&& a.val) < 128 := Nat.and_le_left.trans_lt ordinary.isLt
  have right : (127 ^^^ (a.val ||| b.val)) < 128 :=
    Nat.xor_lt_two_pow (n := 7) (by decide) (Nat.or_lt_two_pow a.isLt b.isLt)
  rw [pop_eq_card ⟨_, Nat.and_le_left.trans_lt ab⟩, pop_eq_card ⟨_, Nat.and_le_left.trans_lt ordinary.isLt⟩,
    intersection_mask ⟨_, ab⟩ b, intersection_mask ordinary a,
    intersection_mask ordinary ⟨_, right⟩, complement_union_mask]
  have disjoint : Disjoint ((decode ordinary.val ∩ decode a.val) ∩ decode b.val)
      (decode ordinary.val ∩ (decode a.val ∪ decode b.val)ᶜ) := by
    rw [Finset.disjoint_left]
    intro g both absent
    simp only [mem_inter, mem_compl, mem_union] at both absent
    exact absent.2 (Or.inl both.1.2)
  have incl : ((decode ordinary.val ∩ decode a.val) ∩ decode b.val) ∪
      (decode ordinary.val ∩ (decode a.val ∪ decode b.val)ᶜ) ⊆ decode ordinary.val := by
    intro g h
    rcases mem_union.mp h with h | h
    · exact (mem_inter.mp (mem_inter.mp h).1).1
    · exact (mem_inter.mp h).1
  rw [← card_union_of_disjoint disjoint]
  exact (card_le_card incl).trans ((pop_eq_card ordinary).symm ▸ smaller)

end SevenRegularPrice
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
