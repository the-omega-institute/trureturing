/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramUpperIntervals
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boolean upper intervals of ordered divisible partitions. -/

import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Partition.Finpartition
import Mathlib.Order.Interval.Finset.Basic

/-! Upper-interval calculations for the ordered and unordered d-divisible partition posets. -/

open Finset
open scoped BigOperators

namespace SaganMobius

/-- The upper Möbius recurrence determines a proposed column, including its diagonal value. -/
theorem upperWeight_unique {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] [Finite P] (t : P) (w : P → ℤ)
    (cancel : ∀ x, x ≤ t → ∑ y ∈ Icc x t, w y = if x = t then 1 else 0)
    {x : P} (hx : x ≤ t) : IncidenceAlgebra.mu ℤ x t = w x := by
  classical
  induction x using (Finite.wellFounded_of_trans_of_irrefl (· > · : P → P → Prop)).induction with
  | h x ih =>
    by_cases hxt : x = t
    · subst x
      simpa using (cancel t le_rfl).symm
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hxt]
      have hsum := cancel x hx
      rw [ite_eq_right hxt, Icc_eq_cons_Ioc hx, sum_cons] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      congr 1
      apply sum_congr rfl
      intro y hy
      exact ih y (mem_Ioc.mp hy).1 (mem_Ioc.mp hy).2

/-- Proper prefix unions of an ordered partition, ordered by deletion of cuts. -/
abbrev CutChain {α : Type*} [DecidableEq α] (d : ℕ) (s : Finset α) :=
  { c : (Finset (Finset α))ᵒᵈ //
    (∀ a ∈ (OrderDual.ofDual c), a.Nonempty ∧ a ⊂ s ∧ d ∣ a.card) ∧
    (∀ a ∈ (OrderDual.ofDual c), ∀ b ∈ (OrderDual.ofDual c), a ⊆ b ∨ b ⊆ a) }

namespace CutChain

variable {α : Type*} [DecidableEq α] {d : ℕ} {s : Finset α}

instance : PartialOrder (CutChain d s) := inferInstanceAs (PartialOrder (Subtype _))
noncomputable instance : DecidableEq (CutChain d s) := Classical.decEq _
instance [Finite α] : Finite (CutChain d s) := by
  let _ := Fintype.ofFinite α
  exact Finite.of_injective (fun c : CutChain d s => OrderDual.ofDual c.val)
    (fun _ _ h => Subtype.ext h)
instance : OrderTop (CutChain d s) where
  top := ⟨OrderDual.toDual (∅ : Finset (Finset α)), by simp⟩
  le_top _ := empty_subset _

noncomputable instance [Finite α] : LocallyFiniteOrder (CutChain d s) :=
  .ofFiniteIcc (fun _ _ => Set.toFinite _)

def restrict (x : CutChain d s) (c : Finset (Finset α)) (hc : c ⊆ OrderDual.ofDual x.val) :
    CutChain d s :=
  ⟨OrderDual.toDual c, ⟨fun _ ha => x.property.1 _ (hc ha),
       fun _ ha _ hb => x.property.2 _ (hc ha) _ (hc hb)⟩⟩

private theorem sum_upperWeight [Finite α] (x : CutChain d s) :
    ∑ y ∈ Icc x ⊤, (-1 : ℤ) ^ (OrderDual.ofDual y.val).card =
      if x = ⊤ then 1 else 0 := by
  classical
  calc
    _ = ∑ c ∈ (OrderDual.ofDual x.val).powerset, (-1 : ℤ) ^ c.card := by
      apply sum_bij (fun y _ => (OrderDual.ofDual y.val))
      · intro y hy
        exact mem_powerset.mpr (mem_Icc.mp hy).1
      · intro a _ b _ h
        exact Subtype.ext h
      · intro c hc
        exact ⟨restrict x c (mem_powerset.mp hc),
          mem_Icc.mpr ⟨mem_powerset.mp hc, le_top⟩, rfl⟩
      · intros
        rfl
    _ = _ := by
      by_cases h : x = ⊤
      · subst x
        rw [ite_eq_left rfl]
        change ∑ c ∈ (∅ : Finset (Finset α)).powerset, (-1 : ℤ) ^ c.card = 1
        simp
      · rw [ite_eq_right h, sum_powerset_neg_one_pow_card_of_nonempty]
        exact nonempty_iff_ne_empty.mpr (fun he => h (Subtype.ext he))

theorem mu_top [Finite α] (x : CutChain d s) :
    IncidenceAlgebra.mu ℤ x ⊤ = (-1 : ℤ) ^ (OrderDual.ofDual x.val).card :=
  upperWeight_unique ⊤ _ (fun x _ => sum_upperWeight x) (x := x) le_top

end CutChain

end SaganMobius
