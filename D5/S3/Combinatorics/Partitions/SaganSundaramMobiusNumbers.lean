/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramMobiusNumbers
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed sums for the two divisible-partition Möbius numbers. -/

import D5.S3.Combinatorics.Partitions.SaganSundaramCoarsening

/-! The full Möbius numbers after adjoining a fresh bottom. -/

open Finset
open scoped BigOperators

namespace SaganMobius

noncomputable local instance freshFinite {P : Type*} [Finite P] : Finite (WithBot P) := by
  let _ := Fintype.ofFinite P
  exact Finite.of_injective (fun (x : WithBot P) => (show Option P from x)) (fun _ _ h => h)

noncomputable local instance freshIntervals {P : Type*} [PartialOrder P] [Finite P] :
    LocallyFiniteOrder (WithBot P) := .ofFiniteIcc (fun _ _ => Set.toFinite _)

section FreshBottom

variable {P : Type*} [PartialOrder P] [Finite P] [LocallyFiniteOrder P] [DecidableEq P]

/-- The genuine upper intervals are unaffected by insertion of a fresh bottom. -/
private theorem mu_coe (x t : P) :
    IncidenceAlgebra.mu ℤ (x : WithBot P) (t : P) = IncidenceAlgebra.mu ℤ x t := by
  classical
  induction x using (Finite.wellFounded_of_trans_of_irrefl (· > · : P → P → Prop)).induction with
  | h x ih =>
    by_cases hxt : x = t
    · subst x
      simp
    have hne : (x : WithBot P) ≠ (t : WithBot P) :=
      fun h => hxt (WithBot.coe_injective h)
    rw [IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hne,
      IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hxt]
    congr 1
    symm
    apply sum_bij (fun (y : P) _ => (y : WithBot P))
    · intro y hy
      have h := mem_Ioc.mp hy
      exact mem_Ioc.mpr ⟨WithBot.coe_lt_coe.mpr h.1, WithBot.coe_le_coe.mpr h.2⟩
    · intro a _ b _ h
      exact WithBot.coe_injective h
    · intro y hy
      rcases y with _ | y
      · exact (not_lt_bot (mem_Ioc.mp hy).1).elim
      · have h := mem_Ioc.mp hy
        exact ⟨y, mem_Ioc.mpr ⟨WithBot.coe_lt_coe.mp h.1, WithBot.coe_le_coe.mp h.2⟩, rfl⟩
    · intro y hy
      exact (ih y (mem_Ioc.mp hy).1).symm

private theorem mu_freshBottom [Fintype P] (t : P) (ht : ∀ p, p ≤ t) (w : P → ℤ)
    (hw : ∀ p, IncidenceAlgebra.mu ℤ p t = w p) :
    IncidenceAlgebra.mu ℤ (⊥ : WithBot P) (t : P) = -∑ p : P, w p := by
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne WithBot.bot_ne_coe]
  congr 1
  symm
  apply sum_bij (fun (y : P) _ => (y : WithBot P))
  · intro y _
    exact mem_Ioc.mpr ⟨WithBot.bot_lt_coe y, WithBot.coe_le_coe.mpr (ht y)⟩
  · intro a _ b _ h
    exact WithBot.coe_injective h
  · intro y hy
    rcases y with _ | y
    · exact (lt_irrefl _ (mem_Ioc.mp hy).1).elim
    · exact ⟨y, mem_univ _, rfl⟩
  · intro y _
    rw [mu_coe, hw]

end FreshBottom

/-- Genuine unordered partitions have block sizes divisible by d. -/
abbrev Divisible {α : Type*} [DecidableEq α] (d : ℕ) (s : Finset α) :=
  {p : Finpartition s // ∀ b ∈ p.parts, d ∣ b.card}


namespace Divisible

variable {α : Type*} [DecidableEq α] {d : ℕ} {s : Finset α}

noncomputable instance : DecidableEq (Divisible d s) := Classical.decEq _
instance [Fintype α] : Finite (Divisible d s) := inferInstanceAs (Finite (Subtype _))
noncomputable instance [Fintype α] : Fintype (Divisible d s) := Fintype.ofFinite _
noncomputable instance [Fintype α] : LocallyFiniteOrder (Divisible d s) :=
  .ofFiniteIcc (fun _ _ => Set.toFinite _)

def top (hs : s.Nonempty) (hd : d ∣ s.card) : Divisible d s :=
  ⟨Finpartition.indiscrete hs.ne_empty, by simpa⟩

private theorem le_top (x : Divisible d s) (hs : s.Nonempty) (hd : d ∣ s.card) :
    x ≤ top hs hd := by
  intro B hB
  exact ⟨s, mem_singleton_self s, x.val.le hB⟩

private theorem parts_card_eq_one_iff (x : Divisible d s) (hs : s.Nonempty) (hd : d ∣ s.card) :
    x.val.parts.card = 1 ↔ x = top hs hd := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := card_eq_one.mp h
    have he := x.val.sup_parts
    rw [hB, sup_singleton] at he
    exact Subtype.ext (Finpartition.ext (hB.trans (congrArg singleton he)))
  · rintro rfl
    exact card_singleton _

private theorem sum_upperWeight [Fintype α] (x : Divisible d s) (hs : s.Nonempty) (hd : d ∣ s.card) :
    ∑ y ∈ Icc x (top hs hd), Insertion.weight y.val.parts.card =
      if x = top hs hd then 1 else 0 := by
  classical
  let merge (r : Finpartition x.val.parts) : Divisible d s :=
    ⟨Coarsening.merge x.val r, by
      intro B hB
      obtain ⟨G, hG, rfl⟩ := mem_image.mp hB
      exact Coarsening.dvd_card_union x.val (r.le hG) x.property⟩
  have hsum : ∑ r : Finpartition x.val.parts, Insertion.weight r.parts.card =
      ∑ y ∈ Icc x (top hs hd), Insertion.weight y.val.parts.card := by
    apply sum_bij (fun r _ => merge r)
    · intro r _
      exact mem_Icc.mpr ⟨Coarsening.le_merge x.val r, le_top _ hs hd⟩
    · intro r _ t _ h
      exact (Coarsening.equiv x.val).injective (Subtype.ext (congrArg (fun p : Divisible d s => p.val) h))
    · intro y hy
      have hxy : x.val ≤ y.val := (mem_Icc.mp hy).1
      refine ⟨Coarsening.split x.val y.val hxy, mem_univ _, Subtype.ext ?_⟩
      exact Coarsening.merge_split x.val y.val hxy
    · intro r _
      rw [show (merge r).val.parts.card = r.parts.card from Coarsening.card_merge _ _]
  rw [← hsum, Insertion.sum_weight (x.val.parts_nonempty hs.ne_empty)]
  simp only [parts_card_eq_one_iff x hs hd]

private theorem mu_top [Fintype α] (x : Divisible d s) (hs : s.Nonempty) (hd : d ∣ s.card) :
    IncidenceAlgebra.mu ℤ x (top hs hd) = Insertion.weight x.val.parts.card :=
  upperWeight_unique (top hs hd) _ (fun x _ => sum_upperWeight x hs hd) (le_top x hs hd)

noncomputable def number [Fintype α] (hs : s.Nonempty) (hd : d ∣ s.card) : ℤ :=
  IncidenceAlgebra.mu ℤ (⊥ : WithBot (Divisible d s)) (top hs hd)

theorem number_eq_sum [Fintype α] (hs : s.Nonempty) (hd : d ∣ s.card) :
    number hs hd = ∑ p : Divisible d s, -Insertion.weight p.val.parts.card := by
  rw [number, mu_freshBottom (top hs hd) (fun p => le_top p hs hd)
    (fun p => Insertion.weight p.val.parts.card)
    (fun p => mu_top p hs hd), sum_neg_distrib]

end Divisible

namespace CutChain

variable {α : Type*} [DecidableEq α] [Fintype α] {d : ℕ} {s : Finset α}

noncomputable instance : Fintype (CutChain d s) := Fintype.ofFinite _

/-- A positive-size carrier uses a fresh bottom. On the empty set the poset is a singleton. -/
noncomputable def number (d : ℕ) (s : Finset α) : ℤ :=
  if s.Nonempty then IncidenceAlgebra.mu ℤ (⊥ : WithBot (CutChain d s)) (⊤ : CutChain d s) else 1

/-- The signed contribution of an ordered partition, including the unique empty suffix. -/
def weight (x : CutChain d s) : ℤ :=
  (-1) ^ ((OrderDual.ofDual x.val).card + if s.Nonempty then 1 else 0)

theorem number_eq_sum (d : ℕ) (s : Finset α) :
    number d s = ∑ x : CutChain d s, weight x := by
  classical
  by_cases hs : s.Nonempty
  · rw [number, ite_eq_left hs, mu_freshBottom (⊤ : CutChain d s) (fun _ => le_top)
      (fun x => (-1 : ℤ) ^ (OrderDual.ofDual x.val).card)
      mu_top, ← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    simp [weight, hs, pow_succ]
  · have htop : ∀ x : CutChain d s, x = ⊤ := by
      intro x
      apply Subtype.ext
      change OrderDual.ofDual x.val = ∅
      apply not_nonempty_iff_eq_empty.mp
      intro h
      obtain ⟨c, hc⟩ := h
      have hc' := (x.property.1 c hc).2.1
      exact hs ((x.property.1 c hc).1.mono hc'.le)
    rw [number, ite_eq_right hs, Fintype.sum_eq_single ⊤ (fun x h => (h (htop x)).elim)]
    change (1 : ℤ) = (-1) ^ ((∅ : Finset (Finset α)).card + if s.Nonempty then 1 else 0)
    simp [hs]

end CutChain

end SaganMobius
