/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeCost
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeCost
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least cost of common zero insertion over all cyclic alignments. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeInsertionFlow

set_option autoImplicit false

open Finset IntegralResidual IntegralResidual.Graph
open D5.S1.Words.AssociatedMersenne.CircularWords (cycAdd cycAdd_val cycAdd_zero cycAdd_assoc)
open scoped BigOperators

namespace Kawabe.CyclicGapOrder

variable {n w : ℕ}

/-- Least attainable natural cost, or infinity when there is no witness. -/
noncomputable def minimumCost (P : ℕ → Prop) : WithTop ℕ := by
  classical
  exact if h : ∃ c, P c then (Nat.find h : WithTop ℕ) else ⊤

theorem minimumCost_le {P : ℕ → Prop} {c : ℕ} (hc : P c) :
    minimumCost P ≤ (c : WithTop ℕ) := by
  classical
  have h : ∃ d, P d := ⟨c, hc⟩
  simpa [minimumCost, h] using Nat.find_min' h hc

theorem minimumCost_eq_top_iff {P : ℕ → Prop} :
    minimumCost P = ⊤ ↔ ¬ ∃ c, P c := by
  classical
  by_cases h : ∃ c, P c <;> simp [minimumCost, h]

theorem minimumCost_eq_coe_iff {P : ℕ → Prop} {c : ℕ} :
    minimumCost P = (c : WithTop ℕ) ↔ P c ∧ ∀ d, P d → c ≤ d := by
  classical
  by_cases h : ∃ d, P d
  · simp only [minimumCost, dite_eq_left h]
    refine ⟨?_, ?_⟩
    · intro he
      have he' : Nat.find h = c := by exact_mod_cast he
      subst c
      exact ⟨Nat.find_spec h, fun _ hd => Nat.find_min' h hd⟩
    · rintro ⟨hc, hmin⟩
      exact_mod_cast le_antisymm (Nat.find_min' h hc) (hmin _ (Nat.find_spec h))
  · have hn : ¬ P c := fun hc => h ⟨c, hc⟩
    simp [minimumCost, h, hn]

theorem minimumCost_exists_le {P : ℕ → Prop} {a : WithTop ℕ} (ha : minimumCost P < a) :
    ∃ c, P c ∧ minimumCost P = (c : WithTop ℕ) := by
  classical
  have h : ∃ d, P d := by
    by_contra hn
    rw [minimumCost_eq_top_iff.mpr hn] at ha
    exact not_lt_of_ge le_top ha
  exact ⟨Nat.find h, Nat.find_spec h, by simp [minimumCost, h]⟩

theorem minimumCost_congr {P Q : ℕ → Prop} (h : ∀ c, P c ↔ Q c) :
    minimumCost P = minimumCost Q := by
  rw [show P = Q from funext (fun c => propext (h c))]

/-- The source insertion minimum, with infinity available until existence is proved. -/
noncomputable def zeroCyclicCost (u v : Fin n → Bool) : WithTop ℕ :=
  minimumCost (fun c => ∃ x, Equalizes u v x ∧ insertionCost x = c)

theorem zeroCyclicCost_self (u : Fin n → Bool) : zeroCyclicCost u u = 0 := by
  change zeroCyclicCost u u = ((0 : ℕ) : WithTop ℕ)
  apply minimumCost_eq_coe_iff.mpr
  exact ⟨⟨fun _ => 0, ⟨0, fun _ => by simp [cycAdd_zero]⟩, by simp [insertionCost]⟩,
    fun _ _ => Nat.zero_le _⟩

theorem zeroCyclicCost_of_weight_zero {u v : Fin n → Bool}
    (hu : weight u = 0) (hv : weight v = 0) : zeroCyclicCost u v = 0 := by
  have h (z : Fin n → Bool) (hz : weight z = 0) (t : Fin n) : z t = false := by
    have he : ones z = ∅ := card_eq_zero.mp hz
    by_contra hn
    have ht : z t = true := by simpa using hn
    have hm : t ∈ ones z := by simp [ones, ht]
    simp [he] at hm
  have he : u = v := funext (fun t => (h u hu t).trans (h v hv t).symm)
  subst v
  exact zeroCyclicCost_self u

theorem zeroCyclicCost_of_weight_full {u v : Fin n → Bool}
    (hu : weight u = n) (hv : weight v = n) : zeroCyclicCost u v = 0 := by
  have h (z : Fin n → Bool) (hz : weight z = n) (t : Fin n) : z t = true := by
    have he : ones z = univ := eq_univ_of_card (ones z) (hz.trans (Fintype.card_fin n).symm)
    have hm : t ∈ ones z := he ▸ mem_univ t
    simpa [ones] using hm
  have he : u = v := funext (fun t => (h u hu t).trans (h v hv t).symm)
  subst v
  exact zeroCyclicCost_self u

theorem Equalizes.symm {u v : Fin n → Bool} {x : Fin n → ℕ} (h : Equalizes u v x) :
    Equalizes v u x := by
  obtain ⟨s, hs⟩ := h
  let m := expandedLength x
  refine ⟨m - s % m, fun t => ?_⟩
  have hm : 0 < m := Nat.zero_lt_of_lt t.isLt
  have hmod := Nat.mod_lt s hm
  have he : cycAdd (cycAdd t (m - s % m)) s = t := by
    rw [cycAdd_assoc]
    apply Fin.ext
    rw [cycAdd_val]
    change (t.val + (m - s % m + s)) % m = t.val
    rw [← Nat.add_assoc, ← Nat.add_mod_mod, Nat.add_assoc,
      show m - s % m + s % m = m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt t.isLt]
  exact (hs _).symm.trans (congrArg (insertZeros v x) he)

theorem zeroCyclicCost_comm (u v : Fin n → Bool) :
    zeroCyclicCost u v = zeroCyclicCost v u := by
  apply minimumCost_congr
  exact fun _ => ⟨fun ⟨x, hx, hc⟩ => ⟨x, hx.symm, hc⟩, fun ⟨x, hx, hc⟩ => ⟨x, hx.symm, hc⟩⟩

private theorem one_of_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) (hf : ∑ i, f i = 1) :
    ∃ a, ∀ i, f i = if i = a then 1 else 0 := by
  classical
  have hpos : ∃ i, f i ≠ 0 := by
    by_contra h
    have he (i : α) : f i = 0 := by
      by_contra hi
      exact h ⟨i, hi⟩
    simp [he] at hf
  obtain ⟨a, ha⟩ := hpos
  have gle (i : α) : f i ≤ 1 := by
    rw [← hf]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨a, ?_⟩
  intro i
  by_cases hi : i = a
  · subst i
    have h := gle a
    rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right hi]
    have hsub : ({a, i} : Finset α) ⊆ univ := subset_univ _
    have h := sum_le_sum_of_subset_of_nonneg hsub (f := f) (fun _ _ _ => Nat.zero_le _)
    rw [hf, sum_insert (by simp [Ne.symm hi]), sum_singleton] at h
    omega

theorem zeroCyclicCost_of_coweight_one [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) (hp : n - w = 1) :
    zeroCyclicCost u v = 0 := by
  obtain ⟨a, ha⟩ := one_of_sum_eq_one (gapZeros w u) ((gapZeros_sum hu).trans hp)
  obtain ⟨b, hb⟩ := one_of_sum_eq_one (gapZeros w v) ((gapZeros_sum hv).trans hp)
  let x : Fin n → ℕ := fun _ => 0
  have hGap (z : Fin n → Bool) (hz : weight z = w) (i : Fin w) :
      gapZeros w (insertZeros z x) i = gapZeros w z i := by
    rw [gapZeros_insertZeros hz]
    simp [insertedGap, x]
  have he (i : Fin w) : i + (b - a) = b ↔ i = a := by
    rw [← add_sub_assoc, sub_eq_iff_eq_add, add_comm b a, add_right_cancel_iff]
  have halign : ∀ i, gapZeros w (insertZeros u x) i =
      gapZeros w (insertZeros v x) (i + (b - a)) := by
    intro i
    rw [hGap u hu, hGap v hv, ha, hb]
    by_cases hi : i = a <;> simp [he i, hi]
  have hEq := (equalizes_iff_feasible hu hv x).mpr
    ⟨_, (alignedGaps_iff_feasible hu hv _ x).mp halign⟩
  change zeroCyclicCost u v = ((0 : ℕ) : WithTop ℕ)
  exact minimumCost_eq_coe_iff.mpr
    ⟨⟨x, hEq, by simp [insertionCost, x]⟩, fun _ _ => Nat.zero_le _⟩

end Kawabe.CyclicGapOrder
