/- GID: D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fin.Pigeonhole]
   utility: none
   digest: The eight-slot obstruction and four-period lower-bound family in pinwheel covering. -/

import D5.S3.Combinatorics.PinwheelCovering.Folding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Rat

/-! The four-period case of Jalan's Theorem 4.2 (arXiv:2612.00099v1). -/

namespace D5.S3.Combinatorics.PinwheelCovering

open Filter Topology
open scoped BigOperators

/-- The three short agents have periods 2, 3, 5. The z long agents each have period 8z + 1. -/
def fourPeriod (z : ℕ) : Fin 3 ⊕ Fin z → ℕ :=
  Sum.elim ![2, 3, 5] (fun _ => 8 * z + 1)

private theorem double_window {α : Type*} {assign : ℤ → α} {marked : α → Prop}
    {agent : α} {start width : ℤ} (hwidth : 0 < width)
    (hit : ∀ u, start ≤ u → u + width ≤ start + 2 * width →
      ∃ t, u ≤ t ∧ t < u + width ∧ (marked (assign t) ∨ assign t = agent))
    (gap : ∀ ⦃s t⦄, start ≤ s → s < t → t < start + 2 * width →
      assign s = agent → assign t = agent → width + 1 ≤ t - s) :
    ∃ t, start ≤ t ∧ t < start + 2 * width ∧ marked (assign t) := by
  obtain ⟨s, hs, hsEnd, hsLabel⟩ := hit start le_rfl (by omega)
  rcases hsLabel with hsMarked | hsAgent
  · exact ⟨s, hs, by omega, hsMarked⟩
  obtain ⟨t, ht, htEnd, htLabel⟩ := hit (start + width) (by omega) (by omega)
  rcases htLabel with htMarked | htAgent
  · exact ⟨t, by omega, by omega, htMarked⟩
  have hgap := gap hs (by omega) (by omega) hsAgent htAgent
  obtain ⟨r, hr, hrEnd, hrLabel⟩ := hit (s + 1) (by omega) (by omega)
  rcases hrLabel with hrMarked | hrAgent
  · exact ⟨r, by omega, by omega, hrMarked⟩
  have htooClose := gap hs (by omega) (by omega) hsAgent hrAgent
  omega

/-- Any eight consecutive slots with valid short-agent separations contain a slot
assigned to an agent other than the three agents of periods 2, 3, and 5. -/
theorem eight_slot_window {α : Type*} (assign : ℤ → Fin 3 ⊕ α) (start : ℤ)
    (separated : ∀ ⦃s t : ℤ⦄ (i : Fin 3), start ≤ s → s < t → t < start + 8 →
      assign s = .inl i → assign t = .inl i → ((![2, 3, 5] i : ℕ) : ℤ) ≤ t - s) :
    ∃ t, start ≤ t ∧ t < start + 8 ∧ ∃ a : α, assign t = .inr a := by
  let marked (a : Fin 3 ⊕ α) := ∃ b, a = .inr b
  have hlabel (a : Fin 3 ⊕ α) :
      ((marked a ∨ a = .inl 2) ∨ a = .inl 1) ∨ a = .inl 0 := by
    cases a with
    | inr b => exact Or.inl (Or.inl (Or.inl ⟨b, rfl⟩))
    | inl i => fin_cases i <;> simp
  have hgap (i : Fin 3) {u w : ℤ} (hw : ((![2, 3, 5] i : ℕ) : ℤ) = w + 1)
      (hu : start ≤ u) (huEnd : u + 2 * w ≤ start + 8)
      {s t : ℤ} (hs : u ≤ s) (hst : s < t) (ht : t < u + 2 * w)
      (hsa : assign s = .inl i) (hta : assign t = .inl i) : w + 1 ≤ t - s := by
    rw [← hw]
    exact separated i (hu.trans hs) hst (ht.trans_le huEnd) hsa hta
  have htwo (u : ℤ) (hu : start ≤ u) (huEnd : u + 2 ≤ start + 8) :
      ∃ t, u ≤ t ∧ t < u + 2 ∧ ((marked (assign t) ∨ assign t = .inl 2) ∨
        assign t = .inl 1) :=
    double_window (assign := assign) (width := 1) (agent := .inl 0)
      (marked := fun a => (marked a ∨ a = .inl 2) ∨ a = .inl 1) (by decide)
      (fun v _ _ => ⟨v, le_rfl, by omega, hlabel (assign v)⟩)
      (fun {_ _} => hgap 0 rfl hu huEnd)
  have hfour (u : ℤ) (hu : start ≤ u) (huEnd : u + 4 ≤ start + 8) :
      ∃ t, u ≤ t ∧ t < u + 4 ∧ (marked (assign t) ∨ assign t = .inl 2) :=
    double_window (assign := assign) (width := 2) (agent := .inl 1)
      (marked := fun a => marked a ∨ a = .inl 2) (by decide)
      (fun v hv hvEnd => htwo v (hu.trans hv) (hvEnd.trans huEnd))
      (fun {_ _} => hgap 1 rfl hu huEnd)
  exact double_window (assign := assign) (width := 4) (agent := .inl 2)
    (marked := marked) (by decide) hfour
    (fun {_ _} => hgap 2 rfl le_rfl le_rfl)

/-- The four-period obstruction uses separation only between slots at or after 1. -/
theorem four_period_no_positive_assignment (z : ℕ) (assign : ℤ → Fin 3 ⊕ Fin z)
    (separated : ∀ ⦃s t : ℤ⦄, 1 ≤ s → s < t → assign s = assign t →
      (fourPeriod z (assign s) : ℤ) ≤ t - s) : False := by
  have hlong (start : ℤ) (hstart : 1 ≤ start) :
      ∃ t, start ≤ t ∧ t < start + 8 ∧ ∃ a : Fin z, assign t = .inr a := by
    apply eight_slot_window assign start
    intro s t i hss hst _ hs ht
    have h := separated (hstart.trans hss) hst (hs.trans ht.symm)
    simpa only [fourPeriod, hs, Sum.elim_inl] using h
  obtain ⟨d, hd, _, first, hfirst⟩ := hlong 1 le_rfl
  have hwitness (i : Fin (z + 1)) :
      ∃ (t : ℤ) (a : Fin z), d ≤ t ∧ d + 8 * (i : ℕ) - 8 < t ∧
        t ≤ d + 8 * (i : ℕ) ∧ assign t = .inr a := by
    by_cases hi : (i : ℕ) = 0
    · exact ⟨d, first, le_rfl, by omega, by omega, hfirst⟩
    · obtain ⟨t, hstart, hend, a, ha⟩ := hlong (d + 8 * (i : ℕ) - 7) (by omega)
      exact ⟨t, a, by omega, by omega, by omega, ha⟩
  choose slot agent hstart hlower hupper hlabel using hwitness
  have hordered : StrictMono slot := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hi := hupper i
    have hj := hlower j
    omega
  have hdistinct : Function.Injective agent := by
    apply Function.Injective.of_lt_imp_ne
    intro i j hij heq
    have h := separated (hd.trans (hstart i)) (hordered hij) (by rw [hlabel i, hlabel j, heq])
    simp only [fourPeriod, hlabel i, Sum.elim_inr, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat] at h
    have hi := hstart i
    have hj := hupper j
    have hjz : (j : ℕ) < z + 1 := j.isLt
    omega
  exact Nat.not_succ_le_self z (Fin.le_of_injective agent hdistinct)

/-- Jalan's four-period family admits no covering schedule. The contradiction uses
only slots at or after 1, as in the source. -/
theorem four_period_nonschedulable (z : ℕ) : ¬ Schedulable (fourPeriod z) := by
  rintro ⟨assign, hschedule⟩
  exact four_period_no_positive_assignment z assign (fun {_ _} _ hst heq => hschedule hst heq)

/-- For positive z the instance has exactly the four stated, positive period values. -/
theorem four_period_values {z : ℕ} (hz : 0 < z) :
    Finset.univ.image (fourPeriod z) = {2, 3, 5, 8 * z + 1} := by
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i | i, rfl⟩
    · fin_cases i <;> simp [fourPeriod]
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨.inl 0, rfl⟩
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 2, rfl⟩
    · exact ⟨.inr ⟨0, hz⟩, rfl⟩

/-- The density of the four-period instance, summing once per agent. -/
def fourPeriodDensity (z : ℕ) : ℚ :=
  ∑ i : Fin 3 ⊕ Fin z, (1 : ℚ) / fourPeriod z i

/-- The exact positive deficit of the density from 139/120. -/
theorem four_period_density_gap (z : ℕ) :
    fourPeriodDensity z = 139 / 120 - 1 / (8 * (8 * (z : ℚ) + 1)) := by
  rw [fourPeriodDensity, Fintype.sum_sum_type, Fin.sum_univ_three]
  change (1 : ℚ) / 2 + 1 / 3 + 1 / 5 +
    (∑ _ : Fin z, (1 : ℚ) / ((8 * z + 1 : ℕ) : ℚ)) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hden : (8 * (z : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The densities stay strictly below 139/120 and converge to it. -/
theorem four_period_density_from_below :
    (∀ z : ℕ, fourPeriodDensity z < 139 / 120) ∧
      Tendsto (fun z => fourPeriodDensity z) atTop (𝓝 (139 / 120 : ℚ)) := by
  constructor
  · intro z
    rw [four_period_density_gap]
    exact sub_lt_self _ (by positivity)
  · have hdensity : fourPeriodDensity = fun z : ℕ => 139 / 120 - 1 / (8 * (8 * (z : ℚ) + 1)) :=
      funext four_period_density_gap
    simp only [hdensity]
    have hden : Tendsto (fun z : ℕ => 8 * (8 * (z : ℚ) + 1)) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
      intro z
      have hz : (0 : ℚ) ≤ z := by positivity
      linarith
    simpa [one_div] using
      (tendsto_const_nhds (x := (139 / 120 : ℚ))).sub (tendsto_inv_atTop_zero.comp hden)

end D5.S3.Combinatorics.PinwheelCovering
