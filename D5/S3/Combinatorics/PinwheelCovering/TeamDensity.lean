/- GID: D5/S3/Combinatorics/PinwheelCovering/TeamDensity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PinwheelCovering/TeamDensity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Floor.Div]
   utility: none
   digest: Residue schedules and the density threshold for two distinct periods. -/

import D5.S3.Combinatorics.PinwheelCovering.FoldedDensity
import Mathlib.Data.Fintype.Sum

/-! One- and two-period covering, with a decomposition by the smallest period. -/

namespace D5.S3.Combinatorics.PinwheelCovering

universe u

/-- Residue cycling covers all integer slots when the team is nonempty and its
common period is at most its size. -/
theorem cover_team {x a : ℕ} (hx : 0 < x) (ha : a ≤ x) :
    Schedulable (fun _ : Fin x => a) := by
  exact ⟨roundRobin hx, fun _ _ hst heq =>
    (Int.ofNat_le.mpr ha).trans (roundRobin_gap hx hst heq)⟩

/-- A schedule on a selected subfamily gives a schedule on the whole family. -/
theorem cover_of_selection {α β : Type*} {p : α → ℕ} {q : β → ℕ} (f : α → β)
    (hf : ∀ i, q (f i) ≤ p i) (h : Schedulable p) (hinj : Function.Injective f) :
    Schedulable q := by
  obtain ⟨assign, hs⟩ := h
  exact ⟨f ∘ assign, fun _ _ hst heq =>
    (Int.ofNat_le.mpr (hf _)).trans (hs hst (hinj heq))⟩

private theorem density_team {a x : ℕ} :
    density (fun _ : Fin x => a) = (x : ℚ) / a := by
  simp [density, div_eq_mul_inv]

/-- Density is additive when a constant-period team is prepended to a finite family. -/
theorem density_sum_team {β : Type*} [Fintype β] {a x : ℕ} (q : β → ℕ) :
    density (Sum.elim (fun _ : Fin x => a) q) = (x : ℚ) / a + density q := by
  simp only [density, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [← density_team (a := a) (x := x)]
  rfl

/-- Split a finite family of positive periods at its smallest period. The equivalence
preserves each agent's period, and the remaining family loses exactly one period value. -/
theorem exists_minimum_team
    {α : Type u} [Fintype α] {p : α → ℕ} (hp : ∀ i, 0 < p i) (hd : 0 < density p) :
    ∃ (a x : ℕ) (β : Type u) (inst : Fintype β) (q : β → ℕ) (e : Fin x ⊕ β ≃ α),
      letI := inst
      0 < a ∧ 0 < x ∧ (∀ i, a < q i) ∧
        (Finset.univ.image q).card + 1 = (Finset.univ.image p).card ∧
        (∀ j, Sum.elim (fun _ : Fin x => a) q j = p (e j)) ∧
        density p = (x : ℚ) / a + density q := by
  classical
  let values := Finset.univ.image p
  have hvalues : values.Nonempty := by
    by_contra h
    have hv := Finset.not_nonempty_iff_eq_empty.mp h
    have hempty : IsEmpty α := ⟨fun i => by
      have hi : p i ∈ values := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      simp [hv] at hi⟩
    have : density p = 0 := by simp [density]
    linarith
  let a := values.min' hvalues
  have ha := values.min'_mem hvalues
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  have haPos : 0 < a := by
    change p i = a at hi
    exact hi ▸ hp i
  let x := Fintype.card {i // p i = a}
  have hx : 0 < x := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  let q (i : {i // p i ≠ a}) := p i
  let e : Fin x ⊕ {i // p i ≠ a} ≃ α :=
    (Equiv.sumCongr (Fintype.equivFin _).symm (Equiv.refl _)).trans
      (Equiv.sumCompl (fun i => p i = a))
  have he (j) : Sum.elim (fun _ : Fin x => a) q j = p (e j) := by
    cases j with
    | inl j => exact ((Fintype.equivFin _).symm j).2.symm
    | inr j => rfl
  have hsum : density (Sum.elim (fun _ : Fin x => a) q) = density p := by
    unfold density
    exact Fintype.sum_equiv e _ _ (fun j => by rw [he])
  have hq (j) : a < q j := lt_of_le_of_ne
    (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j : α)))) (Ne.symm j.2)
  have hcard : (Finset.univ.image q).card + 1 = values.card := by
    change (Finset.univ.image (fun j : {i // p i ≠ a} => p j)).card + 1 = _
    rw [image_subtype_ne_univ_eq_image_erase, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr hvalues
    omega
  exact ⟨a, x, _, inferInstance, q, e, haPos, hx, hq, hcard, he,
    hsum.symm.trans (density_sum_team q)⟩

/-- The density-one sufficiency bound for two labeled teams, including coincident
periods and empty teams. -/
theorem cover_two_teams {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : (1 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b) :
    Schedulable (Sum.elim (fun _ : Fin x => a) (fun _ : Fin y => b)) := by
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  by_cases hxa : a ≤ x
  · exact cover_of_selection Sum.inl (fun _ => le_rfl) (cover_team (ha.trans_le hxa) hxa)
      Sum.inl_injective
  replace hxa := Nat.lt_of_not_ge hxa
  by_cases hx : 0 < x
  · apply fold_team hx hxa
    have hratio : ((a - x : ℕ) : ℚ) / a ≤ (y : ℚ) / b := by
      rw [Nat.cast_sub hxa.le, sub_div, div_self haQ.ne']
      linarith
    have hmul : (b : ℚ) * ((a - x : ℕ) : ℚ) ≤ (a : ℚ) * y := by
      have h := (div_le_div_iff₀ haQ hbQ).mp hratio
      simpa [mul_comm] using h
    have hfold : (b * (a - x)) ⌈/⌉ a ≤ y :=
      (ceilDiv_le_iff_le_mul ha).2 (by exact_mod_cast hmul)
    have hy : 0 < y := by
      by_contra h
      have hy0 : y = 0 := by omega
      simp [hy0, ceilDiv_le_iff_le_mul ha, hb.ne', (Nat.sub_pos_of_lt hxa).ne'] at hfold
    exact cover_team hy hfold
  · have hx0 : x = 0 := by omega
    rw [hx0, Nat.cast_zero, zero_div, zero_add] at hd
    have hy : b ≤ y := by
      have h := (le_div_iff₀ hbQ).mp hd
      rw [one_mul] at h
      exact_mod_cast h
    exact cover_of_selection Sum.inr (fun _ => le_rfl) (cover_team (hb.trans_le hy) hy)
      Sum.inr_injective

/-- Fold two nonempty teams in succession when neither fills its current calendar.
Either saturated team supplies its own schedule. -/
theorem cover_by_two_folds {β : Type*} {a b x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (p : β → ℕ)
    (hresidual : x < a → y < (b * (a - x)) ⌈/⌉ a →
      Schedulable (fun i => (((p i * (a - x)) ⌈/⌉ a) * ((b * (a - x)) ⌈/⌉ a - y))
        ⌈/⌉ ((b * (a - x)) ⌈/⌉ a))) :
    Schedulable (Sum.elim (fun _ : Fin x => a) (Sum.elim (fun _ : Fin y => b) p)) := by
  by_cases hxa : x < a
  · let qb := (b * (a - x)) ⌈/⌉ a
    apply fold_team hx hxa
    have heq : (fun i => (Sum.elim (fun _ : Fin y => b) p i * (a - x)) ⌈/⌉ a) =
        Sum.elim (fun _ : Fin y => qb) (fun i => (p i * (a - x)) ⌈/⌉ a) := by
      funext i
      cases i <;> rfl
    rw [heq]
    by_cases hyb : y < qb
    · exact fold_team hy hyb _ (hresidual hxa hyb)
    · exact cover_of_selection Sum.inl (fun _ => le_rfl) (cover_team hy (Nat.le_of_not_gt hyb))
        Sum.inl_injective
  · exact cover_of_selection Sum.inl (fun _ => le_rfl) (cover_team hx (by omega))
      Sum.inl_injective

/-- Any finite instance with positive periods, at most two distinct period values
and density at least one admits a schedule. -/
theorem cover_of_two_periods {α : Type u} [Fintype α] (p : α → ℕ)
    (hp : ∀ i, 0 < p i) (hk : (Finset.univ.image p).card ≤ 2)
    (hd : (1 : ℚ) ≤ density p) : Schedulable p := by
  obtain ⟨a, x, β, inst, q, e, ha, hx, hq, hcard, he, hsum⟩ :=
    exists_minimum_team hp (lt_of_lt_of_le (by norm_num) hd)
  have hkq : (Finset.univ.image q).card ≤ 1 := by omega
  have hdq := hsum ▸ hd
  apply cover_of_selection e (fun j => (he j).ge) _ e.injective
  by_cases hβ : Nonempty β
  · let b := q (Classical.choice hβ)
    have hconst (i : β) : q i = b := by
      apply Finset.card_le_one.mp hkq
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hb : 0 < b := ha.trans (hq (Classical.choice hβ))
    let y := Fintype.card β
    let e := (Fintype.equivFin β).symm
    have hden : density q = (y : ℚ) / b := by
      simp [density, hconst, y, div_eq_mul_inv]
    apply cover_of_selection (Sum.map id e) _ (cover_two_teams ha hb (hden ▸ hdq))
      (Sum.map_injective.mpr ⟨Function.injective_id, e.injective⟩)
    intro i
    cases i with
    | inl i => exact le_rfl
    | inr i => exact (hconst _).le
  · let : IsEmpty β := not_nonempty_iff.mp hβ
    have hzero : density q = 0 := by simp [density]
    rw [hzero, add_zero] at hdq
    have hxa : a ≤ x := by
      have haQ : (0 : ℚ) < a := by exact_mod_cast ha
      have hh := (le_div_iff₀ haQ).mp hdq
      rw [one_mul] at hh
      exact_mod_cast hh
    exact cover_of_selection Sum.inl (fun _ => le_rfl) (cover_team hx hxa) Sum.inl_injective

end D5.S3.Combinatorics.PinwheelCovering
