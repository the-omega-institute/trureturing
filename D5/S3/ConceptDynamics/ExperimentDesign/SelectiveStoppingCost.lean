/- GID: D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost
   mirror-E: none(waiver:symbolic-selective-stopping)
   anchors: [mathlib/module/Mathlib.Data.Nat.Find]
   utility: none
   digest: Exact cost of selective stopping by time and current observation. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card

/-! Selective stopping under nonincreasing costs. -/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.ExperimentDesign.SelectiveStoppingCost

open Finset

variable {I : Type*} {Y : ℕ → Type*}

/-- The clock is within the interval and the rule signals stop at the current observation. -/
def Hit (obs : (t : ℕ) → I → Y t) (rule : (t : ℕ) → Y t → Bool)
    (L H : ℕ) (p : I) (t : ℕ) : Prop :=
  L ≤ t ∧ t ≤ H ∧ rule t (obs t p) = true

/-- The first allowed stop signal, or the horizon plus one on survival. -/
noncomputable def firstStop (obs : (t : ℕ) → I → Y t) (rule : (t : ℕ) → Y t → Bool)
    (L H : ℕ) (p : I) : ℕ :=
  by
    classical
    exact if h : ∃ t, Hit obs rule L H p t then Nat.find h else H + 1

private theorem first_le {obs : (t : ℕ) → I → Y t} {rule : (t : ℕ) → Y t → Bool}
    {L H : ℕ} {p : I} {t : ℕ} (h : Hit obs rule L H p t) :
    firstStop obs rule L H p ≤ t := by
  classical
  let hex : ∃ s, Hit obs rule L H p s := ⟨t, h⟩
  simpa only [firstStop, dite_eq_left hex] using Nat.find_min' hex h

private theorem first_hit {obs : (t : ℕ) → I → Y t} {rule : (t : ℕ) → Y t → Bool}
    {L H : ℕ} {p : I} (h : firstStop obs rule L H p ≤ H) :
    Hit obs rule L H p (firstStop obs rule L H p) := by
  classical
  by_cases hex : ∃ t, Hit obs rule L H p t
  · simpa only [firstStop, dite_eq_left hex] using Nat.find_spec hex
  · simp [firstStop, hex] at h

private theorem first_eq {obs : (t : ℕ) → I → Y t} {rule : (t : ℕ) → Y t → Bool}
    {L H : ℕ} {p : I} {t : ℕ}
    (h : ∀ s, Hit obs rule L H p s ↔ s = t) : firstStop obs rule L H p = t := by
  have ht := (h t).mpr rfl
  exact (h _).mp (first_hit ((first_le ht).trans ht.2.1))

private theorem survives {obs : (t : ℕ) → I → Y t} {rule : (t : ℕ) → Y t → Bool}
    {L H : ℕ} {p : I} (h : ¬∃ t, Hit obs rule L H p t) :
    firstStop obs rule L H p = H + 1 := by
  simp [firstStop, h]

variable {C : Type*} [AddCommMonoid C]

/-- Points stopping within the horizon incur their time-dependent cost. -/
def paid (cost : I → ℕ → C) (H : ℕ) (p : I) (s : ℕ) : C :=
  if s ≤ H then cost p s else 0

open Classical in
/-- A single selected observation class can attain every feasible budget for stopping
a specified point and keeping the designated points alive. -/
theorem feasible_iff [Fintype I] [Preorder C] [AddLeftMono C] (obs : (t : ℕ) → I → Y t)
    (L H : ℕ) (i : I) (keep : Set I) (cost : I → ℕ → C) (budget : C)
    (hnonneg : ∀ p t, L ≤ t → t ≤ H → 0 ≤ cost p t)
    (horder : ∀ p a b, L ≤ a → a ≤ b → b ≤ H → cost p b ≤ cost p a) :
    (∃ rule : (t : ℕ) → Y t → Bool,
      firstStop obs rule L H i ≤ H ∧
      (∀ j ∈ keep, firstStop obs rule L H j = H + 1) ∧
      ∑ p, paid cost H p (firstStop obs rule L H p) ≤ budget) ↔
    ∃ t, L ≤ t ∧ t ≤ H ∧ (∀ j ∈ keep, obs t i ≠ obs t j) ∧
      (∑ p ∈ univ.filter (fun p => obs t p = obs t i), cost p t) ≤ budget := by
  classical
  constructor
  · rintro ⟨rule, hi, hk, hb⟩
    let T p := firstStop obs rule L H p
    let t := T i
    have ht : Hit obs rule L H i t := first_hit hi
    have hsame (p : I) (hp : obs t p = obs t i) : Hit obs rule L H p t :=
      ⟨ht.1, ht.2.1, by rw [hp]; exact ht.2.2⟩
    refine ⟨t, ht.1, ht.2.1, ?_, ?_⟩
    · intro j hj he
      have hle : T j ≤ H := (first_le (hsame j he.symm)).trans ht.2.1
      have heq : T j = H + 1 := hk j hj
      omega
    · apply le_trans _ hb
      rw [sum_filter]
      apply sum_le_sum
      intro p _
      change (if obs t p = obs t i then cost p t else 0) ≤ paid cost H p (T p)
      by_cases hp : obs t p = obs t i
      · have hle : T p ≤ t := first_le (hsame p hp)
        have hn : T p ≤ H := hle.trans ht.2.1
        have hl : L ≤ T p := (first_hit hn).1
        simpa only [ite_eq_left hp, paid, ite_eq_left hn] using horder p (T p) t hl hle ht.2.1
      · rw [ite_eq_right hp]
        by_cases hle : T p ≤ H
        · simpa only [paid, ite_eq_left hle] using hnonneg p (T p) (first_hit hle).1 hle
        · simp only [paid, hle, ite_false]
          exact le_rfl
  · rintro ⟨t, hL, hH, hkeep, hbudget⟩
    let rule (s : ℕ) (y : Y s) : Bool :=
      if e : s = t then decide ((e ▸ y : Y t) = obs t i) else false
    have hh (p : I) (s : ℕ) :
        Hit obs rule L H p s ↔ s = t ∧ obs t p = obs t i := by
      by_cases he : s = t
      · subst s
        simp [Hit, rule, hL, hH]
      · simp [Hit, rule, he]
    have hit (p : I) (hp : obs t p = obs t i) : firstStop obs rule L H p = t :=
      first_eq (fun s => (hh p s).trans (by simp [hp]))
    have stay (p : I) (hp : obs t p ≠ obs t i) : firstStop obs rule L H p = H + 1 :=
      survives (fun ⟨s, hs⟩ => hp ((hh p s).mp hs).2)
    refine ⟨rule, (hit i rfl).trans_le hH, fun j hj => stay j (hkeep j hj).symm, ?_⟩
    have he : ∑ p, paid cost H p (firstStop obs rule L H p) =
        ∑ p ∈ univ.filter (fun p => obs t p = obs t i), cost p t := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : obs t p = obs t i
      · simp [hit p hp, paid, hH, hp]
      · simp [stay p hp, paid, hp]
    exact he.trans_le hbudget

end D5.S3.ConceptDynamics.ExperimentDesign.SelectiveStoppingCost
