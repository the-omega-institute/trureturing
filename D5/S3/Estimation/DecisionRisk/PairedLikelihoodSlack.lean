/- GID: D5/S3/Estimation/DecisionRisk/PairedLikelihoodSlack
   generality: G
   mirror-B: D5/B/S3/Estimation/DecisionRisk/PairedLikelihoodSlack
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A shared target mass bounds the likelihood slack charged by opposite decision errors. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace D5.S3.Estimation.DecisionRisk.PairedLikelihoodSlack

/-- Charge each paired atom at its mass times its certified lower price. -/
def pairPrice {J : Type*} [Fintype J] (mass price : J → ℝ) : ℝ :=
  ∑ j, mass j * price j

/-- Price a finite collection of paired atoms against a single target mass.
The first and second projections spend the same capacity, so overlapping
projections are counted with multiplicity. Both endpoints may have distinct scores. -/
theorem likelihood_dual_slack_ge_pair_price
    {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J]
    (r d e : X → ℝ) (left right : J → X) (mass price : J → ℝ)
    (he : ∀ x, 0 ≤ e x ∧ e x ≤ 1)
    (hmass : ∀ j, 0 ≤ mass j)
    (hcapacity : ∀ x,
      (∑ j, if left j = x then mass j else 0) +
      (∑ j, if right j = x then mass j else 0) ≤ r x)
    (hpair : ∀ j, 0 < mass j →
      e (left j) + e (right j) = 1 ∧
      price j ≤ max (-(d (left j))) 0 ∧
      price j ≤ max (-(d (right j))) 0) :
    (∑ x, r x * d x * e x) ≤
      (∑ x, r x * max (d x) 0) - pairPrice mass price := by
  unfold pairPrice
  have hr (x : X) : 0 ≤ r x :=
    (add_nonneg
      (Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hmass])
      (Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hmass])).trans
      (hcapacity x)
  let charge (x : X) : ℝ := max (-(d x)) 0 * e x
  have charge_nonneg (x : X) : 0 ≤ charge x :=
    mul_nonneg (le_max_right _ _) (he x).1
  have bound_atom (j : J) :
      mass j * price j ≤ mass j * (charge (left j) + charge (right j)) := by
    rcases (hmass j).eq_or_lt with zero | positive
    · simp [← zero]
    · obtain ⟨opposed, left_le, right_le⟩ := hpair j positive
      apply mul_le_mul_of_nonneg_left _ (hmass j)
      calc
        price j = price j * e (left j) + price j * e (right j) := by
          rw [← mul_add, opposed, mul_one]
        _ ≤ charge (left j) + charge (right j) :=
          add_le_add (mul_le_mul_of_nonneg_right left_le (he _).1)
            (mul_le_mul_of_nonneg_right right_le (he _).1)
  have push_sum (f : J → X) :
      (∑ j, mass j * charge (f j)) =
        ∑ x, (∑ j, if f j = x then mass j else 0) * charge x := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have price_le_charge : (∑ j, mass j * price j) ≤ ∑ x, r x * charge x := by
    calc
      _ ≤ ∑ j, mass j * (charge (left j) + charge (right j)) :=
        Finset.sum_le_sum fun j _ => bound_atom j
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, push_sum, add_mul]
      _ ≤ ∑ x, r x * charge x := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (hcapacity x) (charge_nonneg x)
  have score_plus_charge :
      (∑ x, r x * d x * e x) + (∑ x, r x * charge x) ≤
        ∑ x, r x * max (d x) 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases hd : 0 ≤ d x
    · have hb : r x * d x * e x ≤ r x * d x :=
        mul_le_of_le_one_right (mul_nonneg (hr x) hd) (he x).2
      simpa [charge, max_eq_left hd, max_eq_right (neg_nonpos.mpr hd)] using hb
    · have hn : d x ≤ 0 := le_of_not_ge hd
      rw [max_eq_right hn, mul_zero]
      dsimp [charge]
      rw [max_eq_left (neg_nonneg.mpr hn)]
      exact le_of_eq (by ring)
  exact le_sub_iff_add_le.mpr
    ((add_le_add_right price_le_charge _).trans score_plus_charge)

#print axioms likelihood_dual_slack_ge_pair_price

end D5.S3.Estimation.DecisionRisk.PairedLikelihoodSlack
