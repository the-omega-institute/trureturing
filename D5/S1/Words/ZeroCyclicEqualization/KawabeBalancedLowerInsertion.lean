/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerInsertion
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerInsertion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact common insertion cost for the balanced binary word family. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeBalancedLowerFamily
import D5.S1.Words.ZeroCyclicEqualization.KawabeCost

set_option autoImplicit false

open Finset IntegralResidual IntegralResidual.Graph
open D5.S1.Words.AssociatedMersenne.CircularWords (cycAdd)
open scoped BigOperators

namespace Kawabe.CyclicGapOrder.LowerFamily

variable {n p w : ℕ} [NeZero w]

theorem zeroProfile_eq_gapZeros (u : Fin n → Bool) (i : Fin w) :
    zeroProfile u i = gapZeros w u i := by
  simp only [zeroProfile, gapZeros, gapBlock, filter_filter, and_comm]

theorem paper_demand (r : Fin w) :
    offsetDemand p w (-r).val = alignedDemand (leftWord p w) (rightWord p w) r := by
  funext i
  have hi : cycAdd (i + r) (-r).val = i := by rw [cycAdd_eq_add, add_neg_cancel_right]
  have h := offsetDemand_at_shifted (p := p) (-r).val (i + r)
  rwa [hi, zeroProfile_eq_gapZeros, zeroProfile_eq_gapZeros] at h

theorem paper_feasible_iff (r : Fin w) (f : Fin (p + w) → ℤ) :
    (alignedGraph w (leftWord p w) (rightWord p w) r).Feasible
      (alignedDemand (leftWord p w) (rightWord p w) r) f ↔
    (graph p w (-r).val).Feasible (offsetDemand p w (-r).val) f := by
  rw [paper_demand]
  rfl

/-- The explicit nonnegative common insertion vector, on the original position labels. -/
def insertionVector (p w : ℕ) (t : Fin (p + w)) : ℕ :=
  if p ≤ t.val ∧ t.val + 1 < p + w then p - 1 else 0

omit [NeZero w] in
theorem insertionVector_cast (hp : 2 ≤ p) (t : Fin (p + w)) :
    (insertionVector p w t : ℤ) = attainingVector p w t := by
  unfold insertionVector attainingVector
  split_ifs <;> omega

omit [NeZero w] in
private theorem cast_product (hp : 2 ≤ p) (hw : 2 ≤ w) :
    (((p - 1) * (w - 1) : ℕ) : ℤ) = (p - 1 : ℤ) * (w - 1 : ℤ) := by
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ w),
    Nat.cast_one]

theorem insertion_attains (hp : 2 ≤ p) (hw : 2 ≤ w) :
    Equalizes (leftWord p w) (rightWord p w) (insertionVector p w) ∧
    insertionCost (insertionVector p w) = (p - 1) * (w - 1) := by
  have hf := attaining_feasible hp hw
  have he : (fun t => (insertionVector p w t : ℤ)) = attainingVector p w :=
    funext (insertionVector_cast hp)
  constructor
  · apply (equalizes_iff_feasible (weight_left hp) weight_right _).mpr
    refine ⟨-(1 : Fin w), ?_⟩
    rw [he, paper_feasible_iff, neg_neg]
    have h : (1 : Fin w).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [h]
    exact hf
  · have hc := insertionCost_eq_flow_cost (insertionVector p w)
    rw [he, attaining_cost, ← cast_product hp hw] at hc
    exact Int.ofNat_inj.mp hc.symm

theorem insertion_cost_lower (hp : 2 ≤ p) (hw : 2 ≤ w) {x : Fin (p + w) → ℕ}
    (hx : Equalizes (leftWord p w) (rightWord p w) x) :
    (p - 1) * (w - 1) ≤ insertionCost x := by
  obtain ⟨r, hr⟩ := (equalizes_iff_feasible (weight_left hp) weight_right x).mp hx
  have h := (exact_minimum hp hw).1 _ _ ((paper_feasible_iff r _).mp hr)
  rw [insertionCost_eq_flow_cost, ← cast_product hp hw] at h
  exact Int.ofNat_le.mp h

/-- Kawabe Lemma 6.1 in the source insertion model, with finite positive cost. -/
theorem zeroCyclicCost_eq (hp : 2 ≤ p) (hw : 2 ≤ w) :
    zeroCyclicCost (leftWord p w) (rightWord p w) = (((p - 1) * (w - 1) : ℕ) : WithTop ℕ) ∧
    0 < (p - 1) * (w - 1) := by
  refine ⟨minimumCost_eq_coe_iff.mpr ⟨?_, ?_⟩, Nat.mul_pos (by omega) (by omega)⟩
  · exact ⟨insertionVector p w, insertion_attains hp hw⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact insertion_cost_lower hp hw hx

omit [NeZero w] in
/-- Balanced weight and co-weight attain the global lower product at every length at least four. -/
theorem balanced_lower (hn : 4 ≤ n) :
    let p := n / 2
    let w := n - p
    ∃ u v : Fin n → Bool, weight u = w ∧ weight v = w ∧
      zeroCyclicCost u v = ((((n - 2) ^ 2 / 4) : ℕ) : WithTop ℕ) ∧
      0 < (n - 2) ^ 2 / 4 := by
  let p := n / 2
  let w := n - p
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hw : 2 ≤ w := by dsimp [w, p]; omega
  have : NeZero w := ⟨by omega⟩
  have hlength : p + w = n := by dsimp [w]; omega
  let a := p - 1
  let r := n % 2
  have hr : r < 2 := Nat.mod_lt _ (by decide)
  have hw' : w - 1 = a + r := by dsimp [w, a, p, r]; omega
  have hn' : n - 2 = 2 * a + r := by dsimp [a, p, r]; omega
  have hsq : (2 * a + r) ^ 2 = 4 * (a * (a + r)) + r := by
    have h : r = 0 ∨ r = 1 := by omega
    rcases h with h | h <;> rw [h] <;> ring
  have hprod : (n - 2) ^ 2 / 4 = (p - 1) * (w - 1) := by
    rw [hn', hsq, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega : r < 4),
      add_zero, hw']
  have hc := zeroCyclicCost_eq hp hw
  rw [hprod]
  change ∃ u v : Fin n → Bool, weight u = w ∧ weight v = w ∧
    zeroCyclicCost u v = (((p - 1) * (w - 1) : ℕ) : WithTop ℕ) ∧
    0 < (p - 1) * (w - 1)
  have hAtLength (k : ℕ) (hk : p + w = k) :
      ∃ u v : Fin k → Bool, weight u = w ∧ weight v = w ∧
        zeroCyclicCost u v = (((p - 1) * (w - 1) : ℕ) : WithTop ℕ) ∧
        0 < (p - 1) * (w - 1) := by
    subst k
    exact ⟨leftWord p w, rightWord p w, weight_left hp, weight_right, hc⟩
  exact hAtLength n hlength

end Kawabe.CyclicGapOrder.LowerFamily
