/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallObstruction]
   utility: none
   digest: The integer weight-21 ball is obstructed at every quartet center. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9IntegerBallObstruction

/-! The upper and lower boundaries use the same increasing-axis exterior sign.
Adjacent coordinate transpositions act with a minus sign precisely on masks
containing both transposed axes. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
namespace Q9IntegerBallOrbit

open Q9IntegerBallObstruction
open scoped BigOperators

/-- The signed upper boundary, evaluated only on occupied axes. -/
def upperBoundary (f : Mask → ℤ) (m : Mask) : ℤ :=
  ∑ a : Fin 9, if m.val.testBit a.val then
    prefixSign m.val a.val * f (eraseAxis m a) else 0

/-- The integer unit coefficient at a mask. -/
def delta (c m : Mask) : ℤ := if m = c then 1 else 0

/-- The exact centered integer ball obtained from the two boundary operators. -/
def centeredAt (c m : Mask) : ℤ :=
  upperBoundary (lowerBoundary (delta c)) m - 3 * delta c m

private def axisSwap (i : Fin 8) : Fin 9 ≃ Fin 9 :=
  Equiv.swap i.castSucc i.succ

private def maskSwap (i : Fin 8) (m : Mask) : Mask :=
  ⟨(if m.val.testBit i.val = m.val.testBit (i.val + 1) then m.val
    else if m.val.testBit i.val then m.val - 2 ^ i.val + 2 ^ (i.val + 1)
    else m.val - 2 ^ (i.val + 1) + 2 ^ i.val) % 512,
    Nat.mod_lt _ (by decide)⟩

private def maskPhase (i : Fin 8) (m : Mask) : ℤ :=
  if m.val.testBit i.val && m.val.testBit (i.val + 1) then -1 else 1

private def pull (i : Fin 8) (f : Mask → ℤ) (m : Mask) : ℤ :=
  maskPhase i m * f (maskSwap i m)

private theorem phase_unit (i : Fin 8) (m : Mask) :
    maskPhase i m = -1 ∨ maskPhase i m = 1 := by
  unfold maskPhase
  split <;> simp_all

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Check the 512 masks separately for each adjacent generator.
private theorem swap_geometry (i : Fin 8) :
    ∀ m : Mask, maskSwap i (maskSwap i m) = m ∧
      rank (maskSwap i m) = rank m ∧
      maskPhase i (maskSwap i m) = maskPhase i m := by
  fin_cases i <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Check both signed incidences on nine axes for each adjacent generator.
private theorem incidence_geometry (i : Fin 8) :
    ∀ (m : Mask) (a : Fin 9),
      (maskSwap i m).val.testBit (axisSwap i a).val = m.val.testBit a.val ∧
      (m.val.testBit a.val = false →
        maskSwap i (addAxis m a) = addAxis (maskSwap i m) (axisSwap i a) ∧
        prefixSign m.val a.val * maskPhase i (addAxis m a) =
          maskPhase i m * prefixSign (maskSwap i m).val (axisSwap i a).val) ∧
      (m.val.testBit a.val = true →
        maskSwap i (eraseAxis m a) = eraseAxis (maskSwap i m) (axisSwap i a) ∧
        prefixSign m.val a.val * maskPhase i (eraseAxis m a) =
          maskPhase i m * prefixSign (maskSwap i m).val (axisSwap i a).val) := by
  fin_cases i <;> decide

private theorem lower_pull (i : Fin 8) (f : Mask → ℤ) :
    lowerBoundary (pull i f) = pull i (lowerBoundary f) := by
  funext m
  unfold lowerBoundary pull
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (axisSwap i)
  intro a
  have h := incidence_geometry i m a
  rw [h.1]
  cases ha : m.val.testBit a.val with
  | true => simp only [ite_true, mul_zero]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [← mul_assoc, (h.2.1 ha).2, (h.2.1 ha).1, mul_assoc]

private theorem upper_pull (i : Fin 8) (f : Mask → ℤ) :
    upperBoundary (pull i f) = pull i (upperBoundary f) := by
  funext m
  unfold upperBoundary pull
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (axisSwap i)
  intro a
  have h := incidence_geometry i m a
  rw [h.1]
  cases ha : m.val.testBit a.val with
  | false => simp only [Bool.false_eq_true, ite_false, mul_zero]
  | true =>
    simp only [ite_true]
    rw [← mul_assoc, (h.2.2 ha).2, (h.2.2 ha).1, mul_assoc]

private theorem pull_ternary (i : Fin 8) {f : Mask → ℤ} (hf : Ternary f) :
    Ternary (pull i f) := by
  intro m
  rcases phase_unit i m with hp | hp <;>
    rcases hf (maskSwap i m) with hf | hf | hf <;>
    simp only [pull, hp, hf] <;> omega

private theorem pull_facets (i : Fin 8) {f : Mask → ℤ} (hf : NoFullFacet f) :
    NoFullFacet (pull i f) := by
  intro q hq
  obtain ⟨a, ha, hz⟩ := hf (maskSwap i q) ((swap_geometry i q).2.1.trans hq)
  have hb : q.val.testBit (axisSwap i a).val = true := by
    have h := (incidence_geometry i q (axisSwap i a)).1
    simp only [axisSwap, Equiv.swap_apply_self] at h
    exact h.symm.trans ha
  refine ⟨axisSwap i a, hb, ?_⟩
  have he := (incidence_geometry i q (axisSwap i a)).2.2 hb
  unfold pull
  rw [he.1]
  simp only [axisSwap, Equiv.swap_apply_self, hz, mul_zero]

private theorem pull_delta (i : Fin 8) (c : Mask) :
    pull i (delta c) = fun m => maskPhase i c * delta (maskSwap i c) m := by
  funext m
  have he : maskSwap i m = c ↔ m = maskSwap i c := by
    constructor
    · intro h
      rw [← h, (swap_geometry i m).1]
    · intro h
      rw [h, (swap_geometry i c).1]
  by_cases hm : m = maskSwap i c
  · subst m
    simp only [pull, delta, (swap_geometry i c).1, (swap_geometry i c).2.2,
      ite_true, mul_one]
  · have hn : maskSwap i m ≠ c := fun h => hm (he.mp h)
    simp only [pull, delta, ite_eq_right hn, ite_eq_right hm, mul_zero]

private theorem lower_scale (k : ℤ) (f : Mask → ℤ) :
    lowerBoundary (fun m => k * f m) = fun m => k * lowerBoundary f m := by
  funext m
  unfold lowerBoundary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp_all [mul_left_comm]

private theorem upper_scale (k : ℤ) (f : Mask → ℤ) :
    upperBoundary (fun m => k * f m) = fun m => k * upperBoundary f m := by
  funext m
  unfold upperBoundary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp_all [mul_left_comm]

private theorem centered_pull (i : Fin 8) (c : Mask) :
    pull i (centeredAt c) = fun m => maskPhase i c * centeredAt (maskSwap i c) m := by
  have he : pull i (upperBoundary (lowerBoundary (delta c))) =
      fun m => maskPhase i c * upperBoundary (lowerBoundary (delta (maskSwap i c))) m := by
    rw [← upper_pull, ← lower_pull, pull_delta, lower_scale, upper_scale]
  funext m
  have hu := congrFun he m
  have hd := congrFun (pull_delta i c) m
  dsimp only [pull] at hu hd
  dsimp only [pull, centeredAt]
  rw [mul_sub, hu, mul_left_comm (maskPhase i m) 3, hd]
  simp only [mul_sub, mul_left_comm (maskPhase i c) 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Evaluate the two actual integer boundaries on all 512 masks.
private theorem centered_normalized : centeredAt 15 = centeredWord := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- A noninitial quartet has a vacant axis immediately before an occupied axis.
private theorem descending_swap : ∀ c : Mask, rank c = 4 → c ≠ 15 →
    ∃ i : Fin 8, (maskSwap i c).val < c.val ∧ maskPhase i c = 1 := by
  decide

private theorem pull_congruence (i : Fin 8) (c : Mask)
    (hp : maskPhase i c = 1) (f g : Mask → ℤ)
    (hm : ∀ m, (g m - f m - centeredAt c m) % 3 = 0) :
    ∀ m, (pull i g m - pull i f m - centeredAt (maskSwap i c) m) % 3 = 0 := by
  intro m
  have ht := congrFun (centered_pull i c) m
  dsimp only [pull] at ht
  rw [hp, one_mul] at ht
  have he : pull i g m - pull i f m - centeredAt (maskSwap i c) m =
      maskPhase i m * (g (maskSwap i m) - f (maskSwap i m) -
        centeredAt c (maskSwap i m)) := by
    dsimp only [pull]
    rw [mul_sub, mul_sub, ht]
  rw [he, Int.mul_emod, hm, mul_zero, Int.zero_emod]

private theorem positive_obstruction : ∀ n : ℕ, ∀ c : Mask, c.val = n → rank c = 4 →
    ∀ f g : Mask → ℤ, Ternary f → Ternary g → lowerBoundary f = lowerBoundary g →
      NoFullFacet f → NoFullFacet g →
      ¬ (∀ m, (g m - f m - centeredAt c m) % 3 = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hn hc f g hf hg hb hff hgf hm
    by_cases hcenter : c = 15
    · subst c
      exact normalized_weight21_obstruction f g hf hg hb hff hgf
        (by simpa only [centered_normalized] using hm)
    · obtain ⟨i, hi, hp⟩ := descending_swap c hc hcenter
      have hlt : (maskSwap i c).val < n := by omega
      have hbound : lowerBoundary (pull i f) = lowerBoundary (pull i g) := by
        rw [lower_pull, lower_pull, hb]
      exact ih _ hlt (maskSwap i c) rfl ((swap_geometry i c).2.1.trans hc)
        (pull i f) (pull i g) (pull_ternary i hf) (pull_ternary i hg) hbound
        (pull_facets i hff) (pull_facets i hgf) (pull_congruence i c hp f g hm)

/-- Equal signed lower boundaries and a vacant quartet facet in every quintet
exclude the exact integer centered weight-21 word at every rank-four center,
with either common sign. -/
theorem centered_weight21_obstruction (c : Mask) (hc : rank c = 4)
    (f g : Mask → ℤ) (hf : Ternary f) (hg : Ternary g)
    (hb : lowerBoundary f = lowerBoundary g)
    (hff : NoFullFacet f) (hgf : NoFullFacet g)
    (ε : ℤ) (hε : ε = -1 ∨ ε = 1) :
    ¬ (∀ m, (g m - f m - ε * centeredAt c m) % 3 = 0) := by
  intro hm
  rcases hε with hε | hε
  · subst ε
    apply positive_obstruction c.val c rfl hc g f hg hf hb.symm hgf hff
    intro m
    have h := hm m
    simp only [neg_one_mul] at h
    omega
  · subst ε
    exact positive_obstruction c.val c rfl hc f g hf hg hb hff hgf
      (by simpa only [one_mul] using hm)

end Q9IntegerBallOrbit
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
