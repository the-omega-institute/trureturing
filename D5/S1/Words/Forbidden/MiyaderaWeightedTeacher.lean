/- GID: D5/S1/Words/Forbidden/MiyaderaWeightedTeacher
   generality: I
   mirror-B: D5/B/S1/Words/Forbidden/MiyaderaWeightedTeacher
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.Fintype.BigOperators, mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset, mathlib/module/Mathlib.Basic.Real.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.claim; result=D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.result; claim=D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.claim
   digest: A fixed weight exponential in squared surplus forces a negative sixth marginal at arbitrarily large lengths. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Ryohei Miyadera, *A habit of a teacher*, arXiv:2612.00079v1,
Conjecture 8.1, with Definition 2.1, equation (2) and pattern (1).
https://arxiv.org/html/2612.00079v1#S8
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace MiyaderaWeightedTeacher

private abbrev Word (n : ℕ) := Fin n → Bool

private def admissible {n : ℕ} (q : Word n) : Prop :=
  ¬ [true, true, true] <:+: List.ofFn q ∧
  ¬ [false, false, false] <:+: List.ofFn q

private instance {n : ℕ} (q : Word n) : Decidable (admissible q) := by
  unfold admissible
  infer_instance

private def surplus {n : ℕ} (q : Word n) : ℤ :=
  ∑ i : Fin n, if q i then 1 else -1

private theorem surplus_eq_count_false {n : ℕ} (q : Word n) :
    surplus q = (n : ℤ) - 2 * ((List.ofFn q).count false : ℤ) := by
  have hs (l : List Bool) :
      (l.map (fun b => if b then (1 : ℤ) else -1)).sum =
        (l.length : ℤ) - 2 * (l.count false : ℤ) := by
    induction l with
    | nil => simp
    | cons b l ih =>
      cases b <;> simp [ih] <;> omega
  simpa [surplus, List.map_ofFn, List.sum_ofFn, Function.comp_def] using hs (List.ofFn q)

private def keys (n : ℕ) : Finset (Word n) :=
  univ.filter fun q => admissible q ∧ 0 < surplus q

private def sign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def marginal {n : ℕ} (w : ℕ → ℝ) (i : Fin n) : ℝ :=
  ∑ q ∈ keys n, w (surplus q).toNat * sign (q i)

private noncomputable def totalWeight (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ keys n, w (surplus q).toNat

private noncomputable def weightedScore {n : ℕ} (w : ℕ → ℝ) (g : Word n) : ℝ :=
  ∑ q ∈ keys n, w (surplus q).toNat * ∑ i : Fin n, (if q i = g i then 1 else 0)

private noncomputable def expectedScore {n : ℕ} (w : ℕ → ℝ) (g : Word n) : ℝ :=
  weightedScore w g / totalWeight w n

private def pattern (n : ℕ) : Word n :=
  fun i => decide (i.val ≠ 2 ∧ i.val ≠ n - 3)

/-- Every nonnegative, nonzero weight on positive integral surpluses eventually
makes pattern (1) optimal, at each length with some nonzero marginal.
The unused value of the weight at zero is arbitrary. -/
def claim : Prop :=
  ∀ w : ℕ → ℝ, (∀ d, 0 < d → 0 ≤ w d) → (∃ d, 0 < d ∧ w d ≠ 0) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 7 ≤ n →
      (∃ i : Fin n, marginal w i ≠ 0) →
      ∀ g : Word n, expectedScore w g ≤ expectedScore w (pattern n)

-- The saturation case of the gap bound has two true letters in every gap.
private def extremalList : ℕ → List Bool
  | 0 => [true, true]
  | k + 1 => true :: true :: false :: extremalList k

private theorem extremal_length (k : ℕ) : (extremalList k).length = 3 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [extremalList, ih]
    omega

private theorem extremal_count (k : ℕ) : (extremalList k).count false = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [extremalList, ih]

private theorem extremal_admissible (k : ℕ) :
    ¬ [true, true, true] <:+: extremalList k ∧
    ¬ [false, false, false] <:+: extremalList k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hprefix : ¬ [false, false] <+: extremalList k := by
      cases k <;> simp [extremalList]
    simpa [extremalList, List.infix_cons_iff, hprefix] using ih

-- Removing the initial gap and its following false letter reduces the
-- length by at most three and the false count by exactly one.
private theorem gap_bound (l : List Bool) (h : ¬ [true, true, true] <:+: l) :
    l.length ≤ 3 * l.count false + 2 ∧
    (l.length = 3 * l.count false + 2 → l = extremalList (l.count false)) := by
  match l with
  | [] => simp
  | false :: r =>
    obtain ⟨hb, _⟩ := gap_bound r (fun hr => h (List.infix_cons hr))
    simp only [List.length_cons, List.count_cons_self]
    exact ⟨by omega, fun he => by omega⟩
  | [true] => simp
  | true :: false :: r =>
    obtain ⟨hb, _⟩ := gap_bound r (fun hr => h (List.infix_cons (List.infix_cons hr)))
    simp only [List.length_cons, List.count_cons_of_ne (by decide : true ≠ false),
      List.count_cons_self]
    exact ⟨by omega, fun he => by omega⟩
  | [true, true] => simp [extremalList]
  | true :: true :: false :: r =>
    obtain ⟨hb, he⟩ := gap_bound r
      (fun hr => h (List.infix_cons (List.infix_cons (List.infix_cons hr))))
    simp only [List.length_cons, List.count_cons_of_ne (by decide : true ≠ false),
      List.count_cons_self]
    refine ⟨by omega, fun hl => ?_⟩
    rw [extremalList, ← he (by omega)]
  | true :: true :: true :: r =>
    exact False.elim (h ⟨[], r, rfl⟩)
termination_by l.length

private def extremal (k : ℕ) : Word (3 * k + 2) :=
  fun i => (extremalList k)[i.val]'(by rw [extremal_length]; exact i.isLt)

private theorem ofFn_extremal (k : ℕ) : List.ofFn (extremal k) = extremalList k := by
  apply List.ext_getElem
  · simp [extremal_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem extremal_mem (k : ℕ) : extremal k ∈ keys (3 * k + 2) := by
  unfold keys
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  simp only [admissible, surplus_eq_count_false, ofFn_extremal, extremal_count]
  exact ⟨extremal_admissible k, by omega⟩

private theorem extremal_surplus (k : ℕ) : surplus (extremal k) = (k : ℤ) + 2 := by
  simp only [surplus_eq_count_false, ofFn_extremal, extremal_count]
  omega

private theorem competitor_surplus (k : ℕ) (q : Word (3 * k + 2))
    (hq : q ∈ (keys (3 * k + 2)).erase (extremal k)) : surplus q ≤ (k : ℤ) := by
  have hn := (mem_erase.mp hq).1
  have hm : q ∈ keys (3 * k + 2) := (mem_erase.mp hq).2
  rw [keys, mem_filter] at hm
  have ha := hm.2.1
  have ⟨hb, he⟩ := gap_bound (List.ofFn q) ha.1
  rw [List.length_ofFn] at hb he
  have hcount : k < (List.ofFn q).count false := by
    by_contra! hc
    have eq : (List.ofFn q).count false = k := by omega
    apply hn
    apply List.ofFn_injective
    rw [ofFn_extremal, he (by omega), eq]
  rw [surplus_eq_count_false]
  omega

private noncomputable def fixedWeight (d : ℕ) : ℝ := 2 ^ (d * d)

private theorem competitor_total_lt (k : ℕ) :
    (∑ q ∈ (keys (3 * k + 2)).erase (extremal k), fixedWeight (surplus q).toNat) <
      fixedWeight (surplus (extremal k)).toNat := by
  let competitors := (keys (3 * k + 2)).erase (extremal k)
  have hall : (keys (3 * k + 2)).card ≤ 2 ^ (3 * k + 2) := by
    simpa [Fintype.card_fun] using card_le_univ (keys (3 * k + 2))
  have hcard : competitors.card < 2 ^ (3 * k + 2) :=
    (card_erase_lt_of_mem (extremal_mem k)).trans_le hall
  have hbound (q : Word (3 * k + 2)) (hq : q ∈ competitors) :
      fixedWeight (surplus q).toNat ≤ (2 : ℝ) ^ (k * k) := by
    have hd : (surplus q).toNat ≤ k := Int.toNat_le.mpr (competitor_surplus k q hq)
    unfold fixedWeight
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hd hd)
  have hcast : (competitors.card : ℝ) < (2 : ℝ) ^ (3 * k + 2) := by exact_mod_cast hcard
  have hnat : (surplus (extremal k)).toNat = k + 2 := by
    rw [extremal_surplus]
    omega
  change (∑ q ∈ competitors, fixedWeight (surplus q).toNat) < _
  calc
    _ ≤ ∑ _q ∈ competitors, (2 : ℝ) ^ (k * k) := sum_le_sum hbound
    _ = (competitors.card : ℝ) * (2 : ℝ) ^ (k * k) := by simp
    _ < (2 : ℝ) ^ (3 * k + 2) * (2 : ℝ) ^ (k * k) :=
      mul_lt_mul_of_pos_right hcast (by positivity)
    _ = (2 : ℝ) ^ (3 * k + 2 + k * k) := (pow_add _ _ _).symm
    _ < fixedWeight (surplus (extremal k)).toNat := by
      rw [fixedWeight, hnat]
      exact pow_lt_pow_right₀ (by norm_num) (by nlinarith)

private theorem sixth_false (k : ℕ) (hk : 3 ≤ k) :
    extremal k ⟨5, by omega⟩ = false := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = a + 3 := ⟨k - 3, by omega⟩
  rfl

-- Every marginal has the sign of the distinguished key, since even the
-- largest possible opposing contribution is smaller than its weight.
private theorem extremal_marginal (k : ℕ) (i : Fin (3 * k + 2)) :
    0 < sign (extremal k i) * marginal fixedWeight i := by
  let competitors := (keys (3 * k + 2)).erase (extremal k)
  have h := competitor_total_lt k
  have hr : |∑ q ∈ competitors, fixedWeight (surplus q).toNat * sign (q i)| ≤
      ∑ q ∈ competitors, fixedWeight (surplus q).toNat := by
    calc
      _ ≤ ∑ q ∈ competitors, |fixedWeight (surplus q).toNat * sign (q i)| :=
        abs_sum_le_sum_abs _ _
      _ = _ := by
        apply sum_congr rfl
        intro q _
        have hw : 0 ≤ fixedWeight (surplus q).toNat := by
          unfold fixedWeight
          positivity
        cases q i <;> simp [sign, abs_of_nonneg hw]
  have hr' := lt_of_le_of_lt hr h
  change |∑ q ∈ competitors, fixedWeight (surplus q).toNat * sign (q i)| <
    fixedWeight (surplus (extremal k)).toNat at hr'
  unfold marginal
  rw [← sum_erase_add _ _ (extremal_mem k)]
  change 0 < sign (extremal k i) *
      ((∑ q ∈ competitors, fixedWeight (surplus q).toNat * sign (q i)) +
        fixedWeight (surplus (extremal k)).toNat * sign (extremal k i))
  obtain ⟨hlower, hupper⟩ := abs_lt.mp hr'
  cases extremal k i with
  | false =>
    change 0 < (-1 : ℝ) * (_ + fixedWeight (surplus (extremal k)).toNat * -1)
    linarith
  | true =>
    change 0 < (1 : ℝ) * (_ + fixedWeight (surplus (extremal k)).toNat * 1)
    linarith

private theorem sixth_negative (k : ℕ) (hk : 3 ≤ k) :
    marginal fixedWeight (⟨5, by omega⟩ : Fin (3 * k + 2)) < 0 := by
  have h := extremal_marginal k ⟨5, by omega⟩
  rw [sixth_false k hk, show sign false = -1 from rfl, neg_mul, one_mul] at h
  exact neg_pos.mp h

private theorem score_flip {n : ℕ} (w : ℕ → ℝ) (g : Word n) (i : Fin n)
    (hg : g i = true) :
    weightedScore w g - weightedScore w (Function.update g i false) = marginal w i := by
  simp only [weightedScore, mul_sum]
  rw [sum_comm (s := keys n), sum_comm (s := keys n), ← sum_sub_distrib]
  calc
    _ = ∑ j : Fin n, if j = i then marginal w i else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp only [ite_true, hg, Function.update_self]
        unfold marginal
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro q _
        cases q i <;> simp [sign]
      · simp [hj]
    _ = _ := by simp [marginal]

private theorem totalWeight_pos {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ d, 0 < d → 0 ≤ w d) {i : Fin n} (hi : marginal w i ≠ 0) :
    0 < totalWeight w n := by
  have hnonneg (q : Word n) (hq : q ∈ keys n) : 0 ≤ w (surplus q).toNat := by
    have hpos := ((mem_filter.mp hq).2).2
    exact hw _ (by omega)
  refine lt_of_le_of_ne (sum_nonneg hnonneg) (Ne.symm ?_)
  intro hzero
  have hz := (sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
  apply hi
  exact sum_eq_zero fun q hq => by rw [hz q hq, zero_mul]

private theorem counterexample (k : ℕ) (hk : 3 ≤ k) :
    let i : Fin (3 * k + 2) := ⟨5, by omega⟩
    marginal fixedWeight i < 0 ∧
      expectedScore fixedWeight (pattern (3 * k + 2)) <
        expectedScore fixedWeight (Function.update (pattern (3 * k + 2)) i false) := by
  let i : Fin (3 * k + 2) := ⟨5, by omega⟩
  have hm : marginal fixedWeight i < 0 := sixth_negative k hk
  have hp : pattern (3 * k + 2) i = true := by
    simp [pattern, i]
    omega
  have hZ := totalWeight_pos (fun d _ => by unfold fixedWeight; positivity) (ne_of_lt hm)
  refine ⟨hm, ?_⟩
  unfold expectedScore
  apply (div_lt_div_iff_of_pos_right hZ).mpr
  exact sub_lt_zero.mp ((score_flip fixedWeight (pattern (3 * k + 2)) i hp).trans_lt hm)

/-- The single weight 2^(d²) defeats every threshold along lengths 3k+2. -/
theorem result : ¬ claim := by
  intro hc
  have hw (d : ℕ) (_ : 0 < d) : 0 ≤ fixedWeight d := by
    unfold fixedWeight
    positivity
  obtain ⟨N, hN⟩ := hc fixedWeight hw ⟨1, by norm_num, by norm_num [fixedWeight]⟩
  let k := max N 3
  have hk : 3 ≤ k := le_max_right _ _
  have hn : N ≤ 3 * k + 2 := by
    have hNk : N ≤ k := le_max_left _ _
    omega
  obtain ⟨hm, hbetter⟩ := counterexample k hk
  exact (not_lt_of_ge (hN (3 * k + 2) hn (by omega) ⟨_, ne_of_lt hm⟩ _)) hbetter

end MiyaderaWeightedTeacher
