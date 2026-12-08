/- GID: D5/S3/Analytic/Convexity/FiniteBoxFeasibility
   generality: G
   mirror-B: D5/B/S3/Analytic/Convexity/FiniteBoxFeasibility
   mirror-E: none(waiver:kernel-checked-finite-box-duality)
   anchors: []
   utility: none
   digest: Finite affine feasibility in a box is equivalent to nonnegative row-stochastic support. -/

import D5.S3.Analytic.Convexity.FarkasAlternative
import Mathlib.Tactic

/-! Omega original. -/

open Finset
open scoped BigOperators Matrix

set_option autoImplicit false

namespace D5.S3.Analytic.Convexity.FiniteBoxFeasibility

/-! ### Finite box feasibility -/

/-- Feasibility in a coordinate box is equivalent to nonnegative support in every
nonnegative combination of the affine constraints. -/
private theorem finite_box_iff {I K : Type*} [Fintype I] [Fintype K]
    (c : I → ℝ) (signs : I → K → ℝ) (e : ℝ) (he : 0 ≤ e) :
    (∃ δ : K → ℝ, (∀ k, |δ k| ≤ e) ∧ (∀ i, 0 ≤ c i + ∑ k, signs i k * δ k)) ↔
      ∀ y : I → ℝ, (∀ i, 0 ≤ y i) →
        0 ≤ (∑ i, y i * c i) + e * ∑ k, |∑ i, y i * signs i k| := by
  classical
  constructor
  · rintro ⟨δ, hbox, hrows⟩ y hy
    have hn := Finset.sum_nonneg (fun i (_ : i ∈ univ) => mul_nonneg (hy i) (hrows i))
    simp_rw [mul_add, mul_sum, ← mul_assoc] at hn
    rw [sum_add_distrib] at hn
    have hswap : (∑ i, ∑ k, y i * signs i k * δ k) =
        ∑ k, (∑ i, y i * signs i k) * δ k := by
      rw [sum_comm]
      simp only [sum_mul]
    rw [hswap] at hn
    have hm (k : K) : (∑ i, y i * signs i k) * δ k ≤ e * |∑ i, y i * signs i k| := by
      calc
        _ ≤ |(∑ i, y i * signs i k) * δ k| := le_abs_self _
        _ = |∑ i, y i * signs i k| * |δ k| := abs_mul _ _
        _ ≤ |∑ i, y i * signs i k| * e := mul_le_mul_of_nonneg_left (hbox k) (abs_nonneg _)
        _ = _ := mul_comm _ _
    rw [mul_sum]
    exact hn.trans (add_le_add_right (sum_le_sum fun k _ => hm k) _)
  · intro dual
    let A : Matrix (I ⊕ K) K ℝ := fun row k => match row with
      | .inl i => -signs i k
      | .inr l => if l = k then 1 else 0
    let b : I ⊕ K → ℝ := Sum.elim (fun i => c i - e * ∑ k, signs i k) (fun _ => 2 * e)
    have alt := D5.S3.Analytic.Convexity.FarkasAlternative.inequality_farkas A b
    by_cases hprimal : ∃ x : K → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b
    · obtain ⟨x, hx, hxA⟩ := hprimal
      refine ⟨fun k => x k - e, ?_, ?_⟩
      · intro k
        have h := hxA (Sum.inr k)
        have hu : x k ≤ 2 * e := by
          simpa [Matrix.mulVec, dotProduct, A, b, ite_mul] using h
        change |x k - e| ≤ e
        have hn : 0 ≤ x k := hx k
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro i
        have h := hxA (Sum.inl i)
        change (∑ k, -signs i k * x k) ≤ c i - e * ∑ k, signs i k at h
        simp only [neg_mul, sum_neg_distrib] at h
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_comm (∑ k, signs i k) e]
        linarith
    · have hcert : ∃ v : I ⊕ K → ℝ, 0 ≤ v ∧ 0 ≤ Aᵀ *ᵥ v ∧ b ⬝ᵥ v < 0 := by
        by_contra hn
        exact alt (propext ⟨fun h => (hprimal h).elim, fun h => (hn h).elim⟩)
      obtain ⟨v, hv, hA, hb⟩ := hcert
      let y : I → ℝ := fun i => v (Sum.inl i)
      let z : K → ℝ := fun k => v (Sum.inr k)
      let a : K → ℝ := fun k => ∑ i, y i * signs i k
      have hz (k : K) : a k ≤ z k := by
        have h := hA k
        change 0 ≤ ∑ r, A r k * v r at h
        simp only [Fintype.sum_sum_type, A, neg_mul, sum_neg_distrib, ite_mul, one_mul,
          zero_mul, sum_ite_eq', mem_univ, ite_true] at h
        change 0 ≤ -(∑ i, signs i k * y i) + z k at h
        rw [show (∑ i, signs i k * y i) = a k from
          sum_congr rfl fun i _ => mul_comm _ _] at h
        linarith only [h]
      have habs (k : K) : |a k| ≤ 2 * z k - a k := by
        have hnon : 0 ≤ z k := hv (Sum.inr k)
        exact abs_le.mpr ⟨by linarith only [hnon], by linarith only [hz k]⟩
      have hrearrange : b ⬝ᵥ v = (∑ i, y i * c i) + e * ∑ k, (2 * z k - a k) := by
        unfold dotProduct
        rw [Fintype.sum_sum_type]
        change (∑ i, (c i - e * ∑ k, signs i k) * y i) +
          (∑ k, (2 * e) * z k) = _
        have hswitch : (∑ i, (∑ k, signs i k) * y i) = ∑ k, a k := by
          simp only [sum_mul, a]
          rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => mul_comm _ _
        have hweighted : (∑ i, (c i - e * ∑ k, signs i k) * y i) =
            (∑ i, y i * c i) - e * (∑ k, a k) := by
          simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hswitch]
          rw [show (∑ i, c i * y i) = ∑ i, y i * c i from
            sum_congr rfl fun i _ => mul_comm _ _]
        rw [hweighted, sum_sub_distrib]
        simp only [← mul_sum]
        ring
      have hdual := dual y (fun i => hv (Sum.inl i))
      change 0 ≤ (∑ i, y i * c i) + e * ∑ k, |a k| at hdual
      have hsum : e * (∑ k, |a k|) ≤ e * ∑ k, (2 * z k - a k) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => habs k) he
      rw [hrearrange] at hb
      linarith

private theorem row_marginal_sum {R J : Type*} [Fintype R] [Fintype J] [DecidableEq R] [DecidableEq J]
    (q : (R → J) → ℝ) (r : R) (v : J → ℝ) :
    (∑ j, (∑ f : R → J, if f r = j then q f else 0) * v j) =
      ∑ f : R → J, q f * v (f r) := by
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

/-- A box contains a correction for all deterministic row selections exactly when
every row-stochastic weighting has a nonnegative box support bound. -/
theorem box_row_choice_iff {R J K : Type*} [Fintype R] [Fintype J] [Nonempty J] [Fintype K]
    (c : R → J → ℝ) (signs : J → K → ℝ) (e : ℝ) (he : 0 ≤ e) :
    (∃ δ : K → ℝ, (∀ k, |δ k| ≤ e) ∧
      (∀ f : R → J, 0 ≤ ∑ r, (c r (f r) + ∑ k, signs (f r) k * δ k))) ↔
    ∀ W : R → J → ℝ, (∀ r j, 0 ≤ W r j) → (∀ r, ∑ j, W r j = 1) →
      0 ≤ (∑ r, ∑ j, W r j * c r j) +
        e * ∑ k, |∑ r, ∑ j, W r j * signs j k| := by
  classical
  constructor
  · rintro ⟨δ, hbox, hδ⟩ W hW hsum
    let payoff (r : R) (j : J) : ℝ := c r j + ∑ k, signs j k * δ k
    have minimum (r : R) : ∃ j : J, ∀ k : J, payoff r j ≤ payoff r k := by
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image (univ : Finset J) (payoff r) univ_nonempty
      exact ⟨j, fun k => hj k (mem_univ k)⟩
    choose f hf using minimum
    have hrow (r : R) : payoff r (f r) ≤ ∑ j, W r j * payoff r j := by
      calc
        _ = ∑ j, W r j * payoff r (f r) := by rw [← sum_mul, hsum, one_mul]
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf r j) (hW r j)
    have htotal := (hδ f).trans (sum_le_sum fun r _ => hrow r)
    have heval : (∑ r, ∑ j, W r j * payoff r j) =
        (∑ r, ∑ j, W r j * c r j) + ∑ k, (∑ r, ∑ j, W r j * signs j k) * δ k := by
      simp_rw [payoff, mul_add, mul_sum, ← mul_assoc, sum_add_distrib]
      congr 1
      calc
        (∑ r, ∑ j, ∑ k, W r j * signs j k * δ k) =
            ∑ r, ∑ k, ∑ j, W r j * signs j k * δ k :=
          sum_congr rfl fun r _ => sum_comm
        _ = _ := by
          rw [sum_comm]
          simp only [sum_mul]
    rw [heval] at htotal
    rw [mul_sum]
    refine htotal.trans (add_le_add_right (sum_le_sum fun k _ => ?_) _)
    calc
      _ ≤ |(∑ r, ∑ j, W r j * signs j k) * δ k| := le_abs_self _
      _ = |∑ r, ∑ j, W r j * signs j k| * |δ k| := abs_mul _ _
      _ ≤ |∑ r, ∑ j, W r j * signs j k| * e :=
        mul_le_mul_of_nonneg_left (hbox k) (abs_nonneg _)
      _ = _ := mul_comm _ _
  · intro dual
    let C (f : R → J) := ∑ r, c r (f r)
    let S (f : R → J) (k : K) := ∑ r, signs (f r) k
    have hsupport : ∀ y : (R → J) → ℝ, (∀ f, 0 ≤ y f) →
        0 ≤ (∑ f, y f * C f) + e * ∑ k, |∑ f, y f * S f k| := by
      intro y hy
      let T := ∑ f, y f
      have hT : 0 ≤ T := sum_nonneg fun f _ => hy f
      rcases hT.eq_or_lt with hzero | hpos
      · have zy (f : R → J) : y f = 0 :=
          (sum_eq_zero_iff_of_nonneg (fun f _ => hy f)).mp hzero.symm f (mem_univ f)
        simp [zy]
      · let q (f : R → J) := y f / T
        let W (r : R) (j : J) := ∑ f : R → J, if f r = j then q f else 0
        have hn (r : R) (j : J) : 0 ≤ W r j := by
          exact sum_nonneg fun f _ => by
            split
            · exact div_nonneg (hy f) hpos.le
            · exact le_rfl
        have hsum (r : R) : (∑ j, W r j) = 1 := by
          calc
            _ = ∑ f, q f := by
              simpa only [W, mul_one] using row_marginal_sum q r (fun _ => (1 : ℝ))
            _ = 1 := by
              change (∑ f : R → J, y f / T) = 1
              rw [← sum_div]
              change T / T = 1
              exact div_self hpos.ne'
        have extract (v : R → J → ℝ) :
            (∑ r, ∑ j, W r j * v r j) = (∑ f : R → J, y f * ∑ r, v r (f r)) / T := by
          calc
            _ = ∑ r, ∑ f : R → J, q f * v r (f r) :=
              sum_congr rfl fun r _ => row_marginal_sum q r (v r)
            _ = _ := by
              rw [sum_comm, Finset.sum_div]
              exact sum_congr rfl fun f _ => by
                rw [← mul_sum]
                simp only [q]
                ring
        have hid (k : K) : (∑ r, ∑ j, W r j * signs j k) = (∑ f, y f * S f k) / T :=
          extract (fun _ j => signs j k)
        have hw := dual W hn hsum
        rw [extract c] at hw
        have hnorm : (∑ k, |∑ r, ∑ j, W r j * signs j k|) =
            (∑ k, |∑ f, y f * S f k|) / T := by
          rw [sum_div]
          exact sum_congr rfl fun k _ => by rw [hid, abs_div, abs_of_pos hpos]
        rw [hnorm, ← mul_div_assoc, ← add_div] at hw
        have hfinal := (le_div_iff₀ hpos).mp hw
        simpa only [zero_mul] using hfinal
    obtain ⟨δ, hδ, hr⟩ := (finite_box_iff C S e he).2 hsupport
    refine ⟨δ, hδ, fun f => ?_⟩
    have hf := hr f
    dsimp only [C, S] at hf
    rw [sum_add_distrib]
    have hswap : (∑ r, ∑ k, signs (f r) k * δ k) =
        ∑ k, (∑ r, signs (f r) k) * δ k := by rw [sum_comm]; simp only [sum_mul]
    rwa [hswap]

end D5.S3.Analytic.Convexity.FiniteBoxFeasibility
