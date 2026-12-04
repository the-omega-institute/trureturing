/- GID: D5/S3/Combinatorics/CyclicDifferenceSets/UnitArithmetic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/CyclicDifferenceSets/UnitArithmetic
   mirror-E: none(waiver:symbolic-cyclic-difference-proof)
   anchors: []
   utility: none
   digest: Prime-divisor bounds for the cyclic perfect difference set modulus. -/

import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.CyclicDifferenceSets

private def EligiblePrime (p : ℕ) : Prop := p.Prime ∧ (p = 3 ∨ p % 3 = 1)
private instance (p : ℕ) : Decidable (EligiblePrime p) :=
  inferInstanceAs (Decidable (p.Prime ∧ (p = 3 ∨ p % 3 = 1)))

private theorem eligible_of_dvd {p q : ℕ} (hp : p.Prime) (hd : p ∣ q * q + q + 1) :
    EligiblePrime p := by
  refine ⟨hp, ?_⟩
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  apply Or.inr
  let : Fact p.Prime := ⟨hp⟩
  have he : (q : ZMod p) * q + q + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hone : (q : ZMod p) ≠ 1 := by
    intro h
    rw [h] at he
    have hpdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      convert he using 1
      ring)
    exact hp3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hpdiv).symm
  have hzero : (q : ZMod p) ≠ 0 := by
    intro h
    simp [h] at he
  have hcubed : (q : ZMod p) ^ 3 = 1 := by
    linear_combination ((q : ZMod p) - 1) * he
  have hord : orderOf (q : ZMod p) = 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime hcubed hone
  have hdvd := ZMod.orderOf_dvd_card_sub_one hzero
  rw [hord] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have := hp.two_le
  omega

private def primeCap (i : ℕ) : ℕ := [3, 7, 13, 19, 31, 37, 43, 61, 67, 73].getD i 73

private theorem primeCap_tail {i : ℕ} (hi : 10 ≤ i) : primeCap i = 73 := by
  unfold primeCap List.getD
  rw [List.getElem?_eq_none_iff.mpr (by simpa using hi)]
  rfl

private theorem primeCap_positive (i : ℕ) : 0 < primeCap i := by
  by_cases hi : i < 10
  · interval_cases i <;> decide
  · rw [primeCap_tail (by omega)]
    decide

private theorem card_eligible_below_cap (i : Fin 10) :
    ((range (primeCap i.val)).filter EligiblePrime).card = i.val := by
  fin_cases i <;> decide

/-- The indexed prime cap is a lower bound on the corresponding eligible prime
in any increasing enumeration of a finite prime support. -/
private theorem primeCap_le {P : Finset ℕ} (hP : ∀ p ∈ P, EligiblePrime p)
    {r : ℕ} (hr : P.card = r) (i : Fin r) :
    primeCap i.val ≤ P.orderEmbOfFin hr i := by
  let e := P.orderEmbOfFin hr
  have hsmall (j : Fin r) (hj : j.val < 10) : primeCap j.val ≤ e j := by
    by_contra! hlt
    have hsub : (Iic j).map e.toEmbedding ⊆ (range (primeCap j.val)).filter EligiblePrime := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hp
      obtain hi : i ≤ j := mem_Iic.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr ((e.monotone hi).trans_lt hlt),
        hP _ (P.orderEmbOfFin_mem hr _)⟩
    have h := card_le_card hsub
    have hcount : ((range (primeCap j.val)).filter EligiblePrime).card = j.val :=
      card_eligible_below_cap ⟨j.val, hj⟩
    rw [card_map, Fin.card_Iic, hcount] at h
    omega
  by_cases hi : i.val < 10
  · exact hsmall _ hi
  · have h9 : 9 < r := by omega
    rw [primeCap_tail (by omega)]
    have h9i : (⟨9, h9⟩ : Fin r) ≤ i := by change 9 ≤ i.val; omega
    exact (hsmall ⟨9, h9⟩ (by change 9 < 10; decide)).trans (e.monotone h9i)

private theorem prod_primeCap_le_modulus {q r : ℕ}
    (hr : (q * q + q + 1).primeFactors.card = r) :
    (∏ i : Fin r, primeCap i.val) ≤ q * q + q + 1 := by
  let v := q * q + q + 1
  let P := v.primeFactors
  let e := P.orderEmbOfFin hr
  have hP : ∀ p ∈ P, EligiblePrime p := fun p hp =>
    eligible_of_dvd (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
  calc
    _ ≤ ∏ i : Fin r, e i := Finset.prod_le_prod fun i _ => primeCap_le hP hr i
    _ = ∏ p ∈ P, p := by
      have h := Finset.prod_map univ e.toEmbedding (fun p => p)
      rw [show univ.map e.toEmbedding = P from Finset.map_orderEmbOfFin_univ P hr] at h
      exact h.symm
    _ ≤ v := Nat.le_of_dvd (by dsimp [v]; omega) (Nat.prod_primeFactors_dvd v)

private theorem prime_sum_le_cap_sum {q r : ℕ}
    (hr : (q * q + q + 1).primeFactors.card = r) :
    (∑ p ∈ (q * q + q + 1).primeFactors, 1 / (p : ℝ)) ≤
      ∑ i : Fin r, 1 / (primeCap i.val : ℝ) := by
  let P := (q * q + q + 1).primeFactors
  let e := P.orderEmbOfFin hr
  have hP : ∀ p ∈ P, EligiblePrime p := fun p hp =>
    eligible_of_dvd (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
  calc
    _ = ∑ i : Fin r, 1 / (e i : ℝ) := by
      have h := Finset.sum_map univ e.toEmbedding (fun p => 1 / (p : ℝ))
      rw [show univ.map e.toEmbedding = P from Finset.map_orderEmbOfFin_univ P hr] at h
      exact h
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply one_div_le_one_div_of_le
      · exact_mod_cast primeCap_positive i.val
      · exact_mod_cast primeCap_le hP hr i


private def orderFloor (r : ℕ) : ℕ :=
  [10, 30, 92, 400, 2400, 15000, 1297, 1297].getD (r - 2) 0

private noncomputable def primeSumCap (r : ℕ) : ℝ :=
  if 8 ≤ r then 3/4 else ∑ i : Fin r, 1 / (primeCap i.val : ℝ)

private theorem reciprocal_sum_lt_three_quarters {r : ℕ} (hr₈ : 8 ≤ r) (hr₉ : r ≤ 9) :
    (∑ i : Fin r, 1 / (primeCap i.val : ℝ)) < 3 / 4 := by
  interval_cases r <;> norm_num [primeCap, Fin.sum_univ_succ, Fin.val_succ]

private theorem prime_sum_caps {r : ℕ} (hr₂ : 2 ≤ r) (hr₉ : r ≤ 9) :
    (∑ i : Fin r, 1 / (primeCap i.val : ℝ)) ≤ primeSumCap r ∧
      primeSumCap r < 1 ∧
      ((r : ℝ) - primeSumCap r) ^ 2 < (orderFloor r : ℝ) * (1 - primeSumCap r) ^ 2 := by
  constructor
  · by_cases hr₈ : 8 ≤ r
    · rw [primeSumCap, ite_eq_left hr₈]
      exact (reciprocal_sum_lt_three_quarters hr₈ hr₉).le
    · rw [primeSumCap, ite_eq_right hr₈]
  · interval_cases r <;>
      norm_num [primeSumCap, orderFloor, primeCap, Fin.sum_univ_succ, Fin.val_succ]

private theorem modulus_mono : Monotone (fun q : ℕ => q * q + q + 1) := by
  intro a b hab
  change a * a + a + 1 ≤ b * b + b + 1
  gcongr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem check_small_orders :
    ∀ q : Fin 92, 8 ≤ q.val → q.val % 2 = 0 →
      let r := (q.val * q.val + q.val + 1).primeFactors.card
      (r = 2 → 10 ≤ q.val) ∧ (r = 3 → 30 ≤ q.val ∨ q.val = 16) ∧ r ≠ 4 := by
  decide +kernel

private theorem orderFloor_of_middle_support {q r : ℕ}
    (hq : 8 ≤ q) (he : Even q)
    (hr : (q * q + q + 1).primeFactors.card = r) (hr₂ : 2 ≤ r) (hr₉ : r ≤ 9) :
    q = 16 ∨ orderFloor r ≤ q := by
  by_cases hex : q = 16
  · exact Or.inl hex
  refine Or.inr ?_
  by_contra! hlt
  by_cases hr₄ : r ≤ 4
  · have hlt₉₂ : q < 92 := by
      interval_cases r <;> norm_num [orderFloor] at hlt ⊢ <;> omega
    have hEven : q % 2 = 0 := by
      obtain ⟨k, hk⟩ := he
      omega
    have h := check_small_orders ⟨q, hlt₉₂⟩ hq hEven
    dsimp only at h
    rw [hr] at h
    interval_cases r <;> norm_num [orderFloor] at hlt h <;> omega
  · have hcomparison :
        (orderFloor r - 1) * (orderFloor r - 1) + (orderFloor r - 1) + 1 <
          ∏ i : Fin r, primeCap i.val := by
      interval_cases r <;> norm_num [orderFloor, primeCap, Fin.prod_univ_succ, Fin.val_succ]
    have h := (modulus_mono (show q ≤ orderFloor r - 1 by omega)).trans_lt hcomparison
    exact (not_lt_of_ge (prod_primeCap_le_modulus hr)) h

/-- Supports of size two through nine satisfy the strict union estimate except
possibly at order sixteen. -/
theorem prime_sum_bound_of_middle_support {q : ℕ} (hq : 8 ≤ q) (he : Even q)
    (hr₂ : 2 ≤ (q * q + q + 1).primeFactors.card)
    (hr₉ : (q * q + q + 1).primeFactors.card ≤ 9) :
    q = 16 ∨
      let P := (q * q + q + 1).primeFactors
      let s := ∑ p ∈ P, (1 / (p : ℝ))
      (q + 1 : ℝ) * s + (P.card - s) * Real.sqrt q < q + 1 := by
  let P := (q * q + q + 1).primeFactors
  let r := P.card
  let s : ℝ := ∑ p ∈ P, (1 / (p : ℝ))
  let cap := primeSumCap r
  let t := Real.sqrt q
  obtain hex | hqfloor := orderFloor_of_middle_support hq he (rfl : P.card = r) hr₂ hr₉
  · exact Or.inl hex
  refine Or.inr ?_
  change (q + 1 : ℝ) * s + ((r : ℝ) - s) * t < q + 1
  obtain ⟨hcap, hcap_lt, hcomparison⟩ := prime_sum_caps hr₂ hr₉
  have hs : s ≤ cap := (prime_sum_le_cap_sum (rfl : P.card = r)).trans hcap
  have hqfloor' : (orderFloor r : ℝ) ≤ q := by exact_mod_cast hqfloor
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have ht_lt : t < (q + 1 : ℝ) := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hcap_lt : cap < 1 := hcap_lt
  have hr₂' : (2 : ℝ) ≤ r := by exact_mod_cast hr₂
  have hrt : (r : ℝ) - cap < t * (1 - cap) := by
    apply (sq_lt_sq₀ (by linarith) (mul_nonneg ht₀ (by linarith))).mp
    rw [mul_pow, ht₂]
    exact hcomparison.trans_le (mul_le_mul_of_nonneg_right hqfloor' (sq_nonneg _))
  have hcap_bound : ((r : ℝ) - cap) * t < (q + 1 : ℝ) * (1 - cap) := by
    calc
      _ ≤ (t * (1 - cap)) * t := mul_le_mul_of_nonneg_right hrt.le ht₀
      _ = q * (1 - cap) := by rw [mul_comm, ← mul_assoc, ← pow_two, ht₂]
      _ < _ := mul_lt_mul_of_pos_right (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht_lt.le)]


private noncomputable def primeScore (p : ℕ) : ℝ :=
  p * (1 - 1 / (p : ℝ)) ^ 4

private theorem primeScore_nonneg (p : ℕ) : 0 ≤ primeScore p := by
  unfold primeScore
  exact mul_nonneg (Nat.cast_nonneg _) (by positivity)

private theorem primeScore_le {p t : ℕ} (hp : 0 < p) (hpt : p ≤ t) :
    primeScore p ≤ primeScore t := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpt' : (p : ℝ) ≤ t := by exact_mod_cast hpt
  have hs : 1 - 1 / (p : ℝ) ≤ 1 - 1 / (t : ℝ) :=
    sub_le_sub_left (one_div_le_one_div_of_le hp' hpt') 1
  have hs₀ : 0 ≤ 1 - 1 / (p : ℝ) := by
    have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hp').mpr (by simpa using h)
  unfold primeScore
  gcongr

/-- Normalizing the rational product proves the exact integer comparison
`∏ (p - 1)^4 > 16^10 * ∏ p^3` after clearing the positive denominators. -/
private theorem first_ten_score : (16 : ℝ) ^ 10 <
    ∏ i : Fin 10, primeScore (primeCap i.val) := by
  norm_num [primeScore, primeCap, Fin.prod_univ_succ, Fin.val_succ]

private theorem primeScore_tail : (16 : ℝ) ≤ primeScore 73 := by
  norm_num [primeScore]

/-- Multiplying the first ten eligible prime comparisons and then extending
the product gives the strict positivity needed by inclusion–exclusion. -/
theorem prime_product_bound_of_large_support {q : ℕ}
    (hr : 10 ≤ (q * q + q + 1).primeFactors.card) :
    ((2 : ℝ) ^ (q * q + q + 1).primeFactors.card - 1) * Real.sqrt q <
      (q + 1 : ℝ) * ∏ p ∈ (q * q + q + 1).primeFactors, (1 - 1 / (p : ℝ)) := by
  let v := q * q + q + 1
  let P := v.primeFactors
  let F : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hr
  have hn : P.card = 10 + n := hn
  let e := P.orderEmbOfFin hn
  have hP : ∀ p ∈ P, EligiblePrime p := fun p hp =>
    eligible_of_dvd (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
  have hp (i : Fin (10 + n)) : primeScore (primeCap i.val) ≤ primeScore (e i) :=
    primeScore_le (primeCap_positive _) (primeCap_le hP hn i)
  have hfirst : (16 : ℝ)^10 <
      ∏ i : Fin 10, primeScore (e (i.castAdd n)) := by
    refine first_ten_score.trans_le ?_
    exact Finset.prod_le_prod₀ (fun _ _ => primeScore_nonneg _) (fun i _ => hp (i.castAdd n))
  have htail : (16 : ℝ)^n ≤ ∏ i : Fin n, primeScore (e (Fin.natAdd 10 i)) := by
    rw [← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => ?_)
    have hi : 10 ≤ (Fin.natAdd 10 i).val := by simp
    have h := hp (Fin.natAdd 10 i)
    rw [primeCap_tail hi] at h
    exact primeScore_tail.trans h
  have hscore : (16 : ℝ)^P.card < ∏ p ∈ P, primeScore p := by
    have hmap := Finset.prod_map univ e.toEmbedding primeScore
    rw [show univ.map e.toEmbedding = P from Finset.map_orderEmbOfFin_univ P hn] at hmap
    rw [hmap, hn, pow_add, Fin.prod_univ_add]
    calc
      _ < (∏ i : Fin 10, primeScore (e (i.castAdd n))) * (16 : ℝ)^n :=
        mul_lt_mul_of_pos_right hfirst (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun _ _ => primeScore_nonneg _)
  have hradv : (∏ p ∈ P, (p : ℝ)) ≤ v := by
    have h := Nat.le_of_dvd (show 0 < v by dsimp [v]; omega) (Nat.prod_primeFactors_dvd v)
    rw [← Nat.cast_prod]
    exact_mod_cast h
  have hFpos : 0 < F := by
    refine Finset.prod_pos fun p hp => ?_
    have hp' : (1 : ℝ) < p := by exact_mod_cast (hP p hp).1.one_lt
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by simpa only [one_mul] using hp'))
  have hlarge : (16 : ℝ)^P.card < (v : ℝ) * F ^ 4 := by
    refine hscore.trans_le ?_
    simp only [primeScore, prod_mul_distrib, prod_pow]
    exact mul_le_mul_of_nonneg_right hradv (by positivity)
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hq' : (v : ℝ) * (q : ℝ) ^ 2 ≤ (q + 1 : ℝ) ^ 4 := by
    dsimp [v]
    push_cast
    nlinarith [pow_nonneg hq₀ 3, pow_nonneg hq₀ 2]
  have hqpos : 0 < q := by
    by_contra! h
    have h' : q = 0 := by omega
    subst q
    norm_num at hr
  have hqpos' : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hfour : ((2 : ℝ)^P.card * Real.sqrt q) ^ 4 < ((q + 1 : ℝ) * F) ^ 4 := by
    calc
      _ = (16 : ℝ)^P.card * (q : ℝ)^2 := by
        have h16 : ((2 : ℝ)^P.card)^4 = (16 : ℝ)^P.card := by
          rw [← pow_mul, mul_comm P.card 4, pow_mul]
          norm_num
        have hsqrt₄ : (Real.sqrt q)^4 = (q : ℝ)^2 := by
          rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hq₀]
        rw [mul_pow, h16, hsqrt₄]
      _ < ((v : ℝ) * F^4) * (q : ℝ)^2 := mul_lt_mul_of_pos_right hlarge (by positivity)
      _ = ((v : ℝ) * (q : ℝ)^2) * F^4 := by ring
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hq' (by positivity)
  have hstrong := lt_of_pow_lt_pow_left₀ 4 (by positivity : 0 ≤ (q + 1 : ℝ) * F) hfour
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) (Real.sqrt_nonneg _)).trans_lt hstrong

end D5.S3.Combinatorics.CyclicDifferenceSets
