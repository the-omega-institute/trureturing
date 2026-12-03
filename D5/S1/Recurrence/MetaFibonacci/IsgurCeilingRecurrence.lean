/- GID: D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence
   generality: G
   mirror-B: D5/B/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count lag residues and recover the shift balance in a nested ceiling recurrence. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isgur–Kuznetsov–Tanny, Conjecture 3.2

Isgur, Kuznetsov, and Tanny's equation (1.1) with `k = q`, `pᵢ = q - 1`, and
`ν = 0` forces uniform global counts for the nonzero lag residues. The proof
sums the identity over a complete period at each input residue.

Source: *Nested Recursions with Ceiling Function Solutions*, arXiv:1204.6714v1,
Conjecture 3.2.
-/

set_option autoImplicit false

namespace D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrence

open scoped BigOperators

/-- Integer ceiling division for a positive natural denominator. -/
def ceilDiv (q : ℕ) (x : ℤ) : ℤ :=
  (x + (q : ℤ) - 1) / (q : ℤ)

private theorem ceilDiv_translate {q : ℕ} (hq : 0 < (q : ℤ)) (m x : ℤ) :
    ceilDiv q ((q : ℤ) * m + x) = m + ceilDiv q x := by
  unfold ceilDiv
  rw [show (q : ℤ) * m + x + q - 1 = (x + q - 1) + q * m by ring,
    Int.add_mul_ediv_left _ _ (ne_of_gt hq), add_comm]

private theorem ceilDiv_small {q : ℕ} {x : ℤ} (hx : -(q : ℤ) < x)
    (hx' : x ≤ q) : ceilDiv q x = if 0 < x then 1 else 0 := by
  unfold ceilDiv
  split_ifs with hxpos
  · rw [show x + (q : ℤ) - 1 = (x - 1) + q * 1 by ring,
      Int.add_mul_ediv_left _ _ (by omega : (q : ℤ) ≠ 0),
      Int.ediv_eq_zero_of_lt (by omega : 0 ≤ x - 1) (by omega)]
    simp
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private theorem sum_ceilDiv_period {q : ℕ} (hq : 0 < q) (x : ℤ) :
    (∑ h : Fin q, ceilDiv q ((h : ℤ) + x)) = x + q - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun h => ceilDiv q ((h : ℤ) + x))]
  calc
    _ = ∑ h ∈ Finset.range q, (x + q - 1 + (h : ℤ)) / q := by
      apply Finset.sum_congr rfl
      intro h _
      unfold ceilDiv
      congr 1
      ring
    _ = _ := Int.sum_range_add_ediv _ hq

private theorem twice_sum_fin (q : ℕ) (hq : 0 < q) :
    2 * (∑ h : Fin q, (h : ℤ)) = (q : ℤ) * (q - 1) := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := congrArg (fun n : ℕ => (n : ℤ)) (Finset.sum_range_id_mul_two q)
  push_cast at h
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h
  simpa [mul_comm] using h

private theorem sum_threshold {q : ℕ} {t : ℤ} (ht : 0 ≤ t) (htq : t ≤ q) :
    (∑ h : Fin q, if t ≤ (h : ℤ) then (1 : ℤ) else 0) = (q : ℤ) - t := by
  lift t to ℕ using ht
  rw [Fin.sum_univ_eq_sum_range (fun h => if (t : ℤ) ≤ (h : ℤ) then (1 : ℤ) else 0)]
  simp only [Int.ofNat_le]
  rw [← Finset.sum_filter]
  have hf : (Finset.range q).filter (fun h => t ≤ h) = Finset.Ico t q := by
    ext h
    simp [and_comm]
  rw [hf]
  have hle : t ≤ q := by exact_mod_cast htq
  simp [Nat.cast_sub hle]

/-- A tail solution of the homogeneous nested recurrence has no lag divisible by
`q`, has exactly `q` occurrences of every nonzero residue across the lag array,
and obeys the shift balance from Conjecture 3.2. The paper assumes positive
lags. The same conclusions hold for arbitrary integer lags under the stated
tail substitution identity. -/
theorem conjecture_3_2 {q : ℕ} (hq : 2 ≤ q) (s : Fin q → ℤ)
    (a : Fin q → Fin (q - 1) → ℤ)
    (hrec : ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ceilDiv q n = ∑ i : Fin q, ceilDiv q
        (n - s i - ∑ j : Fin (q - 1), ceilDiv q (n - a i j))) :
    (∀ r : ℤ, 0 ≤ r → r < q →
      (Finset.univ.filter (fun p : Fin q × Fin (q - 1) =>
        a p.1 p.2 % (q : ℤ) = r)).card = if r = 0 then 0 else q) ∧
    (∀ i j, ¬ (q : ℤ) ∣ a i j) ∧
    (q : ℤ) * (∑ i : Fin q, s i) = ∑ i : Fin q, ∑ j : Fin (q - 1), a i j := by
  obtain ⟨N, hrec⟩ := hrec
  let Q : ℤ := q
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hQpred : ((q - 1 : ℕ) : ℤ) = Q - 1 := by dsimp [Q]; omega
  let b (i : Fin q) (j : Fin (q - 1)) : ℤ := a i j / Q
  let t (i : Fin q) (j : Fin (q - 1)) : ℤ := a i j % Q
  have ht0 (i) (j) : 0 ≤ t i j := Int.emod_nonneg _ (ne_of_gt hQ)
  have htQ (i) (j) : t i j < Q := Int.emod_lt_of_pos _ hQ
  have hlag (i) (j) : a i j = Q * b i j + t i j := (Int.mul_ediv_add_emod ..).symm
  let c (i : Fin q) : ℤ := s i - ∑ j : Fin (q - 1), b i j
  let u (i : Fin q) (r : ℤ) : ℤ := ∑ j : Fin (q - 1), if t i j < r then 1 else 0
  let U (r : ℤ) : ℤ := ∑ i : Fin q, u i r
  let S : ℤ := ∑ h : Fin q, (h : ℤ)
  have hS : 2 * S = Q * (Q - 1) := twice_sum_fin q (by omega)
  -- Rewrite the recurrence at an input Q * m + r, including the endpoint r = Q.
  have hinner (m r : ℤ) (hr : 0 ≤ r) (hrQ : r ≤ Q) (i) (j) :
      ceilDiv q (Q * m + r - a i j) = m - b i j + (if t i j < r then 1 else 0) := by
    rw [show Q * m + r - a i j = Q * (m - b i j) + (r - t i j) by
      rw [hlag i j]
      ring]
    rw [ceilDiv_translate hQ, ceilDiv_small (by have := htQ i j; omega)
      (by have := ht0 i j; omega)]
    simp only [sub_pos]
  have hreduced (m r : ℤ) (hr : 0 ≤ r) (hrQ : r ≤ Q) (hn : N ≤ Q * m + r) :
      m + (if 0 < r then 1 else 0) =
        ∑ i : Fin q, ceilDiv q (m + r - c i - u i r) := by
    calc
      _ = ceilDiv q (Q * m + r) := by
        rw [ceilDiv_translate hQ, ceilDiv_small (by omega) hrQ]
      _ = _ := by
        rw [hrec _ hn]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        simp only [hinner m r hr hrQ i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hQpred]
        dsimp [c, u]
        ring
  -- Average over one complete period in m, entirely inside the recurrence tail.
  let M : ℤ := max N 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hNM : N ≤ M := le_max_left _ _
  have hQ1 : 1 ≤ Q := by omega
  have htail (h : Fin q) (r : ℤ) (hr : 0 ≤ r) : N ≤ Q * (Q * M + h) + r := by
    have hh : 0 ≤ (h : ℤ) := Int.natCast_nonneg _
    have hM_le : M ≤ Q * M := le_mul_of_one_le_left hM0 hQ1
    have hm_le : Q * M + (h : ℤ) ≤ Q * (Q * M + h) :=
      le_mul_of_one_le_left (by omega) hQ1
    omega
  have havg (r : ℤ) (hr : 0 ≤ r) (hrQ : r ≤ Q) :
      Q * (Q * M) + S + Q * (if 0 < r then 1 else 0) =
        Q * (Q * M) + Q * r - (∑ i : Fin q, c i) - U r + Q * (Q - 1) := by
    calc
      _ = ∑ h : Fin q, (Q * M + (h : ℤ) + (if 0 < r then 1 else 0)) := by
        simp [S, Q, Finset.sum_add_distrib]
      _ = ∑ h : Fin q, ∑ i : Fin q, ceilDiv q (Q * M + h + r - c i - u i r) :=
        Finset.sum_congr rfl fun h _ => hreduced _ r hr hrQ (htail h r hr)
      _ = ∑ i : Fin q, ∑ h : Fin q, ceilDiv q ((h : ℤ) + (Q * M + r - c i - u i r)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
        congr 1
        ring
      _ = ∑ i : Fin q, (Q * M + r - c i - u i r + Q - 1) :=
        Finset.sum_congr rfl fun i _ => sum_ceilDiv_period (by omega) _
      _ = _ := by
        simp [U, Q, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
  have hU0 : U 0 = 0 := by simp [U, u, not_lt.mpr (ht0 _ _)]
  have hc : (∑ i : Fin q, c i) = S := by
    have h := havg 0 (by omega) hQ.le
    simp only [hU0, lt_irrefl, ite_false, mul_zero, add_zero, sub_zero] at h
    linarith
  have hU (r : ℤ) (hr : 0 < r) (hrQ : r ≤ Q) : U r = Q * (r - 1) := by
    have h := havg r hr.le hrQ
    simp only [ite_eq_left hr, mul_one, hc] at h
    linarith
  -- The difference of consecutive threshold counts is one residue count.
  let count (r : ℤ) := (Finset.univ.filter (fun p : Fin q × Fin (q - 1) =>
    a p.1 p.2 % (q : ℤ) = r)).card
  have hcount (r : ℤ) : (count r : ℤ) = U (r + 1) - U r := by
    simp only [count, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      Fintype.sum_prod_type, U, u, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (↑(if t i j = r then (1 : ℕ) else 0) : ℤ) =
      (if t i j < r + 1 then 1 else 0) - (if t i j < r then 1 else 0)
    split_ifs <;> omega
  have hcount0 : count 0 = 0 := by
    have h := hcount 0
    rw [zero_add, hU 1 (by omega) (by omega), hU0] at h
    simpa using h
  -- Sum the thresholds at r = 1, ..., Q and then sum by lag instead.
  have hsumU : (∑ h : Fin q, U ((h : ℤ) + 1)) = Q * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    have hh : (h : ℤ) < Q := Int.ofNat_lt.mpr h.isLt
    rw [hU _ (by omega) (by omega), add_sub_cancel_right]
  have hsum_by_lag :
      (∑ h : Fin q, U ((h : ℤ) + 1)) = ∑ i : Fin q, ∑ j : Fin (q - 1), (Q - t i j) := by
    dsimp only [U, u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Int.lt_add_one_iff]
    exact sum_threshold (ht0 i j) (htQ i j).le
  have hsum_const : (∑ _ : Fin q, ∑ _ : Fin (q - 1), Q) = Q * (Q * (Q - 1)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hQpred]
    change Q * ((Q - 1) * Q) = _
    ring
  have hsumT : (∑ i : Fin q, ∑ j : Fin (q - 1), t i j) = Q * S := by
    rw [hsum_by_lag] at hsumU
    simp only [Finset.sum_sub_distrib, hsum_const] at hsumU
    linarith [congrArg (Q * ·) hS]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hrQ
    change count r = if r = 0 then 0 else q
    by_cases hz : r = 0
    · simpa [hz] using hcount0
    · rw [ite_eq_right hz]
      have h := hcount r
      rw [hU (r + 1) (by omega) (by omega), hU r (by omega) hrQ.le] at h
      have hcast : (count r : ℤ) = (q : ℤ) := by change _ = Q; linarith
      exact_mod_cast hcast
  · intro i j hdiv
    have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin q × Fin (q - 1) =>
        a p.1 p.2 % (q : ℤ) = 0) := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Int.emod_eq_zero_of_dvd hdiv⟩
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨_, hmem⟩)) hcount0
  · symm
    change (∑ i : Fin q, ∑ j : Fin (q - 1), a i j) = Q * (∑ i : Fin q, s i)
    calc
      _ = Q * (∑ i : Fin q, ∑ j : Fin (q - 1), b i j) +
          ∑ i : Fin q, ∑ j : Fin (q - 1), t i j := by
        simp_rw [hlag, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by
        rw [hsumT, ← hc, ← mul_add]
        congr 1
        simp only [c, Finset.sum_sub_distrib]
        ring

end D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrence
