/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1122Transfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1122Transfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted masks give the formal first-repeat threshold equation. -/

module

import all D5.S3.Combinatorics.Permutation.Cayley.Song1122
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Sum
import D5.S3.Combinatorics.Permutation.Cayley.Song1122Blocks
import all D5.S3.Combinatorics.Permutation.Cayley.Song1122Integral
import all D5.S3.Combinatorics.Permutation.Cayley.Song1122Atom
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.Rat

import all D5.S3.Combinatorics.Permutation.Cayley.Song1122Masks

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1122

open Finset

open scoped Polynomial BigOperators

open Song1122.Threshold

private abbrev P := ℚ[X]
private noncomputable def u : P := Polynomial.X
private noncomputable def w : P := 1 - u

/-- The polynomial volume of the letters before and after a finite threshold. -/
private noncomputable def thresholdWeight (n e : ℕ) : P :=
  dividedPower u e * dividedPower w (n - 1 - e)

private theorem dp_one (p : P) : dividedPower p 1 = p := by simp [dividedPower]

private theorem choose_step (j : ℕ) :
    ((j + 1).choose j : P) * dividedPower u (j + 1) = u * dividedPower u j := by
  simpa only [dp_one, mul_comm] using choose_mul_dividedPower u j 1

private theorem sum_fin_succ {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    (∑ e : Fin (n + 1), f e) = f 0 + ∑ j ∈ range n, f (j + 1) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1))]

private theorem weighted_distinct (m k : ℕ) :
    (∑ e : Fin (m + k + 2), (insertionCount (m + k + 2) m m e : P) *
      thresholdWeight (m + k + 2) e) =
    u * dividedPower (1 : P) m * dividedPower w k := by
  classical
  have he (j : Fin (m + k + 2)) := insertionCount_distinct (m := m) j
  simp_rw [he]
  let f (e : ℕ) : P :=
    (↑(if 1 ≤ e ∧ e - 1 ≤ m then e.choose (e - 1) *
      (m + k + 2 - 1 - e).choose (m - (e - 1)) else 0) : P) *
      thresholdWeight (m + k + 2) e
  change (∑ e : Fin (m + k + 2), f e) = _
  rw [sum_fin_succ (m+k+1) f]
  unfold f
  norm_num only [Nat.not_succ_le_zero, false_and, ite_false, Nat.cast_zero, zero_mul, zero_add]
  have hsplit : u + w = (1 : P) := by simp [w]
  have hb := dividedPower_add u w m
  rw [hsplit] at hb
  rw [hb]
  rw [mul_sum, sum_mul]
  rw [← Finset.sum_subset (s₁ := range (m+1)) (s₂ := range (m+k+1)) (by
      intro j hj
      exact mem_range.mpr (by have := mem_range.mp hj; omega))]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hf : 1 ≤ j + 1 ∧ j + 1 - 1 ≤ m := by omega
    have hsize : m + k + 2 - 1 - (j + 1) = m - j + k := by omega
    rw [ite_eq_left hf, Nat.cast_mul, thresholdWeight, hsize, Nat.add_sub_cancel]
    have hnorm (a b c d : P) : a * b * (c * d) = (a * c) * (b * d) := by ring
    rw [hnorm, choose_step, choose_mul_dividedPower]
    ring
  · intro j hj hj'
    simp only [mem_range, not_lt] at hj'
    have hfalse : ¬ (1 ≤ j + 1 ∧ j + 1 - 1 ≤ m) := by omega
    rw [ite_eq_right hfalse, Nat.cast_zero, zero_mul]

private theorem sum_fin_at {R : Type*} [AddCommMonoid R] {n j : ℕ}
    (hj : j < n) (a : R) : (∑ e : Fin n, if (e : ℕ) = j then a else 0) = a := by
  let e : Fin n := ⟨j, hj⟩
  rw [Finset.sum_eq_single e]
  · simp [e]
  · intro b _ hb
    exact ite_eq_right (fun h => hb (Fin.ext h))
  · simp

/-- One inserted maximum keeps the first old repeat and multiplies its weight
by the full interval length, normalized to one. Two inserted maxima keep the
repeat only when one falls on each side. -/
private theorem weighted_preserving (d r k : ℕ) :
    (∑ e : Fin (d + r + k + 2), (Nat.card (Preserving (d+r+1) d e) : P) *
      thresholdWeight (d+r+k+2) e) =
      (if k = 0 then 1 else if k = 1 then u * w else 0) *
        (dividedPower u d * dividedPower w r) := by
  classical
  let n := d+r+k+2
  have hn (e : Fin n) := e.isLt
  have hd : d < d+r+1 := by omega
  have hb (e : Fin n) := card_preserving hd e
  change (∑ e : Fin n, (Nat.card (Preserving (d+r+1) d e) : P) * thresholdWeight n e) = _
  simp_rw [hb, show d+r+1-1-d = r by omega]
  dsimp only [n]
  have hm (e : Fin n) (a b : ℕ) (h₁ : (e : ℕ) = d + a)
      (h₂ : n - 1 - e = r + b) :
      ((e : ℕ).choose d * (n-1-e).choose r : ℕ) • thresholdWeight n e =
        dividedPower u d * dividedPower w r * (dividedPower u a * dividedPower w b) := by
    rw [nsmul_eq_mul, Nat.cast_mul, thresholdWeight, h₂, h₁]
    calc
      _ = (((d+a).choose d : P) * dividedPower u (d+a)) *
          (((r+b).choose r : P) * dividedPower w (r+b)) := by ring
      _ = _ := by rw [choose_mul_dividedPower, choose_mul_dividedPower]; ring
  have hmul (e : Fin n) (a b : ℕ) (h₁ : (e : ℕ) = d + a)
      (h₂ : n - 1 - e = r + b) (ha : a ≤ 1) (hb' : b ≤ 1) :
      (↑(if d ≤ (e : ℕ) ∧ (e : ℕ)-d ≤ 1 ∧ r ≤ n-1-e ∧ n-1-e-r ≤ 1
        then (e : ℕ).choose d * (n-1-e).choose r else 0) : P) * thresholdWeight n e =
        dividedPower u d * dividedPower w r * (dividedPower u a * dividedPower w b) := by
    rw [ite_eq_left (by omega), ← nsmul_eq_mul]
    exact hm e a b h₁ h₂
  have hguard (e : Fin n) (hc : d ≤ (e : ℕ) ∧ (e : ℕ)-d ≤ 1 ∧
       r ≤ n-1-e ∧ n-1-e-r ≤ 1) :
       ((e : ℕ) = d ∧ k = 0) ∨ ((e : ℕ) = d+1 ∧ (k = 0 ∨ k = 1)) := by
    have := hn e
    dsimp [n] at *
    omega
  rcases k with _ | _ | k
  · have htt (e : Fin (d + r + 0 + 2)) :
        (↑(if d ≤ (e : ℕ) ∧ (e : ℕ)-d ≤ 1 ∧ r ≤ d+r+0+2-1-e ∧ d+r+0+2-1-e-r ≤ 1
          then (e : ℕ).choose d * (d+r+0+2-1-e).choose r else 0) : P) *
          thresholdWeight (d+r+0+2) e =
        (if (e : ℕ) = d then dividedPower u d * dividedPower w r * w else 0) +
        (if (e : ℕ) = d+1 then dividedPower u d * dividedPower w r * u else 0) := by
      by_cases h₀ : (e : ℕ) = d
      · have h₁ : (e : ℕ) ≠ d+1 := by omega
        simp only [ite_eq_left h₀, ite_eq_right h₁, add_zero]
        simpa only [dividedPower_zero, dp_one, one_mul] using
          hmul e 0 1 (by omega) (by dsimp [n]; omega) (by omega) (by omega)
      · by_cases h₁ : (e : ℕ) = d+1
        · rw [ite_eq_right h₀, ite_eq_left h₁, zero_add]
          simpa only [dividedPower_zero, dp_one, mul_one] using
            hmul e 1 0 h₁ (by dsimp [n]; omega) (by omega) (by omega)
        · simp only [ite_eq_right h₀, ite_eq_right h₁, zero_add]
          have hf := fun hc => (hguard e hc).elim (fun h => h₀ h.1) (fun h => h₁ h.1)
          rw [ite_eq_right hf, Nat.cast_zero, zero_mul]
    simp_rw [htt, sum_add_distrib]
    rw [sum_fin_at (by omega), sum_fin_at (by omega)]
    simp only [ite_true, one_mul]
    unfold w
    ring
  · have htt (e : Fin (d + r + 1 + 2)) :
        (↑(if d ≤ (e : ℕ) ∧ (e : ℕ)-d ≤ 1 ∧ r ≤ d+r+1+2-1-e ∧ d+r+1+2-1-e-r ≤ 1
          then (e : ℕ).choose d * (d+r+1+2-1-e).choose r else 0) : P) *
          thresholdWeight (d+r+1+2) e =
        if (e : ℕ) = d+1 then dividedPower u d * dividedPower w r * (u*w) else 0 := by
      by_cases h₁ : (e : ℕ) = d+1
      · rw [ite_eq_left h₁]
        simpa only [dp_one] using
          hmul e 1 1 h₁ (by dsimp [n]; omega) (by omega) (by omega)
      · rw [ite_eq_right h₁]
        have hf := fun hc => (hguard e hc).elim (fun h => by omega) (fun h => h₁ h.1)
        rw [ite_eq_right hf, Nat.cast_zero, zero_mul]
    simp_rw [htt]
    rw [sum_fin_at (by omega)]
    simp only [ite_eq_right (by decide : ¬ (0 + 1 : ℕ) = 0), ite_true]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
    apply Finset.sum_eq_zero
    intro e _
    have hf : ¬ (d ≤ (e : ℕ) ∧ (e : ℕ)-d ≤ 1 ∧ r ≤ n-1-e ∧ n-1-e-r ≤ 1) := by
      intro hc
      rcases hguard e hc with h | h <;> omega
    rw [ite_eq_right hf, Nat.cast_zero, zero_mul]

private abbrev P₂ := P[X]
private noncomputable def v : P₂ := Polynomial.X
private noncomputable def z : P₂ := v - Polynomial.C u
private noncomputable def wv : P₂ := 1 - v
private noncomputable def fromThreshold : P₂ →+ P := integrate P u 1

private theorem lower_polynomial (d r k l : ℕ) :
    u * fromThreshold (dividedPower v d * dividedPower wv r *
        dividedPower z k * dividedPower wv l) =
      ∑ j ∈ range (d+1), (u * dividedPower u j) *
        ((d-j+k).choose (d-j) : P) * ((r+l).choose r : P) *
          dividedPower w (d-j+k+1+(r+l)) := by
  have hv : Polynomial.C u + z = v := by unfold z; ring
  have hp := dividedPower_add (Polynomial.C u) z d
  rw [hv] at hp
  rw [hp]
  simp only [sum_mul, map_sum, mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let a := d - j
  have hc (i : ℕ) :
      dividedPower (Polynomial.C u : P₂) i = Polynomial.C (dividedPower u i) := by
    unfold dividedPower
    rw [map_mul, map_pow]
    rfl
  rw [hc]
  have hcombine :
      Polynomial.C (dividedPower u j) * dividedPower z a * dividedPower wv r *
        dividedPower z k * dividedPower wv l =
      Polynomial.C (dividedPower u j * ((a+k).choose a : P) * ((r+l).choose r : P)) *
        (dividedPower z (a+k) * dividedPower wv (r+l)) := by
    simp only [map_mul, map_natCast]
    calc
      _ = Polynomial.C (dividedPower u j) *
          (dividedPower z a * dividedPower z k) *
          (dividedPower wv r * dividedPower wv l) := by ring
      _ = _ := by rw [← choose_mul_dividedPower z a k, ← choose_mul_dividedPower wv r l]; ring
  change u * fromThreshold (Polynomial.C (dividedPower u j) * dividedPower z a * _ * _ * _) = _
  rw [hcombine]
  unfold fromThreshold
  rw [integrate_C_mul]
  have hbeta := integrate_dividedPowers u (1 : P) (a+k) (r+l)
  rw [Polynomial.C_1] at hbeta
  change integrate P u 1 (dividedPower z (a+k) * dividedPower wv (r+l)) =
    dividedPower w (a+k+(r+l)+1) at hbeta
  rw [hbeta, show a+k+(r+l)+1 = d-j+k+1+(r+l) by dsimp [a]; omega]
  ring

private theorem weighted_lower_cell (d r k l : ℕ) (hl : l ≤ 1) :
    let n := d+r+k+l+3
    let b : Fin n := ⟨d+k+2, by omega⟩
    (∑ e : Fin n, if e < b then
      (Nat.card (Lowering (d+r+1) d e b) : P) * thresholdWeight n e else 0) =
      ∑ j ∈ range (d+1), (u * dividedPower u j) *
        ((d-j+k).choose (d-j) : P) * ((r+l).choose r : P) *
          dividedPower w (d-j+k+1+(r+l)) := by
  classical
  dsimp only
  let n := d+r+k+l+3
  let b : Fin n := ⟨d+k+2, by dsimp [n]; omega⟩
  have hds : d < d+r+1 := by omega
  have hr : d+r+1-1-d = r := by omega
  have hsz : n-1-(b : ℕ) = r+l := by dsimp [b,n]; omega
  let f (e : ℕ) : P :=
    if e < d+k+2 ∧ 1 ≤ e ∧ e-1 ≤ d then
      ((e.choose (e-1) * (d+k+2-e-1).choose (d-(e-1)) *
        (r+l).choose r : ℕ) : P) * thresholdWeight n e else 0
  have ht (e : Fin n) :
      (if e < b then (Nat.card (Lowering (d+r+1) d e b) : P) * thresholdWeight n e else 0) =
        f e := by
    by_cases heb : e < b
    · rw [ite_eq_left heb, card_lowering hds e b heb, hr, hsz]
      have hg : r ≤ r+l := by omega
      have hh : r+l-r ≤ 1 := by omega
      have heb' : (e : ℕ) < d+k+2 := heb
      unfold f
      simp only [hg, hh, heb', and_true, true_and]
      split
      · rfl
      · simp only [Nat.cast_zero, zero_mul]
    · have heb' : ¬ (e : ℕ) < d+k+2 := heb
      simp only [ite_eq_right heb, f, heb', false_and, ite_false]
  change (∑ e : Fin n, if e < b then _ else 0) = _
  have htSum : (∑ e : Fin n, if e < b then
      (Nat.card (Lowering (d+r+1) d e b) : P) * thresholdWeight n e else 0) =
      ∑ e : Fin n, f e :=
    Finset.sum_congr rfl fun e _ => ht e
  rw [htSum]
  rw [show (∑ e : Fin n, f e) = (∑ e : Fin ((d+r+k+l+2)+1), f e) from rfl,
    sum_fin_succ (d+r+k+l+2) f]
  have hzero : f 0 = 0 := by simp [f]
  rw [hzero, zero_add]
  rw [← Finset.sum_subset (s₁ := range (d+1)) (s₂ := range (d+r+k+l+2)) (by
      intro j hj
      exact mem_range.mpr (by have := mem_range.mp hj; omega))]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hf : j+1 < d+k+2 ∧ 1 ≤ j+1 ∧ j+1-1 ≤ d := by omega
    have hmiddle : d+k+2-(j+1)-1 = d-j+k := by omega
    have hsuffix : n-1-(j+1) = d-j+k+1+(r+l) := by dsimp [n]; omega
    unfold f thresholdWeight
    rw [ite_eq_left hf, hmiddle, Nat.add_sub_cancel, hsuffix, Nat.cast_mul, Nat.cast_mul]
    calc
      _ = (((j+1).choose j : P) * dividedPower u (j+1)) *
        ((d-j+k).choose (d-j) : P) * ((r+l).choose r : P) *
          dividedPower w (d-j+k+1+(r+l)) := by ring
      _ = _ := by rw [choose_step]
  · intro j hj hj'
    have hf : ¬ (j+1 < d+k+2 ∧ 1 ≤ j+1 ∧ j+1-1 ≤ d) := by
      simp only [mem_range, not_lt] at hj'
      omega
    exact ite_eq_right hf

private theorem Lowering.old_cut_ge {n m d : ℕ} {e b : Fin n} (heb : e < b)
    (s : Lowering m d e b) : d + 2 ≤ (b : ℕ) := by
  have hm : (before s.1ᶜ ((e : ℕ) + 1)).card = 2 := by
    rw [before_card_succ, ite_eq_left (mem_compl.mpr s.2.2.1), s.2.2.2.1]
  have hl : (e : ℕ) + 1 ≤ b := by exact Nat.succ_le_of_lt heb
  have hm' := card_le_card (before_mono s.1ᶜ hl)
  have hb := before_compl_card s.1 b
  rw [s.2.2.2.2.2.1] at hb
  omega

private theorem Lowering.suffix_cases {n d r : ℕ} {e b : Fin n}
    (s : Lowering (d+r+1) d e b) : n-1-(b : ℕ) = r ∨ n-1-(b : ℕ) = r+1 := by
  obtain ⟨hs, _, _, hb, hpre, hsuf⟩ := s.2
  have hp := prefix_suffix_card s.1 b
  have ha := suffix_compl_card s.1 b
  rw [ite_eq_left hb] at hp
  omega

private theorem weighted_lowering (d r k : ℕ) :
    let n := d+r+k+2
    (∑ e : Fin n, ∑ b : Fin n, if e < b then
      (Nat.card (Lowering (d+r+1) d e b) : P) * thresholdWeight n e else 0) =
      (if 1 ≤ k then
        u * fromThreshold (dividedPower v d * dividedPower wv r * dividedPower z (k-1))
        else 0) +
      (if 2 ≤ k then
        u * fromThreshold (dividedPower v d * dividedPower wv r * dividedPower z (k-2) * wv)
        else 0) := by
  classical
  dsimp only
  let n := d+r+k+2
  let b₀ : Fin n := ⟨d+k+1, by dsimp [n]; omega⟩
  let b₁ : Fin n := ⟨d+k, by dsimp [n]; omega⟩
  let term (e b : Fin n) : P := if e < b then
    (Nat.card (Lowering (d+r+1) d e b) : P) * thresholdWeight n e else 0
  change (∑ e : Fin n, ∑ b : Fin n, term e b) = _
  have ht (e b : Fin n) : term e b =
      (if b = b₀ then term e b₀ else 0) + (if b = b₁ then term e b₁ else 0) := by
    have hne : b₀ ≠ b₁ := by
      intro h
      have hc := congrArg Fin.val h
      dsimp [b₀, b₁] at hc
      omega
    by_cases h₀ : b = b₀
    · subst b
      simp [hne]
    by_cases h₁ : b = b₁
    · subst b
      simp [hne.symm]
    have hzero : term e b = 0 := by
      unfold term
      split
      · next heb =>
        have hc : Nat.card (Lowering (d+r+1) d e b) = 0 := by
          apply card_empty_subtype
          intro s hs
          have hcases := Lowering.suffix_cases (⟨s, hs⟩ : Lowering (d+r+1) d e b)
          rcases hcases with h | h
          · apply h₀
            apply Fin.ext
            have := b.isLt
            dsimp [n,b₀] at *
            omega
          · apply h₁
            apply Fin.ext
            have := b.isLt
            dsimp [n,b₁] at *
            omega
        rw [hc, Nat.cast_zero, zero_mul]
      · rfl
    simp [h₀, h₁, hzero]
  have hsum (e : Fin n) : (∑ b : Fin n, term e b) = term e b₀ + term e b₁ := by
    calc
      _ = ∑ b : Fin n, ((if b = b₀ then term e b₀ else 0) +
          (if b = b₁ then term e b₁ else 0)) := Finset.sum_congr rfl fun b _ => ht e b
      _ = _ := by simp [sum_add_distrib]
  simp_rw [hsum, sum_add_distrib]
  congr 1
  · by_cases hk : 1 ≤ k
    · rw [ite_eq_left hk]
      obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
      have hcell := weighted_lower_cell d r k' 0 (by omega)
      have hpoly := lower_polynomial d r k' 0
      simp only [dividedPower_zero, mul_one] at hpoly
      dsimp only at hcell
      have heq : d+r+(k'+1)+2 = d+r+k'+0+3 := by omega
      -- The cut and all position indices are transported together.
      have hval {n' : ℕ} (hn' : n = n') :
          (∑ e : Fin n, term e b₀) =
            ∑ e : Fin n', if e < Fin.cast hn' b₀ then
              (Nat.card (Lowering (d+r+1) d e (Fin.cast hn' b₀)) : P) *
                thresholdWeight n' e else 0 := by subst n'; rfl
      rw [hval heq]
      have hb : Fin.cast heq b₀ = (⟨d+k'+2, by omega⟩ : Fin (d+r+k'+0+3)) := by
        apply Fin.ext
        dsimp [b₀]
        omega
      rw [hb, hcell, ← hpoly, Nat.add_sub_cancel]
    · rw [ite_eq_right hk]
      apply Finset.sum_eq_zero
      intro e _
      unfold term
      split
      · next he =>
        have hc : Nat.card (Lowering (d+r+1) d e b₀) = 0 := by
          apply card_empty_subtype
          intro s hs
          have h := Lowering.old_cut_ge he (⟨s, hs⟩ : Lowering (d+r+1) d e b₀)
          dsimp [b₀] at h
          omega
        rw [hc, Nat.cast_zero, zero_mul]
      · rfl
  · by_cases hk : 2 ≤ k
    · rw [ite_eq_left hk]
      obtain ⟨k', rfl⟩ : ∃ k', k = k'+2 := ⟨k-2, by omega⟩
      have hcell := weighted_lower_cell d r k' 1 (by omega)
      have hpoly := lower_polynomial d r k' 1
      have hp : dividedPower wv 1 = wv := by simp [dividedPower]
      rw [hp] at hpoly
      dsimp only at hcell
      have heq : d+r+(k'+2)+2 = d+r+k'+1+3 := by omega
      have hval {n' : ℕ} (hn' : n = n') :
          (∑ e : Fin n, term e b₁) =
            ∑ e : Fin n', if e < Fin.cast hn' b₁ then
              (Nat.card (Lowering (d+r+1) d e (Fin.cast hn' b₁)) : P) *
                thresholdWeight n' e else 0 := by subst n'; rfl
      rw [hval heq]
      have hb : Fin.cast heq b₁ = (⟨d+k'+2, by omega⟩ : Fin (d+r+k'+1+3)) := by
        apply Fin.ext
        rfl
      rw [hb, hcell, ← hpoly, Nat.add_sub_cancel]
    · rw [ite_eq_right hk]
      apply Finset.sum_eq_zero
      intro e _
      unfold term
      split
      · next he =>
        have hc : Nat.card (Lowering (d+r+1) d e b₁) = 0 := by
          apply card_empty_subtype
          intro s hs
          have h := Lowering.old_cut_ge he (⟨s, hs⟩ : Lowering (d+r+1) d e b₁)
          dsimp [b₁] at h
          omega
        rw [hc, Nat.cast_zero, zero_mul]
      · rfl

/-- The coefficient of the degree indexed by the length minus one in the
first-repeat density. The all-distinct words have a separate atom. -/
private noncomputable def densityCoeff (n : ℕ) : ℚ[X] :=
  ∑ e : Fin n, (count n e : ℚ[X]) * thresholdWeight n e

/-- Summing the recurrence with polynomial weights gives the legal-mask
transfer at each x-degree. -/
private theorem densityCoeff_masks (n : ℕ) :
    densityCoeff (n + 1) =
      ∑ m : Fin (n + 1), ∑ d : Fin ((m : ℕ) + 1), (count m d : ℚ[X]) *
        ∑ e : Fin (n + 1), (insertionCount (n + 1) m d e : ℚ[X]) *
          thresholdWeight (n + 1) e := by
  have hcount (e : Fin (n + 1)) :
      count (n + 1) e = ∑ m : Fin (n + 1), ∑ d : Fin ((m : ℕ) + 1),
        count m d * insertionCount (n + 1) m d e :=
    count_succ n (Fin.castSucc e)
  unfold densityCoeff
  simp_rw [hcount, Nat.cast_sum, Nat.cast_mul, sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

open PowerSeries
open scoped PowerSeries

private noncomputable def liftVariable : P →+* P₂ :=
  Polynomial.mapRingHom (Polynomial.C : ℚ →+* P)

private noncomputable def coeffwise {R S : Type*} [Semiring R] [Semiring S]
    (L : R →+ S) (f : R⟦X⟧) : S⟦X⟧ :=
  PowerSeries.mk fun n => L (coeff n f)

private noncomputable def E {R : Type*} [CommRing R] [Algebra ℚ R] (p : R) : R⟦X⟧ :=
  rescale p (PowerSeries.exp R)

private theorem coeff_E {R : Type*} [CommRing R] [Algebra ℚ R] (p : R) (n : ℕ) :
    coeff n (E p) = dividedPower p n := by
  rw [E, coeff_rescale, coeff_exp, dividedPower, one_div]

private noncomputable def geom : P⟦X⟧ := (invOneSubPow P 1).val

private theorem coeff_geom (n : ℕ) : coeff n geom = 1 := by
  rw [geom, show (1 : ℕ) = 0+1 by rfl, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
  simp

private noncomputable def keepFactor : P⟦X⟧ := 1 + PowerSeries.X * PowerSeries.C (u*w)
private noncomputable def lowFactor : P₂⟦X⟧ :=
  PowerSeries.X * (E z * (1 + PowerSeries.X * PowerSeries.C wv))

private theorem coeff_keepFactor (k : ℕ) :
    coeff k keepFactor = if k = 0 then 1 else if k = 1 then u*w else 0 := by
  rcases k with _ | _ | k
  · simp [keepFactor]
  · simp [keepFactor, coeff_succ_X_mul]
  · simp [keepFactor, coeff_succ_X_mul]

private theorem coeff_lowFactor (k : ℕ) :
    coeff k lowFactor =
      (if 1 ≤ k then dividedPower z (k-1) else 0) +
      (if 2 ≤ k then dividedPower z (k-2) * wv else 0) := by
  rw [show lowFactor = PowerSeries.X * E z +
      PowerSeries.X * (PowerSeries.X * (E z * PowerSeries.C wv)) by unfold lowFactor; ring]
  rcases k with _ | _ | k
  · simp
  · simp [coeff_succ_X_mul, coeff_zero_X_mul, coeff_E]
  · simp [coeff_succ_X_mul, coeff_E, coeff_mul_C]

private theorem lift_weight (d r : ℕ) :
    liftVariable (dividedPower u d * dividedPower w r) =
      dividedPower v d * dividedPower wv r := by
  have hu : liftVariable u = v := by simp [liftVariable, u, v]
  have hw : liftVariable w = wv := by simp [w, wv, hu]
  have hp (p : P) (i : ℕ) :
      liftVariable (dividedPower p i) = dividedPower (liftVariable p) i := by
    unfold dividedPower
    rw [map_mul, map_pow]
    congr 1
    change liftVariable (Polynomial.C _) = Polynomial.C (Polynomial.C _)
    simp [liftVariable]
  rw [map_mul, hp, hp, hu, hw]

private theorem insertionCount_one_distinct (m : ℕ) (e : Fin (m+1)) :
    insertionCount (m+1) m m e = 0 := by
  rw [insertionCount_distinct]
  split
  · have he := e.isLt
    have hz : m+1-1-(e : ℕ) < m-((e : ℕ)-1) := by omega
    rw [Nat.choose_eq_zero_of_lt hz, mul_zero]
  · rfl

private theorem weighted_atom (m k : ℕ) :
    (count m m : P) * (∑ e : Fin (m+k+1),
      (insertionCount (m+k+1) m m e : P) * thresholdWeight (m+k+1) e) =
    u * coeff k (PowerSeries.X * E w) := by
  cases k with
  | zero => simp [insertionCount_one_distinct, coeff_zero_X_mul]
  | succ k =>
    change (count m m : P) * (∑ e : Fin (m+k+2),
      (insertionCount (m+k+2) m m e : P) * thresholdWeight (m+k+2) e) = _
    rw [weighted_distinct, all_distinct_count, coeff_succ_X_mul, coeff_E]
    have hnat : (m.factorial : ℚ) ≠ 0 := by positivity
    have hcancel : (m.factorial : P) * dividedPower (1 : P) m = 1 := by
      simp only [dividedPower, one_pow, one_mul, ← map_natCast (algebraMap ℚ P),
        ← map_mul, mul_inv_cancel₀ hnat, map_one]
    linear_combination (u * dividedPower w k) * hcancel

private theorem weighted_repeat (d r k : ℕ) :
    (∑ e : Fin (d+r+k+2), (insertionCount (d+r+k+2) (d+r+1) d e : P) *
      thresholdWeight (d+r+k+2) e) =
    (dividedPower u d * dividedPower w r) * coeff k keepFactor +
      u * fromThreshold ((dividedPower v d * dividedPower wv r) * coeff k lowFactor) := by
  classical
  have h (e : Fin (d+r+k+2)) := insertionCount_repeat (by omega : d < d+r+1) e
  simp_rw [h, Nat.cast_add, add_mul, Nat.cast_sum, sum_mul, sum_add_distrib]
  have hi (e b : Fin (d+r+k+2)) :
      (↑(if e < b then Nat.card (Lowering (d+r+1) d e b) else 0) : P) *
        thresholdWeight (d+r+k+2) e =
      if e < b then (Nat.card (Lowering (d+r+1) d e b) : P) *
        thresholdWeight (d+r+k+2) e else 0 := by split <;> simp_all
  simp_rw [hi]
  rw [weighted_preserving, weighted_lowering, coeff_keepFactor, coeff_lowFactor]
  rw [mul_add, map_add, mul_add]
  rw [mul_comm (if k = 0 then 1 else if k = 1 then u*w else 0)]
  congr 1
  apply congrArg₂ (· + ·)
  · split <;> simp_all
  · split
    · simp only [mul_assoc]
    · simp_all

private theorem weighted_transfer_at (n : ℕ) (m : Fin (n+1)) :
    (∑ d : Fin ((m : ℕ) + 1), (count m d : P) *
      ∑ e : Fin (n+1), (insertionCount (n+1) m d e : P) * thresholdWeight (n+1) e) =
      densityCoeff m * coeff (n-m) keepFactor +
        u * coeff (n-m) (PowerSeries.X * E w) +
        u * fromThreshold (liftVariable (densityCoeff m) * coeff (n-m) lowFactor) := by
  classical
  let k := n - (m : ℕ)
  have hlen : n+1 = (m : ℕ)+k+1 := by have := m.isLt; dsimp [k]; omega
  have hatom :
      (count m m : P) * (∑ e : Fin (n+1), (insertionCount (n+1) m m e : P) *
        thresholdWeight (n+1) e) = u * coeff k (PowerSeries.X * E w) := by
    calc
      _ = (count m m : P) * (∑ e : Fin ((m : ℕ)+k+1),
        (insertionCount ((m : ℕ)+k+1) m m e : P) * thresholdWeight ((m : ℕ)+k+1) e) :=
        congrArg (fun a => (count m m : P) * (∑ e : Fin a,
          (insertionCount a m m e : P) * thresholdWeight a e)) hlen
      _ = _ := weighted_atom m k
  have hrepeat (d : Fin (m : ℕ)) :
      (∑ e : Fin (n+1), (insertionCount (n+1) m d e : P) * thresholdWeight (n+1) e) =
        thresholdWeight m d * coeff k keepFactor +
          u * fromThreshold (liftVariable (thresholdWeight m d) * coeff k lowFactor) := by
    have hd : (d : ℕ) < m := d.isLt
    let r := (m : ℕ)-1-d
    have hm : (m : ℕ) = (d : ℕ)+r+1 := by dsimp [r]; omega
    have hnm : n+1 = (d : ℕ)+r+k+2 := by omega
    have hw : thresholdWeight m d = dividedPower u d * dividedPower w r := rfl
    rw [hw, lift_weight]
    calc
      _ = ∑ e : Fin ((d : ℕ)+r+k+2),
        (insertionCount ((d : ℕ)+r+k+2) m d e : P) * thresholdWeight ((d : ℕ)+r+k+2) e :=
        congrArg (fun a => ∑ e : Fin a, (insertionCount a m d e : P) * thresholdWeight a e) hnm
      _ = ∑ e : Fin ((d : ℕ)+r+k+2),
        (insertionCount ((d : ℕ)+r+k+2) ((d : ℕ)+r+1) d e : P) *
          thresholdWeight ((d : ℕ)+r+k+2) e :=
        congrArg (fun a => ∑ e : Fin ((d : ℕ)+r+k+2),
          (insertionCount ((d : ℕ)+r+k+2) a d e : P) * thresholdWeight ((d : ℕ)+r+k+2) e) hm
      _ = _ := weighted_repeat d r k
  rw [Fin.sum_univ_castSucc, Fin.val_last, hatom]
  simp only [Fin.val_castSucc]
  simp_rw [hrepeat, mul_add, sum_add_distrib]
  unfold densityCoeff
  rw [sum_mul, map_sum, sum_mul, map_sum, mul_sum]
  simp only [map_mul, map_natCast]
  have h (c : ℕ) (p q : P₂) :
      fromThreshold ((c : P₂) * p * q) = (c : P) * fromThreshold (p*q) := by
    have hc : (c : P₂) = Polynomial.C (c : P) := by simp
    rw [hc, mul_assoc]
    exact integrate_C_mul P u 1 _ _
  simp only [h]
  dsimp [k]
  simp only [mul_assoc]
  have hsum :
      (∑ d : Fin (m : ℕ), (count m d : P) * (u *
        fromThreshold (liftVariable (thresholdWeight m d) * coeff (n-m) lowFactor))) =
      ∑ d : Fin (m : ℕ), u * ((count m d : P) *
        fromThreshold (liftVariable (thresholdWeight m d) * coeff (n-m) lowFactor)) := by
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsum]
  ring

/-- The scaled first-repeat density, in powers of the length variable. -/
private noncomputable def density : P⟦X⟧ :=
  PowerSeries.mk fun n => densityCoeff (n+1)

private theorem coeff_X_density (n : ℕ) :
    coeff n (PowerSeries.X * density) = densityCoeff n := by
  cases n with
  | zero => simp [coeff_zero_X_mul, densityCoeff]
  | succ n => simp [coeff_succ_X_mul, density, coeff_mk]

private theorem coeff_mul_range {R : Type*} [Semiring R] (n : ℕ) (f g : R⟦X⟧) :
    coeff n (f*g) = ∑ i ∈ range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem density_transfer :
    density = (PowerSeries.X * density) * keepFactor +
      PowerSeries.C u * (geom * (PowerSeries.X * E w)) +
      PowerSeries.C u * coeffwise fromThreshold
        (PowerSeries.map liftVariable (PowerSeries.X * density) * lowFactor) := by
  apply PowerSeries.ext
  intro n
  conv_lhs => rw [density, coeff_mk, densityCoeff_masks]
  simp only [weighted_transfer_at, sum_add_distrib, ← mul_sum, map_add, coeff_C_mul,
    coeffwise, coeff_mk]
  rw [coeff_mul_range n (PowerSeries.X * density) keepFactor,
    coeff_mul_range n geom (PowerSeries.X * E w),
    coeff_mul_range n (PowerSeries.map liftVariable (PowerSeries.X * density)) lowFactor]
  simp only [coeff_map, coeff_X_density, coeff_geom, one_mul, map_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => densityCoeff i * coeff (n-i) keepFactor),
    ← Fin.sum_univ_eq_sum_range (fun i => coeff (n-i) (PowerSeries.X * E w)),
    ← Fin.sum_univ_eq_sum_range (fun i =>
      fromThreshold (liftVariable (densityCoeff i) * coeff (n-i) lowFactor))]

private theorem coeffwise_X {R S : Type*} [Semiring R] [Semiring S]
    (L : R →+ S) (g : R⟦X⟧) :
    coeffwise L (PowerSeries.X * g) = PowerSeries.X * coeffwise L g := by
  ext n
  cases n with
  | zero => simp only [coeffwise, coeff_zero_X_mul, coeff_mk, map_zero]
  | succ n => simp only [coeffwise, coeff_mk, coeff_succ_X_mul]

private theorem fromThreshold_mul (g : P⟦X⟧) (f : P₂⟦X⟧) :
    coeffwise fromThreshold (PowerSeries.map Polynomial.C g * f) =
      g * coeffwise fromThreshold f := by
  apply PowerSeries.ext
  intro n
  simp only [coeffwise, coeff_mk, coeff_mul_range, coeff_map, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact integrate_C_mul P u 1 _ _

private theorem E_add {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    E (a+b) = E a * E b := (exp_mul_exp_eq_exp_add a b).symm

private theorem E_const (a : P) :
    E (Polynomial.C a : P₂) = PowerSeries.map Polynomial.C (E a) := by
  ext n
  simp only [coeff_E, coeff_map, dividedPower, map_mul, map_pow]
  rfl

private noncomputable def denominator : P⟦X⟧ :=
  1 - PowerSeries.X - PowerSeries.X^2 * PowerSeries.C (u*w)

/-- The avoidance recurrence implies the coefficientwise Volterra equation
for the repeat density. The all-distinct contribution is the geometric series. -/
private theorem density_volterra :
    denominator * density =
      PowerSeries.X * PowerSeries.C u * E (-u) *
        (E (1 : P) * geom + PowerSeries.X * coeffwise fromThreshold
          (E v * (1 + PowerSeries.X * PowerSeries.C wv) * PowerSeries.map liftVariable density)) := by
  have h := density_transfer
  have hw : E w = E (-u) * E (1 : P) := by
    rw [← E_add]
    congr 1
    unfold w
    ring
  have hz : E z = PowerSeries.map Polynomial.C (E (-u)) * E v := by
    rw [← E_const, ← E_add]
    congr 1
    unfold z
    rw [map_neg]
    ring
  rw [keepFactor, lowFactor, hw, hz, map_mul (PowerSeries.map liftVariable), map_X] at h
  rw [show PowerSeries.X * PowerSeries.map liftVariable density *
      (PowerSeries.X * (PowerSeries.map Polynomial.C (E (-u)) * E v *
        (1 + PowerSeries.X * PowerSeries.C wv))) =
      PowerSeries.X * (PowerSeries.X * (PowerSeries.map Polynomial.C (E (-u)) *
        (E v * (1 + PowerSeries.X * PowerSeries.C wv) * PowerSeries.map liftVariable density)))
        by ring, coeffwise_X, coeffwise_X, fromThreshold_mul] at h
  unfold denominator
  linear_combination h




end D5.S3.Combinatorics.Permutation.Cayley.Song1122
