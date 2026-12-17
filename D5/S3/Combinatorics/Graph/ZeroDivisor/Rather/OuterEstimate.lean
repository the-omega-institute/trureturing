/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/OuterEstimate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/Rather/OuterEstimate
   mirror-E: none(waiver:unbounded-prime-power-graph-family)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: Sparse complex sums obey geometric estimates determined by their exponent gaps. -/
import D5.S3.Combinatorics.Graph.ZeroDivisor.Rather.InnerRadius

/-!
Sparse complex sums obey geometric estimates determined by their exponent gaps.
admission_basis: escape-witness
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open Finset

namespace RatherAnnulus

/-- A geometric sum with a uniformly bounded number of terms at each exponent. -/
private theorem sum_geom_le_of_card_fiber {ι : Type*} (s : Finset ι) (exponent : ι → ℕ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (m : ℕ)
    (hf : ∀ j, (s.filter fun i => exponent i = j).card ≤ m) :
    ∑ i ∈ s, r ^ exponent i ≤ (m : ℝ) / (1 - r) := by
  classical
  let n := s.sup exponent + 1
  have hmap (i : ι) (hi : i ∈ s) : exponent i ∈ range n :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := exponent) hi))
  calc
    _ = ∑ j ∈ range n, (s.filter fun i => exponent i = j).card * r ^ j := by
      rw [← sum_fiberwise_of_maps_to' hmap (fun j => r ^ j)]
      simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ range n, (m : ℝ) * r ^ j := by
      gcongr with j
      exact_mod_cast hf j
    _ = (m : ℝ) * ((r ^ n - 1) / (r - 1)) := by
      rw [← mul_sum, geom_sum_eq hr₁.ne]
    _ ≤ (m : ℝ) / (1 - r) := by
      have hdiv : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hdiv, ← mul_div_assoc]
      gcongr
      have hpow := pow_nonneg hr₀ n
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) by positivity) hpow]

theorem norm_inv_pow_le {y : ℂ} (hy : 2 ≤ ‖y‖) (n : ℕ) :
    ‖y⁻¹ ^ n‖ ≤ (1 / 2 : ℝ) ^ n := by
  rw [norm_pow, norm_inv]
  apply pow_le_pow_left₀ (by positivity)
  rw [one_div]
  exact inv_anti₀ (by norm_num) hy

private theorem norm_shift_mul_inv_pow_le {y : ℂ} (hy : 2 ≤ ‖y‖) {n : ℕ} (hn : 1 ≤ n) :
    ‖(y - 1) * y⁻¹ ^ n‖ ≤ 3 * (1 / 2 : ℝ) ^ n := by
  have hy₀ : y ≠ 0 := by
    rintro rfl
    norm_num at hy
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  have heq : (y - 1) * y⁻¹ ^ (1 + i) = (1 - y⁻¹) * y⁻¹ ^ i := by
    rw [pow_add, pow_one, ← mul_assoc, sub_mul, mul_inv_cancel₀ hy₀, one_mul]
  have hnorm : ‖1 - y⁻¹‖ ≤ (3 / 2 : ℝ) := by
    have ht := norm_sub_le (1 : ℂ) y⁻¹
    have hi : ‖y⁻¹‖ ≤ (1 / 2 : ℝ) := by
      simpa only [pow_one] using norm_inv_pow_le hy 1
    rw [norm_one] at ht
    linarith
  rw [heq, norm_mul, pow_add, pow_one, ← mul_assoc]
  exact mul_le_mul (by linarith) (norm_inv_pow_le hy i) (norm_nonneg _) (by norm_num)

private theorem card_fiber_of_injOn {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (he : Set.InjOn e (s : Set ι)) (j : ℕ) :
    (s.filter fun i => e i = j).card ≤ 1 := by
  classical
  rw [card_le_one_iff]
  intro x y hx hy
  exact he (mem_filter.mp hx).1 (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- Negative monomials whose gaps have pairwise distinct lower bounds at least `b`.
The gaps themselves may repeat. -/
private theorem outer_distinct_gap_bound {ι : Type*} (s : Finset ι) {y : ℂ}
    (hy : 2 ≤ ‖y‖) (b : ℕ) (gap baseline : ι → ℕ)
    (hgap : ∀ i ∈ s, baseline i ≤ gap i)
    (hmin : ∀ i ∈ s, b ≤ baseline i) (hinj : Set.InjOn baseline (s : Set ι)) :
    ‖∑ i ∈ s, y⁻¹ ^ gap i‖ ≤ 2 * (1 / 2 : ℝ) ^ b := by
  let idx (i : ι) := baseline i - b
  have hidx (i : ι) (hi : i ∈ s) : baseline i = b + idx i := by
    have := hmin i hi
    dsimp [idx]
    omega
  have hi : Set.InjOn idx (s : Set ι) := by
    intro x hx z hz he
    exact hinj hx hz (by rw [hidx x hx, hidx z hz, he])
  calc
    _ ≤ ∑ i ∈ s, ‖y⁻¹ ^ gap i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (1 / 2 : ℝ) ^ baseline i :=
      sum_le_sum fun i hi => (norm_inv_pow_le hy _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hgap i hi))
    _ = (1 / 2 : ℝ) ^ b * ∑ i ∈ s, (1 / 2 : ℝ) ^ idx i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [hidx i hi, pow_add]
    _ ≤ _ := by
      have hsum := sum_geom_le_of_card_fiber s idx (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num) 1 (card_fiber_of_injOn s idx hi)
      norm_num at hsum
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hsum (show 0 ≤ (1 / 2 : ℝ) ^ b by positivity)

/-- Non-leading positive monomials with even, positive gaps of multiplicity at most two. -/
private theorem outer_even_gap_bound {ι : Type*} (s : Finset ι) {y : ℂ}
    (hy : 2 ≤ ‖y‖) (gap : ι → ℕ)
    (hmin : ∀ i ∈ s, 2 ≤ gap i ∧ Even (gap i))
    (hf : ∀ j, (s.filter fun i => gap i = j).card ≤ 2) :
    ‖∑ i ∈ s, y⁻¹ ^ gap i‖ ≤ 2 / 3 := by
  let idx (i : ι) := gap i / 2 - 1
  have hidx (i : ι) (hi : i ∈ s) : gap i = 2 * (idx i + 1) := by
    obtain ⟨hm, r, hr⟩ := hmin i hi
    dsimp only [idx]
    omega
  have hf' (j : ℕ) : (s.filter fun i => idx i = j).card ≤ 2 := by
    refine (card_le_card (show s.filter (fun i => idx i = j) ⊆
      s.filter (fun i => gap i = 2 * (j + 1)) from ?_)).trans (hf _)
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, by rw [hidx i hi, he]⟩
  calc
    _ ≤ ∑ i ∈ s, ‖y⁻¹ ^ gap i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (1 / 2 : ℝ) ^ gap i :=
      sum_le_sum fun i _ => norm_inv_pow_le hy _
    _ = (1 / 4 : ℝ) * ∑ i ∈ s, (1 / 4 : ℝ) ^ idx i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [hidx i hi, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, pow_succ']
    _ ≤ _ := by
      have hsum := sum_geom_le_of_card_fiber s idx (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num) 2 hf'
      norm_num at hsum
      linarith

/-- Clique terms with nonnegative weights and a common lower gap. -/
theorem outer_weighted_bound {ι : Type*} (s : Finset ι) {y : ℂ} (hy : 2 ≤ ‖y‖)
    (g : ℕ) (hg : 1 ≤ g) (gap weight : ι → ℕ)
    (hgap : ∀ i ∈ s, g ≤ gap i) :
    ‖(y - 1) * ∑ i ∈ s, (weight i : ℂ) * y⁻¹ ^ gap i‖ ≤
      3 * ((∑ i ∈ s, weight i : ℕ) : ℝ) * (1 / 2 : ℝ) ^ g := by
  rw [mul_sum]
  push_cast
  calc
    _ ≤ ∑ i ∈ s, ‖(y - 1) * ((weight i : ℂ) * y⁻¹ ^ gap i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (weight i : ℝ) * (3 * (1 / 2 : ℝ) ^ g) := by
      apply sum_le_sum
      intro i hi
      rw [mul_left_comm, norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_shift_mul_inv_pow_le hy (hg.trans (hgap i hi))).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hgap i hi)
    _ = _ := by rw [← sum_mul]; ring


end RatherAnnulus

open scoped BigOperators
open Finset

namespace RatherAnnulus

private theorem norm_parts_lt {a b c : ℂ} {A B C : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C) (h : A + B + C < 1) :
    ‖a - b + c‖ < 1 := by
  have h₁ := norm_sub_le a b
  have h₂ := norm_add_le (a - b) c
  linarith

/-- Outer dominance from the positive exponents and bounds on the signed remainder.
The positive terms at the maximal exponent all have coefficient one. -/
theorem outer_nonzero_of_budgets {ι κ ν : Type*} (s : Finset ι) (t : Finset κ)
    (v : Finset ν) (pos : ι → ℕ) (neg : κ → ℕ) (clique w : ν → ℕ)
    (M : ℕ) (hM : ∃ i ∈ s, pos i = M)
    (hp : ∀ i ∈ s, pos i ≤ M) (hn : ∀ j ∈ t, neg j ≤ M)
    (hc : ∀ j ∈ v, clique j ≤ M)
    {y : ℂ} (hy : y ≠ 0) {A B C : ℝ} (hbudget : A + B + C < 1)
    (ha : ‖∑ i ∈ s.filter (fun i => pos i ≠ M), y⁻¹ ^ (M - pos i)‖ ≤ A)
    (hb : ‖∑ j ∈ t, y⁻¹ ^ (M - neg j)‖ ≤ B)
    (hc' : ‖(y - 1) * ∑ j ∈ v, (w j : ℂ) * y⁻¹ ^ (M - clique j)‖ ≤ C) :
    (∑ i ∈ s, y ^ pos i) - (∑ j ∈ t, y ^ neg j) +
      (y - 1) * ∑ j ∈ v, (w j : ℂ) * y ^ clique j ≠ 0 := by
  classical
  let a := ∑ i ∈ s.filter (fun i => pos i ≠ M), y⁻¹ ^ (M - pos i)
  let b := ∑ j ∈ t, y⁻¹ ^ (M - neg j)
  let c := (y - 1) * ∑ j ∈ v, (w j : ℂ) * y⁻¹ ^ (M - clique j)
  let m := (s.filter (fun i => pos i = M)).card
  have hm : 1 ≤ m := by
    obtain ⟨i, hi, he⟩ := hM
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
  have hrest : ‖a - b + c‖ < 1 := norm_parts_lt ha hb hc' hbudget
  have hmain : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast hm
  have hnonzero : (m : ℂ) + (a - b + c) ≠ 0 := by
    intro hzero
    have he : a - b + c = -(m : ℂ) := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hzero)
    rw [he, norm_neg] at hrest
    exact (not_lt_of_ge hmain) hrest
  have hpow (e : ℕ) (he : e ≤ M) : y ^ M * y⁻¹ ^ (M - e) = y ^ e := by
    have hpM : y ^ M = y ^ e * y ^ (M - e) := by rw [← pow_add, Nat.add_sub_of_le he]
    rw [hpM, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy, one_pow, mul_one]
  have hap : y ^ M * a = ∑ i ∈ s.filter (fun i => pos i ≠ M), y ^ pos i := by
    unfold a
    rw [mul_sum]
    exact sum_congr rfl fun i hi => hpow _ (hp i (mem_filter.mp hi).1)
  have hbp : y ^ M * b = ∑ j ∈ t, y ^ neg j := by
    unfold b
    rw [mul_sum]
    exact sum_congr rfl fun j hj => hpow _ (hn j hj)
  have hcp : y ^ M * c = (y - 1) * ∑ j ∈ v, (w j : ℂ) * y ^ clique j := by
    unfold c
    rw [mul_left_comm (y ^ M) (y - 1)]
    apply congrArg ((y - 1) * ·)
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [mul_left_comm, hpow _ (hc j hj)]
  have hmp : y ^ M * (m : ℂ) = ∑ i ∈ s.filter (fun i => pos i = M), y ^ pos i := by
    symm
    calc
      _ = ∑ i ∈ s.filter (fun i => pos i = M), y ^ M :=
        sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = y ^ M * (m : ℂ) := by simp [m, nsmul_eq_mul, mul_comm]
  have hsplit := sum_filter_add_sum_filter_not s (fun i => pos i = M) (fun i => y ^ pos i)
  have heq : y ^ M * ((m : ℂ) + (a - b + c)) =
      (∑ i ∈ s, y ^ pos i) - (∑ j ∈ t, y ^ neg j) +
        (y - 1) * ∑ j ∈ v, (w j : ℂ) * y ^ clique j := by
    simp only [mul_add, mul_sub, hmp, hap, hbp, hcp]
    rw [← add_assoc, ← add_sub_assoc, hsplit]
  rw [← heq]
  exact mul_ne_zero (pow_ne_zero _ hy) hnonzero

theorem positive_gap_bound_of_three {ι : Type*} (s : Finset ι) {y : ℂ}
    (hy : 2 ≤ ‖y‖) (gap : ι → ℕ) (hs : s.card ≤ 2)
    (hgap : ∀ i ∈ s, 2 ≤ gap i) :
    ‖∑ i ∈ s, y⁻¹ ^ gap i‖ ≤ 1 / 2 := by
  calc
    _ ≤ ∑ i ∈ s, ‖y⁻¹ ^ gap i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, (1 / 4 : ℝ) := by
      refine sum_le_sum fun i hi => (norm_inv_pow_le hy _).trans ?_
      calc
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hgap i hi)
        _ = _ := by norm_num
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have hs' : (s.card : ℝ) ≤ 2 := by exact_mod_cast hs
      linarith

/-- Standard outer estimate once the top exponents and their multiplicities are known. -/
theorem outer_nonzero_of_sparse_gaps {ι κ ν : Type*} (s : Finset ι) (t : Finset κ)
    (v : Finset ν) (pos : ι → ℕ) (neg : κ → ℕ) (clique w : ν → ℕ)
    (negBase : κ → ℕ) (M b : ℕ) (hb : 4 ≤ b)
    (hM : ∃ i ∈ s, pos i = M)
    (hp : ∀ i ∈ s, pos i ≤ M) (hn : ∀ j ∈ t, neg j ≤ M)
    (hclique : ∀ j ∈ v, clique j ≤ M)
    (hpos : ∀ i ∈ s, pos i ≠ M → 2 ≤ M - pos i ∧ Even (M - pos i))
    (hf : ∀ j, ((s.filter (fun i => pos i ≠ M)).filter
      (fun i => M - pos i = j)).card ≤ 2)
    (hneg : ∀ i ∈ t, b ≤ negBase i ∧ negBase i ≤ M - neg i)
    (hinj : Set.InjOn negBase (t : Set κ))
    (hgap : ∀ j ∈ v, 2 * b ≤ M - clique j)
    (hmass : ∑ j ∈ v, w j ≤ 2 * b)
    {y : ℂ} (hy : 2 ≤ ‖y‖) :
    (∑ i ∈ s, y ^ pos i) - (∑ j ∈ t, y ^ neg j) +
      (y - 1) * ∑ j ∈ v, (w j : ℂ) * y ^ clique j ≠ 0 := by
  have hy₀ : y ≠ 0 := by rintro rfl; norm_num at hy
  apply outer_nonzero_of_budgets s t v pos neg clique w M hM hp hn hclique hy₀
    (A := 2 / 3) (B := 1 / 8) (C := 3 / 32) (by norm_num)
  · exact outer_even_gap_bound _ hy _ (fun i hi =>
      hpos i (mem_filter.mp hi).1 (mem_filter.mp hi).2) hf
  · refine (outer_distinct_gap_bound t hy b _ negBase
        (fun i hi => (hneg i hi).2) (fun i hi => (hneg i hi).1) hinj).trans ?_
    have hbnd : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    linarith
  · refine (outer_weighted_bound v hy (2 * b) (by omega) _ w hgap).trans ?_
    have hmass' : (↑(∑ j ∈ v, w j) : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hmass
    have hdecay : (b : ℝ) * (1 / 2 : ℝ) ^ (2 * b) ≤ 1 / 64 := by
      have hsmall : (1 / 2 : ℝ) ^ b ≤ 1 / 16 := by
        calc
          _ ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
          _ = _ := by norm_num
      have hdecayHalf : (b : ℝ) * (1 / 2 : ℝ) ^ b ≤ 1 / 4 := half_decay hb
      rw [two_mul, pow_add, ← mul_assoc]
      nlinarith only [mul_le_mul hdecayHalf hsmall (by positivity : 0 ≤ (1 / 2 : ℝ) ^ b)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hh := mul_le_mul_of_nonneg_right hmass'
      (show 0 ≤ (1 / 2 : ℝ) ^ (2 * b) by positivity)
    linarith


end RatherAnnulus
