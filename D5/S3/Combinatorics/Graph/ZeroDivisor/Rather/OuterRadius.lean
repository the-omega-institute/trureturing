/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/OuterRadius
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/Rather/OuterRadius
   mirror-E: none(waiver:unbounded-prime-power-graph-family)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: The shifted independence expression is nonzero at complex norm at least two. -/
import D5.S3.Combinatorics.Graph.ZeroDivisor.Rather.OuterEstimate
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Data.Fin.VecNotation

/-!
The shifted independence expression is nonzero at complex norm at least two.
admission_basis: escape-witness
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace RatherAnnulus

/-- Strictly decreasing consecutive differences rule out three equal values.
This supplies the fiber bound in the estimate for the positive monomials. -/
private theorem card_fiber_le_two_of_decreasing_differences (f : ℕ → ℤ) (n : ℕ)
    (hs : StrictAntiOn (fun i => f (i + 1) - f i) (Set.Iio n)) (z : ℤ) :
    ((range (n + 1)).filter fun i => f i = z).card ≤ 2 := by
  classical
  let s := (range (n + 1)).filter fun i => f i = z
  change s.card ≤ 2
  by_contra! hcard
  have hsne : s.Nonempty := card_pos.mp (by omega)
  let a := s.min' hsne
  let c := s.max' hsne
  have ha : a ∈ s := min'_mem _ _
  have hc : c ∈ s := max'_mem _ _
  obtain ⟨b, hb, hbout⟩ := exists_mem_notMem_of_card_lt_card
    (t := s) (s := {a, c}) (lt_of_le_of_lt card_le_two hcard)
  have hab : a < b := lt_of_le_of_ne (min'_le _ _ hb) (fun h => hbout (by simp [← h]))
  have hbc : b < c := lt_of_le_of_ne (le_max' _ _ hb) (fun h => hbout (by simp [h]))
  have hfa : f a = z := (mem_filter.mp ha).2
  have hfb : f b = z := (mem_filter.mp hb).2
  have hfc : f c = z := (mem_filter.mp hc).2
  have hcn : c ≤ n := by have := mem_range.mp (mem_filter.mp hc).1; omega
  let delta (i : ℕ) := f (i + 1) - f i
  have hleft : delta (b - 1) ≤ 0 := by
    by_contra! h
    have hmono : StrictMonoOn f (Set.Icc a b) := by
      apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
      intro i _ hi hi'
      have hil : i ≤ b - 1 := by
        have hi'b := hi'.2
        change i + 1 ≤ b at hi'b
        omega
      have hge : delta (b - 1) ≤ delta i := hs.antitoneOn
        (show i < n by omega) (show b - 1 < n by omega) hil
      change f i < f (i + 1)
      change 0 < f (b - 1 + 1) - f (b - 1) at h
      dsimp only [delta] at hge
      omega
    have hj := hmono (a := a) (b := b) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    omega
  have hright : 0 ≤ delta b := by
    by_contra! h
    have hanti : StrictAntiOn f (Set.Icc b c) := by
      apply strictAntiOn_of_succ_lt Set.ordConnected_Icc
      intro i _ hi hi'
      have hbi : b ≤ i := hi.1
      have hii : i < c := by
        have hi'c := hi'.2
        change i + 1 ≤ c at hi'c
        omega
      have hle : delta i ≤ delta b := hs.antitoneOn
        (show b < n by omega) (show i < n by omega) hbi
      change f (i + 1) < f i
      dsimp only [delta] at *
      omega
    have hj := hanti (a := b) (b := c) ⟨le_rfl, hbc.le⟩ ⟨hbc.le, le_rfl⟩ hbc
    omega
  have hdrop : delta b < delta (b - 1) :=
    hs (show b - 1 < n by omega) (show b < n by omega) (by omega)
  omega


end RatherAnnulus

open scoped BigOperators
open Finset

namespace RatherAnnulus

private theorem norm_two_neg_terms {y : ℂ} (hy : 2 ≤ ‖y‖)
    {a b : ℕ} (ha : 4 ≤ a) (hb : 2 ≤ b) :
    ‖y⁻¹ ^ a + y⁻¹ ^ b‖ ≤ 5 / 16 := by
  have h₁ := (norm_inv_pow_le hy a).trans
    (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) ha)
  have h₂ := (norm_inv_pow_le hy b).trans
    (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hb)
  have h := norm_add_le (y⁻¹ ^ a) (y⁻¹ ^ b)
  norm_num only [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num,
    show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h₁ h₂
  linarith

/-- Three positive monomials, two negative monomials and weighted clique terms. -/
private theorem small_outer {ν : Type*} (v : Finset ν) (pos : Fin 3 → ℕ)
    (neg : Fin 2 → ℕ) (clique w : ν → ℕ)
    (heven : ∀ i, Even (pos i)) (hgap₀ : neg 0 + 4 ≤ pos 1)
    (hgap₁ : neg 1 + 2 ≤ pos 2) (g : ℕ) (hg : 1 ≤ g)
    (hclique : ∀ j ∈ v, clique j + g ≤ pos 2)
    (hmass : (1 / 2 : ℝ) + 5 / 16 + 3 * ↑(∑ j ∈ v, w j) * (1 / 2) ^ g < 1)
    {y : ℂ} (hy : 2 ≤ ‖y‖) :
    (∑ i, y ^ pos i) - (∑ i, y ^ neg i) +
      (y - 1) * ∑ j ∈ v, (w j : ℂ) * y ^ clique j ≠ 0 := by
  classical
  let M := univ.sup pos
  have hM : ∃ i ∈ (univ : Finset (Fin 3)), pos i = M := by
    obtain ⟨i, hi, he⟩ := exists_mem_eq_sup univ
      (univ_nonempty : (univ : Finset (Fin 3)).Nonempty) pos
    exact ⟨i, hi, he.symm⟩
  have hpos (i : Fin 3) : pos i ≤ M := le_sup (mem_univ i)
  have hN (i : Fin 2) : neg i ≤ M := by
    fin_cases i
    · exact (Nat.le_add_right _ _).trans (hgap₀.trans (hpos 1))
    · exact (Nat.le_add_right _ _).trans (hgap₁.trans (hpos 2))
  have hcli (j : ν) (hj : j ∈ v) : g ≤ M - clique j := by
    have := (hclique j hj).trans (hpos 2)
    omega
  have hy₀ : y ≠ 0 := by rintro rfl; norm_num at hy
  apply outer_nonzero_of_budgets univ univ v pos neg clique w M hM
    (fun i _ => hpos i) (fun i _ => hN i) (fun j hj => by have := hcli j hj; omega)
    hy₀ hmass
  · apply positive_gap_bound_of_three _ hy
    · have hcard := card_filter_add_card_filter_not
        (s := (univ : Finset (Fin 3))) (p := fun i => pos i = M)
      have hm : 0 < (univ.filter (fun i => pos i = M)).card := by
        obtain ⟨i, hi, he⟩ := hM
        exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
      simp only [card_univ, Fintype.card_fin] at hcard
      change (univ.filter (fun i => ¬pos i = M)).card ≤ 2
      omega
    · intro i hi
      have hne := (mem_filter.mp hi).2
      obtain ⟨j, _, hj⟩ := hM
      obtain ⟨a, ha⟩ := heven i
      obtain ⟨b, hb⟩ := heven j
      have := hpos i
      omega
  · rw [Fin.sum_univ_two]
    apply norm_two_neg_terms hy
    · have := hpos 1
      omega
    · have := hpos 2
      omega
  · exact outer_weighted_bound v hy g hg _ w hcli

private theorem two_three_formula (q : ℕ) (y : ℂ) :
    shifted 2 q 3 y =
      (∑ i : Fin 3, y ^ (![4 * (q - 1), 3 * (q - 1) + 4, 2 * (q - 1) + 6] : Fin 3 → ℕ) i) -
      (∑ i : Fin 2, y ^ (![3 * (q - 1), 2 * (q - 1) + 4] : Fin 2 → ℕ) i) +
      (y - 1) * ∑ _i ∈ ({2} : Finset ℕ), ((1 : ℕ) : ℂ) * y ^ 4 := by
  simp [shifted, c, u, b, f, l, t, start, k, sum_range_succ, Fin.sum_univ_succ,
    show Ico 2 3 = {2} by decide, Nat.mul_comm, Nat.add_comm, sub_mul, ← pow_add]
  ring

/-- The full outer bound for the exceptional height-three family. -/
private theorem shifted_two_three_nonzero_outer {q : ℕ} (hq : q.Prime) (hq₂ : 2 < q)
    {y : ℂ} (hy : 2 ≤ ‖y‖) : shifted 2 q 3 y ≠ 0 := by
  rw [two_three_formula]
  apply small_outer {2}
    ![4 * (q - 1), 3 * (q - 1) + 4, 2 * (q - 1) + 6]
    ![3 * (q - 1), 2 * (q - 1) + 4] (fun _ => 4) (fun _ => 1)
    (g := 6) _ _ _ (by decide) _ _ hy
  · intro i
    obtain ⟨r, hr⟩ := hq.odd_of_ne_two (by omega)
    fin_cases i
    · exact ⟨4 * r, by change 4 * (q - 1) = _; omega⟩
    · exact ⟨3 * r + 2, by change 3 * (q - 1) + 4 = _; omega⟩
    · exact ⟨2 * r + 3, by change 2 * (q - 1) + 6 = _; omega⟩
  · simp
  · simp
  · intro j _
    simp
    omega
  · norm_num

private theorem two_four_formula (q : ℕ) (y : ℂ) :
    shifted 2 q 4 y =
      (∑ i : Fin 3, y ^ (![8 * (q - 1), 7 * (q - 1) + 8, 6 * (q - 1) + 12] : Fin 3 → ℕ) i) -
      (∑ i : Fin 2, y ^ (![7 * (q - 1), 6 * (q - 1) + 8] : Fin 2 → ℕ) i) +
      (y - 1) * ∑ i : Fin 2,
        (((![2, 1] : Fin 2 → ℕ) i : ℕ) : ℂ) *
          y ^ (![4 * (q - 1) + 12, 8] : Fin 2 → ℕ) i := by
  simp [shifted, c, u, b, f, l, t, start, k, sum_range_succ, Fin.sum_univ_succ,
    show Ico 2 4 = {2, 3} by decide, Nat.mul_comm, Nat.add_comm, sub_mul, ← pow_add]
  ring

/-- The outer bound at height four for the odd primes at least five. -/
private theorem shifted_two_four_nonzero_outer_large_q {q : ℕ} (hq : q.Prime) (hq₅ : 5 ≤ q)
    {y : ℂ} (hy : 2 ≤ ‖y‖) : shifted 2 q 4 y ≠ 0 := by
  rw [two_four_formula]
  apply small_outer univ
    ![8 * (q - 1), 7 * (q - 1) + 8, 6 * (q - 1) + 12]
    ![7 * (q - 1), 6 * (q - 1) + 8] ![4 * (q - 1) + 12, 8] ![2, 1]
    (g := 8) _ _ _ (by decide) _ _ hy
  · intro i
    obtain ⟨r, hr⟩ := hq.odd_of_ne_two (by omega)
    fin_cases i
    · exact ⟨8 * r, by change 8 * (q - 1) = _; omega⟩
    · exact ⟨7 * r + 4, by change 7 * (q - 1) + 8 = _; omega⟩
    · exact ⟨6 * r + 6, by change 6 * (q - 1) + 12 = _; omega⟩
  · simp
  · simp
  · intro j _
    fin_cases j <;> simp <;> omega
  · norm_num [Fin.sum_univ_two]

/-- The (p=2, q=3, h=4) outer case, with the individual positive gaps. -/
private theorem shifted_two_three_four_nonzero_outer {y : ℂ} (hy : 2 ≤ ‖y‖) :
    shifted 2 3 4 y ≠ 0 := by
  rw [two_four_formula]
  have hy₀ : y ≠ 0 := by rintro rfl; norm_num at hy
  apply outer_nonzero_of_budgets univ univ univ
    (![16, 22, 24] : Fin 3 → ℕ) (![14, 20] : Fin 2 → ℕ)
    (![20, 8] : Fin 2 → ℕ) (![2, 1] : Fin 2 → ℕ) 24
    ⟨2, mem_univ _, rfl⟩ (by decide) (by decide) (by decide) hy₀
    (A := 1 / 4 + 1 / 256) (B := 1 / 16 + 1 / 1024) (C := 9 / 16)
    (by norm_num)
  · rw [show ((univ : Finset (Fin 3)).filter (fun i => (![16, 22, 24] : Fin 3 → ℕ) i ≠ 24))
        = {0, 1} by decide]
    rw [sum_insert (show (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) by decide), sum_singleton]
    have h := norm_add_le (y⁻¹ ^ 8) (y⁻¹ ^ 2)
    have h₁ := norm_inv_pow_le hy 8
    have h₂ := norm_inv_pow_le hy 2
    norm_num only [show (1 / 2 : ℝ) ^ 8 = 1 / 256 by norm_num,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h₁ h₂
    change ‖y⁻¹ ^ 8 + y⁻¹ ^ 2‖ ≤ _
    linarith
  · rw [Fin.sum_univ_two]
    change ‖y⁻¹ ^ 10 + y⁻¹ ^ 4‖ ≤ _
    have h := norm_add_le (y⁻¹ ^ 10) (y⁻¹ ^ 4)
    have h₁ := norm_inv_pow_le hy 10
    have h₂ := norm_inv_pow_le hy 4
    norm_num only [show (1 / 2 : ℝ) ^ 10 = 1 / 1024 by norm_num,
      show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num] at h₁ h₂
    linarith
  · have hb := outer_weighted_bound (univ : Finset (Fin 2)) hy 4 (by decide)
      (fun j => 24 - (![20, 8] : Fin 2 → ℕ) j) (![2, 1] : Fin 2 → ℕ)
      (by decide)
    exact hb.trans (by norm_num [Fin.sum_univ_two])


end RatherAnnulus

open Finset

namespace RatherAnnulus

/-- The sequence of positive exponents is C, D₀, …, Dₖ. -/
private def outerPos (p q h : ℕ) : ℕ → ℕ
  | 0 => c p q h
  | j + 1 => b p h j + f p q h j

private theorem outerPos_succ_int {p q h j : ℕ} (hp : 2 ≤ p) (hj : j ≤ h - 1)
    (hh : 1 ≤ h) :
    (outerPos p q h (j + 1) : ℤ) =
      (c p q h : ℤ) + (p : ℤ) ^ h -
        ((q - 1 : ℕ) : ℤ) * (p : ℤ) ^ j - (p : ℤ) ^ (h - 1 - j) := by
  have hjpow : p ^ j ≤ p ^ (h - 1) := Nat.pow_le_pow_right (by omega) hj
  have hhp : p ^ (h - j) ≤ p ^ h := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : (p : ℤ) ^ (h - j) = (p : ℤ) ^ (h - 1 - j) * p := by
    rw [← pow_succ, show h - 1 - j + 1 = h - j by omega]
  simp only [outerPos, b, f, t, c, u, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, Nat.cast_sub hhp,
    Nat.cast_sub hjpow, hpow]
  ring

private theorem outerPos_first_diff {p q h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h) :
    (outerPos p q h 1 : ℤ) - (outerPos p q h 0 : ℤ) =
      ((p : ℤ) - 1) * (p : ℤ) ^ (h - 1) - ((q - 1 : ℕ) : ℤ) := by
  change (outerPos p q h (0 + 1) : ℤ) - (c p q h : ℤ) = _
  rw [outerPos_succ_int hp (Nat.zero_le _) hh]
  rw [Nat.sub_zero, pow_zero, show (p : ℤ) ^ h = (p : ℤ) ^ (h - 1) * p by
    rw [← pow_succ, Nat.sub_add_cancel hh]]
  ring

private theorem outerPos_diff {p q h j : ℕ} (hp : 2 ≤ p) (hj : j + 1 ≤ h - 1) :
    (outerPos p q h (j + 1 + 1) : ℤ) - (outerPos p q h (j + 1) : ℤ) =
      ((p : ℤ) - 1) * ((p : ℤ) ^ (h - 1 - (j + 1)) -
        ((q - 1 : ℕ) : ℤ) * (p : ℤ) ^ j) := by
  rw [outerPos_succ_int hp hj (by omega), outerPos_succ_int hp (by omega) (by omega)]
  rw [show (p : ℤ) ^ (h - 1 - j) = (p : ℤ) ^ (h - 1 - (j + 1)) * p by
    rw [← pow_succ, show h - 1 - (j + 1) + 1 = h - 1 - j by omega], pow_succ (p : ℤ) j]
  ring

private theorem outerPos_decreasing_differences {p q h : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hh : 3 ≤ h) :
    StrictAntiOn (fun i => (outerPos p q h (i + 1) : ℤ) - (outerPos p q h i : ℤ))
      (Set.Iio (start h)) := by
  apply strictAntiOn_of_succ_lt Set.ordConnected_Iio
  intro i _ _ hi
  have hi' : i + 1 < start h := hi
  have hi'' : i + 1 ≤ h - 1 := by unfold start k at hi'; omega
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hqZ : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by
    exact_mod_cast (show 0 < q - 1 by omega)
  have hpp : (0 : ℤ) < (p : ℤ) - 1 := by omega
  cases i with
  | zero =>
    change (outerPos p q h (0 + 1 + 1) : ℤ) - outerPos p q h (0 + 1) <
      (outerPos p q h 1 : ℤ) - outerPos p q h 0
    rw [outerPos_diff hp hi'', outerPos_first_diff hp (by omega)]
    simp only [Nat.zero_add, pow_zero, mul_one]
    rw [show h - 1 - 1 = h - 2 by omega]
    rw [show (p : ℤ) ^ (h - 1) = (p : ℤ) ^ (h - 2) * p by
      rw [← pow_succ, show h - 2 + 1 = h - 1 by omega]]
    have hpositive : 0 < ((p : ℤ) - 1) ^ 2 * (p : ℤ) ^ (h - 2) :=
      mul_pos (pow_pos hpp _) (pow_pos (by omega) _)
    have hnonneg : 0 ≤ ((p : ℤ) - 2) * ((q - 1 : ℕ) : ℤ) :=
      mul_nonneg (by omega) hqZ.le
    nlinarith only [hpositive, hnonneg]
  | succ j =>
    change (outerPos p q h (j + 1 + 1 + 1) : ℤ) - outerPos p q h (j + 1 + 1) <
      (outerPos p q h (j + 1 + 1) : ℤ) - outerPos p q h (j + 1)
    rw [outerPos_diff hp hi'', outerPos_diff hp (show j + 1 ≤ h - 1 by omega)]
    apply mul_lt_mul_of_pos_left _ hpp
    apply sub_lt_sub
    · exact pow_lt_pow_right₀ (by omega) (by omega)
    · exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by omega) (by omega)) hqZ

private theorem outerPos_even {p q h i : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hh : 3 ≤ h) (hi : i ∈ range (start h + 1)) :
    Even (outerPos p q h i) := by
  have hp₂ := hp.two_le
  have hqeven : Even (q - 1) := by
    obtain ⟨m, hm⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨m, by omega⟩
  cases i with
  | zero => exact hqeven.mul_right _
  | succ j =>
    have hj : j ≤ k h := by
      have := mem_range.mp hi
      unfold start at this
      omega
    have hj' : j < h - 1 := by unfold k at hj; omega
    have hsub : p ^ (h - j) ≤ p ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    change Even (b p h j + f p q h j)
    have ht : Even (t p q h j) := hqeven.mul_right _
    unfold f
    by_cases hpTwo : p = 2
    · have hEven : Even p := by simp [hpTwo]
      have hB : Even (b p h j) := (hEven.pow_of_ne_zero (by omega : h - 1 - j ≠ 0)).mul_left _
      have hF : Even (p ^ h - p ^ (h - j)) :=
        (Nat.even_sub hsub).2
          ⟨fun _ => hEven.pow_of_ne_zero (by omega), fun _ => hEven.pow_of_ne_zero (by omega)⟩
      exact hB.add (hF.add ht)
    · have hOdd := hp.odd_of_ne_two hpTwo
      have hpEven : Even (p - 1) := by
        obtain ⟨m, hm⟩ := hOdd
        exact ⟨m, by omega⟩
      have hB : Even (b p h j) := hpEven.mul_right _
      have hF : Even (p ^ h - p ^ (h - j)) := Nat.Odd.sub_odd hOdd.pow hOdd.pow
      exact hB.add (hF.add ht)

private theorem cliqueExponent_int {p q h j : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hj : j ≤ h - 1) :
    (l p q h j : ℤ) =
      (c p q h : ℤ) + (p : ℤ) ^ h - (q : ℤ) * (p : ℤ) ^ j := by
  have hjpow : p ^ j ≤ p ^ (h - 1) := Nat.pow_le_pow_right (by omega) hj
  have hjpow' : p ^ j ≤ p ^ h := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [l, c, t, u, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hjpow, Nat.cast_sub hjpow', Nat.cast_sub hq, Nat.cast_one]
  ring

private theorem clique_gap {p q h M j : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hh : 3 ≤ h)
    (hM : outerPos p q h (start h) ≤ M) (hj : j ∈ Ico (start h) h) :
    2 * ((p - 1) * p ^ k h) + l p q h j ≤ M := by
  have hs := (mem_Ico.mp hj).1
  have hj' := (mem_Ico.mp hj).2
  have hk : k h ≤ h - 1 := by unfold k; omega
  have hkt : h - 1 - k h ≤ start h := by unfold start k; omega
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hqZ : (2 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by
    exact_mod_cast (show 2 ≤ q - 1 by omega)
  have hqEq : (q : ℤ) = ((q - 1 : ℕ) : ℤ) + 1 := by omega
  have htop : (l p q h j : ℤ) ≤ (l p q h (start h) : ℤ) := by
    rw [cliqueExponent_int (j := j) hp (by omega) (by omega),
      cliqueExponent_int (j := start h) hp (by omega) (by omega)]
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left
      ((pow_right_strictMono₀ (by omega : (1 : ℤ) < p)).monotone hs) (by omega)
  have hpow : (p : ℤ) ^ (h - 1 - k h) ≤ (p : ℤ) ^ start h :=
    (pow_right_strictMono₀ (by omega : (1 : ℤ) < p)).monotone hkt
  have hmul : 2 * (((p : ℤ) - 1) * (p : ℤ) ^ k h) ≤
      ((q - 1 : ℕ) : ℤ) * (((p : ℤ) - 1) * (p : ℤ) ^ k h) :=
    mul_le_mul_of_nonneg_right hqZ (mul_nonneg (by omega) (pow_nonneg (by omega) _))
  have hdifference : (outerPos p q h (start h) : ℤ) - (l p q h (start h) : ℤ) =
      ((q - 1 : ℕ) : ℤ) * (((p : ℤ) - 1) * (p : ℤ) ^ k h) +
        (p : ℤ) ^ start h - (p : ℤ) ^ (h - 1 - k h) := by
    rw [cliqueExponent_int (j := start h) hp (by omega) (by omega)]
    unfold start
    rw [outerPos_succ_int hp hk (by omega), pow_succ, hqEq]
    ring
  have hMZ : (outerPos p q h (start h) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hbound : 2 * (((p : ℤ) - 1) * (p : ℤ) ^ k h) + (l p q h j : ℤ) ≤ (M : ℤ) := by
    linarith only [hmul, hdifference, hpow, htop, hMZ]
  exact_mod_cast (show (↑(2 * ((p - 1) * p ^ k h) + l p q h j) : ℤ) ≤ (M : ℤ) by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] using hbound)

private theorem clique_mass {p h : ℕ} (hp : 2 ≤ p) (hh : 3 ≤ h) :
    ∑ j ∈ Ico (start h) h, b p h j ≤ 2 * ((p - 1) * p ^ k h) := by
  have hs : start h ≤ h := by unfold start k; omega
  have hk : h - start h ≤ start h := by unfold start k; omega
  rw [sum_layer_weights (by omega) hs le_rfl, Nat.sub_self, pow_zero]
  calc
    _ ≤ p ^ (h - start h) := Nat.sub_le _ _
    _ ≤ p ^ start h := Nat.pow_le_pow_right (by omega) hk
    _ = p * p ^ k h := by rw [start, pow_succ']
    _ ≤ (2 * (p - 1)) * p ^ k h := Nat.mul_le_mul_right _ (by omega)
    _ = _ := Nat.mul_assoc _ _ _

private theorem shifted_nonzero_outer_generic {p q h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hh : 3 ≤ h) (hbase : 4 ≤ (p - 1) * p ^ k h)
    {y : ℂ} (hy : 2 ≤ ‖y‖) : shifted p q h y ≠ 0 := by
  let s := range (start h + 1)
  let low := range (start h)
  let high := Ico (start h) h
  let pos := outerPos p q h
  let base := (p - 1) * p ^ k h
  let exponents := s.image pos
  have hexponents : exponents.Nonempty := ⟨pos 0, mem_image_of_mem _ (mem_range.mpr (by omega))⟩
  let M := exponents.max' hexponents
  have hM : ∃ i ∈ s, pos i = M := mem_image.mp (max'_mem exponents hexponents)
  have hmax : ∀ i ∈ s, pos i ≤ M := fun i hi =>
    le_max' exponents _ (mem_image_of_mem _ hi)
  have hp₂ := hp.two_le
  have hlow : ∀ j ∈ low, j ≤ k h := by
    intro j hj
    have hj' := mem_range.mp hj
    unfold start at hj'
    omega
  have hlowMax : ∀ j ∈ low, b p h j + f p q h j ≤ M := by
    intro j hj
    have hj' := mem_range.mp hj
    exact hmax (j + 1) (mem_range.mpr (by omega))
  have hgap : ∀ j ∈ high, 2 * base + l p q h j ≤ M := by
    intro j hj
    exact clique_gap hp₂ hpq hh (hmax (start h) (mem_range.mpr (by omega))) hj
  have hMeven : Even M := by
    obtain ⟨i, hi, he⟩ := hM
    rw [← he]
    exact outerPos_even hp hq hpq hh hi
  have hsplit :
      shifted p q h y =
        (∑ i ∈ s, y ^ pos i) - (∑ j ∈ low, y ^ f p q h j) +
          (y - 1) * ∑ j ∈ high, (b p h j : ℂ) * y ^ l p q h j := by
    simp only [shifted, s, low, high, pos]
    rw [sum_range_succ' (fun i => y ^ outerPos p q h i) (start h)]
    simp only [outerPos, sub_mul, one_mul, ← pow_add, sum_sub_distrib]
    ring
  rw [hsplit]
  apply outer_nonzero_of_sparse_gaps s low high pos (f p q h) (l p q h) (b p h)
    (b p h) M base hbase hM hmax _ _ _ _ _ _ _ (clique_mass hp₂ hh) hy
  · intro j hj
    have := hlowMax j hj
    omega
  · intro j hj
    have := hgap j hj
    omega
  · intro i hi hne
    have hle := hmax i hi
    have hEven := (Nat.even_sub hle).2
      ⟨fun _ => outerPos_even hp hq hpq hh hi, fun _ => hMeven⟩
    exact ⟨Nat.one_lt_of_ne_zero_of_even (by omega) hEven, hEven⟩
  · intro gap
    refine (card_le_card (t := s.filter (fun i => (pos i : ℤ) = (M : ℤ) - (gap : ℤ))) ?_).trans
      (card_fiber_le_two_of_decreasing_differences (fun i => (pos i : ℤ)) (start h)
        (outerPos_decreasing_differences hp₂ hpq hh) _)
    intro i hi
    obtain ⟨hin, hEq⟩ := mem_filter.mp hi
    have his := (mem_filter.mp hin).1
    have hle := hmax i his
    refine mem_filter.mpr ⟨his, ?_⟩
    have hsum : pos i + gap = M := by omega
    have hsumZ : (pos i : ℤ) + (gap : ℤ) = (M : ℤ) := by exact_mod_cast hsum
    omega
  · intro j hj
    have hk := hlow j hj
    have he : k h ≤ h - 1 - j := by
      have hk' := hk
      unfold k at hk' ⊢
      omega
    refine ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he), ?_⟩
    have := hlowMax j hj
    omega
  · intro i hi j hj he
    have he' := Nat.pow_right_injective hp₂
      (mul_left_cancel₀ (show p - 1 ≠ 0 by omega) (show b p h i = b p h j from he))
    have hi' := hlow i hi
    have hj' := hlow j hj
    have hk : k h ≤ h - 1 := by unfold k; omega
    omega
  · intro j hj
    have := hgap j hj
    omega

/-- The shifted sparse expression has no zero in the closed outer region. -/
theorem shifted_nonzero_outer {p q h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hh : 3 ≤ h) {y : ℂ} (hy : 2 ≤ ‖y‖) :
    shifted p q h y ≠ 0 := by
  by_cases hbase : 4 ≤ (p - 1) * p ^ k h
  · exact shifted_nonzero_outer_generic hp hq hpq hh hbase hy
  have hp₂ := hp.two_le
  have hk : 1 ≤ k h := by unfold k; omega
  have hpTwo : p = 2 := by
    by_contra hne
    have hpow : p ≤ p ^ k h := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (show 0 < p by omega) hk)
    have hbound := Nat.mul_le_mul (show 2 ≤ p - 1 by omega) (show 3 ≤ p ^ k h by omega)
    omega
  subst p
  have hkSmall : k h < 2 := by
    by_contra! hkLarge
    have hpow : 2 ^ 2 ≤ 2 ^ k h := Nat.pow_le_pow_right (by decide) hkLarge
    norm_num at hbase hpow
    omega
  have hcases : h = 3 ∨ h = 4 := by unfold k at hk hkSmall; omega
  rcases hcases with rfl | rfl
  · exact shifted_two_three_nonzero_outer hq hpq hy
  · by_cases hq₅ : 5 ≤ q
    · exact shifted_two_four_nonzero_outer_large_q hq hq₅ hy
    · have hq₃ : q = 3 := by
        obtain ⟨m, hm⟩ := hq.odd_of_ne_two (by omega)
        omega
      subst q
      exact shifted_two_three_four_nonzero_outer hy


end RatherAnnulus
