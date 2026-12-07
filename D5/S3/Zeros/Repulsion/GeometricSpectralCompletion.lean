/- GID: D5/S3/Zeros/Repulsion/GeometricSpectralCompletion
   generality: G
   mirror-B: D5/B/S3/Zeros/Repulsion/GeometricSpectralCompletion
   mirror-E: none(waiver:abstract-spectral-completion)
   anchors: []
   utility: none
   digest: Target-avoiding infinite spectral completions have exact mass and uniform tails. -/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
An abstract critical-line conjugate pair of squared ordinate s contributes
1/(s+1/4) to the first-Li mass and 2/(s+1/4) to reciprocal square mass.
Geometric weights provide an infinite locally finite completion. Two
disjoint geometric families allow a prescribed target pair to be avoided.
This construction makes no assertion that the support consists of zeta zeros.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Zeros.Repulsion.GeometricSpectralCompletion

open Filter
open scoped Topology BigOperators

private def weight (r : ℝ) (D n : ℕ) : ℝ :=
  r / D * (((D : ℝ) - 1) / D) ^ n

private theorem ratio_bounds (D : ℕ) (hD : 2 ≤ D) :
    0 < ((D : ℝ) - 1) / D ∧ ((D : ℝ) - 1) / D < 1 := by
  have hd : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  constructor
  · exact div_pos (by linarith) (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith)

private theorem weight_pos (r : ℝ) (D : ℕ) (hr : 0 < r) (hD : 2 ≤ D) (n : ℕ) :
    0 < weight r D n :=
  mul_pos (div_pos hr (by exact_mod_cast (show 0 < D by omega)))
    (pow_pos (ratio_bounds D hD).1 n)

private theorem weight_anti (r : ℝ) (D : ℕ) (hr : 0 < r) (hD : 2 ≤ D) :
    StrictAnti (weight r D) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have he : weight r D (n+1) = weight r D n * (((D : ℝ)-1)/D) := by
    simp only [weight, pow_succ]
    ring
  rw [he]
  exact mul_lt_of_lt_one_right (weight_pos r D hr hD n) (ratio_bounds D hD).2

private theorem weight_sum (r : ℝ) (D : ℕ) (hD : 2 ≤ D) :
    HasSum (weight r D) r := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hden : 1 - ((D : ℝ)-1)/D = (D : ℝ)⁻¹ := by
    field_simp
    ring
  have hval : r / D * (1 - ((D : ℝ)-1)/D)⁻¹ = r := by
    rw [hden, inv_inv, div_mul_cancel₀ r hd]
  change HasSum (fun n : ℕ => r / D * (((D : ℝ)-1)/D)^n) r
  simpa only [hval] using
    (hasSum_geometric_of_lt_one (ratio_bounds D hD).1.le
      (ratio_bounds D hD).2).mul_left (r / D)

private theorem weight_small (r : ℝ) (D : ℕ) (hD : 2 ≤ D)
    (x : ℝ) (hx : 0 < x) : ∃ n, weight r D n < x := by
  have ht : Tendsto (weight r D) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => r / D * (((D : ℝ)-1)/D)^n) atTop (𝓝 0)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_bounds D hD).1.le
        (ratio_bounds D hD).2).const_mul (r / D)
  exact (ht.eventually (eventually_lt_nhds hx)).exists

private theorem weight_tail (r : ℝ) (D : ℕ) (hr : 0 < r) (hD : 2 ≤ D)
    (x : ℝ) (hx : 0 < x) :
    Summable (fun n => if weight r D n < x then weight r D n else 0) ∧
      (∑' n, if weight r D n < x then weight r D n else 0) < D * x := by
  classical
  have hex := weight_small r D hD x hx
  let j := Nat.find hex
  have hj : weight r D j < x := Nat.find_spec hex
  let g : ℕ → ℝ := fun n => if weight r D n < x then weight r D n else 0
  have hbefore : ∑ n ∈ Finset.range j, g n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact ite_eq_right (Nat.find_min hex (Finset.mem_range.mp hn))
  have hafter (n : ℕ) : g (n+j) = weight r D (n+j) := by
    exact ite_eq_left ((weight_anti r D hr hD).antitone (by omega) |>.trans_lt hj)
  have hshift : HasSum (fun n => g (n+j)) (D * weight r D j) := by
    have h := (weight_sum r D hD).mul_left ((((D : ℝ)-1)/D)^j)
    convert h using 1
    · funext n
      rw [hafter]
      simp only [weight, pow_add]
      ring
    · dsimp [weight]
      have hd : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
      field_simp
  have hfull : HasSum g (D * weight r D j) := by
    simpa only [hbefore, zero_add] using hshift.sum_range_add
  refine ⟨hfull.summable, ?_⟩
  rw [hfull.tsum_eq]
  exact mul_lt_mul_of_pos_left hj (by exact_mod_cast (show 0 < D by omega))

private theorem weight_closed (r : ℝ) (D : ℕ) (hD : 2 ≤ D) (n : ℕ) :
    weight r D n = r * ((D-1 : ℕ) : ℝ)^n / (D : ℝ)^(n+1) := by
  rw [weight, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one, div_pow, pow_succ]
  ring

private theorem disjoint_weights (r : ℝ) (N : ℕ) (hr : 0 < r)
    (hN : 2 ≤ N) (i j : ℕ) :
    weight r N i ≠ weight r (N+1) j := by
  intro he
  rw [weight_closed r N (by omega) i,
    weight_closed r (N+1) (by omega) j] at he
  have heq : ((N-1 : ℕ) : ℝ)^i / (N : ℝ)^(i+1) =
      ((N+1-1 : ℕ) : ℝ)^j / ((N+1 : ℕ) : ℝ)^(j+1) := by
    apply mul_left_cancel₀ (ne_of_gt hr)
    simpa only [mul_div_assoc] using he
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcross := (div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ hm)).mp heq
  have hnat : (N-1)^i * (N+1)^(j+1) = (N+1-1)^j * N^(i+1) := by
    exact_mod_cast hcross
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hright : Even ((N+1-1)^j * N^(i+1)) :=
      (hEven.pow_of_ne_zero (by omega)).mul_left _
    obtain ⟨k, hk⟩ := hEven
    have hmOdd : Odd (N-1) := ⟨k-1, by omega⟩
    have hpOdd : Odd (N+1) := ⟨k, by omega⟩
    have hleft : Odd ((N-1)^i * (N+1)^(j+1)) := hmOdd.pow.mul hpOdd.pow
    rw [← hnat] at hright
    exact (Nat.not_even_iff_odd.mpr hleft) hright
  · have hmEven : Even (N+1) := by
      rcases hOdd with ⟨k, hk⟩
      exact ⟨k+1, by omega⟩
    have heven : Even ((N-1)^i * (N+1)^(j+1)) :=
      (hmEven.pow_of_ne_zero (by omega)).mul_left _
    have hod : Odd ((N+1-1)^j * N^(i+1)) := by
      simpa only [Nat.add_sub_cancel] using hOdd.pow.mul hOdd.pow
    rw [← hnat] at hod
    exact (Nat.not_even_iff_odd.mpr hod) heven

/-- A common infinite simple-pair support with exact mass, target avoidance,
local finiteness and a strict tail bound at every positive squared-height cutoff. -/
theorem exists_completion (r H b : ℝ) (N : ℕ) (hr : 0 < r) (hH : 0 ≤ H)
    (hN : 2 ≤ N) (hstart : r / N < 1 / (H + 1 / 4)) :
    ∃ s : ℕ → ℝ,
      (∀ n, H < s n ∧ s n ≠ b) ∧ StrictMono s ∧
      (∀ X : ℝ, {n | s n ≤ X}.Finite) ∧
      HasSum (fun n => 1 / (s n+1/4)) r ∧
      ∀ K : ℝ, 0 < K →
        Summable (fun n => if K < s n then 2 / (s n+1/4) else 0) ∧
        (∑' n, if K < s n then 2 / (s n+1/4) else 0) <
          2 * (N+1) / (K+1/4) := by
  classical
  let ordinate (D n : ℕ) : ℝ := 1 / weight r D n - 1/4
  have hav : ∃ D : ℕ, 2 ≤ D ∧ N ≤ D ∧ D ≤ N+1 ∧ ∀ n, ordinate D n ≠ b := by
    by_cases ha : ∀ n, ordinate N n ≠ b
    · exact ⟨N, by omega, le_rfl, by omega, ha⟩
    · push Not at ha
      obtain ⟨i, hi⟩ := ha
      refine ⟨N+1, by omega, by omega, le_rfl, ?_⟩
      intro j hj
      apply disjoint_weights r N hr hN i j
      apply inv_injective
      simp only [ordinate, one_div] at hi hj
      linarith
  obtain ⟨D, hD, hND, hDN, havoid⟩ := hav
  have hwpos := weight_pos r D hr hD
  have hwanti := weight_anti r D hr hD
  have hinv (n : ℕ) : 1 / (ordinate D n+1/4) = weight r D n := by
    simp only [ordinate, sub_add_cancel, one_div, inv_inv]
  have hlow (n : ℕ) : H < ordinate D n := by
    have hle : weight r D n ≤ r / N := by
      calc
        weight r D n ≤ weight r D 0 := hwanti.antitone (Nat.zero_le _)
        _ = r / D := by simp [weight]
        _ ≤ r / N := div_le_div_of_nonneg_left hr.le
          (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hND)
    have hh : 0 < H+1/4 := by linarith
    have hlt := hle.trans_lt hstart
    have he := (lt_div_iff₀ hh).mp hlt
    have hi : H+1/4 < 1 / weight r D n :=
      (lt_div_iff₀ (hwpos n)).mpr (by simpa only [mul_comm] using he)
    dsimp [ordinate]
    linarith
  have hmono : StrictMono (ordinate D) := by
    intro i j hij
    have ht := (one_div_lt_one_div_of_lt (hwpos j) (hwanti hij))
    dsimp [ordinate]
    linarith
  refine ⟨ordinate D, (fun n => ⟨hlow n, havoid n⟩), hmono, ?_, ?_, ?_⟩
  · intro X
    obtain ⟨j, hj⟩ := weight_small r D hD (1/(|X|+1)) (by positivity)
    have hx : X < ordinate D j := by
      have he := (lt_div_iff₀ (by positivity : (0 : ℝ) < |X|+1)).mp hj
      have hi : |X|+1 < 1 / weight r D j :=
        (lt_div_iff₀ (hwpos j)).mpr (by simpa only [mul_comm] using he)
      have hxle := le_abs_self X
      dsimp [ordinate]
      linarith
    apply (Finset.range j).finite_toSet.subset
    intro n hn
    apply Finset.mem_range.mpr
    by_contra hnj
    exact (not_le_of_gt hx) ((hmono.monotone (by omega)).trans hn)
  · simpa only [hinv] using weight_sum r D hD
  · intro K hK
    have hk : 0 < K+1/4 := by linarith
    have hiff (n : ℕ) : K < ordinate D n ↔ weight r D n < 1/(K+1/4) := by
      dsimp [ordinate]
      rw [lt_sub_iff_add_lt]
      simpa only [one_div] using (lt_inv_comm₀ hk (hwpos n))
    have htail := weight_tail r D hr hD (1/(K+1/4)) (by positivity)
    have heq (n : ℕ) :
        (if K < ordinate D n then 2/(ordinate D n+1/4) else 0) =
          2 * (if weight r D n < 1/(K+1/4) then weight r D n else 0) := by
      simp only [hiff]
      split_ifs
      · rw [div_eq_mul_one_div, hinv]
      · simp only [mul_zero]
    simp_rw [heq]
    refine ⟨htail.1.mul_left 2, ?_⟩
    rw [htail.1.tsum_mul_left]
    calc
      2 * (∑' n, if weight r D n < 1/(K+1/4) then weight r D n else 0) <
          2 * (D * (1/(K+1/4))) := mul_lt_mul_of_pos_left htail.2 (by norm_num)
      _ ≤ 2 * (N+1) / (K+1/4) := by
        have hd : (D : ℝ) ≤ N+1 := by exact_mod_cast hDN
        apply (le_div_iff₀ hk).mpr
        field_simp
        nlinarith

end D5.S3.Zeros.Repulsion.GeometricSpectralCompletion
