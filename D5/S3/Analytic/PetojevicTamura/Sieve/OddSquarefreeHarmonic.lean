/- GID: D5/S3/Analytic/PetojevicTamura/Sieve/OddSquarefreeHarmonic
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Odd Squarefree Harmonic. -/

module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset

namespace PetojevicTamura

private theorem reciprocal_multiples_le (z : ℕ) {a : ℕ} (ha : 0 < a) :
    (∑ m ∈ (Icc 1 z).filter (a ∣ ·), (m : ℝ)⁻¹) ≤
      (a : ℝ)⁻¹ * ∑ m ∈ Icc 1 z, (m : ℝ)⁻¹ := by
  rw [mul_sum]
  refine sum_le_sum_of_injOn (· / a) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
  · intro m hm n hn h
    have hm' := Nat.div_mul_cancel (mem_filter.mp hm).2
    have hn' := Nat.div_mul_cancel (mem_filter.mp hn).2
    change m / a = n / a at h
    rw [← hm', ← hn', h]
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hn, hdvd⟩ := mem_filter.mp hn
    obtain ⟨hnpos, hnle⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnpos hdvd) ha,
      (Nat.div_le_self n a).trans hnle⟩
  · intro m hm
    have h := congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.div_mul_cancel (mem_filter.mp hm).2)
    push_cast at h
    change (m : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ * ((m / a : ℕ) : ℝ)⁻¹
    rw [← h, mul_inv_rev]

private theorem tail_squares_le (k : ℕ) :
    (∑ i ∈ range k, ((↑i : ℝ) + 4)⁻¹ ^ 2) ≤
      (3 : ℝ)⁻¹ - ((k : ℝ) + 3)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 < (k : ℝ) + 3 := by positivity
    have hb : 0 < (k : ℝ) + 4 := by positivity
    have hstep : ((k : ℝ) + 4)⁻¹ ^ 2 ≤ ((k : ℝ) + 3)⁻¹ - ((k : ℝ) + 4)⁻¹ := by
      have hprod : ((k : ℝ) + 3) * ((k : ℝ) + 4) ≤ ((k : ℝ) + 4) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith) hb.le
      have ht := inv_anti₀ (mul_pos ha hb) hprod
      calc
        _ = (((k : ℝ) + 4) ^ 2)⁻¹ := by rw [inv_pow]
        _ ≤ (((k : ℝ) + 3) * ((k : ℝ) + 4))⁻¹ := ht
        _ = _ := by field_simp; ring
    rw [sum_range_succ, Nat.cast_succ, show (k : ℝ) + 1 + 3 = k + 4 by ring]
    linarith only [ih, hstep]

private theorem square_reciprocals_le (z : ℕ) :
    (∑ k ∈ Icc 3 z, ((k ^ 2 : ℕ) : ℝ)⁻¹) ≤ 4 / 9 := by
  calc
    _ ≤ ∑ k ∈ Icc 3 (z + 3), ((k ^ 2 : ℕ) : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
      intros
      positivity
    _ = (9 : ℝ)⁻¹ + ∑ i ∈ range z, ((↑i : ℝ) + 4)⁻¹ ^ 2 := by
      have hi : Icc 3 (z + 3) = Ico 3 (z + 3 + 1) := by
        ext k
        simp only [mem_Icc, mem_Ico]
        omega
      rw [hi, sum_Ico_eq_sum_range]
      have hn : z + 3 + 1 - 3 = z + 1 := by omega
      rw [hn, sum_range_succ', add_comm (9 : ℝ)⁻¹]
      simp_rw [Nat.cast_pow, Nat.cast_add, inv_pow, Nat.cast_succ]
      congr 1
      · apply sum_congr rfl
        intro i hi
        congr 2
        ring
      · norm_num
    _ ≤ _ := by
      have h := tail_squares_le z
      have hpos : 0 ≤ ((z : ℝ) + 3)⁻¹ := by positivity
      norm_num at h ⊢
      linarith only [h, hpos]

/-- The squarefree odd terms retain at least one eighteenth of the harmonic sum. -/
public theorem harmonic_le_odd_squarefree (z : ℕ) :
    (∑ m ∈ Icc 1 z, (m : ℝ)⁻¹) ≤
      18 * ∑ m ∈ (Icc 1 z).filter (fun m ↦ Odd m ∧ Squarefree m), (m : ℝ)⁻¹ := by
  classical
  let S := Icc 1 z
  let H := ∑ m ∈ S, (m : ℝ)⁻¹
  have hcover (m : ℕ) (hm : m ∈ S.filter (fun m ↦ ¬(Odd m ∧ Squarefree m))) :
      2 ∣ m ∨ ∃ k ∈ Icc 3 z, k ^ 2 ∣ m := by
    obtain ⟨hm, hbad⟩ := mem_filter.mp hm
    by_cases ho : Odd m
    · have hn : ¬Squarefree m := fun hs ↦ hbad ⟨ho, hs⟩
      rw [Nat.squarefree_iff_prime_squarefree] at hn
      push Not at hn
      obtain ⟨k, hk, hd⟩ := hn
      have hpos : 0 < m := (mem_Icc.mp hm).1
      have hkne : k ≠ 2 := by
        rintro rfl
        exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
          ((dvd_mul_right 2 2).trans hd))) ho
      have hkle : k ≤ m :=
        (Nat.le_mul_of_pos_right k hk.pos).trans (Nat.le_of_dvd hpos hd)
      exact Or.inr ⟨k, mem_Icc.mpr ⟨by have := hk.two_le; omega,
        hkle.trans (mem_Icc.mp hm).2⟩, by rwa [sq]⟩
    · exact Or.inl (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho))
  have hbad :
      (∑ m ∈ S.filter (fun m ↦ ¬(Odd m ∧ Squarefree m)), (m : ℝ)⁻¹) ≤
        (∑ m ∈ S.filter (2 ∣ ·), (m : ℝ)⁻¹) +
        ∑ k ∈ Icc 3 z, ∑ m ∈ S.filter (k ^ 2 ∣ ·), (m : ℝ)⁻¹ := by
    simp_rw [sum_filter]
    rw [sum_comm (s := Icc 3 z), ← sum_add_distrib]
    refine sum_le_sum fun m hm ↦ ?_
    have hnon : 0 ≤ ∑ k ∈ Icc 3 z, if k ^ 2 ∣ m then (m : ℝ)⁻¹ else 0 :=
      sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    by_cases hb : ¬(Odd m ∧ Squarefree m)
    · rw [ite_eq_left hb]
      obtain hd | ⟨k, hk, hd⟩ := hcover m (mem_filter.mpr ⟨hm, hb⟩)
      · rw [ite_eq_left hd]
        exact le_add_of_nonneg_right hnon
      · refine (show (m : ℝ)⁻¹ ≤ ∑ k ∈ Icc 3 z,
            if k ^ 2 ∣ m then (m : ℝ)⁻¹ else 0 from ?_).trans
          (le_add_of_nonneg_left (by split_ifs <;> positivity))
        have hsingle : (if k ^ 2 ∣ m then (m : ℝ)⁻¹ else 0) ≤
            ∑ i ∈ Icc 3 z, if i ^ 2 ∣ m then (m : ℝ)⁻¹ else 0 :=
          single_le_sum (f := fun i : ℕ ↦ if i ^ 2 ∣ m then (m : ℝ)⁻¹ else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) hk
        rwa [ite_eq_left hd] at hsingle
    · rw [ite_eq_right hb]
      exact add_nonneg (by split_ifs <;> positivity) hnon
  have hbad' :
      (∑ m ∈ S.filter (fun m ↦ ¬(Odd m ∧ Squarefree m)), (m : ℝ)⁻¹) ≤ (17 / 18 : ℝ) * H := by
    have hH : 0 ≤ H := sum_nonneg fun _ _ ↦ by positivity
    calc
      _ ≤ ((2 : ℕ) : ℝ)⁻¹ * H + ∑ k ∈ Icc 3 z, ((k ^ 2 : ℕ) : ℝ)⁻¹ * H :=
        hbad.trans (add_le_add (reciprocal_multiples_le z (by decide))
          (sum_le_sum fun k hk ↦ reciprocal_multiples_le z
            (pow_pos (show 0 < k from lt_of_lt_of_le (by decide) (mem_Icc.mp hk).1) 2)))
      _ ≤ _ := by
        rw [← sum_mul, ← add_mul]
        apply mul_le_mul_of_nonneg_right _ hH
        linarith [square_reciprocals_le z]
  have hsplit := sum_filter_add_sum_filter_not S (fun m ↦ Odd m ∧ Squarefree m) (fun m : ℕ ↦ (m : ℝ)⁻¹)
  change _ + _ = H at hsplit
  change H ≤ 18 * ∑ m ∈ S.filter (fun m ↦ Odd m ∧ Squarefree m), (m : ℝ)⁻¹
  linarith only [hsplit, hbad']

/-- The odd Selberg denominator grows logarithmically with the sieving cutoff. -/
public theorem log_le_odd_selberg_denominator (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤
      18 * ∑ d ∈ (Icc 1 z).filter (fun d ↦ Odd d ∧ Squarefree d),
        (d.totient : ℝ)⁻¹ := by
  calc
    _ ≤ (harmonic z : ℝ) := by exact_mod_cast log_add_one_le_harmonic z
    _ = ∑ m ∈ Icc 1 z, (m : ℝ)⁻¹ := by simp [harmonic_eq_sum_Icc]
    _ ≤ 18 * ∑ m ∈ (Icc 1 z).filter (fun m ↦ Odd m ∧ Squarefree m), (m : ℝ)⁻¹ :=
      harmonic_le_odd_squarefree z
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun d hd ↦ inv_anti₀ ?_ (by exact_mod_cast Nat.totient_le d)
      exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1

end PetojevicTamura
