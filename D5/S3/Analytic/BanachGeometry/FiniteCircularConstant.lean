/- GID: D5/S3/Analytic/BanachGeometry/FiniteCircularConstant
   generality: G
   mirror-B: D5/B/S3/Analytic/BanachGeometry/FiniteCircularConstant
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The finite circular von Neumann–Jordan constant of complex sup-norm spaces and an attaining pair. -/

import D5.S3.Analytic.BanachGeometry.FiniteCircularSharpRoot

open Finset
open scoped BigOperators
namespace FiniteCircular

private theorem sum_phase_sq {ι : Type*} (A : Finset ι) (w : ι → ℂ)
    (hw : ∀ k ∈ A, ‖w k‖ = 1) (x y : ℂ) :
    ∑ k ∈ A, ‖x + w k * y‖^2 =
      (A.card : ℝ) * (‖x‖^2 + ‖y‖^2) + 2 * (star x * y * (∑ k ∈ A, w k)).re := by
  calc
    _ = ∑ k ∈ A, (‖x‖^2 + ‖y‖^2 + 2 * (star x * y * w k).re) :=
      sum_congr rfl fun k hk => norm_add_phase_sq _ _ _ (hw k hk)
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      congr 1
      rw [← mul_sum]
      congr 1
      rw [mul_sum]
      exact (map_sum Complex.reLm (fun k => star x * y * w k) A).symm

noncomputable def phaseVector {n : ℕ} (m k : ℕ) (x y : Fin n → ℂ) : Fin n → ℂ :=
  x + root m ^ k • y

noncomputable def numerator {n : ℕ} (m : ℕ) (x y : Fin n → ℂ) : ℝ :=
  ∑ k : Fin m, ‖phaseVector m k.val x y‖^2

noncomputable def denominator {n : ℕ} (x y : Fin n → ℂ) : ℝ := ‖x‖^2 + ‖y‖^2

theorem numerator_upper {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (x y : Fin n → ℂ) :
    numerator m x y ≤ ((m : ℝ) + balancedTotal m n) * denominator x y := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmax (k : Fin m) : ∃ j : Fin n, ‖phaseVector m k.val x y j‖ = ‖phaseVector m k.val x y‖ := by
    exact (IsGreatest.pi_norm (phaseVector m k.val x y)).1
  choose j hj using hmax
  let A : Fin n → Finset (Fin m) := fun i => univ.filter fun k => j k = i
  let s : Fin n → ℕ := fun i => (A i).card
  have hs : ∑ i, s i = m := by
    simpa [s, A] using
      sum_card_fiberwise_eq_card_filter (univ : Finset (Fin m)) (univ : Finset (Fin n)) j
  have hsR : ∑ i, (s i : ℝ) = m := by exact_mod_cast hs
  let D := denominator x y
  let P := 2 * ‖x‖ * ‖y‖
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hPD : P ≤ D := by dsimp [P, D, denominator]; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hbal := profile_sum_le_balanced hm hn s hs
  have hT : 0 ≤ balancedTotal m n := by
    apply le_trans _ hbal
    apply sum_nonneg
    intro i _
    exact profile_nonneg hm (by
      have h := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rwa [hs] at h)
  have hblock (i : Fin n) :
      (∑ k ∈ A i, ‖phaseVector m k.val x y‖^2) ≤ (s i : ℝ) * D + P * profile m (s i) := by
    calc
      _ = ∑ k ∈ A i, ‖x i + root m ^ k.val * y i‖^2 := by
        apply sum_congr rfl
        intro k hk
        have hki : j k = i := (mem_filter.mp hk).2
        rw [← hj k, hki]
        rfl
      _ = (s i : ℝ) * (‖x i‖^2 + ‖y i‖^2) +
          2 * (star (x i) * y i * (∑ k ∈ A i, root m ^ k.val)).re :=
        sum_phase_sq _ _ (fun k _ => norm_root_pow m k.val) _ _
      _ ≤ _ := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp [D, denominator]
          gcongr <;> apply norm_le_pi_norm
        · let S := ∑ k ∈ A i, root m ^ k.val
          change 2 * (star (x i) * y i * S).re ≤ _
          calc
            _ ≤ 2 * ‖star (x i) * y i * S‖ := by gcongr; apply Complex.re_le_norm
            _ = 2 * ‖x i‖ * ‖y i‖ * ‖S‖ := by
              rw [norm_mul, norm_mul, Complex.star_def, Complex.norm_conj]
              ring
            _ ≤ P * profile m (s i) := by
              dsimp [P]
              gcongr
              · apply norm_le_pi_norm
              · apply norm_le_pi_norm
              · exact norm_root_subset_sum_le hm (A i)
  calc
    numerator m x y = ∑ i : Fin n, ∑ k ∈ A i, ‖phaseVector m k.val x y‖^2 := by
      symm
      exact sum_fiberwise_of_maps_to (g := j) (fun _ _ => mem_univ _) _
    _ ≤ ∑ i : Fin n, ((s i : ℝ) * D + P * profile m (s i)) :=
      sum_le_sum fun i _ => hblock i
    _ = (m : ℝ) * D + P * ∑ i, profile m (s i) := by
      rw [sum_add_distrib, ← sum_mul, hsR, ← mul_sum]
    _ ≤ (m : ℝ) * D + P * balancedTotal m n := by gcongr
    _ ≤ ((m : ℝ) + balancedTotal m n) * denominator x y := by
      rw [add_mul, mul_comm (balancedTotal m n)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hPD hT) _

def blockStart (m n j : ℕ) : ℕ := j * (m / n) + min j (m % n)

def blockSize (m n j : ℕ) : ℕ := m / n + if j < m % n then 1 else 0

theorem blockStart_step (m n j : ℕ) :
    blockStart m n (j+1) = blockStart m n j + blockSize m n j := by
  unfold blockStart blockSize
  rw [Nat.add_mul, Nat.one_mul]
  split_ifs with h
  · rw [min_eq_left (show j+1 ≤ m % n by omega), min_eq_left h.le]
    omega
  · rw [min_eq_right (show m % n ≤ j+1 by omega), min_eq_right (show m % n ≤ j by omega)]
    omega

theorem blockStart_end {m n : ℕ} (hn : 0 < n) : blockStart m n n = m := by
  rw [blockStart, min_eq_right (Nat.mod_lt m hn).le, add_comm, Nat.mod_add_div]

private theorem sum_blocks {G : Type*} [AddCommMonoid G] (m n : ℕ) (f : ℕ → G) (j : ℕ) :
    ∑ i ∈ range j, ∑ k ∈ range (blockSize m n i), f (blockStart m n i + k) =
      ∑ k ∈ range (blockStart m n j), f k := by
  induction j with
  | zero => simp [blockStart]
  | succ j ih =>
      rw [sum_range_succ, ih, blockStart_step, sum_range_add]

theorem sum_balanced_profile {m n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range n, profile m (blockSize m n i) = balancedTotal m n := by
  let r := m % n
  let q := m / n
  have hr : r ≤ n := (Nat.mod_lt m hn).le
  have hn' : r + (n-r) = n := Nat.add_sub_of_le hr
  conv_lhs => rw [← hn', sum_range_add]; rw [hn']
  have h₁ : ∑ i ∈ range r, profile m (blockSize m n i) = (r : ℝ) * profile m (q+1) := by
    calc
      _ = ∑ _i ∈ range r, profile m (q+1) := by
        apply sum_congr rfl
        intro i hi
        simp [blockSize, q, show i < m % n from mem_range.mp hi]
      _ = _ := by simp
  have h₂ : ∑ i ∈ range (n-r), profile m (blockSize m n (r+i)) =
      (↑(n-r) : ℝ) * profile m q := by
    calc
      _ = ∑ _i ∈ range (n-r), profile m q := by
        apply sum_congr rfl
        intro i _
        simp [blockSize, q, show ¬ r+i < m % n by change ¬ r+i < r; omega]
      _ = _ := by simp
  rw [h₁, h₂, add_comm]
  rfl

noncomputable def extremalX (n : ℕ) : Fin n → ℂ := fun _ => 1

noncomputable def extremalPhase (m n j : ℕ) : ℝ :=
  (2 * (blockStart m n j : ℝ) + (blockSize m n j : ℝ) - 1) * α m

noncomputable def extremalY (m n : ℕ) : Fin n → ℂ := fun i => cis (-extremalPhase m n i.val)

theorem extremal_norms {m n : ℕ} (hn : 0 < n) :
    ‖extremalX n‖ = 1 ∧ ‖extremalY m n‖ = 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · obtain ⟨⟨i, hi⟩, _⟩ := IsGreatest.pi_norm (extremalX n)
    simpa [extremalX] using hi.symm
  · obtain ⟨⟨i, hi⟩, _⟩ := IsGreatest.pi_norm (extremalY m n)
    simpa [extremalY, norm_cis] using hi.symm

private theorem extremal_block_sq {m n : ℕ} (hm : 2 ≤ m) (i : Fin n) :
    ∑ k ∈ range (blockSize m n i.val),
      ‖phaseVector m (blockStart m n i.val + k) (extremalX n) (extremalY m n) i‖^2 =
      2 * (blockSize m n i.val : ℝ) + 2 * profile m (blockSize m n i.val) := by
  let a := blockStart m n i.val
  let s := blockSize m n i.val
  let β := extremalPhase m n i.val
  change ∑ k ∈ range s, ‖(1 : ℂ) + root m ^ (a+k) * cis (-β)‖^2 = _
  have hcs : ∑ k ∈ range s, root m ^ (a+k) = cis β * (profile m s : ℂ) := by
    simp_rw [pow_add, root_pow m a]
    rw [consecutive_sum hm]
    congr 2
    dsimp [β, extremalPhase, a, s]
    ring
  rw [sum_phase_sq _ _ (fun k _ => norm_root_pow m (a+k)), card_range, hcs]
  simp only [norm_one, norm_cis, one_pow, star_one, one_mul]
  rw [← mul_assoc, cis_neg_mul, one_mul, Complex.ofReal_re]
  ring

theorem extremal_numerator {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) :
    numerator m (extremalX n) (extremalY m n) = 2 * ((m : ℝ) + balancedTotal m n) := by
  obtain ⟨hx, hy⟩ := extremal_norms (m := m) hn
  apply le_antisymm
  · have hD : denominator (extremalX n) (extremalY m n) = 2 := by
      norm_num [denominator, hx, hy]
    rw [mul_comm 2]
    simpa only [hD] using numerator_upper hm hn (extremalX n) (extremalY m n)
  · let f := fun k : ℕ => ‖phaseVector m k (extremalX n) (extremalY m n)‖^2
    have hsize : ∑ i ∈ range n, (blockSize m n i : ℝ) = m := by
      have h := sum_blocks m n (fun _ => (1 : ℝ)) n
      simpa [sum_const, blockStart_end hn] using h
    calc
      _ = ∑ i ∈ range n, (2 * (blockSize m n i : ℝ) + 2 * profile m (blockSize m n i)) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsize, sum_balanced_profile hn]
        ring
      _ ≤ ∑ i ∈ range n, ∑ k ∈ range (blockSize m n i), f (blockStart m n i + k) := by
        apply sum_le_sum
        intro i hi
        let j : Fin n := ⟨i, mem_range.mp hi⟩
        rw [← extremal_block_sq hm j]
        apply sum_le_sum
        intro k _
        dsimp [j, f]
        gcongr
        apply norm_le_pi_norm
      _ = numerator m (extremalX n) (extremalY m n) := by
        rw [sum_blocks, blockStart_end hn]
        exact (Fin.sum_univ_eq_sum_range f m).symm

noncomputable def quotient {n : ℕ} (m : ℕ) (x y : Fin n → ℂ) : ℝ :=
  (numerator m x y / (m : ℝ)) / denominator x y

/-- The supremum of the finite phase quotient from Li–Zhao–Li, equation (3.1). -/
noncomputable def circularConstant (m n : ℕ) : ℝ :=
  sSup {q | ∃ x y : Fin n → ℂ, (x, y) ≠ (0, 0) ∧ q = quotient m x y}

theorem quotient_le {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {x y : Fin n → ℂ} (hxy : (x, y) ≠ (0, 0)) :
    quotient m x y ≤ 1 + balancedTotal m n / (m : ℝ) := by
  have hD : 0 < denominator x y := by
    unfold denominator
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by intro hy; exact hxy (by simp [hx, hy])
      simpa [hx] using pow_pos (norm_pos_iff.mpr hy) 2
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hx) 2) (sq_nonneg _)
  have hmR : (0 : ℝ) < m := by positivity
  unfold quotient
  rw [div_div, div_le_iff₀ (mul_pos hmR hD)]
  convert numerator_upper hm hn x y using 1
  field_simp

theorem extremal_quotient {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) :
    quotient m (extremalX n) (extremalY m n) = 1 + balancedTotal m n / (m : ℝ) := by
  obtain ⟨hx, hy⟩ := extremal_norms (m := m) hn
  unfold quotient denominator
  rw [extremal_numerator hm hn, hx, hy]
  have hmR : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The exact value in the range of Li–Zhao–Li, §11(4). -/
theorem circularConstant_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (_hnm : n < m) :
    circularConstant m n =
      1 + ((↑(n - m % n) : ℝ) * Real.sin ((m / n : ℕ) * (Real.pi / m)) +
        ((m % n : ℕ) : ℝ) * Real.sin ((↑(m / n + 1 : ℕ) : ℝ) * (Real.pi / m))) /
        ((m : ℝ) * Real.sin (Real.pi / m)) := by
  have hGreatest : IsGreatest {q | ∃ x y : Fin n → ℂ, (x, y) ≠ (0, 0) ∧ q = quotient m x y}
      (1 + balancedTotal m n / (m : ℝ)) := by
    constructor
    · refine ⟨extremalX n, extremalY m n, ?_, (extremal_quotient hm hn).symm⟩
      intro h
      have hx : extremalX n = 0 := congrArg Prod.fst h
      have := (extremal_norms (m := m) hn).1
      simp [hx] at this
    · rintro q ⟨x, y, hxy, rfl⟩
      exact quotient_le hm hn hxy
  rw [circularConstant, hGreatest.csSup_eq]
  unfold balancedTotal profile α
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hα : Real.sin (Real.pi / m) ≠ 0 := (sin_alpha_pos hm).ne'
  field_simp

end FiniteCircular
