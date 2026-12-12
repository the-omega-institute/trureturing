/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/EnergyTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/EnergyTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive-energy estimates for shifted and interlacing spectra. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.PositiveEnergy

/-! Positive-energy estimates for shifted and interlacing spectra. -/

open Finset
namespace Jadav42427

theorem posSq_shift (x a : ℝ) :
    |posSq (x + a) - posSq x| ≤ 2 * |a| * |x| + a^2 := by
  let u := max (x + a) 0
  let v := max x 0
  have hdu : |u - v| ≤ |a| := by
    have h1 : u ≤ v + |a| :=
      max_le (add_le_add (le_max_left _ _) (le_abs_self _))
        (add_nonneg (le_max_right _ _) (abs_nonneg _))
    have h2 : v ≤ u + |a| := by
      apply max_le
      · linarith [le_max_left (x+a) (0:ℝ), neg_abs_le a]
      · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hv : v ≤ |x| := max_le (le_abs_self _) (abs_nonneg _)
  have huv : 0 ≤ u + v := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hsum : u + v ≤ 2 * |x| + |a| := by
    have := (abs_le.mp hdu).2
    linarith
  change |u^2 - v^2| ≤ _
  rw [show u^2-v^2 = (u-v)*(u+v) by ring, abs_mul, abs_of_nonneg huv]
  calc
    _ ≤ |a| * (2 * |x| + |a|) :=
      mul_le_mul hdu hsum huv (abs_nonneg _)
    _ = _ := by rw [mul_add, ← sq, sq_abs]; ring

theorem normalized_energy_shift {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (a : ℝ) :
    |energy (fun i => x i + a) / (Fintype.card ι : ℝ) -
      energy x / (Fintype.card ι : ℝ)| ≤
    2 * |a| * Real.sqrt (moment x 2 / (Fintype.card ι : ℝ)) + a^2 := by
  let N := (Fintype.card ι : ℝ)
  have hN : 0 < N := by
    exact Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  have h2 : 0 ≤ moment x 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hm : (∑ i, |x i|) ≤ N * Real.sqrt (moment x 2 / N) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset ι) (fun i => |x i|) (fun _ => 1)
    simp only [mul_one, sq_abs, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
    have key : Real.sqrt (moment x 2) * Real.sqrt N =
        N * Real.sqrt (moment x 2 / N) := by
      rw [Real.sqrt_div h2, mul_div_left_comm, ← mul_div_assoc]
      apply (eq_div_iff (Real.sqrt_pos.2 hN).ne').mpr
      rw [mul_assoc, Real.mul_self_sqrt hN.le]
    change _ ≤ Real.sqrt (moment x 2) * Real.sqrt N at h
    exact h.trans_eq key
  change |energy (fun i => x i + a) / N - energy x / N| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg hN.le]
  apply (div_le_iff₀ hN).mpr
  calc
    _ = |∑ i, (posSq (x i + a) - posSq (x i))| := by rw [sum_sub_distrib]; rfl
    _ ≤ ∑ i, (2 * |a| * |x i| + a^2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => posSq_shift (x i) a)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← show _ = N from rfl]
      have := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * |a| by positivity)
      linarith only [this, show (2 * |a| * (N * Real.sqrt (moment x 2 / N))) =
        2 * |a| * Real.sqrt (moment x 2 / N) * N by ring]

theorem energy_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => posSq_nonneg _

theorem posSq_mul_nonneg (b x : ℝ) (hb : 0 ≤ b) :
    posSq (b * x) = b^2 * posSq x := by
  unfold posSq
  have h : b * max x 0 = max (b * x) 0 := by
    rw [mul_max_of_nonneg _ _ hb, mul_zero]
  rw [← h, mul_pow]

theorem energy_le_second_moment {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    energy x ≤ moment x 2 := sum_le_sum fun i _ => posSq_le_sq (x i)

theorem adjacency_tail_energy {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hlo : ∀ i, x i ≤ y i) (hhi : ∀ i : Fin n, y i.succ ≤ x i.castSucc) :
    energy x - posSq (x 0) ≤ energy y - posSq (y 0) ∧
    energy y - posSq (y 0) ≤ energy x - posSq (x (Fin.last n)) := by
  constructor
  · have h := sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => posSq_mono (hlo i.succ))
    simp only [energy, Fin.sum_univ_succ]
    linarith
  · have h := sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => posSq_mono (hhi i))
    have hx := Fin.sum_univ_castSucc (fun i => posSq (x i))
    have hy := Fin.sum_univ_succ (fun i => posSq (y i))
    unfold energy
    linarith

theorem laplacian_bulk_energy {n : ℕ} (x y : Fin (n + 1) → ℝ) (d : ℝ)
    (hlo : ∀ i, y i ≤ x i) (hhi : ∀ i : Fin n, x i.succ ≤ y i.castSucc)
    (hlast : y (Fin.last n) = 0) :
    energy (fun i => d - x i) - posSq (d - x (Fin.last n)) ≤
      energy (fun i => d - y i) - posSq d ∧
    energy (fun i => d - y i) - posSq d ≤
      energy (fun i => d - x i) - posSq (d - x 0) := by
  have hx := Fin.sum_univ_castSucc (fun i => posSq (d-x i))
  have hy := Fin.sum_univ_castSucc (fun i => posSq (d-y i))
  have hx' := Fin.sum_univ_succ (fun i => posSq (d-x i))
  rw [hlast, sub_zero] at hy
  unfold energy
  constructor
  · have h := sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => posSq_mono (sub_le_sub_left (hlo i.castSucc) d))
    linarith
  · have h := sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => posSq_mono (sub_le_sub_left (hhi i) d))
    linarith

end Jadav42427
