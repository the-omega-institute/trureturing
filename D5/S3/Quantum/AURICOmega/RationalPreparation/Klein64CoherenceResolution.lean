/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceResolution
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceResolution
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive clearing multiplier quantizes nonzero physical horizontal coherence; both extremal signs attain the exact threshold. -/

import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight

open D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution

private theorem output_offDiagonal (X Z : ℚ) (i : Axis) :
    output X Z (false, i) (true, i) = X / 8 := by
  simp [output, sheet]
  ring

/-- A multiplier clearing the actual entries makes the scaled coherence integral. -/
private theorem scaled_coherence_integral {M : ℕ} {X Z : ℚ}
    (clear : clears M (output X Z)) : ∃ a : ℤ, (M : ℚ) * X / 8 = a := by
  simpa only [output_offDiagonal, mul_div_assoc] using clear (false, 0) (true, 0)

private theorem eight_le_scaled_abs_coherence {M : ℕ} {X Z : ℚ} (hM : 0 < M)
    (clear : clears M (output X Z)) (hx : X ≠ 0) : 8 ≤ (M : ℚ) * |X| := by
  obtain ⟨a, ha⟩ := scaled_coherence_integral clear
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at ha
    exact (div_ne_zero (mul_ne_zero hMq.ne' hx) (by norm_num)) ha
  have ha1 : (1 : ℤ) ≤ |a| := by
    have := abs_pos.mpr ha0
    omega
  have ha1q : (1 : ℚ) ≤ |(a : ℚ)| := by exact_mod_cast ha1
  rw [← ha, abs_div, abs_mul, abs_of_nonneg hMq.le,
    abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 8)] at ha1q
  linarith only [ha1q]

/-- Resolution through matrix height `H` using any positive clearing multiplier
`M ≤ H`. A surviving nonzero coherence at the threshold is a horizontal tip. -/
private theorem ellipse_resolution {M H : ℕ} {m X Z : ℚ} (hm : 0 < m) (hM : 0 < M)
    (cap : M ≤ H) (clear : clears M (output X Z))
    (disk : (X / m)^2 + Z^2 ≤ 1) (bound : (H : ℚ) * m ≤ 8) :
    X = 0 ∨ ((H : ℚ) * m = 8 ∧ (X = m ∨ X = -m) ∧ Z = 0 ∧
      (X / m)^2 + Z^2 = 1) := by
  by_cases hx : X = 0
  · exact Or.inl hx
  · right
    have hs : (X / m)^2 ≤ 1 := by linarith only [disk, sq_nonneg Z]
    have hxq : |X| ≤ m := by
      have h := abs_le_of_sq_le_sq (by simpa only [one_pow] using hs) (zero_le_one' ℚ)
      rwa [abs_div, abs_of_pos hm, div_le_iff₀ hm, one_mul] at h
    have hcap : (M : ℚ) ≤ H := by exact_mod_cast cap
    have hMq : (0 : ℚ) < M := by exact_mod_cast hM
    have gap := eight_le_scaled_abs_coherence hM clear hx
    have mid := mul_le_mul_of_nonneg_left hxq hMq.le
    have top := mul_le_mul_of_nonneg_right hcap hm.le
    have threshold : (H : ℚ) * m = 8 := le_antisymm bound (gap.trans (mid.trans top))
    have habs : |X| = m := by
      apply le_antisymm hxq
      apply le_of_mul_le_mul_left _ hMq
      exact top.trans (bound.trans gap)
    have sign : X = m ∨ X = -m := (abs_eq_abs.mp (habs.trans (abs_of_pos hm).symm))
    have horizontal : (X / m)^2 = 1 := by
      rcases sign with rfl | rfl <;> simp [hm.ne']
    rw [horizontal] at disk
    have hz : Z = 0 := by nlinarith only [disk, sq_nonneg Z]
    exact ⟨threshold, sign, hz, by simp [horizontal, hz]⟩

private theorem eight_dvd_tip_multiplier {M : ℕ} {X : ℚ}
    (clear : clears M (output X 0)) : 8 ∣ M := by
  obtain ⟨z, h⟩ := clear (false, 0) (false, 0)
  have entry : output X 0 (false, 0) (false, 0) = 1/8 := by
    norm_num [output, sheet]
  rw [entry] at h
  have heq : (M : ℚ) = 8 * (z : ℚ) := by linarith only [h]
  have hz : 0 ≤ (z : ℚ) := by linarith only [h, Nat.cast_nonneg (α := ℚ) M]
  have hz' : 0 ≤ z := by exact_mod_cast hz
  refine ⟨z.toNat, ?_⟩
  have hzq : (z.toNat : ℚ) = z := by exact_mod_cast Int.toNat_of_nonneg hz'
  exact_mod_cast (show (M : ℚ) = 8 * z.toNat by rw [hzq]; exact heq)

private theorem signed_tip_height (q : ℕ) (hq : 0 < q) (X : ℚ)
    (sign : X = 1 / q ∨ X = -(1 / q)) :
    IsLeast {K : ℕ | 0 < K ∧ clears K (output X 0)} (8*q) ∧
      ∀ K : ℕ, clears K (output X 0) ↔ 8*q ∣ K := by
  rcases sign with rfl | rfl
  · simpa [height] using exact_height q hq 1 0 ⟨1,0,0,by simp⟩
  · simpa [height, neg_div] using exact_height q hq (-1) 0 ⟨-1,0,0,by simp⟩

/-- Every reachable actual matrix at positive depth and positive effective
retention obeys the resolution bound, including the closed ellipse boundary. -/
theorem physical_output_resolution (r : ℚ) (n : ℕ) :
    let m := r^(n+1)
    ∀ (M H : ℕ) (N : State), 0 < m → 0 < M → M ≤ H → clears M N →
      (∃ A : State, A.PosSemidef ∧ A.trace = 1 ∧ (step r)^[n+1] A = N) →
      (H : ℚ) * m ≤ 8 →
      ∃ X Z : ℚ, N = output X Z ∧ (X / m)^2 + Z^2 ≤ 1 ∧
        ((H : ℚ) * m < 8 → X = 0) ∧
        (X = 0 ∨ ((H : ℚ) * m = 8 ∧ (X = m ∨ X = -m) ∧ Z = 0 ∧
          (X / m)^2 + Z^2 = 1 ∧ M = H ∧ 8 ∣ H ∧
          IsLeast {K : ℕ | 0 < K ∧ clears K N} H ∧
          ∀ K : ℕ, clears K N ↔ H ∣ K)) := by
  dsimp only
  intro M H N hm hM cap clear reach bound
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hm
  obtain ⟨X, Z, rfl, disk⟩ := (two_sheet_reachability r n N).mp reach
  rw [ite_eq_right hr] at disk
  have sharp := ellipse_resolution hm hM cap clear disk bound
  refine ⟨X, Z, rfl, disk, fun h => sharp.resolve_right (fun v => h.ne v.1), ?_⟩
  by_cases hx : X = 0
  · exact Or.inl hx
  obtain ⟨edge, sign, hz, circle⟩ := sharp.resolve_left hx
  have habs : |X| = r^(n+1) := by
    rcases sign with pos | neg
    · rw [pos, abs_of_pos hm]
    · rw [neg, abs_neg, abs_of_pos hm]
  have gap := eight_le_scaled_abs_coherence hM clear hx
  rw [habs, ← edge] at gap
  have hMH : M = H := le_antisymm cap (by exact_mod_cast (le_of_mul_le_mul_right gap hm))
  have div8 : 8 ∣ H := hMH ▸ eight_dvd_tip_multiplier (hz ▸ clear)
  refine Or.inr ⟨edge, sign, hz, circle, hMH, div8, ?_⟩
  obtain ⟨q, rfl⟩ := div8
  have hq : 0 < q := by omega
  have he : r^(n+1) = 1 / q := by
    push_cast at edge
    apply (eq_div_iff (by positivity : (q : ℚ) ≠ 0)).mpr
    nlinarith only [edge]
  rw [he] at sign
  rw [hz]
  exact signed_tip_height q hq X sign

/-- At the threshold of any positive cap H, each signed tip is physically reachable
in one step with least matrix-entry height H exactly when eight divides H. -/
theorem physical_horizontal_tips_sharp (H : ℕ) (hH : 0 < H) :
    let m := (8 : ℚ) / H
    ∀ X : ℚ, (X = m ∨ X = -m) →
      (((∃ A : State, A.PosSemidef ∧ A.trace = 1 ∧ step m A = output X 0) ∧
        IsLeast {K : ℕ | 0 < K ∧ clears K (output X 0)} H) ↔ 8 ∣ H) := by
  dsimp only
  intro X sign
  constructor
  · intro actual
    exact eight_dvd_tip_multiplier actual.2.1.2
  · rintro ⟨q, rfl⟩
    have hq : 0 < q := by omega
    have he : (8 : ℚ) / ((8 * q : ℕ) : ℚ) = 1 / q := by
      push_cast
      field_simp
    rw [he] at sign ⊢
    have hm : (0 : ℚ) < 1 / q := by positivity
    refine ⟨?_, (signed_tip_height q hq X sign).1⟩
    have reach := (two_sheet_reachability ((1 : ℚ) / q) 0 (output X 0)).mpr
    apply (by simpa only [Nat.zero_add, Function.iterate_one] using reach)
    refine ⟨X, 0, rfl, ?_⟩
    rw [ite_eq_right hm.ne', pow_one]
    rcases sign with rfl | rfl <;> simp [show (q : ℚ) ≠ 0 by positivity]

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution
