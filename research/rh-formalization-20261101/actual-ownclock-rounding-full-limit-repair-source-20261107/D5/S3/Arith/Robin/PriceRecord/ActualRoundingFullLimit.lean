/- SOURCE-ONLY ASSEMBLY CANDIDATE — UNCOMPILED.
   This module assembles the literal actual-prime integer rounding gap from the
   supplied finite estimates, genuine PNT suppliers, finite prime shells, and
   the finite theta Abel tail.  No convergence result is assumed as a premise.
   No kernel, official, or RH acceptance claim is made here. -/

import D5.S3.Arith.Robin.PriceRecord.ActualRoundingCompactUniform
import D5.S3.Arith.Robin.PriceRecord.ActualRoundingPrimeRescaling
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.ActualRoundingFullLimit

open Finset Filter Real Set
open scoped Topology Chebyshev
open D5.S3.Arith.Robin
open BoundaryPrimePrice ActualRoundingGapEstimates
open ActualRoundingPrimeSuppliers ActualRoundingCompactUniform
open ActualRoundingPrimeRescaling

/-- The exact limiting profile after multiplying the literal gap by `L`. -/
def profile (L p : ℝ) : ℝ := min (L / p ^ (2 : ℕ)) (1 / 2)

def tau : ℝ := Real.sqrt 2

private lemma tau_pos : 0 < tau := by
  dsimp [tau]
  positivity

private lemma tau_sq : tau ^ (2 : ℕ) = 2 := by
  dsimp [tau]
  norm_num
  exact sq_sqrt (by norm_num)

private lemma primeInterval_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    primeInterval a c = primeInterval a b ∪ primeInterval b c := by
  classical
  have hfa : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hbc' : ⌊b⌋₊ ≤ ⌊c⌋₊ := Nat.floor_mono hbc
  ext p
  simp only [primeInterval, mem_filter, mem_Ioc, mem_union]
  by_cases hp : p.Prime <;> simp only [hp, and_true, true_and]
  · constructor
    · intro h
      by_cases hpb : p ≤ ⌊b⌋₊
      · exact Or.inl ⟨h.1, hpb⟩
      · exact Or.inr ⟨Nat.lt_of_not_ge hpb, h.2⟩
    · intro h
      rcases h with h | h
      · exact ⟨h.1, h.2.trans hbc'⟩
      · exact ⟨h.1.trans hfa, h.2⟩
  · simp

private lemma profile_left {L p : ℝ} (hL : 0 < L) (hp : 1 < p)
    (hpc : p ≤ tau * Real.sqrt L) :
    profile L p = 1 / 2 := by
  have hs : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hp0 : 0 < p := by linarith
  have hp2 : p ^ (2 : ℕ) ≤ (tau * Real.sqrt L) ^ (2 : ℕ) := by
    exact pow_le_pow_left' hpc 2
  have hsq : (tau * Real.sqrt L) ^ (2 : ℕ) = 2 * L := by
    rw [mul_pow, tau_sq, Real.sq_sqrt hL.le]
    ring
  have hhalf : (1 / 2 : ℝ) ≤ L / p ^ (2 : ℕ) := by
    apply (le_div_iff₀ (pow_pos hp0 2)).2
    nlinarith [hp2, hsq]
  dsimp [profile]
  exact min_eq_right hhalf

private lemma profile_right {L p : ℝ} (hL : 0 < L)
    (hp : tau * Real.sqrt L < (p : ℝ)) :
    profile L p = L / p ^ (2 : ℕ) := by
  have hp0 : 0 < p := by
    have : 0 < tau * Real.sqrt L := mul_pos tau_pos (Real.sqrt_pos.mpr hL)
    linarith
  have hp2 : (tau * Real.sqrt L) ^ (2 : ℕ) < p ^ (2 : ℕ) := by
    gcongr
  have hsq : (tau * Real.sqrt L) ^ (2 : ℕ) = 2 * L := by
    rw [mul_pow, tau_sq, Real.sq_sqrt hL.le]
    ring
  have hhalf : L / p ^ (2 : ℕ) < (1 / 2 : ℝ) := by
    apply (div_lt_iff₀ (pow_pos hp0 2)).2
    nlinarith [hp2, hsq]
  dsimp [profile]
  exact min_eq_left hhalf.le

private lemma profile_shell_split {eps M L : ℝ} (heps : 0 < eps)
    (heM : tau < M) (hepsτ : eps ≤ tau) (hL : 0 < L) :
    (∑ p ∈ primeInterval (eps * Real.sqrt L) (M * Real.sqrt L),
        profile L (p : ℝ)) =
      (1 / 2 : ℝ) * (primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L)).card +
        L * (∑ p ∈ primeInterval (tau * Real.sqrt L) (M * Real.sqrt L),
          (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by
  classical
  have hs : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have h₁ : eps * Real.sqrt L ≤ tau * Real.sqrt L :=
    mul_le_mul_of_nonneg_right hepsτ hs
  have h₂ : tau * Real.sqrt L ≤ M * Real.sqrt L :=
    mul_le_mul_of_nonneg_right heM.le hs
  have hu := primeInterval_union h₁ h₂
  have hdis : Disjoint (primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L))
      (primeInterval (tau * Real.sqrt L) (M * Real.sqrt L)) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact (Nat.not_lt_of_ge ((mem_filter.mp hp₁).1.2))
      ((mem_filter.mp hp₂).1.1)
  rw [hu]
  rw [sum_union hdis]
  · have hleft : ∀ p ∈ primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L),
        profile L (p : ℝ) = (1 / 2 : ℝ) := by
      intro p hp
      obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
      obtain ⟨_, hpupper⟩ := mem_Ioc.mp hpI
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
      have hpc : (p : ℝ) ≤ (⌊tau * Real.sqrt L⌋₊ : ℝ) := by
        exact_mod_cast hpupper
      exact profile_left hL hp1
        (hpc.trans (Nat.floor_le (mul_nonneg tau_pos.le hs)))
    have hright : ∀ p ∈ primeInterval (tau * Real.sqrt L) (M * Real.sqrt L),
        profile L (p : ℝ) = L / (p : ℝ) ^ (2 : ℕ) := by
      intro p hp
      obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
      obtain ⟨hplower, _⟩ := mem_Ioc.mp hpI
      have hfloor : (⌊tau * Real.sqrt L⌋₊ : ℝ) < p := by
        exact_mod_cast hplower
      have hnext : tau * Real.sqrt L < (⌊tau * Real.sqrt L⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hpgt : tau * Real.sqrt L < (p : ℝ) := by
        have hn : ⌊tau * Real.sqrt L⌋₊ + 1 ≤ p := Nat.succ_le_iff.mpr hplower
        exact hnext.trans_le (by exact_mod_cast hn)
      exact profile_right hL hpgt
    calc
      (∑ x ∈ primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L), profile L (x : ℝ)) +
          ∑ x ∈ primeInterval (tau * Real.sqrt L) (M * Real.sqrt L), profile L (x : ℝ) =
        (∑ x ∈ primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L), (1 / 2 : ℝ)) +
          ∑ x ∈ primeInterval (tau * Real.sqrt L) (M * Real.sqrt L),
            L / (x : ℝ) ^ (2 : ℕ) := by
          congr 1
          · apply sum_congr rfl
            intro x hx
            exact hleft x hx
          · apply sum_congr rfl
            intro x hx
            exact hright x hx
      _ = (1 / 2 : ℝ) * (primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L)).card +
          L * (∑ x ∈ primeInterval (tau * Real.sqrt L) (M * Real.sqrt L),
            (1 : ℝ) / (x : ℝ) ^ (2 : ℕ)) := by
          calc
            (∑ x ∈ primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L),
                (1 / 2 : ℝ)) +
                ∑ x ∈ primeInterval (tau * Real.sqrt L) (M * Real.sqrt L),
                  L / (x : ℝ) ^ (2 : ℕ) =
              ((primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L)).card : ℝ) *
                  (1 / 2 : ℝ) +
                ∑ x ∈ primeInterval (tau * Real.sqrt L) (M * Real.sqrt L),
                  L / (x : ℝ) ^ (2 : ℕ) := by
                    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat]
            _ = (1 / 2 : ℝ) *
                  (primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L)).card +
                L * (∑ x ∈ primeInterval (tau * Real.sqrt L) (M * Real.sqrt L),
                  (1 : ℝ) / (x : ℝ) ^ (2 : ℕ)) := by
                    rw [← Finset.mul_sum]
                    apply congrArg (fun s : ℝ =>
                      ((primeInterval (eps * Real.sqrt L) (tau * Real.sqrt L)).card : ℝ) *
                        (1 / 2 : ℝ) + s)
                    apply sum_congr rfl
                    intro x hx
                    ring

/-- The profile shell has the exact limit obtained by the two genuine finite
prime suppliers; the split assigns the equality point to the constant branch. -/
theorem profile_shell_limit {eps M : ℝ} (heps : 0 < eps)
    (hepsτ : eps < tau) (heM : tau < M) :
    Tendsto (fun L : ℝ => log L / sqrt L *
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L), profile L (p : ℝ)))
      atTop (𝓝 (2 * sqrt 2 - eps - 2 / M)) := by
  have hsq := prime_square_shell_sqrt_scale tau_pos
    (lt_of_lt_of_le tau_pos (le_of_lt heM)) heM.le
  have hsplit : ∀ᶠ L : ℝ in atTop,
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L), profile L (p : ℝ)) =
        (1 / 2 : ℝ) * (primeInterval (eps * sqrt L) (tau * sqrt L)).card +
          L * (∑ p ∈ primeInterval (tau * sqrt L) (M * sqrt L),
            (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact profile_shell_split heps heM hepsτ.le hL
  have hcount' : Tendsto (fun L : ℝ =>
      (log L / sqrt L) * ((1 / 2 : ℝ) *
        (primeInterval (eps * sqrt L) (tau * sqrt L)).card)) atTop
      (𝓝 (tau - eps)) := by
    have hc := prime_interval_count_sqrt_scale heps tau_pos tau_pos.le
    have hc' := hc.mul_const (1 / 2 : ℝ)
    have heq : (2 * (tau - eps)) * (1 / 2 : ℝ) = tau - eps := by ring
    rw [heq] at hc'
    apply hc'.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    have hs : 0 < sqrt L := sqrt_pos.mpr (by linarith)
    field_simp
    ring
  have hsq' : Tendsto (fun L : ℝ =>
      log L / sqrt L * (L *
        (∑ p ∈ primeInterval (tau * sqrt L) (M * sqrt L),
          (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)))) atTop (𝓝 (2 * (1 / tau - 1 / M))) := by
    have h := hsq
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hs : 0 < sqrt L := sqrt_pos.mpr hL
    have hs2 : (sqrt L) ^ (2 : ℕ) = L := sq_sqrt hL.le
    calc
      log L / sqrt L * (L *
          (∑ p ∈ primeInterval (tau * sqrt L) (M * sqrt L),
            (1 : ℝ) / (p : ℝ) ^ (2 : ℕ))) =
          log L / sqrt L * ((sqrt L) ^ (2 : ℕ) *
            (∑ p ∈ primeInterval (tau * sqrt L) (M * sqrt L),
              (1 : ℝ) / (p : ℝ) ^ (2 : ℕ))) := by rw [hs2]
      _ = sqrt L * log L *
          (∑ p ∈ primeInterval (tau * sqrt L) (M * sqrt L),
            (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by
        field_simp [hs.ne']
        ring
  have h := hcount'.add hsq'
  have heq : (tau - eps) + 2 * (1 / tau - 1 / M) =
      2 * sqrt 2 - eps - 2 / M := by
    dsimp [tau]
    have hs2 : sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
    ring
  rw [heq] at h
  apply h.congr'
  filter_upwards [hsplit, eventually_gt_atTop (0 : ℝ)] with L hsplitL hL
  rw [hsplitL]
  ring

private lemma compact_error_sum_bound {eps M : ℝ} (heps : 0 < eps) (heM : eps < M) :
    ∀ᶠ L : ℝ in atTop,
      |(log L / sqrt L) *
        (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
          (L * integerGap (p : ℝ) (ownLambda L) - profile L (p : ℝ)))| ≤
      |((primeInterval (eps * sqrt L) (M * sqrt L)).card : ℝ) * log L / sqrt L| *
        compactError eps M L := by
  filter_upwards [eventual_compact_gap_majorant heps heM,
    eventually_gt_atTop (1 : ℝ)] with L hbound hL
  have hs : 0 < sqrt L := sqrt_pos.mpr (by linarith)
  have hq : 0 < log L := log_pos hL
  let S := primeInterval (eps * sqrt L) (M * sqrt L)
  let a : ℝ := log L / sqrt L
  have ha : 0 ≤ a := div_nonneg hq.le hs.le
  calc
    |a * (∑ p ∈ S, (L * integerGap (p : ℝ) (ownLambda L) - profile L (p : ℝ)))| =
        |a| * |∑ p ∈ S, (L * integerGap (p : ℝ) (ownLambda L) - profile L (p : ℝ))| := by rw [abs_mul]
    _ ≤ |a| * (∑ p ∈ S, |L * integerGap (p : ℝ) (ownLambda L) - profile L (p : ℝ)|) := by
      gcongr
      exact abs_sum_le_sum_abs
    _ ≤ |a| * ((S.card : ℝ) * compactError eps M L) := by
      gcongr
      rw [← sum_const]
      apply sum_le_sum
      intro p hp
      have hpI := (mem_filter.mp (by simpa [S] using hp)).1
      obtain ⟨hplower, hpupper⟩ := mem_Ioc.mp hpI
      have hplower' : eps * sqrt L < (p : ℝ) := by
        have hfloor : (⌊eps * sqrt L⌋₊ : ℝ) < p := by exact_mod_cast hplower
        exact (Nat.lt_floor_add_one _).trans_le (by
          have : ⌊eps * sqrt L⌋₊ + 1 ≤ p := Nat.succ_le_iff.mpr hplower
          exact_mod_cast this)
      have hpupper' : (p : ℝ) ≤ M * sqrt L := by
        have hfloor : (p : ℝ) ≤ (⌊M * sqrt L⌋₊ : ℝ) := by exact_mod_cast hpupper
        exact hfloor.trans (Nat.floor_le (mul_nonneg (by positivity) (sqrt_nonneg _)))
      exact hbound (p : ℝ) hplower'.le hpupper'
    _ = |(S.card : ℝ) * log L / sqrt L| * compactError eps M L := by
      rw [abs_of_nonneg ha]
      dsimp [a]
      rw [abs_mul]
      congr 1
      ring

private lemma compact_error_sum_zero {eps M : ℝ} (heps : 0 < eps) (heM : eps < M) :
    Tendsto (fun L : ℝ => (log L / sqrt L) *
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
        (L * integerGap (p : ℝ) (ownLambda L) - profile L (p : ℝ))))
      atTop (𝓝 0) := by
  have hc := prime_interval_count_sqrt_scale heps (lt_of_lt heps heM)
    (le_of_lt heM)
  have hcabs : Tendsto (fun L : ℝ =>
      |((primeInterval (eps * sqrt L) (M * sqrt L)).card : ℝ) * log L / sqrt L|)
      atTop (𝓝 |2 * (M - eps)|) := by
    have h := hc.abs
    apply h.congr'
    filter_upwards [] with L
    ring_nf
  have hprod := hcabs.mul (compactError_tendsto_zero heps (M := M))
  have hbound := compact_error_sum_bound heps heM
  have habs : Tendsto (fun L : ℝ => |(log L / sqrt L) *
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
        (L * integerGap (p : ℝ) (ownLambda L) - profile L (p : ℝ)))|)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun L => abs_nonneg _)) hbound
    simpa using hprod
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs

/-- The actual integer gap over a fixed compact shell has the profile limit. -/
theorem actual_compact_gap_limit {eps M : ℝ} (heps : 0 < eps)
    (hepsτ : eps < tau) (heM : tau < M) :
    Tendsto (fun L : ℝ => sqrt L * log L *
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
        integerGap (p : ℝ) (ownLambda L))) atTop
      (𝓝 (2 * sqrt 2 - eps - 2 / M)) := by
  have hp := profile_shell_limit heps hepsτ heM
  have hz := compact_error_sum_zero heps (lt_trans hepsτ heM)
  have h := hp.add hz
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have hs : 0 < sqrt L := sqrt_pos.mpr (by linarith)
  have hq : 0 < log L := log_pos hL
  have hs2 : (sqrt L) ^ (2 : ℕ) = L := sq_sqrt (by linarith)
  rw [← sum_add_distrib]
  calc
    sqrt L * log L * ∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
        integerGap (p : ℝ) (ownLambda L) =
      (log L / sqrt L) * ∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
        L * integerGap (p : ℝ) (ownLambda L) := by
          calc
            sqrt L * log L * ∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
                integerGap (p : ℝ) (ownLambda L) =
              (log L / sqrt L) * ((sqrt L) ^ (2 : ℕ) *
                ∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
                  integerGap (p : ℝ) (ownLambda L)) := by
                    field_simp [hs.ne']
                    ring
            _ = (log L / sqrt L) * ∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
                L * integerGap (p : ℝ) (ownLambda L) := by rw [hs2]
    _ = (log L / sqrt L) *
        (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
          (L * integerGap (p : ℝ) (ownLambda L) - profile L (p : ℝ)) +
          profile L (p : ℝ)) := by
          rw [sum_add_distrib]
          congr 2
          apply sum_congr rfl
          intro p hp
          ring
    _ = (log L / sqrt L) *
        (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L), profile L (p : ℝ)) +
        (log L / sqrt L) *
        (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
          (L * integerGap (p : ℝ) (ownLambda L) - profile L (p : ℝ))) := by ring

private lemma prime_support_partition {eps M L : ℝ} (heps : 0 < eps)
    (heM : eps < M) (hLM : M * sqrt L ≤ L) :
    actualPrimeGapSum L =
      (∑ p ∈ Nat.primesLE ⌊eps * sqrt L⌋₊,
        integerGap (p : ℝ) (ownLambda L)) +
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
        integerGap (p : ℝ) (ownLambda L)) +
      (∑ p ∈ primeInterval (M * sqrt L) L,
        integerGap (p : ℝ) (ownLambda L)) := by
  classical
  have h₁ : eps * sqrt L ≤ M * sqrt L :=
    mul_le_mul_of_nonneg_right heM.le (sqrt_nonneg _)
  have h₂ : M * sqrt L ≤ L := hLM
  let A : Finset ℕ := Nat.primesLE ⌊eps * sqrt L⌋₊
  let B : Finset ℕ := primeInterval (eps * sqrt L) (M * sqrt L)
  let C : Finset ℕ := primeInterval (M * sqrt L) L
  have hset : Nat.primesLE ⌊L⌋₊ = (A ∪ B) ∪ C := by
    ext p
    constructor
    · intro hpL
      rcases Nat.mem_primesLE.mp hpL with ⟨hpLbound, hpprime⟩
      by_cases hsmall : p ≤ ⌊eps * sqrt L⌋₊
      · apply Finset.mem_union.mpr
        exact Or.inl (by
          apply Nat.mem_primesLE.mpr
          exact ⟨hsmall, hpprime⟩)
      · by_cases hcompact : p ≤ ⌊M * sqrt L⌋₊
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_filter.mpr
          exact ⟨mem_Ioc.mpr ⟨Nat.lt_of_not_ge hsmall, hcompact⟩, hpprime⟩
        · apply Finset.mem_union.mpr
          right
          apply Finset.mem_filter.mpr
          exact ⟨mem_Ioc.mpr ⟨Nat.lt_of_not_ge hcompact, hpLbound⟩, hpprime⟩
    · intro hpABC
      rcases Finset.mem_union.mp hpABC with hpAB | hpC
      · rcases Finset.mem_union.mp hpAB with hpA | hpB
        · rcases Nat.mem_primesLE.mp (by simpa [A] using hpA) with ⟨hpa, hpprime⟩
          exact Nat.mem_primesLE.mpr ⟨hpa.trans (Nat.floor_mono h₁), hpprime⟩
        · rcases Finset.mem_filter.mp (by simpa [B] using hpB) with ⟨hpI, hpprime⟩
          rcases mem_Ioc.mp hpI with ⟨hplower, hpupper⟩
          exact Nat.mem_primesLE.mpr
            ⟨hpupper.trans (Nat.floor_mono h₂), hpprime⟩
      · rcases Finset.mem_filter.mp (by simpa [C] using hpC) with ⟨hpI, hpprime⟩
        rcases mem_Ioc.mp hpI with ⟨_, hpupper⟩
        exact Nat.mem_primesLE.mpr
          ⟨hpupper.trans (Nat.floor_mono h₂), hpprime⟩
  have hdisAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hpA' : p ≤ ⌊eps * sqrt L⌋₊ := by simpa [A] using hpA
    have hpB' : ⌊eps * sqrt L⌋₊ < p :=
      ((mem_filter.mp (by simpa [B] using hpB)).1.1)
    exact (Nat.not_lt_of_ge hpA') hpB'
  have hdisABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hpAB hpC
    rcases Finset.mem_union.mp hpAB with hpA | hpB
    · have hpA' : p ≤ ⌊eps * sqrt L⌋₊ := by simpa [A] using hpA
      have hpC' : ⌊M * sqrt L⌋₊ < p :=
        ((mem_filter.mp (by simpa [C] using hpC)).1.1)
      exact (Nat.not_lt_of_ge (hpA'.trans (Nat.floor_mono h₂))) hpC'
    · have hpB' : p ≤ ⌊M * sqrt L⌋₊ :=
        ((mem_filter.mp (by simpa [B] using hpB)).1.2)
      have hpC' : ⌊M * sqrt L⌋₊ < p :=
        ((mem_filter.mp (by simpa [C] using hpC)).1.1)
      exact (Nat.not_lt_of_ge hpB') hpC'
  rw [actualPrimeGapSum, hset, sum_union hdisABC, sum_union hdisAB]
  rfl

private lemma prime_sum_nonneg {L : ℝ} (hL : 1 < L) {S : Finset ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    0 ≤ ∑ p ∈ S, integerGap (p : ℝ) (ownLambda L) := by
  have hlam : 0 < ownLambda L := by
    dsimp [ownLambda]
    exact div_pos (by norm_num) (mul_pos (by linarith) (log_pos hL))
  apply Finset.sum_nonneg
  intro p hp
  exact (integer_gap_global_bounds (by exact_mod_cast (hprime p hp).one_lt) hlam).1

private lemma support_nonneg {L : ℝ} (hL : 1 < L) :
    0 ≤ sqrt L * log L * actualPrimeGapSum L := by
  have hs : 0 ≤ sqrt L := sqrt_nonneg _
  have hq : 0 ≤ log L := (log_pos hL).le
  have hsum : 0 ≤ actualPrimeGapSum L := by
    dsimp [actualPrimeGapSum]
    apply prime_sum_nonneg hL
    intro p hp
    exact (Nat.mem_primesLE.mp hp).2
  exact mul_nonneg (mul_nonneg hs hq) hsum

private lemma scaled_log_endpoint {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => sqrt L * log L / (c * sqrt L * log (c * sqrt L)))
      atTop (𝓝 (2 / c)) := by
  have h := ((D5.S3.Arith.Robin.EulerLayerRootCorrection.log_sqrt_scale hc).inv₀
    (by norm_num : (1 / 2 : ℝ) ≠ 0)).div_const c
  norm_num only [one_div, inv_inv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_sqrt_atTop.const_mul_atTop hc).eventually (eventually_gt_atTop (1 : ℝ))]
    with L hL hcs
  have hs : sqrt L ≠ 0 := (sqrt_pos.mpr (by linarith : 0 < L)).ne'
  have hq : log L ≠ 0 := (log_pos hL).ne'
  have hcq : log (c * sqrt L) ≠ 0 := (log_pos hcs).ne'
  field_simp
  <;> ring

private lemma large_tail_majorant_limit {M rho : ℝ} (hM : 0 < M) (hrho : 0 ≤ rho) :
    Tendsto (fun L : ℝ => sqrt L * log L *
        ((1 - ((M * sqrt L) ^ (2 : ℕ))⁻¹)⁻¹ *
        ((1 + 3 * rho) / (M * sqrt L * log (M * sqrt L))))) atTop
      (𝓝 (2 * (1 + 3 * rho) / M)) := by
  have hscale := scaled_log_endpoint hM
  have hsqrt : Tendsto (fun L : ℝ => (M * sqrt L) ^ (2 : ℕ)) atTop atTop := by
    exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (tendsto_sqrt_atTop.const_mul_atTop hM)
  have hinv : Tendsto (fun L : ℝ => ((M * sqrt L) ^ (2 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hfac : Tendsto (fun L : ℝ =>
      (1 - ((M * sqrt L) ^ (2 : ℕ))⁻¹)⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    exact (tendsto_inv₀ (by norm_num : (1 : ℝ) ≠ 0)).comp h
  have h := hfac.mul (hscale.const_mul (1 + 3 * rho))
  have heq : (1 : ℝ) * (2 / M * (1 + 3 * rho)) = 2 * (1 + 3 * rho) / M := by ring
  rw [heq] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_sqrt_atTop.const_mul_atTop hM).eventually (eventually_gt_atTop (1 : ℝ))]
    with L hL hML
  have hs : 0 < sqrt L := sqrt_pos.mpr (by linarith)
  have hq : 0 < log L := log_pos hL
  have hm : 0 < M * sqrt L := mul_pos hM hs
  field_simp [hs.ne', hM.ne', hq.ne', (log_pos hML).ne']
  ring

private lemma eventual_large_tail_bound {M rho eta : ℝ} (hM : 0 < M)
    (hrho : 0 < rho) (heta : 0 < eta) :
    ∀ᶠ L : ℝ in atTop, 1 < L → M * sqrt L ≤ L →
      sqrt L * log L *
        (∑ p ∈ primeInterval (M * sqrt L) L,
          integerGap (p : ℝ) (ownLambda L)) <
      2 * (1 + 3 * rho) / M + eta := by
  have hlim := large_tail_majorant_limit hM hrho.le
  have hlt := hlim.eventually_lt_const heta
  obtain ⟨Y, hY, htail⟩ := eventual_prime_gap_tail_bound hrho
  filter_upwards [hlt, (tendsto_sqrt_atTop.const_mul_atTop hM).eventually_ge_atTop Y]
    with L hbound hYL
  intro hL hLM
  have hy : 1 < M * sqrt L := by
    have : 1 < M * sqrt L := lt_of_lt_of_le (by norm_num) hYL
    exact this
  have htail' := htail L (M * sqrt L) L hL hYL hLM
  have hbound' := mul_le_mul_of_nonneg_left htail'
    (mul_nonneg (sqrt_nonneg _) (log_pos hL).le)
  simpa [mul_assoc, mul_left_comm, mul_comm] using hbound'.trans_lt hbound

private lemma eventual_compact_lower {eps M eta : ℝ} (heps : 0 < eps)
    (hepsτ : eps < tau) (heM : tau < M) (heta : 0 < eta) :
    ∀ᶠ L : ℝ in atTop, 1 < L → M * sqrt L ≤ L →
      2 * sqrt 2 - eps - 2 / M - eta <
        sqrt L * log L *
          (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
            integerGap (p : ℝ) (ownLambda L)) := by
  have h := (actual_compact_gap_limit heps hepsτ heM).eventually_gt_const heta
  filter_upwards [h] with L hL
  intro _ _
  exact hL

/-- The exact actual-prime full limit. The compact profile, both finite tails,
and the support partition are all proved below from the supplied suppliers. -/
theorem actual_prime_gap_limit :
    Tendsto (fun L : ℝ => sqrt L * log L * actualPrimeGapSum L)
      atTop (𝓝 (2 * sqrt 2)) := by
  refine Metric.tendsto_atTop.2 ?_
  intro eta heta
  let eps : ℝ := min (sqrt 2 / 4) (eta / 8)
  let M : ℝ := max (2 * sqrt 2) (32 / eta)
  have heps : 0 < eps := by
    dsimp [eps]
    positivity
  have hepsτ : eps < tau := by
    dsimp [eps, tau]
    exact lt_of_le_of_lt (min_le_left _ _) (by positivity)
  have hM : tau < M := by
    dsimp [M, tau]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le tau_pos (le_of_lt hM)
  have hsmall := eventual_small_prime_gap_bound heps (eta / 8) (by positivity)
  have hlarge := eventual_large_tail_bound hMpos (by norm_num) (eta / 8)
  have hcompact := eventual_compact_lower heps hepsτ hM (eta / 8)
  have hupper := (actual_compact_gap_limit heps hepsτ hM).eventually_lt_const (eta / 8)
  have hcut : ∀ᶠ L : ℝ in atTop, 1 < L ∧ M * sqrt L ≤ L := by
    filter_upwards [eventually_gt_atTop (max (1 : ℝ) (M ^ (2 : ℕ))),
      eventually_gt_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    have hs : 0 < sqrt L := sqrt_pos.mpr hL0
    have hs2 : (sqrt L) ^ (2 : ℕ) = L := sq_sqrt hL0.le
    have hM2 : M ^ (2 : ℕ) < L := by
      exact (le_max_left (1 : ℝ) (M ^ (2 : ℕ))).trans_lt hL
    have hMle : M ≤ sqrt L := by
      nlinarith [hM2, hs2, hMpos]
    constructor
    · exact hL1
    · have hmul := mul_le_mul_of_nonneg_right hMle hs.le
      nlinarith [hmul, hs2]
  filter_upwards [hsmall, hlarge, hcompact, hupper, hcut] with L hsmall hlarge hcompact hupper hcut
  have hpart := prime_support_partition heps hM.le hcut.2
  rw [hpart]
  have hs : 0 < sqrt L := sqrt_pos.mpr (by linarith [hcut.1])
  have hq : 0 < log L := log_pos hcut.1
  have hnorm : 0 ≤ sqrt L * log L := mul_nonneg hs.le hq.le
  have hsmall' := hsmall
  have hlarge' := hlarge hcut.1 hcut.2
  have hcompact' := hcompact hcut.1 hcut.2
  have hupper' := hupper
  rw [Real.dist_eq]
  apply abs_lt.2
  constructor
  · calc
      -eta < (2 * sqrt 2 - eps - 2 / M - eta / 8) - 2 * sqrt 2 := by
        dsimp [eps, M]
        have he : eps + 2 / M ≤ 7 * eta / 8 := by
          dsimp [eps, M]
          have hMbound : 2 / M ≤ eta / 16 := by
            apply (div_le_iff₀ (by positivity : 0 < M)).2
            have hm : 32 / eta ≤ M := le_max_right _ _
            have hη : 0 < eta := heta
            have hprod : 32 ≤ eta * M := by
              have := (div_le_iff₀ hη).mp hm
              nlinarith
            nlinarith
          have hepsbound : eps ≤ eta / 8 := min_le_right _ _
          linarith
        linarith
      _ < (sqrt L * log L *
          (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
            integerGap (p : ℝ) (ownLambda L))) - 2 * sqrt 2 := by linarith
      _ ≤ (sqrt L * log L * actualPrimeGapSum L) - 2 * sqrt 2 := by
        have hnonnegsmall : 0 ≤ sqrt L * log L *
            (∑ p ∈ Nat.primesLE ⌊eps * sqrt L⌋₊,
              integerGap (p : ℝ) (ownLambda L)) := by
          have hsum := prime_sum_nonneg hcut.1 (S := Nat.primesLE ⌊eps * sqrt L⌋₊)
            (fun p hp => (Nat.mem_primesLE.mp hp).2)
          exact mul_nonneg hnorm hsum
        have hnonneglarge : 0 ≤ sqrt L * log L *
            (∑ p ∈ primeInterval (M * sqrt L) L,
              integerGap (p : ℝ) (ownLambda L)) := by
          have hsum := prime_sum_nonneg hcut.1
            (S := primeInterval (M * sqrt L) L)
            (fun p hp => (mem_filter.mp hp).2)
          exact mul_nonneg hnorm hsum
        linarith
  · calc
      (sqrt L * log L * actualPrimeGapSum L) - 2 * sqrt 2 ≤
          (sqrt L * log L *
            (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
              integerGap (p : ℝ) (ownLambda L))) - 2 * sqrt 2 +
          (eps + eta / 8) + (2 * (1 + 3 * (1 : ℝ)) / M + eta / 8) := by
            have hsbound := hsmall'.le
            have hlbound := hlarge'.le
            have hnonneg := support_nonneg hcut.1
            nlinarith
      _ < eta := by
        have hM32 : 32 / eta ≤ M := le_max_right _ _
        have htail : 8 / M ≤ eta / 4 := by
          apply (div_le_iff₀ (by positivity : 0 < M)).2
          have hprod : 32 ≤ eta * M := by
            have := (div_le_iff₀ heta).mp hM32
            nlinarith
          nlinarith
        have hepsbound : eps ≤ eta / 8 := min_le_right _ _
        linarith

/-- A concrete eventual lower bound requested by the goal artifact. -/
theorem eventual_five_halves :
    ∀ᶠ L : ℝ in atTop,
      (5 / 2 : ℝ) < sqrt L * log L * actualPrimeGapSum L := by
  have hsqrt : (5 / 4 : ℝ) < sqrt 2 := by
    apply (lt_sqrt (by norm_num)).2
    norm_num
  let delta : ℝ := (2 * sqrt 2 - 5 / 2) / 2
  have hdelta : 0 < delta := by
    dsimp [delta]
    nlinarith
  have h := actual_prime_gap_limit.eventually_gt_const hdelta
  filter_upwards [h] with L hL
  dsimp [delta] at hL
  nlinarith

end D5.S3.Arith.Robin.PriceRecord.ActualRoundingFullLimit
