/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inclusive prime counts by leading digit and their integral error bounds. -/

import D5.S3.Analytic.Asymptotics.PrimeDigits.PrimeApprox
import D5.S3.Analytic.Asymptotics.PrimeDigits.DigitGeometry

open Real Set MeasureTheory intervalIntegral
open Finset (mem_filter)
noncomputable section

namespace Hyman

def primeLeading (d : ℕ) (N : ℝ) : ℝ :=
  letI := Classical.propDecidable
  (Nat.count (fun p ↦ p.Prime ∧ (p : ℝ) ∈ digitSet d) (⌊N⌋₊ + 1) : ℝ)

def low (d j : ℕ) : ℝ := d * (10 : ℝ)^j
def high (d j : ℕ) (N : ℝ) : ℝ :=
  max (low d j) (min N ((d + 1 : ℝ) * (10 : ℝ)^j))

abbrev clipped (d j : ℕ) (N : ℝ) := Ico (low d j) (high d j N)

private theorem low_ge_one {d : ℕ} (hd : 1 ≤ d) (j : ℕ) : 1 ≤ low d j := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold low
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))

private theorem high_complete {d j : ℕ} (hd' : d ≤ 9) {N : ℝ} (hj : j < K N)
    (hN : 1 ≤ N) : high d j N = (d + 1 : ℝ) * 10^j := by
  have hd : (d + 1 : ℝ) ≤ 10 := by exact_mod_cast (show d+1 ≤ 10 by omega)
  have hc : (d + 1 : ℝ) * (10 : ℝ)^j ≤ N := calc
    _ ≤ (10 : ℝ)^(j+1) := by rw [pow_succ']; gcongr
    _ ≤ (10 : ℝ)^K N := pow_le_pow_right₀ (by norm_num) hj
    _ ≤ N := (pow_K_bounds hN).1
  rw [high, min_eq_right hc, max_eq_right]
  unfold low
  gcongr
  linarith

private theorem clipped_subset {d j : ℕ} {N : ℝ} : clipped d j N ⊆ cell d (j : ℤ) := by
  intro x hx
  have hh := (lt_max_iff.mp hx.2).resolve_left (not_lt_of_ge hx.1)
  exact ⟨by simpa [cell, low] using hx.1, by simpa [cell] using (lt_min_iff.mp hh).2⟩

private theorem clipped_decomposition {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) {N : ℝ} (hN : 1 ≤ N) :
    digitSet d ∩ Ico 1 N = ⋃ j ∈ Finset.range (K N + 1), clipped d j N := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have he := cell_subset_decade hd hd' _ hj
    have hj₀ : 0 ≤ j := by
      by_contra! h
      have hx₀ : x < 1 := he.2.trans_le (by
        conv_rhs => rw [← zpow_zero (10 : ℝ)]
        exact zpow_le_zpow_right₀ (by norm_num) (show j + 1 ≤ 0 by omega))
      exact (not_lt_of_ge hx'.1) hx₀
    have hj₁ : j ≤ K N := by
      by_contra! h
      have hz : ((10 : ℝ)^(K N + 1)) ≤ (10 : ℝ)^j := by
        have hh : ((K N : ℤ) + 1) ≤ j := by omega
        simpa [zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), pow_succ] using
          zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) hh
      exact (not_lt_of_ge (hz.trans he.1)) (hx'.2.trans (pow_K_bounds hN).2)
    have hcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj₀
    refine ⟨j.toNat, by omega, ?_⟩
    have hj' : x ∈ cell d (j.toNat : ℤ) := hcast ▸ hj
    have hcell : x ∈ Ico (low d j.toNat) ((d + 1 : ℝ) * 10^j.toNat) := by
      simpa only [cell, low, zpow_natCast] using hj'
    exact ⟨hcell.1, (lt_min hx'.2 hcell.2).trans_le (le_max_right _ _)⟩
  · rintro ⟨j, hj, hx⟩
    have hh := (lt_max_iff.mp hx.2).resolve_left (not_lt_of_ge hx.1)
    exact ⟨mem_iUnion.mpr ⟨_, clipped_subset hx⟩, ⟨(low_ge_one hd j).trans hx.1, (lt_min_iff.mp hh).1⟩⟩

private theorem clipped_pairwise {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) (N : ℝ) :
    Pairwise (fun i j : ℕ ↦ Disjoint (clipped d i N) (clipped d j N)) := by
  intro i j hij
  exact (cell_disjoint hd hd' (show (i : ℤ) ≠ j by exact_mod_cast hij)).mono clipped_subset clipped_subset

private def kernel (t : ℝ) : ℝ := if 2 ≤ t then 1 / log t else 0

private theorem kernelIntegrable {b : ℝ} (_hb : 1 ≤ b) :
    IntegrableOn kernel (Ico 1 b) := by
  have hbnd : ∀ x : ℝ, ‖kernel x‖ ≤ 2 := by
    intro x
    unfold kernel
    split_ifs with h
    · have hl := log_two_half.trans_le (Real.log_le_log (by norm_num) h)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
      exact (div_le_iff₀ (by linarith)).2 (by linarith)
    · simp
  have hm : Measurable kernel := by
    unfold kernel
    exact Measurable.ite measurableSet_Ici (measurable_const.div Real.measurable_log) measurable_const
  exact (integrableOn_const (C := (2 : ℝ)) (measure_Ico_lt_top.ne)).norm.mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun x ↦ by simpa using hbnd x))

private theorem kernel_primitive {b : ℝ} (_hb : 1 ≤ b) :
    (∫ x in Ico 1 b, kernel x) = li b := by
  by_cases h : 2 ≤ b
  · rw [li, ite_eq_left h, integral_of_le h]
    have he : kernel = (Ici 2).indicator (fun x ↦ 1 / log x) := rfl
    rw [he, setIntegral_indicator measurableSet_Ici]
    have hi : Ico (1 : ℝ) b ∩ Ici 2 = Ico 2 b := by ext x; simp
    rw [hi, integral_Ico_eq_integral_Ioc]
  · rw [li, ite_eq_right h]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by
      simp [kernel, not_le_of_gt (hx.2.trans_le (le_of_not_ge h))])

private theorem kernel_diff {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ x in Ico a b, kernel x) = li b - li a := by
  have hb := ha.trans hab
  rw [← kernel_primitive hb, ← kernel_primitive ha]
  have hdis : Disjoint (Ico 1 a) (Ico a b) := by
    exact Set.disjoint_left.2 (fun _ hx hy ↦ (not_lt_of_ge hy.1) hx.2)
  have he : Ico (1 : ℝ) a ∪ Ico a b = Ico 1 b := Ico_union_Ico_eq_Ico ha hab
  have hi := kernelIntegrable hb
  have h := setIntegral_union (f := kernel) hdis measurableSet_Ico
    (hi.mono_set (Ico_subset_Ico_right hab)) (hi.mono_set (Ico_subset_Ico_left ha))
  rw [he] at h
  linarith

private theorem clipped_integral {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) {N : ℝ} (hN : 2 ≤ N) :
    (∫ t in (2 : ℝ)..N, weight d t / log t) =
      ∑ j ∈ Finset.range (K N + 1), (li (high d j N) - li (low d j)) := by
  have hn : 1 ≤ N := by linarith
  rw [integral_of_le hN, ← integral_Ico_eq_integral_Ioc]
  have he : (fun t : ℝ ↦ weight d t / log t) =
      (digitSet d).indicator (fun t ↦ 1 / log t) := by
    ext t
    by_cases ht : t ∈ digitSet d <;> simp [weight, ht]
  rw [he, setIntegral_indicator (digitSet_measurable d)]
  have hh : (∫ t in Ico (2 : ℝ) N ∩ digitSet d, 1 / log t) =
      ∫ t in digitSet d ∩ Ico 1 N, kernel t := by
    rw [show kernel = (Ici 2).indicator (fun x ↦ 1 / log x) from rfl,
      setIntegral_indicator measurableSet_Ici]
    have hset : Ico (2 : ℝ) N ∩ digitSet d = (digitSet d ∩ Ico 1 N) ∩ Ici 2 := by
      ext x : 1
      simp only [mem_inter_iff, mem_Ico, mem_Ici]
      constructor
      · rintro ⟨⟨h₂, h₃⟩, h₁⟩
        exact ⟨⟨h₁, by linarith, h₃⟩, h₂⟩
      · rintro ⟨⟨h₁, _, h₃⟩, h₂⟩
        exact ⟨⟨h₂, h₃⟩, h₁⟩
    rw [hset]
  rw [hh, clipped_decomposition hd hd' hn, integral_biUnion_finset]
  · exact Finset.sum_congr rfl (fun j hj ↦ kernel_diff (low_ge_one hd j) (le_max_left _ _))
  · exact fun j hj ↦ measurableSet_Ico
  · exact fun i _ j _ hij ↦ clipped_pairwise hd hd' N hij
  · intro j hj
    by_cases hp : low d j ≤ N
    · exact (kernelIntegrable hn).mono_set (Ico_subset_Ico (low_ge_one hd j)
        (max_le hp (min_le_left _ _)))
    · unfold clipped
      rw [show high d j N = low d j from max_eq_left ((min_le_left _ _).trans (le_of_not_ge hp))]
      simp

private theorem count_region {a b : ℝ} (hab : a ≤ b) :
    ((Finset.range ⌈b⌉₊ |>.filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ∈ Ico a b)).card : ℝ) =
      primesLT b - primesLT a := by
  have hu : ⌈a⌉₊ ≤ ⌈b⌉₊ := Nat.ceil_mono hab
  have he : ((Finset.range ⌈b⌉₊).filter Nat.Prime) =
      ((Finset.range ⌈a⌉₊).filter Nat.Prime) ∪
        ((Finset.range ⌈b⌉₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ∈ Ico a b)) := by
    ext p
    simp only [mem_filter, Finset.mem_range, Finset.mem_union, mem_Ico, ← Nat.lt_ceil, ← Nat.ceil_le]
    constructor
    · intro h
      by_cases ha : p < ⌈a⌉₊
      · exact Or.inl ⟨ha, h.2⟩
      · exact Or.inr ⟨h.1, h.2, by omega, h.1⟩
    · rintro (h | h)
      · exact ⟨h.1.trans_le hu, h.2⟩
      · exact ⟨h.1, h.2.1⟩
  have hd : Disjoint ((Finset.range ⌈a⌉₊).filter Nat.Prime)
      ((Finset.range ⌈b⌉₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ∈ Ico a b)) := by
    apply Finset.disjoint_left.mpr
    intro p
    simp only [mem_filter, Finset.mem_range, mem_Ico, ← Nat.lt_ceil, ← Nat.ceil_le]
    omega
  have h := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint hd] at h
  simp only [primesLT, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at h'
  linarith

private noncomputable def regionPrimes (a b : ℝ) (n : ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.range n).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ∈ Ico a b)

private theorem region_card {a b N : ℝ} (hab : a ≤ b) (hor : b ≤ N ∨ a = b) :
    ((regionPrimes a b ⌈N⌉₊).card : ℝ) = primesLT b - primesLT a := by
  classical
  rcases hor with h | h
  · have he : regionPrimes a b ⌈N⌉₊ = regionPrimes a b ⌈b⌉₊ := by
      ext p
      simp only [regionPrimes, mem_filter, Finset.mem_range, mem_Ico, ← Nat.lt_ceil]
      exact ⟨fun hh ↦ ⟨hh.2.2.2, hh.2⟩, fun hh ↦ ⟨hh.1.trans_le (Nat.ceil_mono h), hh.2⟩⟩
    rw [he]
    exact count_region hab
  · simp [regionPrimes, h]

private theorem primeLeading_strict {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) {N : ℝ} (hN : 1 ≤ N) :
    letI := Classical.propDecidable
    (Nat.count (fun p ↦ p.Prime ∧ (p : ℝ) ∈ digitSet d) ⌈N⌉₊ : ℝ) =
      ∑ j ∈ Finset.range (K N + 1), (primesLT (high d j N) - primesLT (low d j)) := by
  letI := Classical.propDecidable
  let regions := fun j ↦ regionPrimes (low d j) (high d j N) ⌈N⌉₊
  have hdis : (Finset.range (K N + 1) : Set ℕ).PairwiseDisjoint regions := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    simp only [regions, regionPrimes, mem_filter] at hp hp'
    exact Set.disjoint_left.mp (clipped_pairwise hd hd' N hij) hp.2.2 hp'.2.2
  have hunion : ((Finset.range ⌈N⌉₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ∈ digitSet d)) =
      (Finset.range (K N + 1)).disjiUnion regions hdis := by
    ext p
    rw [Finset.mem_disjiUnion]
    simp only [mem_filter, Finset.mem_range]
    constructor
    · intro hp
      have h₁ : (p : ℝ) ∈ digitSet d ∩ Ico 1 N :=
        ⟨hp.2.2, ⟨by exact_mod_cast hp.2.1.one_lt.le, Nat.lt_ceil.mp hp.1⟩⟩
      rw [clipped_decomposition hd hd' hN] at h₁
      simp only [mem_iUnion, Finset.mem_range] at h₁
      obtain ⟨j, hj, hj'⟩ := h₁
      refine ⟨j, hj, ?_⟩
      simp only [regions, regionPrimes, mem_filter, Finset.mem_range]
      exact ⟨hp.1, hp.2.1, hj'⟩
    · rintro ⟨j, hj, hp⟩
      simp only [regions, regionPrimes, mem_filter, Finset.mem_range] at hp
      exact ⟨hp.1, hp.2.1, mem_iUnion.mpr ⟨_, clipped_subset hp.2.2⟩⟩
  rw [Nat.count_eq_card_filter_range, hunion, Finset.card_disjiUnion]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  apply region_card (le_max_left _ _)
  by_cases hl : low d j ≤ N
  · exact Or.inl (max_le hl (min_le_left _ _))
  · exact Or.inr (max_eq_left ((min_le_left _ _).trans (le_of_not_ge hl))).symm

private theorem leading_endpoint {d : ℕ} {N : ℝ} :
    letI := Classical.propDecidable
    |primeLeading d N - (Nat.count (fun p ↦ p.Prime ∧ (p : ℝ) ∈ digitSet d) ⌈N⌉₊ : ℝ)| ≤ 1 := by
  letI := Classical.propDecidable
  let p : ℕ → Prop := fun n : ℕ ↦ n.Prime ∧ (n : ℝ) ∈ digitSet d
  letI : DecidablePred p := fun _ ↦ Classical.propDecidable _
  change |(Nat.count p (⌊N⌋₊ + 1) : ℝ) - Nat.count p ⌈N⌉₊| ≤ 1
  have hlo : ⌊N⌋₊ ≤ ⌈N⌉₊ := Nat.floor_le_ceil N
  have hhi : ⌈N⌉₊ ≤ ⌊N⌋₊ + 1 := Nat.ceil_le.2 (by push_cast; exact (Nat.lt_floor_add_one N).le)
  have h₁ : (Nat.count p ⌈N⌉₊ : ℝ) ≤ Nat.count p (⌊N⌋₊ + 1) := by exact_mod_cast Nat.count_monotone p hhi
  have h₂ : (Nat.count p (⌊N⌋₊ + 1) : ℝ) ≤ (Nat.count p ⌈N⌉₊ : ℝ) + 1 := by
    exact_mod_cast (calc
      Nat.count p (⌊N⌋₊ + 1) ≤ Nat.count p ⌊N⌋₊ + 1 := by
        rw [Nat.count_succ]
        apply Nat.add_le_add_left
        split
        · exact le_rfl
        · exact Nat.zero_le _
      _ ≤ Nat.count p ⌈N⌉₊ + 1 := Nat.add_le_add_right (Nat.count_monotone p hlo) 1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem K_mul_log_ten_le {N : ℝ} (hN : 1 ≤ N) : (K N : ℝ) * log 10 ≤ log N := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (pow_K_bounds hN).1

private theorem sqrt_powers (k : ℕ) :
    (∑ j ∈ Finset.range k, √((10 : ℝ)^(j+1))) ≤ (3 / 2) * √((10 : ℝ)^k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h₃ : (3 : ℝ) ≤ √10 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_nonneg 10]
    have h : 3 * √((10 : ℝ)^k) ≤ √((10 : ℝ)^(k+1)) := by
      rw [pow_succ', Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)]
      exact mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _)
    rw [Finset.sum_range_succ]
    linarith

private theorem approximation_diff (psiBound : PsiEstimate) {a b M N : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hM : b ≤ M) (hN : b ≤ N) :
    |(primesLT b - primesLT a) - (li b - li a)| ≤ 24002 + 8 * log N * √M := by
  have hL : 0 ≤ log N := Real.log_nonneg (ha.trans (hab.trans hN))
  have hPt {x : ℝ} (hx : 1 ≤ x) (hxM : x ≤ M) (hxN : x ≤ N) :
      4 * √x * log x ≤ 4 * log N * √M := by
    have h₁ := Real.sqrt_le_sqrt hxM
    have h₂ := Real.log_le_log (by linarith) hxN
    have h₃ := Real.log_nonneg hx
    calc
      _ ≤ 4 * √M * log N := by gcongr
      _ = _ := by ring
  have h₁ := (primeApprox psiBound ha).trans
    (add_le_add_right (hPt ha (hab.trans hM) (hab.trans hN)) _)
  have h₂ := (primeApprox psiBound (ha.trans hab)).trans
    (add_le_add_right (hPt (ha.trans hab) hM hN) _)
  rw [show (primesLT b - primesLT a) - (li b - li a) =
    (primesLT b - li b) - (primesLT a - li a) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))

theorem leading_count_approx (psiBound : PsiEstimate) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9)
    {N : ℝ} (hN : 2 ≤ N) (hW : 38 ≤ log N) :
    |primeLeading d N - (∫ t in (2 : ℝ)..N, weight d t / log t)| ≤
      20 * log N * √N + 50000 * log N := by
  letI := Classical.propDecidable
  have hn : 1 ≤ N := by linarith
  let err := fun j : ℕ ↦ (primesLT (high d j N) - primesLT (low d j)) -
    (li (high d j N) - li (low d j))
  have hW₀ : 0 ≤ log N := by linarith
  have hcnt := primeLeading_strict hd hd' hn
  have hend := leading_endpoint (d := d) (N := N)
  have he : (primeLeading d N - ∫ t in (2 : ℝ)..N, weight d t / log t) =
      (primeLeading d N - (Nat.count (fun p ↦ p.Prime ∧ (p : ℝ) ∈ digitSet d) ⌈N⌉₊ : ℝ))
        + ∑ j ∈ Finset.range (K N + 1), err j := by
    rw [hcnt, clipped_integral hd hd' hN]
    simp only [err, Finset.sum_sub_distrib]
    ring
  have sum_bound : (∑ j ∈ Finset.range (K N), |err j|) ≤
      24002 * (K N : ℝ) + 12 * log N * √N := by
    have hp (j : ℕ) (hj : j ∈ Finset.range (K N)) :
        |err j| ≤ 24002 + (8 * log N) * √((10 : ℝ)^(j+1)) := by
      have hj' := Finset.mem_range.mp hj
      have hb : high d j N ≤ (10 : ℝ)^(j+1) := by
        rw [high_complete hd' hj' hn, pow_succ']
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show d + 1 ≤ 10 from Nat.succ_le_succ hd')
      have hc : high d j N ≤ N :=
        hb.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hj').trans (pow_K_bounds hn).1)
      exact approximation_diff psiBound (low_ge_one hd j) (le_max_left _ _) hb hc
    calc
      _ ≤ ∑ j ∈ Finset.range (K N), (24002 + (8 * log N) * √((10 : ℝ)^(j+1))) :=
        Finset.sum_le_sum hp
      _ = 24002 * (K N : ℝ) + (8 * log N) * ∑ j ∈ Finset.range (K N), √((10 : ℝ)^(j+1)) := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm (24002 : ℝ)]
      _ ≤ _ := by
        have hh := (sqrt_powers (K N)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_K_bounds hn).1) (by norm_num))
        have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8 * log N by positivity)
        linarith
  have last_bound : |err (K N)| ≤ 24002 + 8 * log N * √N := by
    by_cases hz : low d (K N) ≤ N
    · have hb : high d (K N) N ≤ N := max_le hz (min_le_left _ _)
      exact approximation_diff psiBound (low_ge_one hd _) (le_max_left _ _) hb hb
    · have hs : high d (K N) N = low d (K N) := max_eq_left ((min_le_left _ _).trans (le_of_not_ge hz))
      simp only [err, hs, sub_self, abs_zero]
      positivity
  have hk : 2 * (K N : ℝ) ≤ log N := by
    exact (mul_le_mul_of_nonneg_left log_ten_bounds.1.le (Nat.cast_nonneg _)).trans
      (K_mul_log_ten_le hn) |>.trans' (by rw [mul_comm])
  rw [he]
  calc
    _ ≤ 1 + ∑ j ∈ Finset.range (K N + 1), |err j| :=
      (abs_add_le _ _).trans (add_le_add hend (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ _ := by
      rw [Finset.sum_range_succ]
      linarith

end Hyman
