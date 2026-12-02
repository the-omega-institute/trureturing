/- GID: D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Classify singular translates of fixed odd-size Nyman sampling grids. -/

import D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The divided difference on a translated depth grid determines exactly
when the sampling map loses rank. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Polynomial
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient

open D5.S3.Analytic.Interpolation.UniformCoefficientBudget (interpolate_coeff_mean)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
  (kernel term kernel_formula continuousAt_kernel contDiffAt_kernel iteratedDeriv_kernel
    iteratedDeriv_term_nonneg positive_samples_injective_iff)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
  (depth depth_strict finiteMultiplicityWeights)
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)

private lemma kernel_odd_deriv_bound {n : ℕ} (hn : Odd n) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : iteratedDeriv n kernel r ≤ -2 * (n.factorial : ℝ) := by
  rw [iteratedDeriv_kernel n hr, hn.neg_one_pow]
  have hp : 1 ≤ r ^ (-2 - n : ℤ) :=
    one_le_zpow_of_nonpos₀ hr.1 hr.2.le (by omega)
  have hq : 2 ≤ 4 * ((n : ℝ) + 1) - 2 * r :=
    by linarith [hr.2, Nat.cast_nonneg (α := ℝ) n]
  have hf : 0 ≤ (n.factorial : ℝ) := by positivity
  have hpq : (n.factorial : ℝ) * 2 ≤
      (n.factorial : ℝ) * r ^ (-2 - n : ℤ) * (4 * (n + 1) - 2 * r) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hf
    simpa using mul_le_mul hp hq (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
  nlinarith [iteratedDeriv_term_nonneg n 0 2 hr.2]

/-- The leading interpolation coefficient of the translated depth grid. -/
def translationCoeff (n : ℕ) (u : Fin (n + 2) → ℝ) (t : ℝ) : ℝ :=
  (Lagrange.interpolate Finset.univ (fun i => t + u i)
    (fun i => kernel (t + u i))).coeff (n + 1)

lemma translationCoeff_formula (n : ℕ) (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (t : ℝ) :
    translationCoeff n u t = ∑ i : Fin (n + 2), kernel (t + u i) /
      ∏ j ∈ Finset.univ.erase i, (u i - u j) := by
  let z (i : Fin (n + 2)) := t + u i
  have hz : StrictMono z := fun i j hij => by dsimp [z]; linarith [hmono hij]
  let p := Lagrange.interpolate Finset.univ z (fun i => kernel (z i))
  have hd : p.degree < (Finset.univ : Finset (Fin (n + 2))).card :=
    Lagrange.degree_interpolate_lt _ hz.injective.injOn
  have hc := Lagrange.coeff_eq_sum hz.injective.injOn hd
  have hcard : (Finset.univ : Finset (Fin (n + 2))).card - 1 = n + 1 := by simp
  rw [hcard] at hc
  refine hc.trans (Finset.sum_congr rfl fun i hi => ?_)
  rw [Lagrange.eval_interpolate_at_node (fun i => kernel (z i)) hz.injective.injOn hi]
  simp [z, add_sub_add_left_eq_sub]

private lemma translationCoeff_continuousAt (n : ℕ) (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) {t : ℝ} (ht : ∀ i, t + u i ∈ Ioc (0 : ℝ) 1) :
    ContinuousAt (translationCoeff n u) t := by
  simp_rw [show translationCoeff n u = _ from funext (translationCoeff_formula n u hmono)]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hc : ContinuousAt (fun y : ℝ => kernel (y + u i)) t := by
    exact ContinuousAt.comp (f := fun y : ℝ => y + u i)
      (continuousAt_kernel (ht i).1) (by fun_prop)
  exact (hc.div_const _).tendsto

lemma translationCoeff_deriv (n : ℕ) (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) {t : ℝ} (ht : ∀ i, t + u i ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (translationCoeff n u)
      ((Lagrange.interpolate Finset.univ (fun i => t + u i)
        (fun i => deriv kernel (t + u i))).coeff (n + 1)) t := by
  let z (i : Fin (n + 2)) := t + u i
  have hz : StrictMono z := fun i j hij => by dsimp [z]; linarith [hmono hij]
  let p := Lagrange.interpolate Finset.univ z (fun i => deriv kernel (z i))
  have hd : p.degree < (Finset.univ : Finset (Fin (n + 2))).card :=
    Lagrange.degree_interpolate_lt _ hz.injective.injOn
  have hc := Lagrange.coeff_eq_sum hz.injective.injOn hd
  have hcard : (Finset.univ : Finset (Fin (n + 2))).card - 1 = n + 1 := by simp
  rw [hcard] at hc
  have hp : p.coeff (n + 1) = ∑ i : Fin (n + 2), deriv kernel (z i) /
      ∏ j ∈ Finset.univ.erase i, (u i - u j) := by
    refine hc.trans (Finset.sum_congr rfl fun i hi => ?_)
    rw [Lagrange.eval_interpolate_at_node (fun i => deriv kernel (z i)) hz.injective.injOn hi]
    simp [z, add_sub_add_left_eq_sub]
  change HasDerivAt (translationCoeff n u) (p.coeff (n + 1)) t
  rw [hp, show translationCoeff n u = _ from funext (translationCoeff_formula n u hmono)]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hs := ((contDiffAt_kernel (n := 1) (ht i))).differentiableAt (by norm_num)
  have hshift : HasDerivAt (fun y : ℝ => y + u i) 1 t := (hasDerivAt_id t).add_const _
  have hh := hs.hasDerivAt.comp t hshift
  simpa only [z, Function.comp_def, mul_one] using hh.div_const
    (∏ j ∈ Finset.univ.erase i, (u i - u j))

private theorem translation_slope (n : ℕ) (hn : Even (n + 1))
    (u : Fin (n + 2) → ℝ) (hmono : StrictMono u) (hzero : u 0 = 0)
    {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (ht : t₁ < t₂) (h₂ : t₂ + u (Fin.last (n + 1)) ≤ 1) :
    translationCoeff n u t₂ - translationCoeff n u t₁ ≤ -2 * (n + 2) * (t₂ - t₁) := by
  have hnode (i : Fin (n + 2)) : 0 ≤ u i := hzero ▸ hmono.monotone (Fin.zero_le i)
  have hall {t : ℝ} (ht' : t ∈ Icc t₁ t₂) (i : Fin (n + 2)) :
      t + u i ∈ Ioc (0 : ℝ) 1 := by
    exact ⟨by linarith [hnode i, ht'.1], by linarith [ht'.2, hmono.monotone (Fin.le_last i)]⟩
  have hinterior {t : ℝ} (ht' : t ∈ Ioo t₁ t₂) (i : Fin (n + 2)) :
      t + u i ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨by linarith [hnode i, ht'.1], by linarith [ht'.2, hmono.monotone (Fin.le_last i)]⟩
  have hc : ContinuousOn (translationCoeff n u) (Icc t₁ t₂) := fun _ hs =>
    (translationCoeff_continuousAt n u hmono (hall hs)).continuousWithinAt
  have hd : DifferentiableOn ℝ (translationCoeff n u) (Ioo t₁ t₂) := fun _ hs =>
    (translationCoeff_deriv n u hmono (hinterior hs)).differentiableAt.differentiableWithinAt
  obtain ⟨t, hti, he⟩ := exists_deriv_eq_slope _ ht hc hd
  let z (i : Fin (n + 2)) := t + u i
  have hz : StrictMono z := fun i j hij => by dsimp [z]; linarith [hmono hij]
  let a := z 0
  let b := z (Fin.last (n + 1))
  let s := Finset.univ.image z
  have ha : 0 < a := (hinterior hti 0).1
  have hb : b < 1 := (hinterior hti (Fin.last (n + 1))).2
  have hzi (i : Fin (n + 2)) : z i ∈ Icc a b :=
    ⟨hz.monotone (Fin.zero_le _), hz.monotone (Fin.le_last _)⟩
  have hdiff {x : ℝ} (hx : x ∈ Icc a b) :
      ContDiffAt ℝ (n + 1 : ℕ) (deriv kernel) x :=
    (contDiffAt_kernel (n := (n + 2 : ℕ)) ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩).derivWithin
      (by norm_cast)
  have hcard : s.card = (n + 1) + 1 := by
    simp only [s, Finset.card_image_of_injective _ hz.injective, Finset.card_univ, Fintype.card_fin]
  have hpoly : Lagrange.interpolate s id (deriv kernel) =
      Lagrange.interpolate Finset.univ z (deriv kernel ∘ z) := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ) hz.injective.injOn
    · simpa only [hcard, Finset.card_univ, Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := s) (deriv kernel) Function.injective_id.injOn
    · exact Lagrange.degree_interpolate_lt _ hz.injective.injOn
    · intro i hi
      have hm : z i ∈ s := Finset.mem_image.2 ⟨i, hi, rfl⟩
      have hleft := Lagrange.eval_interpolate_at_node (deriv kernel) Function.injective_id.injOn hm
      have hright := Lagrange.eval_interpolate_at_node (deriv kernel ∘ z) hz.injective.injOn hi
      exact hleft.trans hright.symm
  obtain ⟨x, hx, hmean⟩ := interpolate_coeff_mean s (n + 1) hcard a b (deriv kernel)
    (by rintro r hr; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; exact hzi i)
    (fun _ hr => hdiff hr)
  rw [hpoly] at hmean
  rw [← iteratedDeriv_succ'] at hmean
  have hx' : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hbnd := kernel_odd_deriv_bound (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hn)) hx'
  have hpos : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
  rw [Nat.factorial_succ (n + 1), Nat.cast_mul] at hbnd
  push_cast at hbnd
  have htop : (Lagrange.interpolate Finset.univ z (deriv kernel ∘ z)).coeff (n + 1) ≤
      -2 * (n + 2 : ℝ) := by
    apply le_of_mul_le_mul_left _ hpos
    rw [hmean]
    nlinarith [hbnd]
  rw [(translationCoeff_deriv n u hmono (hinterior hti)).deriv] at he
  apply (div_le_iff₀ (sub_pos.2 ht)).mp
  rw [← he]
  exact htop

private lemma kernel_tendsto_right_zero : Tendsto kernel (𝓝[>] (0 : ℝ)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [ht] with t ht
  rw [kernel_formula ⟨ht.1, ht.2.le⟩, ← one_div]
  have hh : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.1.le (sub_nonneg.2 ht.2.le)]
  have hnum : 1 ≤ (1 + Real.sqrt (1 - t)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (1 - t), sq_nonneg (Real.sqrt (1 - t))]
  exact (one_div_le_one_div_of_le (pow_pos ht.1 _) hh).trans
    (div_le_div_of_nonneg_right hnum (by positivity))

private theorem translation_diverges (n : ℕ) (hn : Even (n + 1))
    (u : Fin (n + 2) → ℝ) (hmono : StrictMono u) (hzero : u 0 = 0)
    (hmax : u (Fin.last (n + 1)) < 1) :
    Tendsto (translationCoeff n u) (𝓝[>] (0 : ℝ)) atTop := by
  classical
  let offsets := (Finset.univ : Finset (Fin (n + 2))).erase 0
  let den (i : Fin (n + 2)) := ∏ j ∈ Finset.univ.erase i, (u i - u j)
  have hpos (i : Fin (n + 2)) (hi : i ∈ offsets) : 0 < u i := by
    have hnz : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hil : 0 < i := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hnz)
    exact hzero ▸ hmono hil
  have hd : 0 < den 0 := by
    change 0 < ∏ j ∈ offsets, (u 0 - u j)
    simp only [hzero, zero_sub, Finset.prod_neg]
    have hcard : offsets.card = n + 1 := by simp [offsets]
    rw [hcard, hn.neg_one_pow, one_mul]
    exact Finset.prod_pos hpos
  let f (i : Fin (n + 2)) (t : ℝ) := kernel (t + u i) / den i
  have hfirst : Tendsto (f 0) (𝓝[>] (0 : ℝ)) atTop := by
    change Tendsto (fun t => kernel (t + u 0) / den 0) (𝓝[>] (0 : ℝ)) atTop
    simpa only [hzero, add_zero, div_eq_mul_inv, mul_comm] using
      kernel_tendsto_right_zero.const_mul_atTop (inv_pos.2 hd)
  have hrest : Tendsto (fun t => ∑ i ∈ offsets, f i t) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i ∈ offsets, f i 0)) := by
    refine tendsto_finsetSum offsets fun i hi => ?_
    have hui : u i ∈ Ioc (0 : ℝ) 1 :=
      ⟨hpos i hi, ((hmono.monotone (Fin.le_last i)).trans_lt hmax).le⟩
    have hf₀ : ContinuousAt (f i) 0 := by
      have ha : ContinuousAt (fun t : ℝ => t + u i) 0 := by fun_prop
      have hb : ContinuousAt kernel ((fun t : ℝ => t + u i) 0) := by
        simpa using continuousAt_kernel hui.1
      exact (ContinuousAt.comp (f := fun t : ℝ => t + u i) hb ha).div_const (den i)
    exact hf₀.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : translationCoeff n u = fun t => f 0 t + ∑ i ∈ offsets, f i t := by
    funext t
    rw [translationCoeff_formula n u hmono]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  rw [hsum]
  exact hfirst.atTop_add hrest

private theorem translation_zeros (n : ℕ) (hn : Even (n + 1))
    (u : Fin (n + 2) → ℝ) (hmono : StrictMono u) (hzero : u 0 = 0)
    (hmax : u (Fin.last (n + 1)) < 1) :
    let b := 1 - u (Fin.last (n + 1))
    let D := translationCoeff n u
    (0 < D b → ∀ t ∈ Ioc (0 : ℝ) b, D t ≠ 0) ∧
    (D b = 0 → ∀ t ∈ Ioc (0 : ℝ) b, D t = 0 ↔ t = b) ∧
    (D b < 0 → ∃! t, t ∈ Ioc (0 : ℝ) b ∧ D t = 0) := by
  dsimp only
  set b := 1 - u (Fin.last (n + 1)) with hb
  let D := translationCoeff n u
  change (0 < D b → ∀ t ∈ Ioc (0 : ℝ) b, D t ≠ 0) ∧
    (D b = 0 → ∀ t ∈ Ioc (0 : ℝ) b, D t = 0 ↔ t = b) ∧
    (D b < 0 → ∃! t, t ∈ Ioc (0 : ℝ) b ∧ D t = 0)
  have hb₀ : 0 < b := sub_pos.2 hmax
  have hneg : StrictAntiOn D (Ioc 0 b) := by
    intro x hx y hy hxy
    have hlast : y + u (Fin.last (n + 1)) ≤ 1 := by linarith [hy.2, hb]
    have h := translation_slope n hn u hmono hzero hx.1 hxy hlast
    have hnpos : (0 : ℝ) < n + 2 := by positivity
    nlinarith [mul_pos hnpos (sub_pos.2 hxy)]
  have hbmem : b ∈ Ioc (0 : ℝ) b := ⟨hb₀, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h t ht
    exact (h.trans_le (hneg.antitoneOn ht hbmem ht.2)).ne'
  · intro he t ht
    exact ⟨fun hz => hneg.injOn ht hbmem (hz.trans he.symm), fun h => h ▸ he⟩
  · intro h
    have htend := translation_diverges n hn u hmono hzero hmax
    have hleft : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) b ∧ 0 < D t := by
      have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) b := Ioo_mem_nhdsGT hb₀
      exact hmem.and (htend.eventually (eventually_gt_atTop 0))
    obtain ⟨a, ha, haD⟩ := hleft.exists
    have hc : ContinuousOn D (Icc a b) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      apply translationCoeff_continuousAt n u hmono
      intro i
      have hmin := hmono.monotone (Fin.zero_le i)
      have hupper := hmono.monotone (Fin.le_last i)
      exact ⟨by linarith [ha.1, ht.1, hzero], by linarith [ht.2, hb]⟩
    obtain ⟨t, ht, hzeroD⟩ := intermediate_value_Icc' ha.2.le hc ⟨h.le, haD.le⟩
    have htm : t ∈ Ioc (0 : ℝ) b := ⟨ha.1.trans_le ht.1, ht.2⟩
    exact ⟨t, ⟨htm, hzeroD⟩, fun y hy => hneg.injOn hy.1 htm (hy.2.trans hzeroD.symm)⟩

private lemma translationCoeff_exact (n : ℕ) (u : Fin (n + 2) → ℝ) (t : ℝ)
    (hu : ∀ i, t + u i ∈ Ioc (0 : ℝ) 1) :
    translationCoeff n u t = (Lagrange.interpolate Finset.univ (fun i => t + u i)
      (fun i => (1 + Real.sqrt (1 - (t + u i))) ^ 2 / (t + u i) ^ 2)).coeff (n + 1) := by
  have hf : (fun i : Fin (n + 2) => kernel (t + u i)) =
      (fun i => (1 + Real.sqrt (1 - (t + u i))) ^ 2 / (t + u i) ^ 2) :=
    funext fun i => kernel_formula (hu i)
  simp only [translationCoeff, hf]

private lemma translation_distance (n : ℕ) (hn : Even (n + 1))
    (u : Fin (n + 2) → ℝ) (hmono : StrictMono u) (hzero : u 0 = 0)
    {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (htb : t + u (Fin.last (n + 1)) ≤ 1)
    (hcb : c + u (Fin.last (n + 1)) ≤ 1) (hz : translationCoeff n u c = 0) :
    2 * (n + 2) * |t - c| ≤ |translationCoeff n u t| := by
  rcases lt_trichotomy t c with htc | rfl | hct
  · rw [abs_of_neg (sub_neg.2 htc)]
    have h := translation_slope n hn u hmono hzero ht htc hcb
    rw [hz] at h
    linarith [le_abs_self (translationCoeff n u t)]
  · simp [hz]
  · rw [abs_of_pos (sub_pos.2 hct)]
    have h := translation_slope n hn u hmono hzero hc hct htb
    rw [hz] at h
    linarith [neg_le_abs (translationCoeff n u t)]

/-- A fixed grid of odd size has at most one singular translate. The endpoint
sign decides existence, and the coefficient grows at least linearly away
from a singular translate. -/
theorem translated_sampling_classification (n : ℕ) (hn : Even (n + 1))
    (u : Fin (n + 2) → ℝ) (hmono : StrictMono u) (hzero : u 0 = 0)
    (hmax : u (Fin.last (n + 1)) < 1) :
    let b := 1 - u (Fin.last (n + 1))
    let D := translationCoeff n u
    (∀ t ∈ Ioc (0 : ℝ) b, D t =
      (Lagrange.interpolate Finset.univ (fun i => t + u i)
        (fun i => (1 + Real.sqrt (1 - (t + u i))) ^ 2 / (t + u i) ^ 2)).coeff (n + 1)) ∧
    (∀ t₁ ∈ Ioc (0 : ℝ) b, ∀ t₂ ∈ Ioc (0 : ℝ) b, t₁ < t₂ →
      D t₂ - D t₁ ≤ -2 * (n + 2) * (t₂ - t₁)) ∧
    Tendsto D (𝓝[>] (0 : ℝ)) atTop ∧
    (0 < D b → ∀ t ∈ Ioc (0 : ℝ) b, D t ≠ 0) ∧
    (D b = 0 → ∀ t ∈ Ioc (0 : ℝ) b, D t = 0 ↔ t = b) ∧
    (D b < 0 → ∃! t, t ∈ Ioo (0 : ℝ) b ∧ D t = 0) ∧
    (∀ c ∈ Ioc (0 : ℝ) b, D c = 0 → ∀ t ∈ Ioc (0 : ℝ) b,
      2 * (n + 2) * |t - c| ≤ |D t|) ∧
    (∀ t ∈ Ioc (0 : ℝ) b, ∀ k : Fin (n + 2) → ℝ,
      (∀ i, k i ∈ Ioc (0 : ℝ) 1) → (∀ i, depth (k i) = t + u i) →
      (Function.Injective (fun (w : Fin (n + 2) → ℝ) i =>
        multiplicityCoefficient (finiteMultiplicityWeights w) (k i)) ↔ D t ≠ 0)) := by
  let b := 1 - u (Fin.last (n + 1))
  let D := translationCoeff n u
  have hend {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) b) : t + u (Fin.last (n + 1)) ≤ 1 := by
    have h := ht.2
    dsimp [b] at h
    linarith
  have hdepth {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) b) (i : Fin (n + 2)) :
      t + u i ∈ Ioc (0 : ℝ) 1 := by
    have hmin := hmono.monotone (Fin.zero_le i)
    have hmax' := hmono.monotone (Fin.le_last i)
    exact ⟨by linarith [ht.1], by linarith [hend ht]⟩
  obtain ⟨hpos, hboundary, hneg⟩ := translation_zeros n hn u hmono hzero hmax
  refine ⟨?_, ?_, translation_diverges n hn u hmono hzero hmax, hpos, hboundary, ?_, ?_, ?_⟩
  · intro t ht
    exact translationCoeff_exact n u t (hdepth ht)
  · intro t₁ ht₁ t₂ ht₂ hlt
    exact translation_slope n hn u hmono hzero ht₁.1 hlt (hend ht₂)
  · intro h
    obtain ⟨t, ⟨ht, hz⟩, hu⟩ := hneg h
    have htb : t < b := lt_of_le_of_ne ht.2 (by
      intro he
      rw [he] at hz
      exact h.ne hz)
    exact ⟨t, ⟨⟨ht.1, htb⟩, hz⟩, fun x hx => hu x ⟨⟨hx.1.1, hx.1.2.le⟩, hx.2⟩⟩
  · intro c hc hz t ht
    exact translation_distance n hn u hmono hzero ht.1 hc.1 (hend ht) (hend hc) hz
  · intro t ht k hk he
    have hmono' : StrictMono k := by
      intro i j hij
      by_contra! h
      have hp := depth_strict.monotoneOn ⟨(hk j).1.le, (hk j).2⟩ ⟨(hk i).1.le, (hk i).2⟩ h
      rw [he j, he i] at hp
      exact (hmono hij).not_ge (by linarith)
    have hf : depth ∘ k = fun i => t + u i := funext he
    have hs : (fun i : Fin (n + 2) =>
        (1 + Real.sqrt (1 - depth (k i))) ^ 2 / (depth (k i)) ^ 2) =
        fun i => (1 + Real.sqrt (1 - (t + u i))) ^ 2 / (t + u i) ^ 2 := by
      funext i
      rw [he i]
    rw [positive_samples_injective_iff (Nat.succ_pos n) k hmono' hk, translationCoeff_exact _ _ _
      (hdepth ht), hf, hs]

private theorem coeff_insert_pair (tail : Finset ℝ) {t s : ℝ} (hts : t < s)
    (ht : t ∉ tail) (hs : s ∉ tail) (f : ℝ → ℝ) :
    (Lagrange.interpolate (insert t (insert s tail)) id f).coeff (tail.card + 1) =
      ((Lagrange.interpolate (insert s tail) id f).coeff tail.card -
        (Lagrange.interpolate (insert t tail) id f).coeff tail.card) / (s - t) := by
  set u := insert t (insert s tail)
  have hu (x : ℝ) : x ∈ u ↔ x = t ∨ x = s ∨ x ∈ tail := by simp [u]
  have hS : s ∈ u := (hu s).mpr (Or.inr (Or.inl rfl))
  have hT : t ∈ u := (hu t).mpr (Or.inl rfl)
  have het : u.erase t = insert s tail := by
    ext x
    simp only [Finset.mem_erase, hu, Finset.mem_insert]
    by_cases hx : x ∈ tail
    · have hxt : x ≠ t := fun h => ht (h ▸ hx)
      simp [hx, hxt]
    · simp [hx]
      constructor
      · rintro ⟨h, h' | h'⟩
        · exact (h h').elim
        · exact h'
      · rintro rfl
        exact ⟨hts.ne', Or.inr rfl⟩
  have hes : u.erase s = insert t tail := by
    ext x
    simp only [Finset.mem_erase, hu, Finset.mem_insert]
    by_cases hx : x ∈ tail
    · have hxs : x ≠ s := fun h => hs (h ▸ hx)
      simp [hx, hxs]
    · simp [hx]
      constructor
      · rintro ⟨h, h' | h'⟩
        · exact h'
        · exact (h h').elim
      · rintro rfl
        exact ⟨hts.ne, Or.inl rfl⟩
  rw [Lagrange.interpolate_eq_add_interpolate_erase _ Function.injective_id.injOn hS hT hts.ne',
    het, hes, coeff_add]
  have coeffOne (a b : ℝ) (ha : a ∉ tail) (d : ℝ) :
      ((Lagrange.interpolate (insert a tail) id f) * Lagrange.basisDivisor d b).coeff
          (tail.card + 1) =
        (d - b)⁻¹ * (Lagrange.interpolate (insert a tail) id f).coeff tail.card := by
    simp only [Lagrange.basisDivisor, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_sub_C]
    have hd := Lagrange.degree_interpolate_lt (s := insert a tail) f Function.injective_id.injOn
    rw [Finset.card_insert_of_notMem ha] at hd
    rw [coeff_eq_zero_of_degree_lt hd, zero_mul, sub_zero]
  rw [coeffOne _ _ hs, coeffOne _ _ ht]
  simp only [id_eq]
  field_simp [sub_ne_zero.mpr hts.ne, sub_ne_zero.mpr hts.ne']
  ring

private theorem odd_coeff_closed_right (u : Finset ℝ) (n : ℕ) (hn : Odd n)
    (hcard : u.card = n + 1) (a : ℝ) (ha : 0 < a) (hu : ∀ x ∈ u, x ∈ Icc a 1) :
    (Lagrange.interpolate u id kernel).coeff n ≤ -2 := by
  let F (ε : ℝ) := (Lagrange.interpolate u id (fun x => kernel (x - ε))).coeff n
  have hshift (ε : ℝ) (he : ε ∈ Ioo (0 : ℝ) a) : F ε ≤ -2 := by
    have hi (x : ℝ) (hx : x ∈ Icc a 1) : x - ε ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr (he.2.trans_le hx.1), (sub_lt_self x he.1).trans_le hx.2⟩
    have hd (x : ℝ) (hx : x ∈ Icc a 1) :
        ContDiffAt ℝ n (fun y => kernel (y - ε)) x := by
      exact (contDiffAt_kernel (hi x hx)).comp x (contDiffAt_id.sub contDiffAt_const)
    obtain ⟨x, hx, heq⟩ := interpolate_coeff_mean u n hcard a 1 _ hu hd
    rw [iteratedDeriv_comp_sub_const] at heq
    have hbound := kernel_odd_deriv_bound hn (hi x hx)
    have hm : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    change (n.factorial : ℝ) * F ε = _ at heq
    nlinarith
  have hF (ε : ℝ) : F ε = ∑ i ∈ u, kernel (i - ε) / ∏ j ∈ u.erase i, (i - j) := by
    let f (x : ℝ) := kernel (x - ε)
    have hi := Function.injective_id.injOn (s := (↑u : Set ℝ))
    have h := Lagrange.coeff_eq_sum hi (Lagrange.degree_interpolate_lt f hi)
    rw [hcard, Nat.add_sub_cancel] at h
    change (Lagrange.interpolate u id f).coeff n = _
    rw [h]
    exact Finset.sum_congr rfl fun i hi' => by
      rw [Lagrange.eval_interpolate_at_node f hi hi']
      rfl
  have hcont : Tendsto F (𝓝 (0 : ℝ)) (𝓝 (F 0)) := by
    rw [show F = fun ε => ∑ i ∈ u, kernel (i - ε) / ∏ j ∈ u.erase i, (i - j) from funext hF]
    apply tendsto_finsetSum
    intro i hi
    have hk : ContinuousAt kernel (i - (0 : ℝ)) := by simpa using continuousAt_kernel (ha.trans_le (hu i hi).1)
    have hc : ContinuousAt (fun x : ℝ => i - x) 0 := by fun_prop
    have hterm : ContinuousAt (fun ε : ℝ => kernel (i - ε) / ∏ j ∈ u.erase i, (i - j)) 0 :=
      (hk.comp hc).div_const _
    exact hterm.tendsto
  have hle : F 0 ≤ -2 := by
    have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
      hcont.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto hlim
    have he : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) a := Ioo_mem_nhdsGT ha
    filter_upwards [he] with ε hε
    exact hshift ε hε
  simpa [F] using hle

/-- Moving the first node of an odd sampling grid strictly lowers the leading
coefficient. The tail stays fixed and can include depth one. -/
theorem fixed_tail_slope (tail : Finset ℝ) (hn : Odd (tail.card + 1)) {t s : ℝ}
    (ht : 0 < t) (hts : t < s) (hs : s ≤ 1)
    (hrest : ∀ x ∈ tail, s < x ∧ x ≤ 1) :
    let D (u : ℝ) := (Lagrange.interpolate (insert u tail) id kernel).coeff tail.card
    D s - D t ≤ -2 * (s - t) := by
  dsimp only
  have htS : t ∉ tail := fun h => (hts.trans (hrest t h).1).false
  have hsS : s ∉ tail := fun h => (hrest s h).1.false
  have htU : t ∉ insert s tail := by simpa [hts.ne] using htS
  have hU : (insert t (insert s tail)).card = tail.card + 1 + 1 := by
    rw [Finset.card_insert_of_notMem htU, Finset.card_insert_of_notMem hsS]
  have hbound := odd_coeff_closed_right (insert t (insert s tail)) (tail.card + 1) hn hU t ht (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, hts.le.trans hs⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hts.le, hs⟩
    exact ⟨(hts.trans (hrest _ hx).1).le, (hrest _ hx).2⟩)
  rw [coeff_insert_pair tail hts htS hsS] at hbound
  exact (div_le_iff₀ (sub_pos.mpr hts)).mp hbound

end D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient
