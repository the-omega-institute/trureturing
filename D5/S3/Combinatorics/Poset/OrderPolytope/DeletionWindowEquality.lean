/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowEquality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Corrected deletion mass controls equality in the sharp window moment bound. -/
import D5.S3.Combinatorics.Poset.OrderPolytope.DeletionWindowMoments

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace AiresKahn

variable {P Q I : Type*} [Fintype P] [Fintype Q] [Fintype I]

/-- The same internal comparisons, with the two families of cross-comparisons removed. -/
private def withoutCross (C : Comparisons P Q I) : Comparisons P Q I :=
  {C with preInc := fun _ _ => False, incPost := fun _ _ => False}

private abbrev comparableCount (P Q : Type*) [Fintype P] [Fintype Q] : ℝ :=
  (Fintype.card P : ℝ) + (Fintype.card Q : ℝ)

private noncomputable def massWithoutDecay (C : Comparisons P Q I) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ({z | (s, z) ∈ transformedDomain C} : Set (Coordinates P Q I)).indicator
    (fun z => ENNReal.ofReal (Real.exp (logWeight (0, z)))) z

omit [Fintype I] in
private theorem logWeight_eq_sub (z : Coordinates P Q I) (s : ℝ) :
    logWeight (s, z) = logWeight (0, z) - comparableCount P Q * s := by
  change (∑ p, (preCoord z p - s)) + ∑ q, (-postCoord z q - s) =
    ((∑ p, (preCoord z p - 0)) + ∑ q, (-postCoord z q - 0)) - comparableCount P Q * s
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_zero]
  ring

private theorem transformedMass_factor (C : Comparisons P Q I) (s : ℝ) :
    transformedMass C s =
      ENNReal.ofReal (Real.exp (-comparableCount P Q * s)) * massWithoutDecay C s := by
  unfold transformedMass massWithoutDecay transformedDensity
  rw [← lintegral_const_mul']
  · apply lintegral_congr
    intro z
    by_cases hz : (s, z) ∈ transformedDomain C
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ {z | (s, z) ∈ transformedDomain C} from hz),
        logWeight_eq_sub, sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
        mul_comm, neg_mul]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ {z | (s, z) ∈ transformedDomain C} from hz),
        mul_zero]
  · exact ENNReal.ofReal_ne_top

omit [Fintype P] [Fintype Q] [Fintype I] in
private theorem fiber_mono (C : Comparisons P Q I) {s t : ℝ} (hst : s ≤ t) :
    {z | (s, z) ∈ transformedDomain C} ⊆ {z | (t, z) ∈ transformedDomain C} := by
  intro z hz
  rcases hz with ⟨hs, hp, hq, hi, hpp, hqq, hii, hgap, hpi, hiq⟩
  refine ⟨hs.trans hst, hp, hq, hi, hpp, hqq, hii, hgap, ?_, ?_⟩
  · intro p i h
    exact (Real.exp_le_exp.mpr (sub_le_sub_left hst _)).trans (hpi p i h)
  · intro i q h
    exact (Real.exp_le_exp.mpr (sub_le_sub_left hst _)).trans (hiq i q h)

private theorem massWithoutDecay_mono (C : Comparisons P Q I) : Monotone (massWithoutDecay C) :=
  fun _ _ hst => lintegral_mono (indicator_le_indicator_of_subset (fiber_mono C hst) (by simp))

private theorem massWithoutDecay_zero (C : Comparisons P Q I) :
    massWithoutDecay C 0 = transformedMass C 0 := by
  rw [transformedMass_factor]
  simp

private theorem massWithoutDecay_le_one (C : Comparisons P Q I) (s : ℝ) :
    massWithoutDecay C s ≤ 1 := by
  have hsub : {z | (s, z) ∈ transformedDomain C} ⊆ {z | ((0 : ℝ), z) ∈ transformedDomain (withoutCross C)} := by
    intro z hz
    rcases hz with ⟨_, hp, hq, hi, hpp, hqq, hii, hgap, _, _⟩
    exact ⟨le_rfl, hp, hq, hi, hpp, hqq, hii, hgap, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  calc
    _ ≤ massWithoutDecay (withoutCross C) 0 :=
      lintegral_mono (indicator_le_indicator_of_subset hsub (by simp))
    _ ≤ 1 := by rw [massWithoutDecay_zero]; exact transformedMass_le_one _ _

/-- Deletion mass after removing the exponential factor from the comparable coordinates. -/
noncomputable def correctedMass (C : Comparisons P Q I) (s : ℝ) : ℝ :=
  (massWithoutDecay C s).toReal

private theorem correctedMass_mono (C : Comparisons P Q I) : Monotone (correctedMass C) :=
  fun _ t hst => ENNReal.toReal_mono ((massWithoutDecay_le_one C t).trans_lt ENNReal.one_lt_top).ne
    (massWithoutDecay_mono C hst)

private theorem correctedMass_le_one (C : Comparisons P Q I) (s : ℝ) :
    correctedMass C s ≤ 1 := by
  simpa [correctedMass] using ENNReal.toReal_mono ENNReal.one_ne_top (massWithoutDecay_le_one C s)

private theorem transformedMass_toReal_factor (C : Comparisons P Q I) (s : ℝ) :
    (transformedMass C s).toReal = Real.exp (-comparableCount P Q * s) * correctedMass C s := by
  rw [transformedMass_factor, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rfl

private theorem beta_eq_exp (β s : ℝ) :
    betaOneDensity β (threshold s) = β * Real.exp (-(β - 1) * s) := by
  rw [betaOneDensity, threshold, sub_sub_cancel, ← Real.exp_mul]
  ring_nf

private theorem deletionDensity_threshold_factor (C : Comparisons P Q I) (Z s : ℝ) :
    deletionDensity C Z (threshold s) =
      Real.exp (-comparableCount P Q * s) * correctedMass C s / Z := by
  unfold deletionDensity threshold
  rw [sub_sub_cancel, Real.log_exp, neg_neg, transformedMass_toReal_factor]


private theorem exists_beta_eq_between {g : ℝ → ℝ} {β : ℝ}
    (heq : g =ᵐ[volume.restrict (Ioo 0 1)] betaOneDensity β)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∃ u ∈ Ioo s t, g (threshold u) = betaOneDensity β (threshold u) := by
  let A := Ioo (threshold s) (threshold t)
  have hsub : A ⊆ Ioo (0 : ℝ) 1 := by
    intro y hy
    have hs0 : 0 = threshold 0 := by simp [threshold]
    exact ⟨(hs0.trans_le (threshold_strictMono.monotone hs)).trans_lt hy.1,
      hy.2.trans (by unfold threshold; linarith [Real.exp_pos (-t)])⟩
  have hvol : volume A ≠ 0 := by
    unfold A
    rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
    exact sub_pos.mpr (threshold_strictMono hst)
  have : NeBot (ae (volume.restrict A)) :=
    ae_neBot.mpr (fun h => hvol (Measure.restrict_eq_zero.mp h))
  have hAEq : g =ᵐ[volume.restrict A] betaOneDensity β :=
    ae_mono (Measure.restrict_mono hsub le_rfl) heq
  have hAe := Eventually.and hAEq
    (ae_restrict_mem (μ := volume) (s := A) measurableSet_Ioo)
  obtain ⟨y, hy, hyA⟩ := hAe.exists
  have hinv := threshold_inv (hsub hyA)
  refine ⟨-Real.log (1 - y), ⟨threshold_strictMono.lt_iff_lt.mp ?_,
    threshold_strictMono.lt_iff_lt.mp ?_⟩, ?_⟩
  · rw [hinv]
    exact hyA.1
  · rw [hinv]
    exact hyA.2
  · rw [hinv]
    exact hy

private theorem correctedMass_of_beta_eq (C : Comparisons P Q I) {Z β : ℝ}
    (hZ : 0 < Z) (hβ : 0 < β)
    (heq : deletionDensity C Z =ᵐ[volume.restrict (Ioo 0 1)] betaOneDensity β) :
    ∀ s > 0, correctedMass C s = Z * β := by
  let r := comparableCount P Q - (β - 1)
  let A := Z * β
  have hA : 0 < A := mul_pos hZ hβ
  have hpoint (s : ℝ) (h : deletionDensity C Z (threshold s) = betaOneDensity β (threshold s)) :
      correctedMass C s = A * Real.exp (r * s) := by
    rw [deletionDensity_threshold_factor, beta_eq_exp, div_eq_iff hZ.ne'] at h
    have he := Real.exp_pos (-comparableCount P Q * s)
    apply (mul_right_inj' he.ne').mp
    rw [h, mul_left_comm, ← Real.exp_add]
    have harg : -comparableCount P Q * s + r * s = -(β - 1) * s := by dsimp [r]; ring
    rw [harg]
    dsimp [A]
    ring
  have hnonneg : 0 ≤ r := by
    by_contra! hneg
    obtain ⟨s, hs, hs'⟩ := exists_beta_eq_between heq (s := 0) (t := 1) le_rfl zero_lt_one
    obtain ⟨t, ht, ht'⟩ := exists_beta_eq_between heq (s := 1) (t := 2) zero_le_one (by norm_num)
    have hst := hs.2.trans ht.1
    have hmono := correctedMass_mono C hst.le
    rw [hpoint s hs', hpoint t ht'] at hmono
    have hdec := Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst hneg)
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hdec hA)) hmono
  have hnonpos : r ≤ 0 := by
    by_contra! hr
    let s := (1 / A) / r
    have hs : 0 ≤ s := by positivity
    obtain ⟨t, ht, ht'⟩ := exists_beta_eq_between heq hs (lt_add_one s)
    have hrt : 1 / A < r * t := by
      have hh := (div_lt_iff₀ hr).mp ht.1
      rw [mul_comm]
      exact hh
    have hgt : 1 / A < Real.exp (r * t) := by
      have hb := Real.add_one_le_exp (r * t)
      linarith
    have hbound := correctedMass_le_one C t
    rw [hpoint t ht'] at hbound
    exact (not_lt_of_ge hbound) (by
      have h := mul_lt_mul_of_pos_left hgt hA
      rw [mul_one_div_cancel hA.ne'] at h
      exact h)
  have hr : r = 0 := le_antisymm hnonpos hnonneg
  have hconstant (s : ℝ) (h : deletionDensity C Z (threshold s) = betaOneDensity β (threshold s)) :
      correctedMass C s = A := by rw [hpoint s h, hr, zero_mul, Real.exp_zero, mul_one]
  intro s hs
  obtain ⟨l, hl, hl'⟩ := exists_beta_eq_between heq le_rfl hs
  obtain ⟨u, hu, hu'⟩ := exists_beta_eq_between heq hs.le (lt_add_one s)
  exact le_antisymm ((correctedMass_mono C hu.1.le).trans_eq (hconstant u hu'))
    ((hconstant l hl').symm.trans_le (correctedMass_mono C hl.2.le))

/-- Equality in the matched-beta window comparison forces the corrected mass to
be constant on the positive logarithmic half-line. -/
private theorem correctedMass_eq_of_windowMoment_eq (C : Comparisons P Q I)
    (hM : 0 < windowMoment C 1)
    (h : windowMoment C 3 / windowMoment C 1 =
      3 * ((windowMoment C 2 / windowMoment C 1) ^ 2 /
        (2 + windowMoment C 2 / windowMoment C 1))) :
    ∀ s > 0, correctedMass C s =
      windowMoment C 1 * (2 / (windowMoment C 2 / windowMoment C 1) - 1) := by
  have hBetaEq := (windowMoment_three_div_one_le C hM).2.mp h
  have hmass : (∫ y in Ioo (0 : ℝ) 1, deletionDensity C (windowMoment C 1) y) = 1 := by
    have h₀ := deletionDensity_moment C (windowMoment C 1) 0
    norm_num at h₀
    rw [h₀]
    have hz : (∫ z, windowLength z ∂deletionMeasure C) = windowMoment C 1 := by simp [windowMoment]
    rw [hz, div_self hM.ne']
  let β := 2 / (windowMoment C 2 / windowMoment C 1) - 1
  have hβpos : 0 < β := by
    by_contra! hb
    have hnonpos : (∫ y in Ioo (0 : ℝ) 1, betaOneDensity β y) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo] with y hy
      exact mul_nonpos_of_nonpos_of_nonneg hb (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _)
    have he : (∫ y in Ioo (0 : ℝ) 1, deletionDensity C (windowMoment C 1) y) =
        ∫ y in Ioo (0 : ℝ) 1, betaOneDensity β y := integral_congr_ae hBetaEq
    linarith
  exact correctedMass_of_beta_eq C hM hβpos hBetaEq

/-- A constant corrected mass gives equality in the matched-beta moment bound. -/
theorem windowMoment_eq_of_correctedMass_const (C : Comparisons P Q I)
    (hM : 0 < windowMoment C 1)
    (hc : ∀ s > 0, correctedMass C s = correctedMass C 1) :
    let W := windowMoment C 2 / windowMoment C 1
    windowMoment C 3 / windowMoment C 1 = 3 * (W ^ 2 / (2 + W)) := by
  dsimp only
  let Z := windowMoment C 1
  let β : ℝ := comparableCount P Q + 1
  let K := correctedMass C 1 / (Z * β)
  have hβ : 1 ≤ β := by
    dsimp [β, comparableCount]
    have hP : 0 ≤ (Fintype.card P : ℝ) := by positivity
    have hQ : 0 ≤ (Fintype.card Q : ℝ) := by positivity
    linarith
  have hb : 0 < β := zero_lt_one.trans_le hβ
  obtain ⟨hmassβ, hmeanβ, _⟩ := betaOneDensity_moments hβ
  have hpoint (y : ℝ) (hy : y ∈ Ioo 0 1) :
      deletionDensity C Z y = K * betaOneDensity β y := by
    let s := -Real.log (1 - y)
    have hs : 0 < s := by
      dsimp [s]
      exact neg_pos.mpr (Real.log_neg (sub_pos.mpr hy.2) (by linarith [hy.1]))
    rw [← threshold_inv hy, deletionDensity_threshold_factor, beta_eq_exp, hc _ hs]
    have harg : -(β - 1) * s = -comparableCount P Q * s := by dsimp [β]; ring
    change Real.exp (-comparableCount P Q * s) * correctedMass C 1 / Z =
      K * (β * Real.exp (-(β - 1) * s))
    rw [harg]
    dsimp [K]
    field_simp [hM.ne', hb.ne']
  have hmass : (∫ y in Ioo (0 : ℝ) 1, deletionDensity C Z y) = 1 := by
    have h := deletionDensity_moment C Z 0
    norm_num at h
    rw [h]
    have hz : (∫ z, windowLength z ∂deletionMeasure C) = Z := by simp [Z, windowMoment]
    rw [hz, div_self hM.ne']
  have hK : K = 1 := calc
    K = ∫ y in Ioo (0 : ℝ) 1, K * betaOneDensity β y := by
      rw [integral_const_mul, hmassβ, mul_one]
    _ = 1 := (setIntegral_congr_fun measurableSet_Ioo (fun y hy => (hpoint y hy).symm)).trans hmass
  have hEq : deletionDensity C Z =ᵐ[volume.restrict (Ioo 0 1)] betaOneDensity β := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo] with y hy
    rw [hpoint y hy, hK, one_mul]
  let W := windowMoment C 2 / Z
  have hmean : (∫ y in Ioo (0 : ℝ) 1, y * deletionDensity C Z y) = W / 2 := by
    have h := deletionDensity_moment C Z 1
    norm_num at h
    rw [h]
    change windowMoment C 2 / (2 * Z) = (windowMoment C 2 / Z) / 2
    rw [div_div, mul_comm Z]
  have hmean' : W / 2 = 1 / (β + 1) := by
    rw [← hmean, ← hmeanβ]
    apply integral_congr_ae
    exact hEq.mono (fun y hy => congrArg (y * ·) hy)
  have hW : W = 2 / (β + 1) := calc
    W = 2 * (W / 2) := by ring
    _ = 2 / (β + 1) := by rw [hmean']; ring
  have hmatch : 2 / W - 1 = β := by
    rw [hW]
    have hn : β + 1 ≠ 0 := by positivity
    field_simp [hn]
    ring
  apply (windowMoment_three_div_one_le C hM).2.mpr
  change deletionDensity C Z =ᵐ[volume.restrict (Ioo 0 1)] betaOneDensity (2 / W - 1)
  rw [hmatch]
  exact hEq

/-- In the absence of both kinds of cross-comparison, the corrected mass is
constant on the positive half-line. -/
theorem correctedMass_const_of_no_cross (C : Comparisons P Q I)
    (hp : ∀ p i, ¬ C.preInc p i) (hq : ∀ i q, ¬ C.incPost i q) :
    ∀ s > 0, correctedMass C s = correctedMass C 1 := by
  intro s hs
  unfold correctedMass massWithoutDecay
  congr 1
  apply lintegral_congr
  intro z
  have hset : z ∈ {z | (s, z) ∈ transformedDomain C} ↔
      z ∈ {z | ((1 : ℝ), z) ∈ transformedDomain C} := by
    simp only [mem_ofPred_eq, transformedDomain]
    simp [hs.le, hp, hq]
  by_cases h : z ∈ {z | (s, z) ∈ transformedDomain C}
  · rw [indicator_of_mem h, indicator_of_mem (hset.mp h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hset.mpr h)]

/-- Strict growth of the corrected mass forces strictness in the window comparison. -/
theorem windowMoment_three_div_one_lt_of_correctedMass_lt (C : Comparisons P Q I)
    (hM : 0 < windowMoment C 1) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hgrowth : correctedMass C s < correctedMass C t) :
    let W := windowMoment C 2 / windowMoment C 1
    windowMoment C 3 / windowMoment C 1 < 3 * (W ^ 2 / (2 + W)) := by
  dsimp only
  refine lt_of_le_of_ne (windowMoment_three_div_one_le C hM).1 (fun h => ?_)
  have hconst := correctedMass_eq_of_windowMoment_eq C hM h
  rw [hconst s hs, hconst t ht] at hgrowth
  exact (lt_irrefl _) hgrowth

/-- An open coordinate box admitted at a later threshold gives a strict increase
when every point of the box was excluded at the earlier threshold. -/
theorem correctedMass_lt_of_box (C : Comparisons P Q I) {s t : ℝ} (hst : s ≤ t)
    (l u : P ⊕ Q ⊕ I → ℝ) (hlu : ∀ j, l j < u j)
    (hbox : Set.pi univ (fun j => Ioo (l j) (u j)) ⊆
      {z | (t, z) ∈ transformedDomain C} \ {z | (s, z) ∈ transformedDomain C}) :
    correctedMass C s < correctedMass C t := by
  let f (r : ℝ) : Coordinates P Q I → ℝ≥0∞ :=
    {z | (r, z) ∈ transformedDomain C}.indicator
      (fun z => ENNReal.ofReal (Real.exp (logWeight (0, z))))
  have hf (r : ℝ) : Measurable (f r) := by
    apply Measurable.indicator
    · unfold logWeight
      fun_prop
    · exact measurable_prodMk_left (measurableSet_transformedDomain C)
  have hfin (r : ℝ) : (∫⁻ z, f r z) ≠ ∞ :=
    ((massWithoutDecay_le_one C r).trans_lt ENNReal.one_lt_top).ne
  change (∫⁻ z, f s z).toReal < (∫⁻ z, f t z).toReal
  apply (ENNReal.toReal_lt_toReal (hfin s) (hfin t)).2
  have hmono : f s ≤ f t :=
    indicator_le_indicator_of_subset (fiber_mono C hst) (by simp)
  have hpos : 0 < ∫⁻ z, f t z - f s z := by
    change 0 < ∫⁻ z, (f t - f s) z
    rw [lintegral_pos_iff_support ((hf t).sub (hf s))]
    have hv : 0 < volume (Set.pi univ (fun j => Ioo (l j) (u j))) := by
      rw [volume_pi, Measure.pi_pi]
      simp only [Real.volume_Ioo]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.2 fun j _ =>
        (ENNReal.ofReal_pos.2 (sub_pos.2 (hlu j))).ne')
    apply hv.trans_le (measure_mono ?_)
    intro z hz
    obtain ⟨ht, hs⟩ := hbox hz
    rw [Function.mem_support]
    change f t z - f s z ≠ 0
    unfold f
    rw [indicator_of_mem ht, indicator_of_notMem hs, tsub_zero]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [lintegral_sub (hf s) (hfin s) (ae_of_all _ hmono), tsub_pos_iff_lt] at hpos
  exact hpos

end AiresKahn
