/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/MatchedBeta
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/MatchedBeta
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A matched-mean Beta density bounds the second moment across a single superlevel interval. -/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter

namespace AiresKahn

private abbrev unitInterval := Ioo (0 : ℝ) 1

/-- The endpoints of a nonempty order-connected set distinguish the signs of the
quadratic used in the moment comparison, including when either endpoint belongs to the set. -/
private theorem exists_quadratic_sign {S : Set ℝ} (hsub : S ⊆ unitInterval)
    (hS : S.OrdConnected) :
    ∃ c d : ℝ, c ≤ d ∧ (∀ x ∈ S, x ∈ Icc c d) ∧ Ioo c d ⊆ S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, le_rfl, by simp, by simp⟩
  have hlo : BddBelow S := ⟨0, fun x hx => (hsub hx).1.le⟩
  have hhi : BddAbove S := ⟨1, fun x hx => (hsub hx).2.le⟩
  have ⟨x, hx⟩ := hne
  refine ⟨sInf S, sSup S, (csInf_le hlo hx).trans (le_csSup hhi hx),
    fun y hy => ⟨csInf_le hlo hy, le_csSup hhi hy⟩, ?_⟩
  intro y hy
  obtain ⟨l, hl, hly⟩ := (csInf_lt_iff hlo hne).mp hy.1
  obtain ⟨r, hr, hyr⟩ := (lt_csSup_iff hhi hne).mp hy.2
  exact hS.out hl hr ⟨hly.le, hyr.le⟩

/-- For integrable densities with equal mass and first moment, a single interval of
positive difference gives an upper bound on the second moment. Equality characterizes
almost-everywhere equality of the densities on the open unit interval. -/
theorem secondMoment_le_of_ordConnected {g b : ℝ → ℝ}
    (hg : IntegrableOn g unitInterval) (hb : IntegrableOn b unitInterval)
    (hmass : ∫ x in unitInterval, g x = ∫ x in unitInterval, b x)
    (hmean : ∫ x in unitInterval, x * g x = ∫ x in unitInterval, x * b x)
    (hcross : OrdConnected {x ∈ unitInterval | b x < g x}) :
    (∫ x in unitInterval, x ^ 2 * g x) ≤ (∫ x in unitInterval, x ^ 2 * b x) ∧
    ((∫ x in unitInterval, x ^ 2 * g x) = (∫ x in unitInterval, x ^ 2 * b x) ↔
      g =ᵐ[volume.restrict unitInterval] b) := by
  obtain ⟨c, d, hcd, hins, hout⟩ := exists_quadratic_sign (fun _ hx => hx.1) hcross
  let μ : Measure ℝ := volume.restrict unitInterval
  let δ : ℝ → ℝ := fun x => g x - b x
  let q : ℝ → ℝ := fun x => (x - c) * (x - d)
  have hU : ∀ᵐ x ∂μ, x ∈ unitInterval := ae_restrict_mem measurableSet_Ioo
  have hxnorm : ∀ᵐ x ∂μ, ‖x‖ ≤ (1 : ℝ) := hU.mono fun x hx => by
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  have hxxnorm : ∀ᵐ x ∂μ, ‖x ^ 2‖ ≤ (1 : ℝ) := hxnorm.mono fun x hx => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  have mul_x {f : ℝ → ℝ} (hf : Integrable f μ) : Integrable (fun x => x * f x) μ :=
    hf.bdd_mul continuous_id.aestronglyMeasurable hxnorm
  have mul_xx {f : ℝ → ℝ} (hf : Integrable f μ) : Integrable (fun x => x ^ 2 * f x) μ :=
    hf.bdd_mul (continuous_id.pow 2).aestronglyMeasurable hxxnorm
  have hδ : Integrable δ μ := hg.sub hb
  have hpoly : (fun x => q x * δ x) =
      fun x => x ^ 2 * δ x - (c + d) * (x * δ x) + c * d * δ x := by
    funext x
    dsimp [q]
    ring
  have hqint : Integrable (fun x => q x * δ x) μ := by
    rw [hpoly]
    exact ((mul_xx hδ).sub ((mul_x hδ).const_mul (c + d))).add (hδ.const_mul (c * d))
  have hm0 : ∫ x, δ x ∂μ = 0 := by
    rw [integral_sub hg hb, hmass, sub_self]
  have hm1 : ∫ x, x * δ x ∂μ = 0 := by
    simp only [δ, mul_sub]
    rw [integral_sub (mul_x hg) (mul_x hb), hmean, sub_self]
  have hmoment : (∫ x, q x * δ x ∂μ) =
      (∫ x, x ^ 2 * g x ∂μ) - ∫ x, x ^ 2 * b x ∂μ := by
    have hlin : Integrable (fun x => (c + d) * (x * δ x)) μ :=
      (mul_x hδ).const_mul (c + d)
    have hquad : Integrable (fun x => x ^ 2 * δ x - (c + d) * (x * δ x)) μ :=
      (mul_xx hδ).sub hlin
    rw [hpoly, integral_add hquad (hδ.const_mul (c * d)),
      integral_sub (mul_xx hδ) hlin,
      integral_const_mul, integral_const_mul, hm0, hm1, mul_zero, mul_zero, sub_zero, add_zero]
    simp only [δ, mul_sub]
    exact integral_sub (mul_xx hg) (mul_xx hb)
  have hsign : (fun x => q x * δ x) ≤ᵐ[μ] (0 : ℝ → ℝ) := hU.mono fun x hx => by
    change q x * (g x - b x) ≤ 0
    by_cases h : b x < g x
    · have hi := hins x ⟨hx, h⟩
      have hq : q x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.1)
        (sub_nonpos.mpr hi.2)
      exact mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr h.le)
    · have ho : x ∉ Ioo c d := fun hi => h (hout hi).2
      have hq : 0 ≤ q x := by
        by_cases hc : x ≤ c
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc)
            (sub_nonpos.mpr (hc.trans hcd))
        · have hd : d ≤ x := le_of_not_gt (fun hxd => ho ⟨lt_of_not_ge hc, hxd⟩)
          exact mul_nonneg (sub_nonneg.mpr (hcd.trans hd)) (sub_nonneg.mpr hd)
      exact mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr (le_of_not_gt h))
  have hle : (∫ x, q x * δ x ∂μ) ≤ 0 := by
    simpa using integral_mono_ae hqint (integrable_zero _ _ _) hsign
  refine ⟨sub_nonpos.mp (hmoment ▸ hle), ?_⟩
  constructor
  · intro heq
    have hi : ∫ x, q x * δ x ∂μ = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
      rw [integral_zero]
      rw [hmoment, sub_eq_zero]
      exact heq
    have hz := (integral_eq_iff_of_ae_le hqint (integrable_zero _ _ _) hsign).mp hi
    have avoid (a : ℝ) : ∀ᵐ x ∂μ, x ≠ a := by
      rw [ae_iff]
      simp
    filter_upwards [hz, avoid c, avoid d] with x hx hc hd
    have hq : q x ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hc) (sub_ne_zero.mpr hd)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hq)
  · intro heq
    exact integral_congr_ae (heq.mono fun x hx => congrArg (x ^ 2 * ·) hx)


/-- The beta density with first parameter one, used on the open unit interval. -/
noncomputable def betaOneDensity (β x : ℝ) : ℝ := β * (1 - x) ^ (β - 1)

private theorem betaOneDensity_integrable {β : ℝ} (hβ : 1 ≤ β) :
    IntegrableOn (betaOneDensity β) unitInterval := by
  have hc : ContinuousOn (betaOneDensity β) (Icc 0 1) := by
    unfold betaOneDensity
    exact continuousOn_const.mul
      ((continuous_const.sub continuous_id).continuousOn.rpow_const
        (fun _ _ => Or.inr (sub_nonneg.mpr hβ)))
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem integral_unitInterval_one_sub_rpow {r : ℝ} (hr : -1 < r) :
    (∫ x in unitInterval, (1 - x) ^ r) = 1 / (r + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun z : ℝ => z ^ r) 1]
  simpa [Real.zero_rpow (by linarith : r + 1 ≠ 0)] using
    (integral_rpow (a := (0 : ℝ)) (b := 1) (Or.inl hr))

/-- The mass, mean, and second moment of `Beta(1, β)`, as Lebesgue integrals. -/
theorem betaOneDensity_moments {β : ℝ} (hβ : 1 ≤ β) :
    (∫ x in unitInterval, betaOneDensity β x) = 1 ∧
    (∫ x in unitInterval, x * betaOneDensity β x) = 1 / (β + 1) ∧
    (∫ x in unitInterval, x ^ 2 * betaOneDensity β x) = 2 / ((β + 1) * (β + 2)) := by
  let f (k x : ℝ) := (1 - x) ^ (β + k - 1)
  have hf (k : ℝ) (hk : 0 ≤ k) : IntegrableOn (f k) unitInterval := by
    have hc : ContinuousOn (f k) (Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn.rpow_const
        (fun _ _ => Or.inr (by linarith))
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpow (k : ℝ) (hk : 0 ≤ k) :
      (∫ x in unitInterval, f k x) = 1 / (β + k) := by
    unfold f
    rw [integral_unitInterval_one_sub_rpow (by linarith : -1 < β + k - 1)]
    ring_nf
  have hbase : betaOneDensity β = fun x => β * f 0 x := by
    ext x
    simp [betaOneDensity, f]
  have hmul (x : ℝ) (hx : x ∈ unitInterval) (k : ℝ) :
      f (k + 1) x = f k x * (1 - x) := by
    unfold f
    rw [show β + (k + 1) - 1 = β + k - 1 + 1 by ring,
      Real.rpow_add (sub_pos.mpr hx.2), Real.rpow_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbase, integral_const_mul, hpow 0 le_rfl, add_zero]
    field_simp
  · calc
      (∫ x in unitInterval, x * betaOneDensity β x) =
          ∫ x in unitInterval, β * (f 0 x - f 1 x) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        rw [hbase]
        change x * (β * f 0 x) = β * (f 0 x - f 1 x)
        have h1 : f 1 x = f 0 x * (1 - x) := by simpa only [zero_add] using hmul x hx 0
        rw [h1]
        ring
      _ = 1 / (β + 1) := by
        rw [integral_const_mul, integral_sub (hf 0 le_rfl) (hf 1 zero_le_one),
          hpow 0 le_rfl, hpow 1 zero_le_one, add_zero]
        field_simp
        ring
  · calc
      (∫ x in unitInterval, x ^ 2 * betaOneDensity β x) =
          ∫ x in unitInterval, β * (f 0 x - 2 * f 1 x + f 2 x) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        rw [hbase]
        change x ^ 2 * (β * f 0 x) = β * (f 0 x - 2 * f 1 x + f 2 x)
        have h1 : f 1 x = f 0 x * (1 - x) := by simpa only [zero_add] using hmul x hx 0
        have h2 : f 2 x = f 1 x * (1 - x) := by simpa only [one_add_one_eq_two] using hmul x hx 1
        rw [h2, h1]
        ring
      _ = 2 / ((β + 1) * (β + 2)) := by
        have htwo : IntegrableOn (fun x => 2 * f 1 x) unitInterval :=
          (hf 1 zero_le_one).const_mul 2
        have hdiff : IntegrableOn (fun x => f 0 x - 2 * f 1 x) unitInterval :=
          (hf 0 le_rfl).sub htwo
        rw [integral_const_mul, integral_add hdiff (hf 2 zero_le_two),
          integral_sub (hf 0 le_rfl) htwo, integral_const_mul,
          hpow 0 le_rfl, hpow 1 zero_le_one, hpow 2 zero_le_two, add_zero]
        field_simp
        ring


/-- The threshold corresponding to the logarithmic coordinate. -/
noncomputable def threshold (s : ℝ) : ℝ := 1 - Real.exp (-s)

theorem threshold_strictMono : StrictMono threshold := by
  intro s t hst
  unfold threshold
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hst)]

theorem threshold_inv {x : ℝ} (hx : x ∈ unitInterval) :
    threshold (-Real.log (1 - x)) = x := by
  unfold threshold
  rw [neg_neg, Real.exp_log (sub_pos.mpr hx.2)]
  ring

/-- Log-concavity in the threshold coordinate gives the single interval of positive
difference against the beta density, whose log is affine in that coordinate. -/
private theorem betaOneDensity_ordConnected {g : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hlog : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      g (threshold s) ^ a * g (threshold t) ^ b ≤ g (threshold (a * s + b * t))) :
    OrdConnected {x ∈ unitInterval | betaOneDensity β x < g x} := by
  let S : Set ℝ := {s | 0 < s ∧ betaOneDensity β (threshold s) < g (threshold s)}
  have hb (s : ℝ) : betaOneDensity β (threshold s) = β * Real.exp (-s * (β - 1)) := by
    rw [betaOneDensity, threshold, sub_sub_cancel, Real.exp_mul]
  have hbpos (s : ℝ) : 0 < betaOneDensity β (threshold s) := by
    rw [hb]
    positivity
  have hgeom (s t a b : ℝ) (hab : a + b = 1) :
      betaOneDensity β (threshold s) ^ a * betaOneDensity β (threshold t) ^ b =
      betaOneDensity β (threshold (a * s + b * t)) := by
    simp only [hb, Real.mul_rpow hβ.le (Real.exp_nonneg _), ← Real.exp_mul]
    calc
      (β ^ a * Real.exp (-s * (β - 1) * a)) * (β ^ b * Real.exp (-t * (β - 1) * b)) =
          (β ^ a * β ^ b) * (Real.exp (-s * (β - 1) * a) * Real.exp (-t * (β - 1) * b)) := by ring
      _ = β * Real.exp (-(a * s + b * t) * (β - 1)) := by
        rw [← Real.rpow_add hβ, hab, Real.rpow_one, ← Real.exp_add]
        congr 2
        ring
  have hS : Convex ℝ S := by
    intro s hs t ht a b ha hb' hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using ht
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [ha1, hb0] using hs
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb'' : 0 < b := lt_of_le_of_ne hb' (Ne.symm hb0)
    change 0 < a * s + b * t ∧
      betaOneDensity β (threshold (a * s + b * t)) < g (threshold (a * s + b * t))
    refine ⟨add_pos (mul_pos ha' hs.1) (mul_pos hb'' ht.1), ?_⟩
    rw [← hgeom s t a b hab]
    have h₁ := Real.rpow_lt_rpow (hbpos s).le hs.2 ha'
    have h₂ := Real.rpow_lt_rpow (hbpos t).le ht.2 hb''
    calc
      _ < g (threshold s) ^ a * betaOneDensity β (threshold t) ^ b :=
        mul_lt_mul_of_pos_right h₁ (Real.rpow_pos_of_pos (hbpos t) _)
      _ ≤ g (threshold s) ^ a * g (threshold t) ^ b :=
        mul_le_mul_of_nonneg_left h₂.le (Real.rpow_nonneg ((hbpos s).trans hs.2).le _)
      _ ≤ _ := hlog s t hs.1 ht.1 a b ha' hb'' hab
  have inv_mem {x : ℝ} (hx : x ∈ unitInterval) : 0 < -Real.log (1 - x) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hx.2) (sub_lt_self _ hx.1))
  refine ⟨fun {x} hx {y} hy z hz => ?_⟩
  have hzU : z ∈ unitInterval := ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩
  have hxS : -Real.log (1 - x) ∈ S := ⟨inv_mem hx.1, by simpa [threshold_inv hx.1] using hx.2⟩
  have hyS : -Real.log (1 - y) ∈ S := ⟨inv_mem hy.1, by simpa [threshold_inv hy.1] using hy.2⟩
  have hmid : -Real.log (1 - z) ∈ Icc (-Real.log (1 - x)) (-Real.log (1 - y)) := by
    constructor
    · apply threshold_strictMono.le_iff_le.mp
      simpa [threshold_inv hx.1, threshold_inv hzU] using hz.1
    · apply threshold_strictMono.le_iff_le.mp
      simpa [threshold_inv hzU, threshold_inv hy.1] using hz.2
  have hzS := hS.ordConnected.out hxS hyS hmid
  exact ⟨hzU, by simpa [threshold_inv hzU] using hzS.2⟩

/-- The matched-beta second moment bound in terms of the mean window `W`.
Equality holds precisely for the matched beta density almost everywhere. -/
theorem secondMoment_le_matchedBeta {g : ℝ → ℝ} {W : ℝ} (hW : W ∈ Ioc 0 1)
    (hg : IntegrableOn g unitInterval)
    (hmass : (∫ x in unitInterval, g x) = 1)
    (hmean : (∫ x in unitInterval, x * g x) = W / 2)
    (hlog : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      g (threshold s) ^ a * g (threshold t) ^ b ≤ g (threshold (a * s + b * t))) :
    (∫ x in unitInterval, x ^ 2 * g x) ≤ W ^ 2 / (2 + W) ∧
    ((∫ x in unitInterval, x ^ 2 * g x) = W ^ 2 / (2 + W) ↔
      g =ᵐ[volume.restrict unitInterval] betaOneDensity (2 / W - 1)) := by
  let β := 2 / W - 1
  have hβ : 1 ≤ β := by
    have h : 2 * W ≤ 2 := by linarith [hW.2]
    linarith [(le_div_iff₀ hW.1).mpr h]
  obtain ⟨hb0, hb1, hb2⟩ := betaOneDensity_moments hβ
  have hβ1 : β + 1 = 2 / W := by dsimp [β]; ring
  have hβ2 : β + 2 = (2 + W) / W := by
    dsimp [β]
    field_simp [hW.1.ne']
    ring
  have hm1 : 1 / (β + 1) = W / 2 := by
    rw [hβ1]
    field_simp
  have hm2 : 2 / ((β + 1) * (β + 2)) = W ^ 2 / (2 + W) := by
    rw [hβ1, hβ2]
    field_simp
  have result := secondMoment_le_of_ordConnected hg (betaOneDensity_integrable hβ) (hmass.trans hb0.symm)
    (hmean.trans (hb1.trans hm1).symm) (betaOneDensity_ordConnected (by linarith) hlog)
  rwa [hb2, hm2] at result

end AiresKahn
