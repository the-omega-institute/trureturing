/- GID: D5/S3/Geometry/ProbabilityTransport/PrescribedSurvivalResidual
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/PrescribedSurvivalResidual
   mirror-E: none(waiver:noncomputational-measure-transport)
   anchors: []
   utility: none
   digest: Uniform slack gives same-tolerance transport for a prescribed survival residual. -/

import D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout

open MeasureTheory Set
open scoped NNReal
open CostTransport.JointSurvivalReadout CostTransport.ReciprocalMomentCorrection
open CostTransport.GlobalSurvivalQuantization

namespace CostTransport.PrescribedSurvivalResidual

private theorem slack_mix (s ε C δ u v : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hu : |s + u| ≤ ε + C) (hv : |s + v| ≤ ε - δ) :
    |s + (δ / (δ + C)) * u + (C / (δ + C)) * v| ≤ ε := by
  have hden : 0 < δ + C := add_pos_of_pos_of_nonneg hδ hC
  have hw : δ / (δ + C) + C / (δ + C) = 1 := by
    rw [← add_div, div_self hden.ne']
  have hsplit :
      s + (δ / (δ + C)) * u + (C / (δ + C)) * v =
      (δ / (δ + C)) * (s + u) + (C / (δ + C)) * (s + v) := by
    calc
      _ = (δ / (δ + C) + C / (δ + C)) * s +
          (δ / (δ + C)) * u + (C / (δ + C)) * v := by rw [hw, one_mul]
      _ = _ := by ring
  calc
    _ ≤ |(δ / (δ + C)) * (s + u)| + |(C / (δ + C)) * (s + v)| := by
      rw [hsplit]
      exact abs_add_le _ _
    _ ≤ (δ / (δ + C)) * (ε + C) + (C / (δ + C)) * (ε - δ) := by
      simp only [abs_mul, abs_of_nonneg (div_nonneg hδ.le hden.le),
        abs_of_nonneg (div_nonneg hC hden.le)]
      gcongr
    _ = ε := by
      field_simp
      ring

private theorem integral_reverse_mix (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (∫ x, |f x|) ≤ (∫ x, |a * f x + b * g x|) + b * ∫ x, |g x| := by
  have hsum : Integrable (fun x => |a * f x + b * g x|) :=
    ((hf.const_mul a).add (hg.const_mul b)).abs
  have h := integral_mono (hf.abs.const_mul a) (hsum.add (hg.abs.const_mul b))
    (fun x => by
      have hpoint := abs_sub (a * f x + b * g x) (b * g x)
      rw [add_sub_cancel_right, abs_mul, abs_of_nonneg ha,
        abs_mul, abs_of_nonneg hb] at hpoint
      exact hpoint)
  change (∫ x, a * |f x|) ≤ ∫ x, |a * f x + b * g x| + b * |g x| at h
  rw [integral_add hsum (hg.abs.const_mul b)] at h
  simpa only [integral_const_mul] using h

private theorem integrable_positive_part (P : Measure ℝ) {f : ℝ → ℝ}
    (h : Integrable f P) : Integrable (fun x => max (f x) 0) P :=
  h.abs.mono' (h.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))

private theorem feasible_mix (P : Measure ℝ) [IsFiniteMeasure P] (Δ : ℝ≥0) (pos neg : ℝ)
    (f g : ℝ → ℝ) (hf : f ∈ feasible P Δ 0 pos neg)
    (hg : g ∈ feasible P Δ 0 pos neg)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (fun x => a * f x + b * g x) ∈ feasible P Δ 0 pos neg := by
  obtain ⟨hfm, hfb, hfi, hfp, hfn⟩ := hf
  obtain ⟨hgm, hgb, hgi, hgp, hgn⟩ := hg
  have hF : Integrable f P :=
    Integrable.of_bound hfm.aestronglyMeasurable Δ
      (by simpa only [Real.norm_eq_abs] using hfb)
  have hG : Integrable g P :=
    Integrable.of_bound hgm.aestronglyMeasurable Δ
      (by simpa only [Real.norm_eq_abs] using hgb)
  refine ⟨(hfm.const_mul a).add (hgm.const_mul b), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hfb, hgb] with x hx hy
    calc
      _ ≤ a * |f x| + b * |g x| := by
        simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
          abs_add_le (a * f x) (b * g x)
      _ ≤ a * Δ + b * Δ := by gcongr
      _ = Δ := by rw [← add_mul, hab, one_mul]
  · rw [integral_add (hF.const_mul a) (hG.const_mul b),
      integral_const_mul, integral_const_mul, hfi, hgi]
    simp
  · have hFp : Integrable (fun x => max (f x) 0) P := integrable_positive_part P hF
    have hGp : Integrable (fun x => max (g x) 0) P := integrable_positive_part P hG
    calc
      _ ≤ ∫ x, a * max (f x) 0 + b * max (g x) 0 ∂P := by
        apply integral_mono (integrable_positive_part P ((hF.const_mul a).add (hG.const_mul b)))
          ((hFp.const_mul a).add (hGp.const_mul b))
        intro x
        simp only [Pi.add_apply]
        apply max_le
        · gcongr <;> exact le_max_left _ _
        · positivity
      _ ≤ pos := by
        rw [integral_add (hFp.const_mul a) (hGp.const_mul b),
          integral_const_mul, integral_const_mul]
        calc
          _ ≤ a * pos + b * pos := by gcongr
          _ = _ := by rw [← add_mul, hab, one_mul]
  · have hFn : Integrable (fun x => max (-f x) 0) P := integrable_positive_part P hF.neg
    have hGn : Integrable (fun x => max (-g x) 0) P := integrable_positive_part P hG.neg
    calc
      _ ≤ ∫ x, a * max (-f x) 0 + b * max (-g x) 0 ∂P := by
        apply integral_mono (integrable_positive_part P ((hF.const_mul a).add (hG.const_mul b)).neg)
          ((hFn.const_mul a).add (hGn.const_mul b))
        intro x
        simp only [Pi.add_apply, Pi.neg_apply]
        apply max_le
        · rw [neg_add, ← mul_neg, ← mul_neg]
          gcongr <;> exact le_max_left _ _
        · positivity
      _ ≤ neg := by
        rw [integral_add (hFn.const_mul a) (hGn.const_mul b),
          integral_const_mul, integral_const_mul]
        calc
          _ ≤ a * neg + b * neg := by gcongr
          _ = _ := by rw [← add_mul, hab, one_mul]

private theorem integral_mix (P : Measure ℝ) (f g k : ℝ → ℝ) (a b : ℝ)
    (hf : Integrable (fun x => f x * k x) P)
    (hg : Integrable (fun x => g x * k x) P) :
    (∫ x, (a * f x + b * g x) * k x ∂P) =
      a * (∫ x, f x * k x ∂P) + b * (∫ x, g x * k x ∂P) := by
  simp only [add_mul, mul_assoc]
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

private theorem tail_mix (P : Measure ℝ) (f g F : ℝ → ℝ) (a b r : ℝ)
    (hf : Integrable f P) (hg : Integrable g P) (hF : AEMeasurable F P) :
    tail P (fun x => a * f x + b * g x) F r =
       a * tail P f F r + b * tail P g F r := by
  let k (x : ℝ) : ℝ := if r < F x then 1 else 0
  have hkm : AEMeasurable k P := by
    have hv : Measurable (fun z : ℝ => if r < z then (1 : ℝ) else 0) :=
      measurable_const.piecewise measurableSet_Ioi measurable_const
    exact hv.comp_aemeasurable hF
  have hkb : ∀ᵐ x ∂P, ‖k x‖ ≤ (1 : ℝ) := ae_of_all _ fun x => by
    by_cases hr : r < F x <;> simp [k, hr]
  change (∫ x, (a * f x + b * g x) * k x ∂P) =
      a * (∫ x, f x * k x ∂P) + b * (∫ x, g x * k x ∂P)
  exact integral_mix P f g k a b
    (hf.mul_bdd hkm.aestronglyMeasurable hkb)
    (hg.mul_bdd hkm.aestronglyMeasurable hkb)

private theorem correction_mix (P : Measure ℝ) (f g : ℝ → ℝ) (a b t : ℝ)
    (ht : 0 ≤ t) (hP : ∀ᵐ x ∂P, 0 < x)
    (hf : Integrable f P) (hg : Integrable g P) :
    correction P (fun x => a * f x + b * g x) t =
       a * correction P f t + b * correction P g t := by
  let k (x : ℝ) : ℝ := max (1 - t / x) 0
  have hkm : Measurable k :=
    (measurable_const.sub (measurable_const.div measurable_id)).max measurable_const
  have hkb : ∀ᵐ x ∂P, ‖k x‖ ≤ (1 : ℝ) := by
    filter_upwards [hP] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [div_nonneg ht hx.le]) zero_le_one
  unfold correction
  exact integral_mix P f g k a b
    (hf.mul_bdd hkm.aestronglyMeasurable hkb)
    (hg.mul_bdd hkm.aestronglyMeasurable hkb)

private theorem profile_tail_bound (P : Measure ℝ) [IsFiniteMeasure P] (h F : ℝ → ℝ) (Δ : ℝ≥0) (pos neg : ℝ)
    (hP : ∀ᵐ w ∂P, 0 < w) (hh : h ∈ feasible P Δ 0 pos neg) (hF : Integrable F P) :
    Integrable (tail P h F) ∧ tailNorm P h F ≤ (Δ : ℝ) * ∫ w, |F w| ∂P := by
  let dia (w : ℝ) := (w,w)
  have hdm : Measurable dia := measurable_id.prodMk measurable_id
  let π := P.map dia
  have hπ : CostTransport.IsCoupling π P P := by
    constructor
    · rw [show π = P.map dia from rfl, Measure.map_map measurable_fst hdm]
      exact Measure.map_id
    · rw [show π = P.map dia from rfl, Measure.map_map measurable_snd hdm]
      exact Measure.map_id
  obtain ⟨k, _, _, hk0, _, _, hint, _, _, _, hdiff, _⟩ :=
    joint_transport P P π hπ hP hP h F (fun _ => 0) hh.1 hF (by simp) Δ hh.2.1 hh.2.2.1
  refine ⟨hint, ?_⟩
  have hk : tailNorm P k (fun _ => 0) = 0 := by
    unfold tailNorm
    have he (r : ℝ) : tail P k (fun _ => 0) r = 0 := by
      change (∫ w, k w * (if r < (0 : ℝ) then (1 : ℝ) else 0) ∂P) = 0
      rw [integral_mul_const, hk0, zero_mul]
    simp [he]
  rw [hk, sub_zero] at hdiff
  have hm : MeasurePreserving Prod.fst π P := ⟨measurable_fst, hπ.1⟩
  have hmass : (∫ z, |F z.1 - (0 : ℝ)| ∂π) = ∫ w, |F w| ∂P := by
    simp only [sub_zero]
    have hMap := hm.map_eq.symm ▸ hF.abs.aestronglyMeasurable
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hMap]
  exact (le_abs_self _).trans (by simpa only [hmass] using hdiff)

/-- Profiles obeying the signed mass, part budgets, and affine survival tolerance. -/
def admissibleWithResidual (P : Measure ℝ) (residual : ℝ → ℝ)
    (Δ : ℝ≥0) (pos neg ε : ℝ) : Set (ℝ → ℝ) :=
  { f | f ∈ feasible P Δ 0 pos neg ∧
      ∀ t ≥ 0, |residual t + correction P f t| ≤ ε }

/-- Supremal integrated absolute tail among profiles at a prescribed survival tolerance. -/
noncomputable def valueWithResidual (P : Measure ℝ) (F residual : ℝ → ℝ)
    (Δ : ℝ≥0) (pos neg ε : ℝ) : ℝ :=
  sSup ((fun f => tailNorm P f F) '' admissibleWithResidual P residual Δ pos neg ε)

private theorem profile_integrable (P : Measure ℝ) [IsFiniteMeasure P] {Δ : ℝ≥0}
    {pos neg : ℝ} {f : ℝ → ℝ} (hf : f ∈ feasible P Δ 0 pos neg) : Integrable f P :=
  Integrable.of_bound hf.1.aestronglyMeasurable Δ
    (by simpa only [Real.norm_eq_abs] using hf.2.1)

private theorem compare_to_slack (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π P Q)
    (hsP : ∀ᵐ w ∂P, 0 < w) (hsQ : ∀ᵐ w ∂Q, 0 < w)
    (F G residual : ℝ → ℝ) (hF : Integrable F P) (hG : Integrable G Q)
    (Δ : ℝ≥0) (pos neg ε δ : ℝ) (hδ : 0 < δ)
    (hP : (admissibleWithResidual P residual Δ pos neg ε).Nonempty)
    (hQ : (admissibleWithResidual Q residual Δ pos neg (ε - δ)).Nonempty) :
    let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
    let D := (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
    let M := (Δ : ℝ) * ((∫ w, |F w| ∂P) + (∫ w, |G w| ∂Q))
    valueWithResidual P F residual Δ pos neg ε - valueWithResidual Q G residual Δ pos neg ε ≤
      δ / (δ + C) * D + C / (δ + C) * M := by
  dsimp
  let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
  let D := (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
  let MP := (Δ : ℝ) * ∫ w, |F w| ∂P
  let MQ := (Δ : ℝ) * ∫ w, |G w| ∂Q
  have hsπ := ae_of_ae_map measurable_fst.aemeasurable
    (p := fun w => 0 < w) (hπ.1.symm ▸ hsP)
  have hC : 0 ≤ C := mul_nonneg Δ.coe_nonneg (integral_nonneg_of_ae
    (hsπ.mono fun z hz => div_nonneg (abs_nonneg _) (hz.le.trans (le_max_left _ _))))
  have hden : 0 < δ + C := add_pos_of_pos_of_nonneg hδ hC
  let a := δ / (δ + C)
  let b := C / (δ + C)
  have ha : 0 ≤ a := div_nonneg hδ.le hden.le
  have hb : 0 ≤ b := div_nonneg hC hden.le
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_self hden.ne']
  obtain ⟨k₀, hk₀⟩ := hQ
  have hk₀f := profile_integrable Q hk₀.1
  have ⟨hk₀t, hk₀bound⟩ := profile_tail_bound Q k₀ G Δ pos neg hsQ hk₀.1 hG
  have hBQ : BddAbove ((fun f => tailNorm Q f G) '' admissibleWithResidual Q residual Δ pos neg ε) := by
    refine ⟨MQ, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact (profile_tail_bound Q k G Δ pos neg hsQ hk.1 hG).2
  have hSup : valueWithResidual P F residual Δ pos neg ε ≤
      valueWithResidual Q G residual Δ pos neg ε + (a * D + b * (MP + MQ)) := by
    apply csSup_le (hP.image _)
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨k, hkm, hkc, hkz, hkp, hkn, _, hkt, _, _, hdist, hsurv⟩ :=
      joint_transport P Q π hπ hsP hsQ f F G hf.1.1 hF hG Δ hf.1.2.1 hf.1.2.2.1
    have hk : k ∈ feasible Q Δ 0 pos neg :=
      ⟨hkm.aemeasurable, hkc, hkz,
        hkp.trans hf.1.2.2.2.1, hkn.trans hf.1.2.2.2.2⟩
    have hkf := profile_integrable Q hk
    let k₁ := fun w => a * k w + b * k₀ w
    have hk₁ : k₁ ∈ admissibleWithResidual Q residual Δ pos neg ε := by
      refine ⟨feasible_mix Q Δ pos neg k k₀ hk hk₀.1 a b ha hb hab, ?_⟩
      intro t ht
      have hnear : |residual t + correction Q k t| ≤ ε + C := by
        calc
          _ = |(residual t + correction P f t) - (correction P f t - correction Q k t)| := by
            congr 1
            ring
          _ ≤ _ := abs_sub _ _
          _ ≤ _ := add_le_add (hf.2 t ht) (hsurv t ht)
      rw [show correction Q k₁ t =
          a * correction Q k t + b * correction Q k₀ t from
            correction_mix Q k k₀ a b t ht hsQ hkf hk₀f]
      simpa only [add_assoc] using
        slack_mix (residual t) ε C δ (correction Q k t) (correction Q k₀ t)
          hδ hC hnear (hk₀.2 t ht)
    have hret : a * tailNorm Q k G ≤ tailNorm Q k₁ G + b * tailNorm Q k₀ G := by
      have htail (r : ℝ) : tail Q k₁ G r = a * tail Q k G r + b * tail Q k₀ G r :=
        tail_mix Q k k₀ G a b r hkf hk₀f hG.aemeasurable
      simpa only [tailNorm, htail] using
        integral_reverse_mix (tail Q k G) (tail Q k₀ G) hkt hk₀t a b ha hb
    have hvalue := le_csSup hBQ (mem_image_of_mem (fun g => tailNorm Q g G) hk₁)
    have hdist' : tailNorm P f F - tailNorm Q k G ≤ D := (abs_le.mp hdist).2
    have hfp : tailNorm P f F ≤ MP := (profile_tail_bound P f F Δ pos neg hsP hf.1 hF).2
    have hweighted := mul_le_mul_of_nonneg_left hdist' ha
    have hanchor := mul_le_mul_of_nonneg_left hk₀bound hb
    have hsource := mul_le_mul_of_nonneg_left hfp hb
    have hsplit : tailNorm P f F = a * tailNorm P f F + b * tailNorm P f F := by
      rw [← add_mul, hab, one_mul]
    change tailNorm Q k₁ G ≤ valueWithResidual Q G residual Δ pos neg ε at hvalue
    linarith only [hweighted, hanchor, hsource, hret, hvalue, hsplit]
  have hsum : MP + MQ = (Δ : ℝ) * ((∫ w, |F w| ∂P) + (∫ w, |G w| ∂Q)) := by
    dsimp [MP, MQ]
    ring
  rw [hsum] at hSup
  linarith only [hSup]

/-- Uniform slack gives stability at the original tolerance with a shared prescribed residual. -/
theorem same_tolerance_of_slack (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π P Q)
    (hsP : ∀ᵐ w ∂P, 0 < w) (hsQ : ∀ᵐ w ∂Q, 0 < w)
    (F G residual : ℝ → ℝ) (hF : Integrable F P) (hG : Integrable G Q)
    (Δ : ℝ≥0) (pos neg ε δ : ℝ) (hδ : 0 < δ)
    (hP : (admissibleWithResidual P residual Δ pos neg (ε - δ)).Nonempty)
    (hQ : (admissibleWithResidual Q residual Δ pos neg (ε - δ)).Nonempty) :
    let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
    let D := (Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
    let M := (Δ : ℝ) * ((∫ w, |F w| ∂P) + (∫ w, |G w| ∂Q))
    |valueWithResidual P F residual Δ pos neg ε - valueWithResidual Q G residual Δ pos neg ε| ≤
      δ / (δ + C) * D + C / (δ + C) * M := by
  dsimp
  have lift {M : Measure ℝ} :
      (admissibleWithResidual M residual Δ pos neg (ε - δ)).Nonempty →
      (admissibleWithResidual M residual Δ pos neg ε).Nonempty := by
    rintro ⟨f, hf⟩
    exact ⟨f, hf.1, fun t ht => (hf.2 t ht).trans (sub_le_self _ hδ.le)⟩
  apply abs_sub_le_iff.mpr
  refine ⟨compare_to_slack P Q π hπ hsP hsQ F G residual hF hG Δ pos neg ε δ hδ (lift hP) hQ, ?_⟩
  have hswap : CostTransport.IsCoupling (π.map Prod.swap) Q P :=
    ⟨by rw [Measure.map_map measurable_fst measurable_swap]; exact hπ.2,
     by rw [Measure.map_map measurable_snd measurable_swap]; exact hπ.1⟩
  have hgeom : (∫ z, |z.1-z.2| / max z.1 z.2 ∂(π.map Prod.swap)) =
      ∫ z, |z.1-z.2| / max z.1 z.2 ∂π := by
    have hm : Measurable (fun z : ℝ × ℝ => |z.1-z.2| / max z.1 z.2) :=
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div
        (measurable_fst.max measurable_snd)
    rw [integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by simp [abs_sub_comm, max_comm])
  have hobj : (∫ z, |G z.1 - F z.2| ∂(π.map Prod.swap)) = ∫ z, |F z.1 - G z.2| ∂π := by
    have hf : MeasurePreserving Prod.snd (π.map Prod.swap) P := ⟨measurable_snd, hswap.2⟩
    have hg : MeasurePreserving Prod.fst (π.map Prod.swap) Q := ⟨measurable_fst, hswap.1⟩
    have hm : Integrable (fun z : ℝ × ℝ => |G z.1 - F z.2|) (π.map Prod.swap) :=
      ((hg.integrable_comp_of_integrable hG).sub (hf.integrable_comp_of_integrable hF)).abs
    rw [integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => abs_sub_comm _ _)
  simpa only [hgeom, hobj, add_comm (∫ w, |G w| ∂Q)] using
    compare_to_slack Q P (π.map Prod.swap) hswap hsQ hsP G F residual hG hF Δ pos neg ε δ hδ
      (lift hQ) hP

end CostTransport.PrescribedSurvivalResidual
