/- GID: D5/S3/Weil/ZetaTail/TailAnchorDistortion
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/TailAnchorDistortion
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: The strict positive-ordinate tail has an explicit one-anchor readout bound. -/

import D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter MeasureTheory Set

namespace D5.S3.Weil.ZetaTail.TailAnchorDistortion

open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw referenceLaw_logMomentTail)
open D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass (referenceLaw_strictMass_twoTerms)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)

private theorem integral_excess_le_anchor_distortion {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : α → ℝ) (hF : Measurable F)
    (hFi : Integrable F μ) (v r : ℝ)
    (hhalf : μ.real univ ≤ 2 * μ.real {x | F x ≤ v}) :
    (∫ x, max (F x - v) 0 ∂μ) ≤ ∫ x, |F x - r| ∂μ := by
  let B := {x | F x ≤ v}
  have hB : MeasurableSet B := hF measurableSet_Iic
  have hr : Integrable (fun x => |F x - r|) μ :=
    (hFi.sub (integrable_const r)).abs
  have hv : Integrable (fun x => max (F x - v) 0) μ :=
    Integrable.sup (hFi.sub (integrable_const v)) (integrable_const 0)
  by_cases hrv : r ≤ v
  · apply integral_mono hv hr
    intro x
    exact max_le ((sub_le_sub_left hrv _).trans (le_abs_self _)) (abs_nonneg _)
  · have hvr : v ≤ r := le_of_not_ge hrv
    let difference := fun x => |F x - r| - max (F x - v) 0
    have hi : Integrable difference μ := hr.sub hv
    have hLeft :
        (r - v) * μ.real B ≤ ∫ x in B, difference x ∂μ := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hB
      intro x hx
      have hx' : F x ≤ v := hx
      dsimp [difference]
      rw [max_eq_right (sub_nonpos.mpr hx'), abs_of_nonpos (sub_nonpos.mpr (hx'.trans hvr))]
      linarith
    have hRight :
        (v - r) * μ.real Bᶜ ≤ ∫ x in Bᶜ, difference x ∂μ := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hB.compl
      intro x hx
      have hx' : v ≤ F x := le_of_not_ge hx
      dsimp [difference]
      rw [max_eq_left (sub_nonneg.mpr hx')]
      linarith [le_abs_self (F x - r)]
    have hBalance : 0 ≤ (r - v) * μ.real B + (v - r) * μ.real Bᶜ := by
      have hBge : μ.real Bᶜ ≤ μ.real B := by
        linarith [measureReal_add_measureReal_compl (μ := μ) hB]
      nlinarith only [mul_le_mul_of_nonneg_left hBge (sub_nonneg.mpr hvr)]
    have hNonneg : 0 ≤ ∫ x, difference x ∂μ :=
      hBalance.trans ((add_le_add hLeft hRight).trans_eq (integral_add_compl hB hi))
    rw [show (∫ x, difference x ∂μ) = (∫ x, |F x - r| ∂μ) -
      (∫ x, max (F x - v) 0 ∂μ) from integral_sub hr hv] at hNonneg
    exact sub_nonneg.mp hNonneg

private theorem tail_anchor_bounds (μ : Measure ℝ) [IsFiniteMeasure μ] (S : Set ℝ)
    (hS : ∀ᵐ x ∂μ, x ∈ S) (F : ℝ → ℝ) (hF : Measurable F)
    {H U : ℝ} (hHU : H < U) (hFi : IntegrableOn F (Ioi H) μ)
    (hMono : MonotoneOn F (Ioi H)) (hPos : ∀ x ∈ Ioi H, 0 ≤ F x)
    (hmass : 0 < μ.real (Ioi H)) (hhalf : μ.real (Ioi U) ≤ μ.real (Ioi H) / 2) :
    (∀ r : ℝ, (∫ x in Ioi H, max (F x - F U) 0 ∂μ) ≤ ∫ x in Ioi H, |F x - r| ∂μ) ∧
    ∃ v ∈ S ∩ Ioc H U,
      (∫ x in Ioi H, |F x - F v| ∂μ) ≤ (∫ x in Ioi H, F x ∂μ) + F U * μ.real (Ioi H) := by
  let ν := μ.restrict (Ioi H)
  have huniv : ν.real univ = μ.real (Ioi H) := measureReal_restrict_apply_univ _
  have hright : ν.real (Ioi U) = μ.real (Ioi U) := by
    rw [measureReal_restrict_apply measurableSet_Ioi]
    congr 1
    exact inter_eq_left.mpr (Ioi_subset_Ioi hHU.le)
  have hBand : ν.real (Iic U) + ν.real (Ioi U) = ν.real univ := by
    simpa using measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iic (a := U))
  have hMap : ν.real (Iic U) ≤ ν.real {x | F x ≤ F U} := by
    have hl : Iic U ∩ Ioi H ⊆ {x | F x ≤ F U} ∩ Ioi H := by
      intro x hx
      exact ⟨hMono hx.2 hHU hx.1, hx.2⟩
    have hSublevel : MeasurableSet {x | F x ≤ F U} := hF measurableSet_Iic
    rw [measureReal_restrict_apply measurableSet_Iic, measureReal_restrict_apply hSublevel]
    exact measureReal_mono hl
  have hmass' : ν.real univ ≤ 2 * ν.real {x | F x ≤ F U} := by
    linarith
  refine ⟨?_, ?_⟩
  · intro r
    exact integral_excess_le_anchor_distortion ν F hF hFi (F U) r hmass'
  · have hbandreal : 0 < ν.real (Iic U) := by linarith
    have hbandnonzero : ν (Iic U) ≠ 0 := by
      intro he
      exact hbandreal.ne' (by rw [measureReal_def, he, ENNReal.toReal_zero])
    have hSupport : ∀ᵐ x ∂ν, x ∈ S ∩ Ioi H :=
      (ae_restrict_of_ae hS).and (ae_restrict_mem measurableSet_Ioi)
    have hWitness : (S ∩ Ioc H U).Nonempty := by
      by_contra hno
      apply hbandnonzero
      have hz : ∀ᵐ x ∂ν, x ∉ Iic U := hSupport.mono fun x hx hxU =>
        hno ⟨x, hx.1, hx.2, hxU⟩
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
    obtain ⟨v, hv⟩ := hWitness
    refine ⟨v, hv, ?_⟩
    have hFv : 0 ≤ F v := hPos v hv.2.1
    have hU : F v ≤ F U := hMono hv.2.1 hHU hv.2.2
    have huInt : Integrable (fun x => F x + F U) ν := hFi.add (integrable_const _)
    have hUpper : (∫ x, |F x - F v| ∂ν) ≤ ∫ x, (F x + F U) ∂ν := by
      apply integral_mono_ae (hFi.sub (integrable_const _)).abs huInt
      filter_upwards [ae_restrict_mem (s := Ioi H) measurableSet_Ioi] with x hx
      change |F x - F v| ≤ F x + F U
      exact abs_le.mpr ⟨by linarith [hPos x hx], by linarith⟩
    have hFi' : Integrable F ν := hFi
    have hc : Integrable (fun _ : ℝ => F U) ν := integrable_const _
    rw [integral_add hFi' hc, integral_const, smul_eq_mul, huniv, mul_comm (μ.real (Ioi H))]
      at hUpper
    exact hUpper

section StrictMass

variable (m : ℝ → ℝ) (K : ℝ) (hK : 0 < K)
variable (approximation : ∃ H₀ C : ℝ, 1 < H₀ ∧ 0 ≤ C ∧ ∀ H, H₀ ≤ H →
  |m H - (Real.log (H / (2 * Real.pi)) + 1) / (K * H)| ≤ C * (Real.log H ^ 2 / H ^ 2))

include hK approximation in
private theorem strict_mass_comparable :
    ∀ᶠ H : ℝ in atTop, 1 < H ∧
      (3 / 4) * (Real.log H / (K * H)) ≤ m H ∧
      m H ≤ (5 / 4) * (Real.log H / (K * H)) := by
  obtain ⟨H₀, C, _, hC, htail⟩ := approximation
  let shift : ℝ := 1 - Real.log (2 * Real.pi)
  have hsmall : 0 < 1 / (8 * (C * K + 1)) := by positivity
  have hshift := Real.tendsto_log_atTop.eventually_ge_atTop (8 * |shift|)
  have hratio := Real.isLittleO_log_id_atTop.bound hsmall
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop H₀,
    hshift, hratio] with H hH hH₀ hsh hrat
  have hHp : 0 < H := zero_lt_one.trans hH
  have hlog : 0 < Real.log H := Real.log_pos hH
  change ‖Real.log H‖ ≤ (1 / (8 * (C * K + 1))) * ‖H‖ at hrat
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hHp.le] at hrat
  have hq : Real.log H / H ≤ 1 / (8 * (C * K + 1)) := (div_le_iff₀ hHp).mpr hrat
  have hCK : C * K + 1 > 0 := by positivity
  have hErr₁ : C * K * (Real.log H / H) ≤ 1 / 8 := by
    have hh := (le_div_iff₀ (show 0 < 8 * (C * K + 1) by positivity)).mp hq
    nlinarith only [hh, div_nonneg hlog.le hHp.le]
  have hD : 0 < K * H := mul_pos hK hHp
  have hErr : C * (Real.log H ^ 2 / H ^ 2) ≤
      (1 / 8) * (Real.log H / (K * H)) := by
    calc
      _ = (C * K * (Real.log H / H)) * (Real.log H / (K * H)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hErr₁ (div_nonneg hlog.le hD.le)
  have hShiftBound : |shift| / (K * H) ≤ (1 / 8) * (Real.log H / (K * H)) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hD.le
    linarith
  have hApprox := htail H hH₀
  rw [Real.log_div hHp.ne' (mul_pos (by norm_num) Real.pi_pos).ne'] at hApprox
  change |m H - (Real.log H - Real.log (2 * Real.pi) + 1) / (K * H)| ≤ _ at hApprox
  have hApprox' : |m H -
      (Real.log H / (K * H) + shift / (K * H))| ≤ C * (Real.log H ^ 2 / H ^ 2) := by
    convert hApprox using 2
    dsimp [shift]
    ring
  have hShiftBounds := abs_le.mp (show |shift / (K * H)| ≤ _ by
    rw [abs_div, abs_of_pos hD]
    )
  obtain ⟨hlo, hhi⟩ := abs_le.mp hApprox'
  exact ⟨hH, by linarith [hShiftBounds.1], by linarith [hShiftBounds.2]⟩

include hK approximation in
private theorem strict_mass_four_le_half :
    ∀ᶠ H : ℝ in atTop,
      m (4 * H) ≤ m H / 2 := by
  have hscale : Tendsto (fun H : ℝ => 4 * H) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (r := (4 : ℝ)) (by norm_num)).mpr tendsto_id
  have hfour := hscale.eventually (strict_mass_comparable m K hK approximation)
  have hlarge := Real.tendsto_log_atTop.eventually_ge_atTop (5 * Real.log 4)
  filter_upwards [strict_mass_comparable m K hK approximation, hfour, hlarge] with H hH hH4 hlog
  have hHp : 0 < H := zero_lt_one.trans hH.1
  have hD : 0 < K * H := by positivity
  have hlog4 : Real.log (4 * H) ≤ (6 / 5) * Real.log H := by
    rw [Real.log_mul (by norm_num) hHp.ne']
    linarith
  have hcmp :
      (5 / 4) * (Real.log (4 * H) / (K * (4 * H))) ≤
      ((3 / 4) * (Real.log H / (K * H))) / 2 := by
    have he : (5 / 4 : ℝ) * (Real.log (4 * H) / (K * (4 * H))) =
        (5 / 16) * (Real.log (4 * H) / (K * H)) := by ring
    rw [he]
    have h := div_le_div_of_nonneg_right hlog4 hD.le
    rw [mul_div_assoc] at h
    linarith only [h]
  linarith [hH.2.1, hH4.2.2]

end StrictMass

private theorem log_readout_monotoneOn {s : ℝ} (hs : 0 ≤ s) :
    MonotoneOn (fun x : ℝ => x / Real.log x ^ s) (Ioi (Real.exp s)) := by
  have hd (x : ℝ) (hx : x ∈ Ioi (Real.exp s)) :
      ∃ d, HasDerivAt (fun x : ℝ => x / Real.log x ^ s) d x ∧ 0 ≤ d := by
    have hx0 : 0 < x := (Real.exp_pos s).trans hx
    have hlogs : s < Real.log x := by
      rw [← Real.log_exp s]
      exact Real.log_lt_log (Real.exp_pos s) hx
    have hlog : 0 < Real.log x := hs.trans_lt hlogs
    have hden := (Real.hasDerivAt_log hx0.ne').rpow_const
      (Or.inl hlog.ne' : Real.log x ≠ 0 ∨ 1 ≤ s)
    have hd := (hasDerivAt_id x).div hden (Real.rpow_pos_of_pos hlog s).ne'
    refine ⟨_, hd, ?_⟩
    apply div_nonneg _ (sq_nonneg _)
    have hcancel : x * (x⁻¹ * s * Real.log x ^ (s - 1)) =
        s * Real.log x ^ (s - 1) := by field_simp
    have hr : Real.log x ^ s = Real.log x ^ (s - 1) * Real.log x := by
      conv_rhs => arg 2; rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hlog]
      congr 1
      ring
    change 0 ≤ 1 * Real.log x ^ s - x * (x⁻¹ * s * Real.log x ^ (s - 1))
    rw [one_mul, hcancel, hr, mul_comm s, ← mul_sub]
    exact mul_nonneg (Real.rpow_nonneg hlog.le _) (sub_nonneg.mpr hlogs.le)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro x hx
    exact (hd x hx).choose_spec.1.continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro x hx
    have h := (hd x (interior_subset hx)).choose_spec
    rw [h.1.deriv]
    exact h.2

private theorem anchor_mark_mul_mass_le {H K s mass : ℝ}
    (hH : 1 < H) (hK : 0 < K) (hs : 0 ≤ s) (hm0 : 0 ≤ mass)
    (hm : mass ≤ (5 / 4) * (Real.log H / (K * H))) :
    (4 * H / (Real.log (4 * H)) ^ s) * mass ≤
      (5 / K) * (Real.log H) ^ (1 - s) := by
  have hHp : 0 < H := zero_lt_one.trans hH
  have hlog : 0 < Real.log H := Real.log_pos hH
  have hlog4 : Real.log H ≤ Real.log (4 * H) :=
    Real.log_le_log hHp (by linarith)
  have hp : 0 < (Real.log H) ^ s := Real.rpow_pos_of_pos hlog _
  have hp4 : 0 < (Real.log (4 * H)) ^ s := Real.rpow_pos_of_pos (hlog.trans_le hlog4) _
  have hpow : (Real.log H) ^ s ≤ (Real.log (4 * H)) ^ s :=
    Real.rpow_le_rpow hlog.le hlog4 hs
  have hcap : 4 * H / (Real.log (4 * H)) ^ s ≤ 4 * H / (Real.log H) ^ s :=
    div_le_div_of_nonneg_left (by positivity) hp hpow
  calc
    _ ≤ (4 * H / (Real.log H) ^ s) * mass := mul_le_mul_of_nonneg_right hcap hm0
    _ ≤ (4 * H / (Real.log H) ^ s) *
        ((5 / 4) * (Real.log H / (K * H))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hlog, Real.rpow_one]
      field_simp
/-- A single anchor misses the first readout moment up to a smaller logarithmic term. -/
theorem referenceLaw_tail_anchor_bounds (s : ℝ) (hs : 2 < s)
    (S : Set ℝ) (hS : ∀ᵐ x ∂referenceLaw, x ∈ S) :
    ∀ᶠ H : ℝ in atTop,
      let F := fun x : ℝ => x / Real.log x ^ s
      let W := ∫ x in Ioi H, F x ∂referenceLaw
      let E := (5 / (Real.pi * firstLiMass)) * Real.log H ^ (1 - s)
      (∀ r : ℝ, W - E ≤ ∫ x in Ioi H, |F x - r| ∂referenceLaw) ∧
      ∃ v ∈ S ∩ Ioc H (4 * H),
        (∫ x in Ioi H, |F x - F v| ∂referenceLaw) ≤ W + E := by
  let K := Real.pi * firstLiMass
  have hK : 0 < K := mul_pos Real.pi_pos firstLiMass_pos
  let m := fun H : ℝ => referenceLaw.real (Ioi H)
  have hhalf := strict_mass_four_le_half m K hK referenceLaw_strictMass_twoTerms
  have hcompare := strict_mass_comparable m K hK referenceLaw_strictMass_twoTerms
  obtain ⟨H₀, _, hmoment⟩ := referenceLaw_logMomentTail.2
  filter_upwards [hhalf, hcompare, eventually_ge_atTop H₀,
    eventually_gt_atTop (Real.exp s)] with H hhalf hcompare hH₀ hHexp
  dsimp
  let F := fun x : ℝ => x / Real.log x ^ s
  let ν := referenceLaw.restrict (Ioi H)
  have hs0 : 0 ≤ s := by linarith
  have hH : 1 < H := hcompare.1
  have hHpos : 0 < H := zero_lt_one.trans hH
  have hU : H < 4 * H := by linarith
  have hMonoExp : MonotoneOn F (Ioi (Real.exp s)) := log_readout_monotoneOn hs0
  have hMono : MonotoneOn F (Ioi H) := hMonoExp.mono (Ioi_subset_Ioi hHexp.le)
  have hF : Measurable F := by unfold F; fun_prop
  have hPos (x : ℝ) (hx : x ∈ Ioi H) : 0 ≤ F x := by
    have hx1 : 1 < x := hH.trans hx
    exact div_nonneg (zero_lt_one.trans hx1).le (Real.rpow_nonneg (Real.log_pos hx1).le s)
  have hmomentBound := ((hmoment H hH₀ s hs0).1 hs).2
  have hFin : (∫⁻ x, ENNReal.ofReal (F x) ∂ν) ≠ ⊤ :=
    (lt_of_le_of_lt hmomentBound (by finiteness)).ne
  have hPosAE : ∀ᵐ x ∂ν, 0 ≤ F x :=
    (ae_restrict_mem (μ := referenceLaw) (s := Ioi H) measurableSet_Ioi).mono hPos
  have hFi : Integrable F ν :=
    (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hPosAE).mp hFin
  have hmass : 0 < m H := by
    apply lt_of_lt_of_le _ hcompare.2.1
    have := Real.log_pos hH
    positivity
  have hFH : 0 < F H := div_pos hHpos (Real.rpow_pos_of_pos (Real.log_pos hH) _)
  have constInt : Integrable (fun _ : ℝ => F H) ν := by
    refine hFi.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem (μ := referenceLaw) (s := Ioi H) measurableSet_Ioi]
      with x hx
    rw [Real.norm_of_nonneg hFH.le]
    exact hMonoExp hHexp (hHexp.trans hx) hx.le
  let : IsFiniteMeasure ν := (integrable_const_iff_isFiniteMeasure hFH.ne').mp constInt
  have hRest (T : ℝ) (hHT : H ≤ T) : ν.restrict (Ioi T) = referenceLaw.restrict (Ioi T) := by
    dsimp [ν]
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hHT)]
  have hReal (T : ℝ) (hHT : H ≤ T) : ν.real (Ioi T) = m T := by
    rw [← measureReal_restrict_apply_univ, hRest T hHT, measureReal_restrict_apply_univ]
  have hJ : IntegrableOn F (Ioi H) ν := by
    change Integrable F (ν.restrict (Ioi H))
    rw [hRest H le_rfl]
    exact hFi
  obtain ⟨lower, v, hv, upper⟩ :=
    tail_anchor_bounds ν S (ae_restrict_of_ae hS) F hF hU hJ hMono hPos
      (by simpa only [hReal H le_rfl] using hmass)
      (by simpa only [hReal H le_rfl, hReal (4 * H) hU.le] using hhalf)
  simp only [hRest H le_rfl] at lower
  simp only [hRest H le_rfl, hReal H le_rfl] at upper
  have herror := anchor_mark_mul_mass_le hH hK hs0 ENNReal.toReal_nonneg hcompare.2.2
  have hDiff : (∫ x, F x - F (4 * H) ∂ν) =
      (∫ x, F x ∂ν) - F (4 * H) * m H := by
    rw [integral_sub hFi (integrable_const (F (4 * H))), integral_const, smul_eq_mul,
      measureReal_restrict_apply_univ, mul_comm]
  have hEx : (∫ x, F x - F (4 * H) ∂ν) ≤ ∫ x, max (F x - F (4 * H)) 0 ∂ν :=
    integral_mono (hFi.sub (integrable_const _))
      (Integrable.sup (hFi.sub (integrable_const _)) (integrable_const 0)) (fun _ => le_max_left _ _)
  rw [hDiff] at hEx
  refine ⟨fun r => ?_, v, hv, ?_⟩
  · exact (sub_le_sub_left herror _).trans (hEx.trans (lower r))
  · exact upper.trans (add_le_add_right herror _)

end D5.S3.Weil.ZetaTail.TailAnchorDistortion
