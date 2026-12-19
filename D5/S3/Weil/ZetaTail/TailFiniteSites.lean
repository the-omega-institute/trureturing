/- GID: D5/S3/Weil/ZetaTail/TailFiniteSites
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/TailFiniteSites
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Each finite readout site saves at most one lower-order tail term. -/

import D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace D5.S3.Weil.ZetaTail.TailFiniteSites

open Filter MeasureTheory Set
open scoped BigOperators

open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw referenceLaw_logMomentTail)
open D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass (referenceLaw_strictMass_twoTerms)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)

private theorem gain_threshold {H s R : ℝ} (hH : Real.exp 1 ≤ H) (hs : 1 ≤ s) (hR : 0 < R) :
    let B := max H R
    let T := max H (R * Real.log B ^ s)
    (∀ u > H, R < u / Real.log u ^ s → T < u) ∧
    R * (Real.log T / T) ≤ (1 + s) * Real.log H ^ (1 - s) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  let B := max H R
  let T := max H (R * Real.log B ^ s)
  have hH0 : 0 < H := (Real.exp_pos 1).trans_le hH
  have hHlog : 1 ≤ Real.log H := (Real.le_log_iff_exp_le hH0).mpr hH
  have hHB : H ≤ B := le_max_left _ _
  have hRB : R ≤ B := le_max_right _ _
  have hB0 : 0 < B := hH0.trans_le hHB
  have hBge : Real.log H ≤ Real.log B := Real.log_le_log hH0 hHB
  have hBlog : 0 < Real.log B := zero_lt_one.trans_le (hHlog.trans hBge)
  have hPowB : 0 < Real.log B ^ s := Real.rpow_pos_of_pos hBlog _
  have hHlogPos : 0 < Real.log H := zero_lt_one.trans_le hHlog
  have hPowH : 0 < Real.log H ^ s := Real.rpow_pos_of_pos hHlogPos _
  have hPowCompare : Real.log H ^ s ≤ Real.log B ^ s :=
    Real.rpow_le_rpow hHlogPos.le hBge hs0
  constructor
  · intro u hu hr
    have hu0 := hH0.trans hu
    have hlogHu := Real.log_le_log hH0 hu.le
    have hpowU : 1 ≤ Real.log u ^ s := Real.one_le_rpow (hHlog.trans hlogHu) hs0
    have hR_u : R < u := hr.trans_le ((div_le_self hu0.le) hpowU)
    have hB_u : B ≤ u := max_le hu.le hR_u.le
    have hlogB_u := Real.log_le_log hB0 hB_u
    have hpowBu := Real.rpow_le_rpow hBlog.le hlogB_u hs0
    have hden : 0 < Real.log u ^ s := zero_lt_one.trans_le hpowU
    exact max_lt hu ((mul_le_mul_of_nonneg_left hpowBu hR.le).trans_lt
      ((lt_div_iff₀ hden).mp hr))
  · have identity (x : ℝ) (hx : 0 < x) : x / x ^ s = x ^ (1 - s) := by
      rw [Real.rpow_sub hx, Real.rpow_one]
    by_cases caseLow : R * Real.log B ^ s ≤ H
    · change R * (Real.log (max H (R * Real.log B ^ s)) /
          max H (R * Real.log B ^ s)) ≤ _
      rw [max_eq_left caseLow]
      have hRbound : R * Real.log H ^ s ≤ H :=
        (mul_le_mul_of_nonneg_left hPowCompare hR.le).trans caseLow
      have hRatio : R / H ≤ 1 / Real.log H ^ s := by
        apply (div_le_iff₀ hH0).mpr
        simpa only [mul_comm (1 / Real.log H ^ s) H, mul_one_div] using
          (le_div_iff₀ hPowH).mpr hRbound
      calc
        _ = Real.log H * (R / H) := by ring
        _ ≤ Real.log H * (1 / Real.log H ^ s) :=
          mul_le_mul_of_nonneg_left hRatio hHlogPos.le
        _ = Real.log H ^ (1 - s) := by rw [mul_one_div, identity _ hHlogPos]
        _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hHlogPos.le _) (by linarith)
    · change R * (Real.log (max H (R * Real.log B ^ s)) /
          max H (R * Real.log B ^ s)) ≤ _
      rw [max_eq_right (le_of_not_ge caseLow)]
      have hLogBound : Real.log (R * Real.log B ^ s) ≤ (1 + s) * Real.log B := by
        rw [Real.log_mul hR.ne' hPowB.ne', Real.log_rpow hBlog]
        have hRlog := Real.log_le_log hR hRB
        have hLogLog := mul_le_mul_of_nonneg_left (Real.log_le_self hBlog.le) hs0
        linarith
      have hPower :
          Real.log B ^ (1 - s) ≤ Real.log H ^ (1 - s) := by
        exact Real.rpow_le_rpow_of_nonpos hHlogPos hBge (sub_nonpos.mpr hs)
      calc
        _ = Real.log (R * Real.log B ^ s) / Real.log B ^ s := by
          field_simp
        _ ≤ ((1 + s) * Real.log B) / Real.log B ^ s :=
          div_le_div_of_nonneg_right hLogBound hPowB.le
        _ = (1 + s) * Real.log B ^ (1 - s) := by
          rw [mul_div_assoc, identity _ hBlog]
        _ ≤ _ := mul_le_mul_of_nonneg_left hPower (by linarith)

private theorem grid_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : α → ℝ} (hFi : Integrable F μ)
    (Γ : Finset ℝ) (hne : Γ.Nonempty) :
    Integrable (fun x => Γ.inf' hne fun r => |F x - r|) μ := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton r =>
    have hi : Integrable (fun x => |F x - r|) μ := (hFi.sub (integrable_const r)).abs
    convert hi using 1
    ext x
    exact Finset.inf'_singleton _
  | cons r Γ hr hne ih =>
    have ha : Integrable (fun x => |F x - r|) μ := (hFi.sub (integrable_const r)).abs
    convert ha.inf ih using 1
    ext x
    exact Finset.inf'_cons hne _

private theorem integral_grid_lower {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : α → ℝ} (hFi : Integrable F μ) (Γ : Finset ℝ) (hne : Γ.Nonempty) (E : ℝ)
    (hE : ∀ r ∈ Γ, (∫ x, max (F x - |F x - r|) 0 ∂μ) ≤ E) :
    (∫ x, F x ∂μ) - (Γ.card : ℝ) * E ≤
      ∫ x, Γ.inf' hne (fun r => |F x - r|) ∂μ := by
  classical
  let gain (r : ℝ) (x : α) := max (F x - |F x - r|) 0
  have hg (r : ℝ) : Integrable (gain r) μ :=
    Integrable.sup (hFi.sub (hFi.sub (integrable_const r)).abs) (integrable_const 0)
  have hsum : Integrable (fun x => ∑ r ∈ Γ, gain r x) μ :=
    integrable_finsetSum Γ fun i _ => hg i
  have hPoint (x : α) :
      F x - (∑ r ∈ Γ, gain r x) ≤ Γ.inf' hne (fun r => |F x - r|) := by
    apply Finset.le_inf'
    intro r hr
    have h := Finset.single_le_sum (f := fun a => gain a x) (fun a _ => le_max_right _ _) hr
    linarith [le_max_left (F x - |F x - r|) 0]
  have h := integral_mono (hFi.sub hsum) (grid_integrable hFi Γ hne) hPoint
  change (∫ x, F x - (∑ r ∈ Γ, gain r x) ∂μ) ≤ _ at h
  rw [integral_sub hFi hsum, integral_finsetSum Γ (fun r _ => hg r)] at h
  apply le_trans _ h
  apply sub_le_sub_left
  calc
    _ ≤ ∑ r ∈ Γ, E := Finset.sum_le_sum fun r hr => hE r hr
    _ = _ := by simp

private theorem strict_mass_uniform_upper :
    ∃ H₀ B : ℝ, Real.exp 1 ≤ H₀ ∧ 0 < B ∧ ∀ H ≥ H₀,
      referenceLaw.real (Ioi H) ≤ B * (Real.log H / H) := by
  obtain ⟨G, C, _, hC, hmass⟩ := referenceLaw_strictMass_twoTerms
  let K := Real.pi * firstLiMass
  have hK : 0 < K := mul_pos Real.pi_pos firstLiMass_pos
  let B := (2 + |Real.log (2 * Real.pi)|) / K + C
  refine ⟨max (Real.exp 1) G, B, le_max_left _ _, ?_, ?_⟩
  · dsimp [B]
    positivity
  · intro H hH
    have hHexp := (le_max_left (Real.exp 1) G).trans hH
    have hH0 : 0 < H := (Real.exp_pos 1).trans_le hHexp
    have hlog : 1 ≤ Real.log H := (Real.le_log_iff_exp_le hH0).mpr hHexp
    have hl0 : 0 ≤ Real.log H := zero_le_one.trans hlog
    have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    have hraw := (abs_le.mp (hmass H ((le_max_right _ _).trans hH))).2
    rw [Real.log_div hH0.ne' hpi.ne'] at hraw
    change referenceLaw.real (Ioi H) - (Real.log H - Real.log (2 * Real.pi) + 1) /
      (K * H) ≤ _ at hraw
    have hnum : Real.log H - Real.log (2 * Real.pi) + 1 ≤
        (2 + |Real.log (2 * Real.pi)|) * Real.log H := by
      nlinarith only [hlog, neg_le_abs (Real.log (2 * Real.pi)),
        mul_le_mul_of_nonneg_left hlog (abs_nonneg (Real.log (2 * Real.pi)))]
    have hmain := div_le_div_of_nonneg_right hnum (mul_nonneg hK.le hH0.le)
    have hn : Real.log H / H ≤ 1 := (div_le_one hH0).mpr (Real.log_le_self hH0.le)
    have hratio : 0 ≤ Real.log H / H := div_nonneg hl0 hH0.le
    have he : Real.log H ^ 2 / H ^ 2 ≤ Real.log H / H := by
      rw [← div_pow, pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hn hratio
    calc
      _ ≤ (Real.log H - Real.log (2 * Real.pi) + 1) / (K * H) +
          C * (Real.log H ^ 2 / H ^ 2) := sub_le_iff_le_add.mp hraw |>.trans_eq (add_comm _ _)
      _ ≤ (2 + |Real.log (2 * Real.pi)|) * Real.log H / (K * H) +
          C * (Real.log H / H) := add_le_add hmain (mul_le_mul_of_nonneg_left he hC)
      _ = B * (Real.log H / H) := by dsimp [B]; ring

private theorem tail_integrable_and_finite (s : ℝ) (hs : 2 < s) :
    ∀ᶠ H : ℝ in atTop,
      IntegrableOn (fun x : ℝ => x / Real.log x ^ s) (Ioi H) referenceLaw ∧
      IsFiniteMeasure (referenceLaw.restrict (Ioi H)) := by
  obtain ⟨G, hG, htail⟩ := referenceLaw_logMomentTail.2
  have hs0 : 0 ≤ s := by linarith
  have hsmall := (isLittleO_log_rpow_rpow_atTop s (show 0 < (1 : ℝ) by norm_num)).bound
    (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hsmall
  filter_upwards [eventually_ge_atTop G, eventually_ge_atTop J] with H hHG hHJ
  let F := fun x : ℝ => x / Real.log x ^ s
  let ν := referenceLaw.restrict (Ioi H)
  have hF : Measurable F := by unfold F; fun_prop
  have hOne : ∀ᵐ x ∂ν, 1 ≤ F x := by
    filter_upwards [ae_restrict_mem (μ := referenceLaw) (s := Ioi H) measurableSet_Ioi]
      with x hx
    have hx1 : 1 < x := by linarith [show H < x from hx]
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hp : 0 < Real.log x ^ s := Real.rpow_pos_of_pos (Real.log_pos hx1) _
    have ht := hJ x (hHJ.trans hx.le)
    change ‖Real.log x ^ s‖ ≤ 1 * ‖x ^ (1 : ℝ)‖ at ht
    rw [Real.rpow_one, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hx0.le, one_mul] at ht
    exact (one_le_div hp).mpr ht
  have hFin : (∫⁻ x, ENNReal.ofReal (F x) ∂ν) ≠ ⊤ :=
    (lt_of_le_of_lt (((htail H hHG s hs0).1 hs).2) (by finiteness)).ne
  have hFi : Integrable F ν :=
    (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable
      (hOne.mono fun _ hx => zero_le_one.trans hx)).mp hFin
  have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) ν := by
    refine hFi.mono' aestronglyMeasurable_const ?_
    simpa using hOne
  exact ⟨hFi, (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp hconst⟩

/-- The best pointwise fit to any finite grid saves at most its cardinality
times a lower-order term of the strict readout moment. -/
theorem referenceLaw_tail_finite_sites_lower (s : ℝ) (hs : 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ (Γ : Finset ℝ) (hne : Γ.Nonempty),
      let F := fun x : ℝ => x / Real.log x ^ s
      (∫ x in Ioi H, F x ∂referenceLaw) - C * Γ.card * Real.log H ^ (1 - s) ≤
        ∫ x in Ioi H, Γ.inf' hne (fun r => |F x - r|) ∂referenceLaw := by
  obtain ⟨H₀, B, hH₀, hB, hmass⟩ := strict_mass_uniform_upper
  have hs1 : 1 ≤ s := by linarith
  let C := 2 * B * (1 + s)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop H₀, tail_integrable_and_finite s hs] with H hH htail
  let F := fun x : ℝ => x / Real.log x ^ s
  let ν := referenceLaw.restrict (Ioi H)
  let : IsFiniteMeasure ν := htail.2
  have hFi : Integrable F ν := htail.1
  have hHexp : Real.exp 1 ≤ H := hH₀.trans hH
  have hH0 : 0 < H := (Real.exp_pos 1).trans_le hHexp
  have hlog : 0 < Real.log H :=
    zero_lt_one.trans_le ((Real.le_log_iff_exp_le hH0).mpr hHexp)
  have hE0 : 0 ≤ C * Real.log H ^ (1 - s) :=
    mul_nonneg hC.le (Real.rpow_nonneg hlog.le _)
  have hgain (r : ℝ) :
      (∫ x, max (F x - |F x - r|) 0 ∂ν) ≤ C * Real.log H ^ (1 - s) := by
    let gain := fun x => max (F x - |F x - r|) 0
    have hgainInt : Integrable gain ν :=
      Integrable.sup (hFi.sub (hFi.sub (integrable_const r)).abs) (integrable_const 0)
    by_cases hr : 0 < r
    · let R := r / 2
      let T := max H (R * Real.log (max H R) ^ s)
      have hR : 0 < R := by dsimp [R]; positivity
      obtain ⟨hG, hScale⟩ := gain_threshold hHexp hs1 hR
      have hHT : H ≤ T := le_max_left _ _
      have hPoint : ∀ᵐ x ∂ν, gain x ≤ (Ioi T).indicator (fun _ => r) x := by
        filter_upwards [ae_restrict_mem (μ := referenceLaw) (s := Ioi H) measurableSet_Ioi]
          with x hx
        by_cases hmark : R < F x
        · have hxT : x ∈ Ioi T := hG x hx hmark
          rw [indicator_of_mem hxT]
          exact max_le (by linarith [le_abs_self (F x - r)]) hr.le
        · have hn : F x ≤ R := le_of_not_gt hmark
          have hFr : F x ≤ r := by dsimp [R] at hn; linarith
          dsimp [gain]
          rw [abs_of_nonpos (sub_nonpos.mpr hFr), max_eq_right (by dsimp [R] at hn; linarith)]
          exact indicator_nonneg (fun _ _ => hr.le) _
      have hI := integral_mono_ae hgainInt ((integrable_const r).indicator measurableSet_Ioi) hPoint
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, measureReal_restrict_apply
        measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hHT), smul_eq_mul, mul_comm] at hI
      refine hI.trans ?_
      calc
        r * referenceLaw.real (Ioi T) ≤ r * (B * (Real.log T / T)) :=
          mul_le_mul_of_nonneg_left (hmass T (hH.trans hHT)) hr.le
        _ = 2 * B * (R * (Real.log T / T)) := by dsimp [R]; ring
        _ ≤ 2 * B * ((1 + s) * Real.log H ^ (1 - s)) :=
          mul_le_mul_of_nonneg_left hScale (by positivity)
        _ = _ := by dsimp [C]; ring
    · have hr0 := le_of_not_gt hr
      have hzero : gain = 0 := by
        funext x
        exact max_eq_right (by linarith [le_abs_self (F x - r)])
      change (∫ x, gain x ∂ν) ≤ _
      rw [hzero]
      simpa only [Pi.zero_apply, integral_zero] using hE0
  intro Γ hne
  change (∫ x, F x ∂ν) - C * ↑Γ.card * Real.log H ^ (1 - s) ≤
    ∫ x, Γ.inf' hne (fun r => |F x - r|) ∂ν
  rw [mul_comm C, mul_assoc]
  exact integral_grid_lower hFi Γ hne _ fun r _ => hgain r

end D5.S3.Weil.ZetaTail.TailFiniteSites
