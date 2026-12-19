/- GID: D5/S3/Weil/ZetaTail/TailCriticalJointSites
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/TailCriticalJointSites
   mirror-E: none(waiver:noncomputational-measure-estimate)
   anchors: []
   utility: none
   digest: A fine initial window and the far-tail grid jointly control two readouts at the critical cutoff. -/

import D5.S3.Weil.ZetaTail.TailCriticalSites
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.Floor
import D5.S3.Weil.ZetaTail.TailFiniteSites
import Batteries.Tactic.OpenPrivate

namespace D5.S3.Weil.ZetaTail.TailCriticalJointSites

/-! A fine grid on the first tail window controls the sector-time error.
The critical readout grid on the remaining tail uses the same measurable assignment. -/

private theorem sqrt_ratio_bound {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) :
    |a * Real.sqrt (1 + x) - a * Real.sqrt (1 + y)| /
      max (a * Real.sqrt (1 + x)) (a * Real.sqrt (1 + y)) ≤ |x - y| / 2 := by
  wlog hxy : y ≤ x generalizing x y
  · simpa only [abs_sub_comm, max_comm] using this hy hx (le_of_not_ge hxy)
  let X := Real.sqrt (1 + x)
  let Y := Real.sqrt (1 + y)
  have hX : 1 ≤ X := by
    dsimp [X]
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x by linarith)
  have hY : 1 ≤ Y := by
    dsimp [Y]
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + y by linarith)
  have hYX : Y ≤ X := Real.sqrt_le_sqrt (by linarith)
  have hXY : a * Y ≤ a * X := mul_le_mul_of_nonneg_left hYX ha.le
  have hXs : X ^ 2 = 1 + x := Real.sq_sqrt (by positivity)
  have hYs : Y ^ 2 = 1 + y := Real.sq_sqrt (by positivity)
  change |a * X - a * Y| / max (a * X) (a * Y) ≤ |x-y| / 2
  rw [max_eq_left hXY, abs_of_nonneg (sub_nonneg.mpr hXY), abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hXp : 0 < X := by linarith
  calc
    (a * X - a * Y) / (a * X) = (X - Y) / X := by field_simp
    _ ≤ X - Y := by
      apply (div_le_iff₀ hXp).mpr
      simpa using mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hYX)
    _ ≤ (x-y)/2 := by
      have hprod := mul_le_mul_of_nonneg_left (show 2 ≤ X + Y by linarith)
        (sub_nonneg.mpr hYX)
      nlinarith only [hprod, hXs, hYs]

private theorem inv_sq_log_window {H u v d : ℝ} (hH : 0 < H)
    (hHu : H ≤ u) (hHv : H ≤ v) (hgap : |Real.log u - Real.log v| ≤ d) :
    |u⁻¹ ^ 2 - v⁻¹ ^ 2| ≤ 2 * d / H^2 := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm] at hgap ⊢
    exact this hHv hHu hgap (le_of_not_ge huv)
  have hu := hH.trans_le hHu
  have hv := hH.trans_le hHv
  have hlog := Real.log_le_log hu huv
  rw [abs_of_nonpos (sub_nonpos.mpr hlog)] at hgap
  have hδ : 0 ≤ d := by linarith
  have hinv := inv_anti₀ hu huv
  have hnonneg : 0 ≤ u⁻¹ ^ 2 - v⁻¹ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hinv 2)
  rw [abs_of_nonneg hnonneg]
  have hr : Real.exp (2 * (Real.log u - Real.log v)) = u^2 / v^2 := by
    rw [show 2 * (Real.log u - Real.log v) =
      (Real.log u - Real.log v) + (Real.log u - Real.log v) by ring,
      Real.exp_add, ← Real.log_div hu.ne' hv.ne', Real.exp_log (div_pos hu hv)]
    ring
  have hR : 1 - u^2 / v^2 ≤ 2 * d := by
    have hE := Real.add_one_le_exp (2 * (Real.log u - Real.log v))
    rw [hr] at hE
    linarith
  have hden : H^2 ≤ u^2 := pow_le_pow_left₀ hH.le hHu 2
  calc
    u⁻¹ ^ 2 - v⁻¹ ^ 2 = (1 - u^2 / v^2) / u^2 := by
      field_simp
    _ ≤ (2*d) / u^2 := div_le_div_of_nonneg_right hR (by positivity)
    _ ≤ 2*d / H^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden


open MeasureTheory Set

private theorem logarithmic_mesh (S : Set ℝ) {anchor H R d : ℝ}
    (hanchor : anchor ∈ S) (hH : 0 < H) (hd : 0 < d) :
    ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
      (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S) ∧
      sites.card ≤ ⌈(Real.log R - Real.log H) / d⌉₊ + 2 ∧
      ∀ x ∈ S ∩ Ioc H R, Q x ∈ Ioc H R ∧ |Real.log x - Real.log (Q x)| ≤ d := by
  classical
  let position (x : ℝ) := (Real.log x - Real.log H) / d
  let rawLabel (x : ℝ) := ⌈position x⌉₊
  let count := rawLabel R
  let label (x : ℝ) := min count (rawLabel x)
  let represented (k : ℕ) := ∃ x ∈ S ∩ Ioc H R, label x = k
  let representative (k : ℕ) :=
    if hk : represented k then Classical.choose hk else anchor
  let Q := representative ∘ label
  let sites := (Finset.range (count + 1)).image representative
  have hrepresentative (k : ℕ) (hk : represented k) :
      representative k ∈ S ∩ Ioc H R ∧ label (representative k) = k := by
    simpa only [representative, dite_eq_left hk] using Classical.choose_spec hk
  have hPos : Measurable position :=
    (measurable_id.log.sub_const (Real.log H)).div_const d
  have hRaw : Measurable rawLabel := hPos.nat_ceil
  have hLabel : Measurable label :=
    (measurable_of_countable (min count)).comp hRaw
  have hQ : Measurable Q := (measurable_of_countable representative).comp hLabel
  have hCount : sites.card ≤ count + 2 := by
    exact Finset.card_image_le.trans (by simp)
  refine ⟨Q, sites, hQ, ?_, ?_, hCount, ?_⟩
  · intro x
    have hx : label x < count + 1 := Nat.lt_succ_of_le (min_le_left _ _)
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hx)
  · intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hk : represented k
    · exact (hrepresentative k hk).1.1
    · simpa [representative, hk] using hanchor
  · intro x hx
    obtain ⟨hy, hyLabel⟩ := hrepresentative (label x) ⟨x, hx, rfl⟩
    refine ⟨hy.2, ?_⟩
    have hraw (y : ℝ) (hy : y ∈ Ioc H R) : label y = rawLabel y := by
      apply min_eq_right
      apply Nat.ceil_mono
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (Real.log_le_log (hH.trans hy.1) hy.2) _) hd.le
    have hsame : rawLabel (Q x) = rawLabel x := by
      change rawLabel (representative (label x)) = rawLabel x
      rw [← hraw _ hx.2, ← hraw _ hy.2]
      exact hyLabel
    have hposition (y : ℝ) (hy : y ∈ Ioc H R) : 0 ≤ position y :=
      div_nonneg (sub_nonneg.mpr (Real.log_le_log hH hy.1.le)) hd.le
    have hxLe : position x ≤ rawLabel x := Nat.le_ceil _
    have hxLt : (rawLabel x : ℝ) < position x + 1 := Nat.ceil_lt_add_one (hposition x hx.2)
    have hyLe : position (Q x) ≤ rawLabel (Q x) := Nat.le_ceil _
    have hyLt : (rawLabel (Q x) : ℝ) < position (Q x) + 1 :=
      Nat.ceil_lt_add_one (hposition _ hy.2)
    rw [hsame] at hyLe hyLt
    have hUpper : position x - position (Q x) ≤ 1 := by linarith
    have hLower : position (Q x) - position x ≤ 1 := by linarith
    have hconvert (v w : ℝ) :
        position v - position w = (Real.log v - Real.log w) / d := by
      dsimp [position]
      ring
    rw [hconvert] at hUpper hLower
    have hUpper' := (div_le_iff₀ hd).mp hUpper
    have hLower' := (div_le_iff₀ hd).mp hLower
    exact abs_le.mpr ⟨by linarith, by linarith⟩


noncomputable def sectorTime (a B u : ℝ) : ℝ :=
  a * Real.sqrt (1 + B^2 * u⁻¹ ^ 2)

noncomputable def sectorCost (a B u v : ℝ) : ℝ :=
  |sectorTime a B u - sectorTime a B v| / max (sectorTime a B u) (sectorTime a B v)

theorem sectorCost_le_inv_sq_diff {a B u v : ℝ} (ha : 0 < a) :
    sectorCost a B u v ≤ B^2 * |u⁻¹ ^ 2 - v⁻¹ ^ 2| / 2 := by
  unfold sectorCost sectorTime
  refine (sqrt_ratio_bound (by positivity) (by positivity) ha).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg B)]

private theorem sectorCost_log_window {a B H u v d : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hHu : H ≤ u) (hHv : H ≤ v) (hgap : |Real.log u - Real.log v| ≤ d) :
    sectorCost a B u v ≤ B^2 * d / H^2 := by
  calc
    sectorCost a B u v ≤ B^2 * |u⁻¹ ^ 2 - v⁻¹ ^ 2| / 2 :=
      sectorCost_le_inv_sq_diff ha
    _ ≤ B^2 * (2 * d / H^2) / 2 := by
      gcongr
      exact inv_sq_log_window hH hHu hHv hgap
    _ = B^2 * d / H^2 := by ring

private theorem sectorCost_tail {a B H u v : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hHu : H ≤ u) (hHv : H ≤ v) :
    sectorCost a B u v ≤ B^2 / (2 * H^2) := by
  have hHinv (x : ℝ) (hx : H ≤ x) : x⁻¹ ^ 2 ≤ H⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (hH.le.trans hx)) (inv_anti₀ hH hx) 2
  have hnonneg (x : ℝ) : 0 ≤ x⁻¹ ^ 2 := sq_nonneg _
  have hAbs : |u⁻¹ ^ 2 - v⁻¹ ^ 2| ≤ H⁻¹ ^ 2 :=
    abs_le.mpr ⟨by linarith [hHinv v hHv, hnonneg u], by linarith [hHinv u hHu, hnonneg v]⟩
  calc
    sectorCost a B u v ≤ B^2 * |u⁻¹ ^ 2 - v⁻¹ ^ 2| / 2 :=
      sectorCost_le_inv_sq_diff ha
    _ ≤ B^2 * H⁻¹ ^ 2 / 2 := by gcongr
    _ = B^2 / (2 * H^2) := by field_simp


open private log_readout_increment readout_exp_log from D5.S3.Weil.ZetaTail.TailOrdinateBandGrid
open D5.S3.Weil.ZetaTail.TailOrdinateBandGrid (readout_relative_cell)

open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
open D5.S3.Weil.ZetaTail.TailAdaptiveSites (reference_moment_upper)
open D5.S3.Weil.ZetaTail.TailCriticalSites (referenceLaw_tail_critical_sites_upper)
open Filter

private theorem piecewise_costs {a B H R d : ℝ} (ha : 0 < a)
    (hH : Real.exp 3 ≤ H) (hHR : H ≤ R) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (S : Set ℝ) (hS : ∀ᵐ x ∂referenceLaw, x ∈ S)
    (Q : ℝ → ℝ) (sites : Finset ℝ) (hQ : Measurable Q) (hsite : ∀ x, Q x ∈ sites)
    (hnear : ∀ x ∈ S ∩ Ioc H R, Q x ∈ Ioc H R ∧ |Real.log x - Real.log (Q x)| ≤ d)
    (hfar : ∀ x ∈ Ioi R, Q x ∈ Ioi R)
    (hFi : IntegrableOn (fun u => u / Real.log u ^ (3 : ℝ)) (Ioi H) referenceLaw) :
    let F := fun u => u / Real.log u ^ (3 : ℝ)
    (∫ u in Ioi H, |F u - F (Q u)| ∂referenceLaw) ≤
      2 * d * (∫ u in Ioi H, F u ∂referenceLaw) +
        (∫ u in Ioi R, |F u - F (Q u)| ∂referenceLaw) ∧
    (∫ u in Ioi H, sectorCost a B u (Q u) ∂referenceLaw) ≤
      B^2 * d / H^2 * referenceLaw.real (Ioi H) +
        B^2 / (2 * R^2) * referenceLaw.real (Ioi R) := by
  dsimp only
  let F := fun u : ℝ => u / Real.log u ^ (3 : ℝ)
  let D := fun u : ℝ => |F u - F (Q u)|
  let C := fun u : ℝ => sectorCost a B u (Q u)
  let μ := referenceLaw
  have hH0 := (Real.exp_pos 3).trans_le hH
  have hR0 := hH0.trans_le hHR
  have hlogH : 3 ≤ Real.log H := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hH
  have hlog (u : ℝ) (hu : H ≤ u) : 3 ≤ Real.log u :=
    hlogH.trans (Real.log_le_log hH0 hu)
  have hsub : Ioc H R ⊆ Ioi H := fun _ h => h.1
  have hsub' : Ioi R ⊆ Ioi H := Ioi_subset_Ioi hHR
  have hF : Measurable F := by unfold F; fun_prop
  have hH1 : 1 < H := (Real.log_pos_iff hH0.le).mp (by linarith)
  have hFH : 0 < F H := div_pos hH0 (Real.rpow_pos_of_pos (Real.log_pos hH1) _)
  have hConst : IntegrableOn (fun _ : ℝ => F H) (Ioi H) μ := by
    apply hFi.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := μ) (s := Ioi H) measurableSet_Ioi] with x hx
    have hx1 := hH1.trans hx
    have hinc := log_readout_increment (by norm_num : (0 : ℝ) < 3) hlogH
      (Real.log_le_log hH0 hx.le)
    rw [Real.norm_of_nonneg hFH.le]
    change H / Real.log H ^ (3 : ℝ) ≤ x / Real.log x ^ (3 : ℝ)
    rw [readout_exp_log hH1, readout_exp_log hx1]
    exact Real.exp_le_exp.mpr (sub_nonneg.mp hinc.1)
  let : IsFiniteMeasure (μ.restrict (Ioi H)) :=
    (integrable_const_iff_isFiniteMeasure hFH.ne').mp hConst
  let : IsFiniteMeasure (μ.restrict (Ioc H R)) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hsub le_rfl)
  let : IsFiniteMeasure (μ.restrict (Ioi R)) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hsub' le_rfl)
  have hfinite : μ (Ioi H) ≠ ⊤ := by
    simpa [Measure.restrict_apply_univ] using (measure_ne_top (μ.restrict (Ioi H)) Set.univ)
  have hFQ : IntegrableOn (F ∘ Q) (Ioi H) μ := by
    apply Integrable.of_bound (hF.comp hQ).aestronglyMeasurable (∑ v ∈ sites, |F v|)
    exact ae_of_all _ fun x => by
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact Finset.single_le_sum (fun z _ => abs_nonneg (F z)) (hsite x)
  have hD : IntegrableOn D (Ioi H) μ := (hFi.sub hFQ).abs
  have hFnonneg : ∀ u ∈ Ioi H, 0 ≤ F u := by
    intro u hu
    have hu' : H ≤ u := hu.le
    exact div_nonneg (hH0.trans_le hu').le (Real.rpow_nonneg (by linarith [hlog u hu']) _)
  have hnearD : ∀ᵐ x ∂μ.restrict (Ioc H R), D x ≤ (2*d) * F x := by
    filter_upwards [ae_restrict_of_ae hS, ae_restrict_mem (μ := μ) (s := Ioc H R) measurableSet_Ioc]
      with x hx hxR
    obtain ⟨hq, hspan⟩ := hnear x ⟨hx, hxR⟩
    have hxH : H ≤ x := hxR.1.le
    have hqH : H ≤ Q x := hq.1.le
    exact readout_relative_cell (by norm_num) (hlog x hxH) (hlog _ hqH)
      (hH0.trans_le hxH) (hH0.trans_le hqH) hd₁ hspan
  have hDN := setIntegral_mono_ae_restrict (hD.mono_set hsub)
    ((hFi.mono_set hsub).const_mul (2*d)) hnearD
  rw [integral_const_mul] at hDN
  have hFN := setIntegral_mono_set hFi
    (ae_restrict_of_forall_mem measurableSet_Ioi hFnonneg) (ae_of_all _ hsub)
  have hTm : Measurable (sectorTime a B) := by unfold sectorTime; fun_prop
  have hCmeas : Measurable C := by
    unfold C sectorCost
    exact ((hTm.sub (hTm.comp hQ)).abs).div (hTm.max (hTm.comp hQ))
  have hCnonneg (u : ℝ) : 0 ≤ C u := by
    have hT (v : ℝ) : 0 < sectorTime a B v := by
      unfold sectorTime
      exact mul_pos ha (Real.sqrt_pos.mpr (by positivity))
    exact div_nonneg (abs_nonneg _) ((hT u).trans_le (le_max_left _ _)).le
  have hC : IntegrableOn C (Ioi H) μ := by
    apply Integrable.of_bound hCmeas.aestronglyMeasurable (B^2 * d / H^2 + B^2 / (2 * R^2))
    filter_upwards [ae_restrict_of_ae hS, ae_restrict_mem (μ := μ) (s := Ioi H) measurableSet_Ioi]
      with x hx hxH
    rw [Real.norm_of_nonneg (hCnonneg x)]
    by_cases hxR : x ≤ R
    · obtain ⟨hq, hgap⟩ := hnear x ⟨hx, hxH, hxR⟩
      exact (sectorCost_log_window ha hH0 hxH.le hq.1.le hgap).trans
        (le_add_of_nonneg_right (by positivity))
    · have h : x ∈ Ioi R := lt_of_not_ge hxR
      exact (sectorCost_tail ha hR0 h.le (hfar x h).le).trans
        (le_add_of_nonneg_left (by positivity))
  have hCN : (∫ u in Ioc H R, C u ∂μ) ≤ B^2*d/H^2 * μ.real (Ioc H R) := by
    have hh : ∀ᵐ x ∂μ.restrict (Ioc H R), C x ≤ B^2*d/H^2 := by
      filter_upwards [ae_restrict_of_ae hS, ae_restrict_mem (μ := μ) (s := Ioc H R) measurableSet_Ioc]
        with x hx hxR
      obtain ⟨hq, hgap⟩ := hnear x ⟨hx, hxR⟩
      exact sectorCost_log_window ha hH0 hxR.1.le hq.1.le hgap
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using
      setIntegral_mono_ae_restrict (hC.mono_set hsub)
        (integrable_const (B^2*d/H^2)) hh
  have hCF : (∫ u in Ioi R, C u ∂μ) ≤ B^2/(2*R^2) * μ.real (Ioi R) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using
      setIntegral_mono_on (hC.mono_set hsub') (integrable_const (B^2/(2*R^2)))
        measurableSet_Ioi (fun x hx => sectorCost_tail ha hR0 hx.le (hfar x hx).le)
  have hParts : Ioc H R ∪ Ioi R = Ioi H := Ioc_union_Ioi_eq_Ioi hHR
  have hDS := setIntegral_union (Ioc_disjoint_Ioi_same (a := H) (b := R)) measurableSet_Ioi
    (hD.mono_set hsub) (hD.mono_set hsub')
  have hCS := setIntegral_union (Ioc_disjoint_Ioi_same (a := H) (b := R)) measurableSet_Ioi
    (hC.mono_set hsub) (hC.mono_set hsub')
  rw [hParts] at hDS hCS
  change (∫ u in Ioi H, D u ∂μ) ≤ _ ∧ (∫ u in Ioi H, C u ∂μ) ≤ _
  rw [hDS, hCS]
  exact ⟨add_le_add_left (hDN.trans (mul_le_mul_of_nonneg_left hFN (by positivity))) _,
    add_le_add (hCN.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfinite) (by positivity))) hCF⟩


private theorem joint_sites :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : Set ℝ), (∀ᵐ x ∂referenceLaw, x ∈ S) →
      ∀ᶠ H : ℝ in atTop, ∀ (R Y d a B : ℝ),
        H ≤ R → Real.log R ≤ Y → 0 < d → d ≤ 1 → 0 < a →
        let F := fun u => u / Real.log u ^ (3 : ℝ)
        let J := ⌈Real.log (Y / Real.log R) / Real.log 2⌉₊
        ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
          (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
          (sites.card : ℝ) ≤ K*Y*((J : ℝ) + 1)^2 +
            (⌈(Real.log R - Real.log H) / d⌉₊ : ℝ) + 3 ∧
          (∫ u in Ioi H, |F u - F (Q u)| ∂referenceLaw) ≤ K*(d / Real.log H + 1/Y) ∧
          (∫ u in Ioi H, sectorCost a B u (Q u) ∂referenceLaw) ≤
            B^2*d/H^2 * referenceLaw.real (Ioi H) +
              B^2/(2*R^2) * referenceLaw.real (Ioi R) := by
  obtain ⟨C, hC, hupper⟩ := referenceLaw_tail_critical_sites_upper
  obtain ⟨A, T, hA, _, hMoment⟩ := reference_moment_upper (s := 3) (by norm_num)
  let K := max C (2*A)
  have hK : 0 < K := hC.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro S hS
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hupper S hS)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop U,
    eventually_ge_atTop (Real.exp 3)] with H hTH hUH hExp
  intro R Y d a B hHR hY hd hd₁ ha
  dsimp only
  let F := fun u : ℝ => u / Real.log u ^ (3 : ℝ)
  let J := ⌈Real.log (Y / Real.log R) / Real.log 2⌉₊
  let n := ⌈(Real.log R - Real.log H) / d⌉₊
  obtain ⟨far, sf, hfar, hfarMem, hfarAllowed, hfarCount, hfarCost⟩ :=
    hU R (hUH.trans hHR) Y hY
  have haF := hfarAllowed (far 0) (hfarMem 0)
  have haS : far 0 ∈ S ∩ Ioi H := ⟨haF.1, hHR.trans_lt haF.2⟩
  have hH0 := (Real.exp_pos 3).trans_le hExp
  have hlogH : 3 ≤ Real.log H := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hExp
  have hY0 : 0 < Y := (by norm_num : (0:ℝ) < 3).trans_le
    (hlogH.trans ((Real.log_le_log hH0 hHR).trans hY))
  obtain ⟨near, sn, hnear, hnearMem, hnearAllowed, hnearCount, hclose⟩ :=
    logarithmic_mesh (S ∩ Ioi H) haS hH0 hd
  classical
  let Q := (Ioc H R).piecewise near far
  let sites := sn ∪ sf
  have hQ : Measurable Q := hnear.piecewise measurableSet_Ioc hfar
  have hQfar : ∀ x ∈ Ioi R, Q x = far x := by
    intro x hx
    exact Set.piecewise_eq_of_notMem _ _ _ (fun h => hx.not_ge h.2)
  have hsites : ∀ x, Q x ∈ sites := by
    intro x
    by_cases hx : x ∈ Ioc H R
    · rw [show Q x = near x from Set.piecewise_eq_of_mem _ _ _ hx]
      exact Finset.mem_union_left _ (hnearMem x)
    · rw [show Q x = far x from Set.piecewise_eq_of_notMem _ _ _ hx]
      exact Finset.mem_union_right _ (hfarMem x)
  refine ⟨Q, sites, hQ, hsites, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hn | hf
    · exact hnearAllowed x hn
    · have hl := hfarAllowed x hf
      exact ⟨hl.1, hHR.trans_lt hl.2⟩
  · have hunion : (sites.card : ℝ) ≤ (sn.card : ℝ) + (sf.card : ℝ) := by
      exact_mod_cast Finset.card_union_le sn sf
    have hn' : (sn.card : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hnearCount
    have hK' : C*Y*((J : ℝ)+1)^2 ≤ K*Y*((J : ℝ)+1)^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY0.le) (sq_nonneg _)
    change (sites.card : ℝ) ≤ K*Y*((J : ℝ)+1)^2 + (n : ℝ) + 3
    linarith only [hunion, hn', hfarCount, hK']
  all_goals
    have hnearQ : ∀ x ∈ S ∩ Ioc H R, Q x ∈ Ioc H R ∧
        |Real.log x - Real.log (Q x)| ≤ d := by
      intro x hx
      rw [show Q x = near x from Set.piecewise_eq_of_mem _ _ _ hx.2]
      exact hclose x ⟨⟨hx.1, hx.2.1⟩, hx.2⟩
    have hfarQ : ∀ x ∈ Ioi R, Q x ∈ Ioi R := by
      intro x hx
      rw [hQfar x hx]
      exact (hfarAllowed _ (hfarMem x)).2
    obtain ⟨hFi, hMom⟩ := hMoment H hTH
    have hcost := piecewise_costs (a := a) (B := B) ha hExp hHR hd.le hd₁ S hS Q sites hQ
      hsites hnearQ hfarQ hFi
  · have hFar : (∫ u in Ioi R, |F u - F (Q u)| ∂referenceLaw) ≤ C/Y := by
      apply le_trans _ hfarCost
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := referenceLaw) (s := Ioi R) measurableSet_Ioi] with x hx
      rw [hQfar x hx]
    have hMom' : (∫ x in Ioi H, F x ∂referenceLaw) ≤ A / Real.log H := by
      simpa only [F, show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg (by linarith : 0 ≤ Real.log H),
        Real.rpow_one, div_eq_mul_inv] using hMom
    have hDa : 2*d * (∫ x in Ioi H, F x ∂referenceLaw) ≤ K*(d/Real.log H) := by
      calc
        _ ≤ 2*d * (A / Real.log H) := mul_le_mul_of_nonneg_left hMom' (by positivity)
        _ = (2*A) * (d / Real.log H) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : 0 ≤ d / Real.log H)
    have hDf : C/Y ≤ K*(1/Y) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) hY0.le
    exact hcost.1.trans ((add_le_add hDa (hFar.trans hDf)).trans_eq (by ring))
  · exact hcost.2


open D5.S3.Weil.ZetaTail.TailFiniteSites (strict_mass_uniform_upper)

private theorem critical_parameters {L m : ℝ}
    (hL : 9 ≤ L) (hlog : 1 ≤ Real.log L) (hm : 1 ≤ m) (hmL : m ≤ L) :
    let H := Real.exp (L/3)
    let R := H*L
    let Y := L^2*m
    let d := (L^2 * Real.log L)⁻¹
    let J := ⌈Real.log (Y / Real.log R) / Real.log 2⌉₊
    H ≤ R ∧ Real.log R ≤ Y ∧ 0 < d ∧ d ≤ 1 ∧
      Real.log H = L/3 ∧ Real.log R = L/3 + Real.log L ∧
      (J : ℝ) + 1 ≤ (3 / Real.log 2 + 2) * Real.log L ∧
      (⌈(Real.log R - Real.log H) / d⌉₊ : ℝ) + 3 ≤ 5 * (L^2 * (Real.log L)^2) ∧
      d / Real.log H + 1/Y ≤ 4 / (L^2*m) := by
  dsimp only
  let H := Real.exp (L/3)
  let R := H*L
  let Y := L^2*m
  let d := (L^2 * Real.log L)⁻¹
  let J := ⌈Real.log (Y / Real.log R) / Real.log 2⌉₊
  have hL0 : 0 < L := by linarith
  have hm0 : 0 < m := by linarith
  have hH0 : 0 < H := Real.exp_pos _
  have hR0 : 0 < R := mul_pos hH0 hL0
  have hY0 : 0 < Y := mul_pos (sq_pos_of_pos hL0) hm0
  have hHR : H ≤ R := le_mul_of_one_le_right hH0.le (by linarith)
  have hHlog : Real.log H = L/3 := Real.log_exp _
  have hRlog : Real.log R = L/3 + Real.log L := by
    exact (Real.log_mul hH0.ne' hL0.ne').trans (by rw [hHlog])
  have hYLow : L^2 ≤ Y := le_mul_of_one_le_right (sq_nonneg _) hm
  have hYBound : Y ≤ L^3 := by
    calc
      Y ≤ L^2*L := mul_le_mul_of_nonneg_left hmL (sq_nonneg _)
      _ = _ := by ring
  have hlogR : 1 ≤ Real.log R := by rw [hRlog]; linarith
  have hlogRY : Real.log R ≤ Y := by
    rw [hRlog]
    nlinarith only [hYLow, hL, Real.log_le_self hL0.le]
  have hLsq : 1 ≤ L^2 := by nlinarith only [hL]
  have hLlog : 1 ≤ L^2 * Real.log L :=
    (le_mul_of_one_le_right (sq_nonneg _) hlog).trans' hLsq
  have hd0 : 0 < d := inv_pos.mpr (zero_lt_one.trans_le hLlog)
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ hLlog
  refine ⟨hHR, hlogRY, hd0, hd1, hHlog, hRlog, ?_, ?_, ?_⟩
  · have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    have hratio0 := div_pos hY0 (zero_lt_one.trans_le hlogR)
    have hratio1 : 1 ≤ Y / Real.log R :=
      (le_div_iff₀ (zero_lt_one.trans_le hlogR)).mpr (by simpa only [one_mul] using hlogRY)
    have hinv := inv_le_one_of_one_le₀ hlogR
    have hratio : Y / Real.log R ≤ L^3 := by
      calc
        Y / Real.log R = Y * (Real.log R)⁻¹ := by ring
        _ ≤ Y := by simpa using mul_le_mul_of_nonneg_left hinv hY0.le
        _ ≤ _ := hYBound
    have hJ := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hratio1) h₂.le)
    have hlogur : Real.log (Y / Real.log R) ≤ 3 * Real.log L := by
      have h := Real.log_le_log hratio0 hratio
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hJu := div_le_div_of_nonneg_right hlogur h₂.le
    have hnon := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 by norm_num)
    change (J : ℝ) + 1 ≤ _
    change (J : ℝ) < _ at hJ
    calc
      (J : ℝ) + 1 ≤ (3*Real.log L) / Real.log 2 + 2 := by linarith
      _ ≤ (3 / Real.log 2 + 2) * Real.log L := by
        rw [add_mul]
        linarith [show 3 * Real.log L / Real.log 2 = 3 / Real.log 2 * Real.log L by ring]
  · change (⌈(Real.log R - Real.log H) / d⌉₊ : ℝ) + 3 ≤ _
    rw [hHlog, hRlog, add_sub_cancel_left]
    have hdform : Real.log L / d = L^2 * (Real.log L)^2 := by
      dsimp [d]
      rw [div_inv_eq_mul]
      ring
    rw [hdform]
    have hC := Nat.ceil_lt_add_one (show 0 ≤ L^2 * (Real.log L)^2 by positivity)
    have hS : 1 ≤ (Real.log L)^2 := by nlinarith only [hlog]
    have hlarge : 1 ≤ L^2 * (Real.log L)^2 :=
      hLsq.trans (le_mul_of_one_le_right (sq_nonneg _) hS)
    linarith
  · change d / Real.log H + 1/Y ≤ _
    rw [hHlog]
    have hProd : m ≤ L * Real.log L := hmL.trans (le_mul_of_one_le_right hL0.le hlog)
    have hDen : L^2*m ≤ L^2*(L * Real.log L) :=
      mul_le_mul_of_nonneg_left hProd (sq_nonneg _)
    have hTerm : d / (L/3) ≤ 3 / (L^2*m) := by
      have hEq : d / (L/3) = 3 / (L^2*(L * Real.log L)) := by
        dsimp [d]
        field_simp
      rw [hEq]
      exact div_le_div_of_nonneg_left (by norm_num) hY0 hDen
    change d / (L/3) + 1/(L^2*m) ≤ _
    linarith only [hTerm, show 3/(L^2*m) + 1/(L^2*m) = 4/(L^2*m) by ring]


private theorem critical_survival_cost {L B M : ℝ}
    (hL : 9 ≤ L) (hlog : 1 ≤ Real.log L) (hM : 0 ≤ M) :
    let H := Real.exp (L/3)
    let R := H*L
    let d := (L^2 * Real.log L)⁻¹
    B^2*d/H^2 * (M * (Real.log H/H)) + B^2/(2*R^2) * (M * (Real.log R/R)) ≤
      (B^2*M) * Real.exp (-L) / (L*Real.log L) := by
  dsimp only
  let H := Real.exp (L/3)
  let R := H*L
  let d := (L^2 * Real.log L)⁻¹
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 < Real.log L := by linarith
  have hH0 : 0 < H := Real.exp_pos _
  have hR0 : 0 < R := mul_pos hH0 hL0
  have hHlog : Real.log H = L/3 := Real.log_exp _
  have hRlog : Real.log R = L/3 + Real.log L := by
    exact (Real.log_mul hH0.ne' hL0.ne').trans (by rw [hHlog])
  have hHpow : H^3 = Real.exp L := by
    dsimp [H]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hRpow : R^3 = Real.exp L * L^3 := by
    dsimp [R]
    rw [mul_pow, hHpow]
  have hLogle : Real.log L ≤ L := Real.log_le_self hL0.le
  have hRL : Real.log R ≤ (4/3)*L := by rw [hRlog]; linarith
  have hnearEq :
      B^2*d/H^2 * (M * (Real.log H/H)) = (B^2*M) * Real.exp (-L) / (3*L*Real.log L) := by
    rw [hHlog, Real.exp_neg, ← hHpow]
    dsimp [d]
    field_simp
  have hfarEq :
      B^2/(2*R^2) * (M * (Real.log R/R)) =
        (B^2*M) * Real.log R / (2*R^3) := by
    field_simp
  have hfarBound :
      (B^2*M) * Real.log R / (2*R^3) ≤
        (B^2*M) * (2*(Real.exp (-L)) / (3*L^2)) := by
    calc
      _ ≤ (B^2*M) * ((4/3)*L) / (2*R^3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRL (by positivity)) (by positivity)
      _ = _ := by
        rw [hRpow, Real.exp_neg]
        field_simp
        ring
  have hFar' :
      (B^2*M) * (2*(Real.exp (-L)) / (3*L^2)) ≤
        (B^2*M) * (2*(Real.exp (-L)) / (3*L*Real.log L)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hLogle hL0.le]
  change B^2*d/H^2 * (M * (Real.log H/H)) + B^2/(2*R^2) * (M*(Real.log R/R)) ≤ _
  rw [hnearEq, hfarEq]
  exact (add_le_add le_rfl (hfarBound.trans hFar')).trans_eq (by ring)


private theorem critical_joint_rates :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : Set ℝ), (∀ᵐ x ∂referenceLaw, x ∈ S) →
      ∀ᶠ L : ℝ in atTop, ∀ (m a B : ℝ), 1 ≤ m → m ≤ L → 0 < a →
        let H := Real.exp (L/3)
        let F := fun u => u / Real.log u ^ (3 : ℝ)
        ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
          (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
          (sites.card : ℝ) ≤ K*L^2*m*(Real.log L)^2 ∧
          (∫ u in Ioi H, |F u - F (Q u)| ∂referenceLaw) ≤ K/(L^2*m) ∧
          (∫ u in Ioi H, sectorCost a B u (Q u) ∂referenceLaw) ≤
            K*B^2*Real.exp (-L)/(L*Real.log L) := by
  obtain ⟨C, hC, hc⟩ := joint_sites
  obtain ⟨T, M, _, hM, hMass⟩ := strict_mass_uniform_upper
  let W := 3 / Real.log 2 + 2
  let K := max (C*W^2 + 5) (max (4*C) M)
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hW : 0 < W := by dsimp [W]; positivity
  have hK : 0 < K := (show 0 < C*W^2 + 5 by positivity).trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro S hS
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hc S hS)
  have hexp : Tendsto (fun L : ℝ => Real.exp (L / 3)) atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [eventually_ge_atTop (3*x)] with y hy
    change x ≤ y/3
    linarith
  filter_upwards [eventually_ge_atTop (9:ℝ), eventually_ge_atTop (Real.exp 1),
    hexp.eventually_ge_atTop T, hexp.eventually_ge_atTop U] with L hL hLogL hTH hUH
  intro m a B hm hmL ha
  dsimp only
  let H := Real.exp (L/3)
  let R := H*L
  let Y := L^2*m
  let d := (L^2 * Real.log L)⁻¹
  let J := ⌈Real.log (Y / Real.log R) / Real.log 2⌉₊
  have hlog : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLogL
  obtain ⟨hHR, hRY, hd, hd₁, _, _, hJ, hNear, hD⟩ :=
    critical_parameters hL hlog hm hmL
  obtain ⟨Q, sites, hQ, hQsite, hAllow, hCount, hRead, hSurv⟩ :=
    hU H hUH R Y d a B hHR hRY hd hd₁ ha
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < Y := mul_pos (sq_pos_of_pos hL0) (by linarith)
  have hH0 : 0 < H := Real.exp_pos _
  have hR0 : 0 < R := mul_pos hH0 hL0
  refine ⟨Q, sites, hQ, hQsite, hAllow, ?_, ?_, ?_⟩
  · have hJpow : ((J : ℝ)+1)^2 ≤ (W * Real.log L)^2 :=
      pow_le_pow_left₀ (by positivity) hJ 2
    have hNear' : 5*(L^2 * (Real.log L)^2) ≤ 5*Y*(Real.log L)^2 := by
      dsimp [Y]
      calc
        _ = (5*L^2*(Real.log L)^2)*1 := by ring
        _ ≤ (5*L^2*(Real.log L)^2)*m := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by ring
    have hFar := mul_le_mul_of_nonneg_left hJpow (mul_nonneg hC.le hY0.le)
    calc
      (sites.card : ℝ) ≤ _ := hCount
      _ ≤ C*Y*(W*Real.log L)^2 + 5*Y*(Real.log L)^2 := by linarith only [hFar, hNear, hNear']
      _ = (C*W^2+5)*Y*(Real.log L)^2 := by ring
      _ ≤ K*Y*(Real.log L)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY0.le) (sq_nonneg _)
      _ = K*L^2*m*(Real.log L)^2 := by dsimp [Y]; ring
  · calc
      _ ≤ C * (d / Real.log H + 1/Y) := hRead
      _ ≤ C * (4/(L^2*m)) := mul_le_mul_of_nonneg_left hD hC.le
      _ = (4*C) / (L^2*m) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ((le_max_left (4*C) M).trans (le_max_right _ _)) hY0.le
  · have hN := mul_le_mul_of_nonneg_left (hMass H hTH)
        (show 0 ≤ B^2*d/H^2 by positivity)
    have hF := mul_le_mul_of_nonneg_left (hMass R (hTH.trans hHR))
        (show 0 ≤ B^2/(2*R^2) by positivity)
    have hterm := critical_survival_cost (B := B) hL hlog hM.le
    calc
      _ ≤ _ := hSurv
      _ ≤ _ := add_le_add hN hF
      _ ≤ _ := hterm
      _ ≤ _ := by
        rw [mul_comm (B^2) M]
        gcongr
        exact (le_max_right (4*C) M).trans (le_max_right _ _)


private theorem budget_parameter {K : ℝ} (hK : 0 < K) (n : ℝ → ℕ)
    (h : Tendsto (fun L => (n L : ℝ)/(L^2*(Real.log L)^2)) atTop atTop) :
    ∃ m : ℝ → ℝ, Tendsto m atTop atTop ∧ ∀ᶠ L in atTop,
      1 ≤ m L ∧ m L ≤ L ∧ K * L^2 * m L * (Real.log L)^2 ≤ (n L : ℝ) := by
  let q (L : ℝ) := (n L : ℝ)/(L^2*(Real.log L)^2)
  let m (L : ℝ) := min L (Real.sqrt (q L))
  have hq : Tendsto q atTop atTop := h
  refine ⟨m, ?_, ?_⟩
  · refine tendsto_atTop.2 fun s => ?_
    filter_upwards [eventually_ge_atTop s, hq.eventually_ge_atTop ((max s 0)^2)] with L hL hs
    exact le_min hL ((le_max_left _ _).trans ((Real.le_sqrt (le_max_right _ _) (by positivity)).mpr hs))
  · filter_upwards [eventually_ge_atTop (Real.exp 1), hq.eventually_ge_atTop (max 1 (K^2))]
      with L hL hqL
    have hL0 := (Real.exp_pos 1).trans_le hL
    have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hL
    have hlog : 1 ≤ Real.log L := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
    have hq1 := (le_max_left (1:ℝ) (K^2)).trans hqL
    have hqK := (le_max_right (1:ℝ) (K^2)).trans hqL
    have hsqrt := (Real.le_sqrt hK.le (by linarith : 0 ≤ q L)).mpr hqK
    have hm : m L ≤ Real.sqrt (q L) := min_le_right _ _
    have hprod : K * m L ≤ q L := by
      calc
        _ ≤ K * Real.sqrt (q L) := mul_le_mul_of_nonneg_left hm hK.le
        _ ≤ Real.sqrt (q L) ^ 2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
        _ = _ := Real.sq_sqrt (by linarith)
    have hDen : 0 < L^2 * (Real.log L)^2 :=
      mul_pos (sq_pos_of_pos hL0) (sq_pos_of_pos (by linarith))
    refine ⟨le_min hL1 ((Real.le_sqrt (by norm_num) (by linarith : 0 ≤ q L)).mpr (by simpa using hq1)),
      min_le_left _ _, ?_⟩
    calc
      _ = (K*m L) * (L^2*(Real.log L)^2) := by ring
      _ ≤ _ := (le_div_iff₀ hDen).mp hprod


/-- One assignment to allowed strict-tail sites meets both critical distortion rates. -/
theorem referenceLaw_tail_critical_sites_joint (S : Set ℝ) (hS : ∀ᵐ x ∂referenceLaw, x ∈ S)
    (n : ℝ → ℕ) (hn : Tendsto (fun L => (n L : ℝ)/(L^2*(Real.log L)^2)) atTop atTop)
    {a B : ℝ} (ha : 0 < a) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (L/3)
      let F := fun u => u / Real.log u ^ (3 : ℝ)
      let w := fun u : ℝ => a * Real.sqrt (1 + B^2 * u⁻¹ ^ 2)
      ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
        (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
        sites.card ≤ n L ∧
        (∫ u in Ioi H, |F u - F (Q u)| ∂referenceLaw) ≤ δ/L^2 ∧
        (∫ u in Ioi H, |w u - w (Q u)| / max (w u) (w (Q u)) ∂referenceLaw) ≤
          δ*Real.exp (-L)/L := by
  obtain ⟨K, hK, hgrid⟩ := critical_joint_rates
  obtain ⟨m, hm, hbudget⟩ := budget_parameter hK n hn
  intro δ hδ
  filter_upwards [hgrid S hS, hbudget, eventually_ge_atTop (1 : ℝ),
    hm.eventually_ge_atTop (K/δ), Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K*B^2/δ))]
    with L hLgrid hLbudget hL1 hLm hLog
  obtain ⟨hm1, hmL, hcard⟩ := hLbudget
  obtain ⟨Q, sites, hQ, hsites, hAllowed, hcount, hread, hsurv⟩ := hLgrid (m L) a B hm1 hmL ha
  have hCards : sites.card ≤ n L := by exact_mod_cast hcount.trans hcard
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hmp : 0 < m L := zero_lt_one.trans_le hm1
  have hLog0 : 0 < Real.log L := zero_lt_one.trans_le ((le_max_left _ _).trans hLog)
  have hRead' : K/m L ≤ δ :=
    (div_le_iff₀ hmp).mpr (by simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp hLm)
  have hSurv' : K*B^2 / Real.log L ≤ δ :=
    (div_le_iff₀ hLog0).mpr
      (by simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hLog))
  refine ⟨Q, sites, hQ, hsites, hAllowed, hCards, ?_, ?_⟩
  · refine hread.trans ?_
    calc
      K/(L^2*m L) = (K/m L)/L^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hRead' (sq_nonneg _)
  · refine hsurv.trans ?_
    calc
      K*B^2*Real.exp (-L)/(L*Real.log L) = (K*B^2/Real.log L)*Real.exp (-L)/L := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hSurv' (Real.exp_nonneg _)) hLpos.le

end D5.S3.Weil.ZetaTail.TailCriticalJointSites
