/- GID: D5/S3/Weil/ZetaTail/TailSubcriticalJointSites
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/TailSubcriticalJointSites
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: The subcritical budget is sharp for joint readout and sector-time quantization. -/

import D5.S3.Weil.ZetaTail.TailCriticalJointSites
import D5.S3.Geometry.ProbabilityTransport.OrderedJointQuantization
import D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower

/-! An ordered common refinement on the near band joins the critical tail grid. -/

namespace D5.S3.Weil.ZetaTail.TailSubcriticalJointSites

open Filter MeasureTheory Set
open scoped Topology
open CostTransport.GeometricSurvivalQuantization (cost_le_one)
open CostTransport.OrderedJointQuantization (exists_cell_map occupied_card)
open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open D5.S3.Weil.ZetaTail.TailAdaptiveSites (reference_moment_upper)
open D5.S3.Weil.ZetaTail.TailCriticalJointSites
  (sectorCost sectorTime sectorCost_le_inv_sq_diff referenceLaw_tail_critical_sites_joint)
open D5.S3.Weil.ZetaTail.TailFiniteSites (strict_mass_uniform_upper tail_integrable_and_finite)
open D5.S3.Weil.ZetaTail.TailOrdinateBandGrid (readout_relative_cell)
open D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower (referenceLaw_tail_subcritical_sector_lower)

private def finiteLabel (n : ℕ) (k : ℕ) : Fin (n + 1) :=
  ⟨min n k, Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem ceil_span {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌈x⌉₊ = ⌈y⌉₊) : |x - y| ≤ 1 := by
  have hx₁ := Nat.le_ceil x
  have hx₂ := Nat.ceil_lt_add_one hx
  have hy₁ := Nat.le_ceil y
  have hy₂ := Nat.ceil_lt_add_one hy
  rw [← h] at hy₁ hy₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open Classical in
private theorem common_mesh (A : Set ℝ) (hA : MeasurableSet A)
    (p q : ℝ → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hpord : MonotoneOn p A) (hqord : MonotoneOn q A)
    (N M : ℕ) (hprange : ∀ x ∈ A, p x ∈ Icc 0 (N : ℝ))
    (hqrange : ∀ x ∈ A, q x ∈ Icc 0 (M : ℝ)) (anchor : ℝ) :
    ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
      (∀ x, Q x ∈ sites) ∧ (∀ y ∈ sites, y ∈ insert anchor A) ∧
      sites.card ≤ N + M + 2 ∧
      ∀ x ∈ A, Q x ∈ A ∧ |p x - p (Q x)| ≤ 1 ∧ |q x - q (Q x)| ≤ 1 := by
  let labels (x : ℝ) := (finiteLabel N ⌈p x⌉₊, finiteLabel M ⌈q x⌉₊)
  have hl : Measurable labels := ((measurable_of_countable (finiteLabel N)).comp hp.nat_ceil).prodMk
    ((measurable_of_countable (finiteLabel M)).comp hq.nat_ceil)
  obtain ⟨Q, hQ, hin, _, hout, sites, hsites, hcard⟩ := exists_cell_map A hA labels hl anchor
  let occupied := (Finset.univ : Finset (Fin (N + 1) × Fin (M + 1))).filter
    (fun k => ∃ x ∈ A, labels x = k)
  have horel (x y : ℝ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≤ y) :
      (labels x).1 ≤ (labels y).1 ∧ (labels x).2 ≤ (labels y).2 := by
    exact ⟨min_le_min_left _ (Nat.ceil_mono (hpord hx hy hxy)),
      min_le_min_left _ (Nat.ceil_mono (hqord hx hy hxy))⟩
  have hoc : occupied.card ≤ (N + 1) + (M + 1) - 1 := by
    apply occupied_card
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨y, hy, rfl⟩ := (Finset.mem_filter.mp hb).2
    have hxy : x ≤ y := le_of_not_ge fun hyx => (not_le_of_gt hab) (horel y x hy hx hyx).1
    exact (horel x y hx hy hxy).2
  have hpval (x : ℝ) (hx : x ∈ A) : ((labels x).1 : ℕ) = ⌈p x⌉₊ :=
    min_eq_right (Nat.ceil_le.mpr (hprange x hx).2)
  have hqval (x : ℝ) (hx : x ∈ A) : ((labels x).2 : ℕ) = ⌈q x⌉₊ :=
    min_eq_right (Nat.ceil_le.mpr (hqrange x hx).2)
  refine ⟨Q, sites.filter (fun x => x ∈ insert anchor A), hQ, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Finset.mem_filter.mpr
    refine ⟨hsites (Set.mem_range_self x), ?_⟩
    by_cases hx : x ∈ A
    · exact Or.inr (hin x hx).1
    · rw [hout x hx]
      exact Or.inl rfl
  · intro y hy
    exact (Finset.mem_filter.mp hy).2
  · apply (Finset.card_filter_le _ _).trans
    change sites.card ≤ occupied.card + 1 at hcard
    omega
  · intro x hx
    obtain ⟨hy, he⟩ := hin x hx
    have h₁ : ⌈p x⌉₊ = ⌈p (Q x)⌉₊ := by
      rw [← hpval _ hx, ← hpval _ hy, he]
    have h₂ : ⌈q x⌉₊ = ⌈q (Q x)⌉₊ := by
      rw [← hqval _ hx, ← hqval _ hy, he]
    exact ⟨hy, ceil_span (hprange x hx).1 (hprange _ hy).1 h₁,
      ceil_span (hqrange x hx).1 (hqrange _ hy).1 h₂⟩



private theorem joint_band_mesh (S : Set ℝ) (hS : MeasurableSet S) {anchor H R d a B : ℝ}
    (hanchor : anchor ∈ S ∩ Ioi H) (hH : 0 < H) (hlog : 3 ≤ Real.log H)
    (hd : 0 < d) (hd₁ : d ≤ 1) (ha : 0 < a) (m : ℕ) (hm : 0 < m) :
    ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
      (∀ x, Q x ∈ sites) ∧ (∀ y ∈ sites, y ∈ S ∩ Ioi H) ∧
      sites.card ≤ ⌈(Real.log R - Real.log H)/d⌉₊ + m + 2 ∧
      ∀ x ∈ S ∩ Ioc H R, Q x ∈ S ∩ Ioc H R ∧
        |x / Real.log x^(3:ℝ) - Q x / Real.log (Q x)^(3:ℝ)| ≤ 2*d*(x/Real.log x^(3:ℝ)) ∧
        sectorCost a B x (Q x) ≤ B^2/(2*H^2*(m:ℝ)) := by
  let A := S ∩ Ioc H R
  let p := fun x : ℝ => (Real.log x - Real.log H)/d
  let q := fun x : ℝ => (m:ℝ)*(1-H^2*x⁻¹^2)
  let N := ⌈p R⌉₊
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hscale : 0 < (m:ℝ)*H^2 := by positivity
  have hp : Measurable p := (measurable_id.log.sub_const (Real.log H)).div_const d
  have hq : Measurable q := by dsimp [q]; fun_prop
  have hpord : MonotoneOn p A := fun x hx _ _ hxy =>
    div_le_div_of_nonneg_right (sub_le_sub_right (Real.log_le_log (hH.trans hx.2.1) hxy) _) hd.le
  have hqord : MonotoneOn q A := by
    intro x hx y hy hxy
    apply mul_le_mul_of_nonneg_left _ hmR.le
    apply sub_le_sub_left _ 1
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg H)
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hH.trans hy.2.1).le) (inv_anti₀ (hH.trans hx.2.1) hxy) 2
  have hprange (x : ℝ) (hx : x ∈ A) : p x ∈ Icc 0 (N:ℝ) := by
    exact ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log hH hx.2.1.le)) hd.le,
      (div_le_div_of_nonneg_right (sub_le_sub_right (Real.log_le_log (hH.trans hx.2.1) hx.2.2) _) hd.le).trans (Nat.le_ceil _)⟩
  have hqrange (x : ℝ) (hx : x ∈ A) : q x ∈ Icc 0 (m:ℝ) := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr (hH.trans hx.2.1).le) (inv_anti₀ hH hx.2.1.le) 2
    have hprod : H^2*x⁻¹^2 ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left h (sq_nonneg H)).trans_eq ?_
      field_simp
    exact ⟨mul_nonneg hmR.le (sub_nonneg.mpr hprod),
      mul_le_of_le_one_right hmR.le (sub_le_self _ (by positivity))⟩
  obtain ⟨Q, sites, hQ, hvalues, hsites, hcard, hmesh⟩ :=
    common_mesh A (hS.inter measurableSet_Ioc) p q hp hq hpord hqord N m hprange hqrange anchor
  refine ⟨Q, sites, hQ, hvalues, ?_, hcard, ?_⟩
  · intro y hy
    rcases hsites y hy with rfl | hy
    · exact hanchor
    · exact ⟨hy.1, hy.2.1⟩
  · intro x hx
    obtain ⟨hy, hpclose, hqclose⟩ := hmesh x hx
    have hlogclose : |Real.log x - Real.log (Q x)| ≤ d := by
      have hEq : p x - p (Q x) = (Real.log x - Real.log (Q x))/d := by dsimp [p]; ring
      rwa [hEq, abs_div, abs_of_pos hd, div_le_one hd] at hpclose
    have hread := readout_relative_cell (s := 3) (by norm_num)
      (hlog.trans (Real.log_le_log hH hx.2.1.le)) (hlog.trans (Real.log_le_log hH hy.2.1.le))
      (hH.trans hx.2.1) (hH.trans hy.2.1) hd₁ hlogclose
    refine ⟨hy, hread, (sectorCost_le_inv_sq_diff ha).trans ?_⟩
    have hEq : q x - q (Q x) = ((m:ℝ)*H^2)*((Q x)⁻¹^2 - x⁻¹^2) := by dsimp [q]; ring
    rw [hEq, abs_mul, abs_of_pos hscale, abs_sub_comm] at hqclose
    have hinv : |x⁻¹^2 - (Q x)⁻¹^2| ≤ 1/((m:ℝ)*H^2) := (le_div_iff₀ hscale).mpr
      (by simpa only [mul_comm ((m:ℝ)*H^2)] using hqclose)
    calc
      B^2 * |x⁻¹^2 - (Q x)⁻¹^2| / 2 ≤ B^2 * (1/((m:ℝ)*H^2)) / 2 := by gcongr
      _ = _ := by
        field_simp



private theorem readout_integrable_finite_range {μ : Measure ℝ} {U : Set ℝ}
    [IsFiniteMeasure (μ.restrict U)] (F Q : ℝ → ℝ) (hF : Measurable F) (hQ : Measurable Q)
    (hFi : IntegrableOn F U μ) (sites : Finset ℝ) (hvalues : ∀ x, Q x ∈ sites) :
    IntegrableOn (fun x => |F x - F (Q x)|) U μ := by
  have hFQ : IntegrableOn (F ∘ Q) U μ := by
    apply Integrable.of_bound (hF.comp hQ).aestronglyMeasurable (∑ v ∈ sites, |F v|)
    exact ae_of_all _ fun x => by
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact Finset.single_le_sum (fun z _ => abs_nonneg (F z)) (hvalues x)
  exact (hFi.sub hFQ).abs


private theorem sector_integrable {μ : Measure ℝ} {U : Set ℝ}
    [IsFiniteMeasure (μ.restrict U)] {a B : ℝ} (ha : 0 < a) {Q : ℝ → ℝ} (hQ : Measurable Q) :
    IntegrableOn (fun x => sectorCost a B x (Q x)) U μ := by
  let C := fun x => sectorCost a B x (Q x)
  have hmeas : Measurable C := by
    unfold C sectorCost sectorTime
    fun_prop
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (show 0 ≤ C x by unfold C sectorCost sectorTime; positivity)]
    exact cost_le_one (w := sectorTime a B x) (v := sectorTime a B (Q x))
      (by unfold sectorTime; positivity) (by unfold sectorTime; positivity)

private theorem paired_band_integrals (S : Set ℝ) (hS : MeasurableSet S)
    (hFull : ∀ᵐ x ∂referenceLaw, x ∈ S) {H R anchor d a B : ℝ}
    (hanchor : anchor ∈ S ∩ Ioi H) (hH : 0 < H) (hlog : 3 ≤ Real.log H)
    (hd : 0 < d) (hd₁ : d ≤ 1) (ha : 0 < a) (m : ℕ) (hm : 0 < m)
    (hFinite : IsFiniteMeasure (referenceLaw.restrict (Ioi H)))
    (hFi : IntegrableOn (fun x => x/Real.log x^(3:ℝ)) (Ioi H) referenceLaw) :
    ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
      (∀ x, Q x ∈ sites) ∧ (∀ y ∈ sites, y ∈ S ∩ Ioi H) ∧
      sites.card ≤ ⌈(Real.log R - Real.log H)/d⌉₊ + m + 2 ∧
      (∫ x in Ioc H R, |x/Real.log x^(3:ℝ) - Q x/Real.log (Q x)^(3:ℝ)| ∂referenceLaw) ≤
        2*d*(∫ x in Ioi H, x/Real.log x^(3:ℝ) ∂referenceLaw) ∧
      (∫ x in Ioc H R, sectorCost a B x (Q x) ∂referenceLaw) ≤
        (B^2/(2*H^2*(m:ℝ))) * referenceLaw.real (Ioi H) := by
  obtain ⟨Q, sites, hQ, hvalues, hsites, hcard, hmesh⟩ :=
    joint_band_mesh S hS hanchor hH hlog hd hd₁ ha m hm
  refine ⟨Q, sites, hQ, hvalues, hsites, hcard, ?_⟩
  let F := fun x : ℝ => x/Real.log x^(3:ℝ)
  let D := fun x : ℝ => |F x - F (Q x)|
  let C := fun x : ℝ => sectorCost a B x (Q x)
  let A := Ioc H R
  have hsub : A ⊆ Ioi H := Ioc_subset_Ioi_self
  let : IsFiniteMeasure (referenceLaw.restrict (Ioi H)) := hFinite
  let : IsFiniteMeasure (referenceLaw.restrict A) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hsub le_rfl)
  have hF : Measurable F := by unfold F; fun_prop
  have hDi : IntegrableOn D A referenceLaw :=
    readout_integrable_finite_range F Q hF hQ (hFi.mono_set hsub) sites hvalues
  have hCi : IntegrableOn C A referenceLaw := sector_integrable ha hQ
  have hD : ∀ᵐ x ∂referenceLaw.restrict A, D x ≤ (2*d)*F x := by
    filter_upwards [ae_restrict_of_ae hFull, ae_restrict_mem (μ := referenceLaw) (s := A) measurableSet_Ioc]
      with x hx hxA
    exact (hmesh x ⟨hx, hxA⟩).2.1
  have hC : ∀ᵐ x ∂referenceLaw.restrict A, C x ≤ B^2/(2*H^2*(m:ℝ)) := by
    filter_upwards [ae_restrict_of_ae hFull, ae_restrict_mem (μ := referenceLaw) (s := A) measurableSet_Ioc]
      with x hx hxA
    exact (hmesh x ⟨hx, hxA⟩).2.2
  constructor
  · have hscale : 0 ≤ 2*d := by positivity
    have hFN : ∀ᵐ x ∂referenceLaw.restrict (Ioi H), 0 ≤ F x := by
      filter_upwards [ae_restrict_mem (μ := referenceLaw) (s := Ioi H) measurableSet_Ioi] with x hx
      dsimp [F]
      have hlogx := hlog.trans (Real.log_le_log hH hx.le)
      exact div_nonneg (hH.trans hx).le (Real.rpow_nonneg (by linarith) _)
    have hDmono := setIntegral_mono_ae_restrict hDi ((hFi.mono_set hsub).const_mul (2*d)) hD
    rw [integral_const_mul] at hDmono
    exact hDmono.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hFi hFN hsub.eventuallyLE) hscale)
  · have ht := setIntegral_mono_ae_restrict hCi (integrable_const (B^2/(2*H^2*(m:ℝ)))) hC
    rw [setIntegral_const, smul_eq_mul, mul_comm] at ht
    have hfinite : referenceLaw (Ioi H) ≠ ⊤ := by
      simpa only [Measure.restrict_apply_univ] using measure_ne_top (referenceLaw.restrict (Ioi H)) univ
    exact ht.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfinite) (by positivity))


open Classical in
private theorem piecewise_tail_integral {μ : Measure ℝ} {H R : ℝ} (hHR : H ≤ R)
    (D : ℝ → ℝ → ℝ) (P T : ℝ → ℝ)
    (hP : IntegrableOn (fun x => D x (P x)) (Ioc H R) μ)
    (hT : IntegrableOn (fun x => D x (T x)) (Ioi R) μ) :
    let Q := (Ioc H R).piecewise P T
    (∫ x in Ioi H, D x (Q x) ∂μ) =
      (∫ x in Ioc H R, D x (P x) ∂μ) + (∫ x in Ioi R, D x (T x) ∂μ) := by
  dsimp only
  let Q := (Ioc H R).piecewise P T
  change (∫ x in Ioi H, D x (Q x) ∂μ) = _
  have hLeft : EqOn (fun x => D x (Q x)) (fun x => D x (P x)) (Ioc H R) :=
    fun x hx => congrArg (D x) (piecewise_eq_of_mem _ _ _ hx)
  have hRight : EqOn (fun x => D x (Q x)) (fun x => D x (T x)) (Ioi R) :=
    fun x hx => congrArg (D x) (piecewise_eq_of_notMem _ _ _ (not_le_of_gt hx ∘ And.right))
  rw [← Ioc_union_Ioi_eq_Ioi hHR, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((integrableOn_congr_fun hLeft measurableSet_Ioc).2 hP)
    ((integrableOn_congr_fun hRight measurableSet_Ioi).2 hT),
    setIntegral_congr_fun measurableSet_Ioc hLeft, setIntegral_congr_fun measurableSet_Ioi hRight]

private theorem third_tendsto_atTop (n : ℝ → ℕ) (D : ℝ → ℝ)
    (hD : ∀ᶠ L in atTop, 1 ≤ D L)
    (hn : Tendsto (fun L => (n L : ℝ)/D L) atTop atTop) :
    Tendsto (fun L => (↑(n L / 3) : ℝ)/D L) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let c := max 0 b
  filter_upwards [hD, hn.eventually_ge_atTop (3*c+2)] with L hDL hbudget
  have hd : 0 < D L := by linarith
  have hn' : (3*c+2) * D L ≤ n L := (le_div_iff₀ hd).mp hbudget
  have hfloor : (n L : ℝ) ≤ 3*(↑(n L/3) : ℝ)+2 := by
    exact_mod_cast (show n L ≤ 3*(n L/3)+2 by omega)
  have htop : c*D L ≤ (↑(n L/3) : ℝ) := by nlinarith only [hn', hfloor, hDL]
  exact (le_max_right 0 b).trans ((le_div_iff₀ hd).mpr htop)

private theorem subcritical_dominates_log_budget {κ : ℝ} (hκ : κ < 1/3)
    (n : ℝ → ℕ)
    (hn : Tendsto (fun L => (n L:ℝ)/(Real.exp ((1-3*κ)*L)*L^2)) atTop atTop) :
    Tendsto (fun L => (↑(n L/3):ℝ)/(L^2*(Real.log L)^2)) atTop atTop := by
  have hex : 0 < 1-3*κ := by linarith
  have hevent : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.exp ((1-3*κ)*L)*L^2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (mul_nonneg hex.le (zero_le_one.trans hL))) (one_le_pow₀ hL)
  have hthird := third_tendsto_atTop n _ hevent hn
  have hsmall := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1-3*κ) hex
  have hcomp : ∀ᶠ L : ℝ in atTop, (Real.log L)^2 ≤ Real.exp ((1-3*κ)*L) := by
    filter_upwards [eventually_ge_atTop (1:ℝ), hsmall.eventually_lt_const (show (0:ℝ)<1 by norm_num)]
      with L hL hsl
    have hL0 := zero_lt_one.trans_le hL
    have hlog : Real.log L ≤ L := Real.log_le_self hL0.le
    have hlog0 := Real.log_nonneg hL
    rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, neg_mul, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hsl
    exact (pow_le_pow_left₀ hlog0 hlog 2).trans hsl.le
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [hthird.eventually_ge_atTop x, hcomp, eventually_ge_atTop (Real.exp 1)]
    with L hdiv hcomp hL
  have hL0 := (Real.exp_pos _).trans_le hL
  have hlog : 0 < Real.log L := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rw [Real.log_exp] at h
    linarith
  exact hdiv.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_left hcomp (sq_nonneg L)]))

private theorem subcritical_grid_share {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1/3)
    (n : ℝ → ℕ)
    (hn : Tendsto (fun L => (n L:ℝ)/(Real.exp ((1-3*κ)*L)*L^2)) atTop atTop) :
    ∀ᶠ L : ℝ in atTop,
      ⌈(Real.log (Real.exp (L/3)) - Real.log (Real.exp (κ*L)))/(1/L^2)⌉₊ + 2 ≤ n L/3 := by
  have hex : 0 < 1-3*κ := by linarith
  have hevent : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.exp ((1-3*κ)*L)*L^2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (mul_nonneg hex.le (zero_le_one.trans hL))) (one_le_pow₀ hL)
  have hthird := third_tendsto_atTop n _ hevent hn
  have hsmall := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1-3*κ) hex
  filter_upwards [eventually_ge_atTop (1:ℝ), hthird.eventually_ge_atTop (4:ℝ),
    hsmall.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with L hL hdiv hsmall
  have hL0 := zero_lt_one.trans_le hL
  have hE : L ≤ Real.exp ((1-3*κ)*L) := by
    rw [Real.rpow_one, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hsmall
    exact hsmall.le
  let v := (Real.log (Real.exp (L/3)) - Real.log (Real.exp (κ*L)))/(1/L^2)
  have hform : v = (1/3-κ)*L^3 := by
    dsimp [v]
    rw [Real.log_exp, Real.log_exp, div_div_eq_mul_div, div_one]
    ring
  have hv0 : 0 ≤ v := by
    rw [hform]
    exact mul_nonneg (sub_nonneg.mpr hκ₁.le) (by positivity)
  have hvle : v ≤ L^3 := by
    rw [hform]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hc := Nat.ceil_lt_add_one hv0
  have hp : L^3 ≤ Real.exp ((1-3*κ)*L)*L^2 := by
    simpa only [pow_succ' L 2] using mul_le_mul_of_nonneg_right hE (sq_nonneg L)
  have hp1 : 1 ≤ L^3 := one_le_pow₀ hL
  have hnB : 4*(Real.exp ((1-3*κ)*L)*L^2) ≤ (↑(n L/3):ℝ) :=
    (le_div_iff₀ (by positivity)).mp hdiv
  have hfinish : (↑⌈v⌉₊ : ℝ) + 2 ≤ (↑(n L/3):ℝ) :=
    by linarith only [hc,hvle,hp,hp1,hnB]
  exact_mod_cast hfinish

private theorem band_rate_compare {κ L B A M δ : ℝ} {m : ℕ}
    (hκ : 0 < κ) (hL : 0 < L) (hm : 0 < m) (hδ : 0 < δ)
    (hLA : 4*A/(κ*δ) ≤ L)
    (hmB : M*B^2*κ/δ ≤ (m:ℝ)/(Real.exp ((1-3*κ)*L)*L^2)) :
    let H := Real.exp (κ*L)
    (2*(1/L^2))*(A/Real.log H) ≤ (δ/2)/L^2 ∧
      (B^2/(2*H^2*(m:ℝ)))*(M*(Real.log H/H)) ≤ (δ/2)*Real.exp (-L)/L := by
  dsimp only
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hD : 0 < Real.exp ((1-3*κ)*L)*L^2 := by positivity
  rw [Real.log_exp]
  constructor
  · have hscale := (div_le_iff₀ (mul_pos hκ hδ)).mp hLA
    have hhalf : 2*A ≤ (δ/2)*(κ*L) := by nlinarith only [hscale]
    calc
      _ = ((2*A)/(κ*L))/L^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        ((div_le_iff₀ (mul_pos hκ hL)).mpr hhalf) (sq_nonneg _)
  · have hscale := (div_le_iff₀ hδ).mp (show M*B^2*κ/δ ≤ (m:ℝ)/(Real.exp ((1-3*κ)*L)*L^2) from hmB)
    have hB : M*B^2*κ*(Real.exp ((1-3*κ)*L)*L^2) ≤ δ*(m:ℝ) := by
      have h := mul_le_mul_of_nonneg_right hscale hD.le
      have heq : (↑m / (Real.exp ((1-3*κ)*L)*L^2) * δ) *
          (Real.exp ((1-3*κ)*L)*L^2) = δ * (m:ℝ) := by field_simp
      rw [heq] at h
      exact h
    have hExp : Real.exp (κ*L)^3 * Real.exp ((1-3*κ)*L) = Real.exp L := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hterm := div_le_div_of_nonneg_right hB
      (show 0 ≤ 2*Real.exp L*L*(m:ℝ) by positivity)
    calc
      _ = (M*B^2*κ*(Real.exp ((1-3*κ)*L)*L^2))/(2*Real.exp L*L*(m:ℝ)) := by
        rw [← hExp]
        field_simp
      _ ≤ _ := hterm.trans_eq (by rw [Real.exp_neg]; field_simp)

open Classical in
private theorem subcritical_upper (S : Set ℝ) (hS : MeasurableSet S)
    (hFull : ∀ᵐ x ∂referenceLaw, x ∈ S) {κ a B : ℝ} (hκ : 0 < κ)
    (hκ₁ : κ < 1/3) (ha : 0 < a) (n : ℝ → ℕ)
    (hn : Tendsto (fun L => (n L:ℝ)/(Real.exp ((1-3*κ)*L)*L^2)) atTop atTop) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (κ*L)
      let F := fun x : ℝ => x/Real.log x^(3:ℝ)
      ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
        (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧ sites.card ≤ n L ∧
        (∫ x in Ioi H, |F x - F (Q x)| ∂referenceLaw) ≤ δ/L^2 ∧
        (∫ x in Ioi H, sectorCost a B x (Q x) ∂referenceLaw) ≤ δ*Real.exp (-L)/L := by
  let m := fun L : ℝ => n L/3
  have hex : 0 < 1-3*κ := by linarith
  have hevent : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.exp ((1-3*κ)*L)*L^2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (mul_nonneg hex.le (zero_le_one.trans hL))) (one_le_pow₀ hL)
  have hthird := third_tendsto_atTop n _ hevent hn
  have hHlim : Tendsto (fun L : ℝ => Real.exp (κ*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hκ).mpr tendsto_id)
  obtain ⟨A, T, hA, _, hmoment⟩ := reference_moment_upper (s := 3) (by norm_num)
  obtain ⟨U, M, _, hM, hmass⟩ := strict_mass_uniform_upper
  have hcrit := referenceLaw_tail_critical_sites_joint S hFull m
    (subcritical_dominates_log_budget hκ₁ n hn) (B := B) ha
  intro δ hδ
  filter_upwards [hcrit (δ/2) (by positivity), subcritical_grid_share hκ hκ₁ n hn,
    hHlim.eventually (eventually_ge_atTop T), hHlim.eventually (eventually_ge_atTop U),
    hHlim.eventually (tail_integrable_and_finite 3 (by norm_num)),
    hHlim.eventually (eventually_ge_atTop (Real.exp 3)),
    hthird.eventually_ge_atTop (M*B^2*κ/δ),
    eventually_ge_atTop (max 1 (4*A/(κ*δ)))] with L hfar hshare hHT hHU hFinite hH3 hbudget hL
  let H := Real.exp (κ*L)
  let R := Real.exp (L/3)
  let F := fun x : ℝ => x/Real.log x^(3:ℝ)
  let d := 1/L^2
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hH0 : 0 < H := Real.exp_pos _
  have hHR : H ≤ R := Real.exp_le_exp.mpr (calc
    κ*L ≤ (1/3:ℝ)*L := mul_le_mul_of_nonneg_right hκ₁.le hL0.le
    _ = L/3 := by ring)
  have hlog : 3 ≤ Real.log H := (Real.le_log_iff_exp_le hH0).mpr hH3
  have hd1 : d ≤ 1 := (div_le_one (sq_pos_of_pos hL0)).mpr (one_le_pow₀ hL1)
  have hm : 0 < m L := by dsimp [m]; omega
  obtain ⟨TQ, farSites, hTQ, hFarValues, hFarAllowed, hFarCard, hFarRead, hFarSector⟩ := hfar
  have hanchor : TQ 0 ∈ S ∩ Ioi H := by
    obtain ⟨hS, hR⟩ := hFarAllowed (TQ 0) (hFarValues 0)
    exact ⟨hS, hHR.trans_lt hR⟩
  obtain ⟨P, nearSites, hP, hNearValues, hNearAllowed, hNearCard, hNearRead, hNearSector⟩ :=
    paired_band_integrals S hS hFull hanchor hH0 hlog (by positivity : 0 < d)
      hd1 ha (m L) hm hFinite.2 hFinite.1
  let Q := (Ioc H R).piecewise P TQ
  refine ⟨Q, nearSites ∪ farSites, hP.piecewise measurableSet_Ioc hTQ, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Ioc H R
    · rw [show Q x = P x from piecewise_eq_of_mem _ _ _ hx]
      exact Finset.mem_union_left _ (hNearValues x)
    · rw [show Q x = TQ x from piecewise_eq_of_notMem _ _ _ hx]
      exact Finset.mem_union_right _ (hFarValues x)
  · intro x hx
    rcases Finset.mem_union.mp hx with hn | hf
    · exact hNearAllowed x hn
    · obtain ⟨hs, hz⟩ := hFarAllowed x hf
      exact ⟨hs, hHR.trans_lt hz⟩
  · apply (Finset.card_union_le _ _).trans
    change nearSites.card ≤ ⌈(Real.log R - Real.log H)/d⌉₊ + m L + 2 at hNearCard
    change ⌈(Real.log R - Real.log H)/d⌉₊ + 2 ≤ m L at hshare
    change farSites.card ≤ m L at hFarCard
    dsimp [m] at hshare hNearCard hFarCard
    omega
  have hBandSubset : Ioc H R ⊆ Ioi H := Ioc_subset_Ioi_self
  have hFarSubset : Ioi R ⊆ Ioi H := Ioi_subset_Ioi hHR
  let : IsFiniteMeasure (referenceLaw.restrict (Ioi H)) := hFinite.2
  let : IsFiniteMeasure (referenceLaw.restrict (Ioc H R)) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hBandSubset le_rfl)
  let : IsFiniteMeasure (referenceLaw.restrict (Ioi R)) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hFarSubset le_rfl)
  have hFM := (hmoment H hHT).2
  have hFM' : (∫ x in Ioi H, F x ∂referenceLaw) ≤ A / Real.log H := by
    have hpos : 0 ≤ Real.log H := by linarith
    rw [show (2:ℝ)-3 = -1 by norm_num, Real.rpow_neg_one] at hFM
    rwa [div_eq_mul_inv]
  have hFmeas : Measurable F := by unfold F; fun_prop
  have hrate := band_rate_compare hκ hL0 hm hδ ((le_max_right _ _).trans hL) hbudget
  constructor
  · have hsplit := piecewise_tail_integral hHR (μ := referenceLaw) (fun x y => |F x - F y|) P TQ
      (readout_integrable_finite_range F P hFmeas hP (hFinite.1.mono_set hBandSubset) nearSites hNearValues)
      (readout_integrable_finite_range F TQ hFmeas hTQ (hFinite.1.mono_set hFarSubset) farSites hFarValues)
    dsimp only at hsplit
    rw [hsplit]
    refine (add_le_add ((hNearRead.trans (mul_le_mul_of_nonneg_left hFM' (by positivity))).trans hrate.1)
      hFarRead).trans_eq ?_
    ring
  · have hsplit := piecewise_tail_integral hHR (μ := referenceLaw) (sectorCost a B) P TQ
      (sector_integrable (B := B) ha hP) (sector_integrable (B := B) ha hTQ)
    dsimp only at hsplit
    rw [hsplit]
    refine (add_le_add ((hNearSector.trans
      (mul_le_mul_of_nonneg_left (hmass H hHU) (by positivity))).trans hrate.2)
      hFarSector).trans_eq ?_
    ring

private theorem sector_approximation_necessary {κ a B : ℝ} (hκ₀ : 1/4 < κ) (hκ₁ : κ < 1/3) (ha : 0 < a) (hB : 0 < B)
    (n : ℝ → ℕ)
    (hApprox : ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (κ*L)
      let w := fun u : ℝ => a * Real.sqrt (1 + B^2 * u⁻¹ ^ 2)
      ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
        (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, H < x) ∧ sites.card ≤ n L ∧
        (∫ x in Ioi H, |w x - w (Q x)| / max (w x) (w (Q x)) ∂referenceLaw) ≤
          δ * Real.exp (-L) / L) :
    Tendsto (fun L => (n L : ℝ)/(Real.exp ((1-3*κ)*L)*L^2)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let K := max b 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨C, hC, hFloor⟩ := referenceLaw_tail_subcritical_sector_lower
    (K := K) hκ₀ hκ₁ hK ha hB
  filter_upwards [hFloor, hApprox (C/2) (by positivity), eventually_ge_atTop (1:ℝ)]
    with L hfloor hclose hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hden : 0 < Real.exp ((1-3*κ)*L)*L^2 := mul_pos (Real.exp_pos _) (sq_pos_of_pos hL0)
  have hratio : K < (n L : ℝ)/(Real.exp ((1-3*κ)*L)*L^2) := by
    by_contra! h
    obtain ⟨Q, sites, hQ, hvalues, hsite, hcard, herror⟩ := hclose
    have hcost := hfloor (n L) ((div_le_iff₀ hden).mp h) Q sites hQ hvalues
      (fun x hx => (hsite x hx).le) hcard
    have hlt : (C/2)*Real.exp (-L)/L < C*Real.exp (-L)/L := by
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)) hL0
    exact (not_le_of_gt hlt) (hcost.trans herror)
  exact (le_max_left b 1).trans hratio.le

/-- At a subcritical cutoff, one assignment satisfies the two asymptotic
distortions exactly under a diverging normalized site budget. -/
theorem referenceLaw_tail_subcritical_sites_joint_iff
    (S : Set ℝ) (hS : ∀ᵐ x ∂referenceLaw, x ∈ S) {κ a B : ℝ}
    (hκ₀ : 1/4 < κ) (hκ₁ : κ < 1/3) (ha : 0 < a) (hB : 0 < B)
    (n : ℝ → ℕ) :
    (∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (κ*L)
      let F := fun x : ℝ => x/Real.log x^(3:ℝ)
      let w := fun u : ℝ => a * Real.sqrt (1 + B^2 * u⁻¹ ^ 2)
      ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
        (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧ sites.card ≤ n L ∧
        (∫ x in Ioi H, |F x - F (Q x)| ∂referenceLaw) ≤ δ/L^2 ∧
        (∫ x in Ioi H, |w x - w (Q x)| / max (w x) (w (Q x)) ∂referenceLaw) ≤
          δ*Real.exp (-L)/L) ↔
      Tendsto (fun L => (n L:ℝ)/(Real.exp ((1-3*κ)*L)*L^2)) atTop atTop := by
  constructor
  · intro hjoint
    apply sector_approximation_necessary hκ₀ hκ₁ ha hB n
    intro δ hδ
    filter_upwards [hjoint δ hδ] with L hL
    obtain ⟨Q, sites, hQ, hvalues, hallowed, hcard, _, htime⟩ := hL
    exact ⟨Q, sites, hQ, hvalues, fun x hx => (hallowed x hx).2, hcard, htime⟩
  · intro hn δ hδ
    have hnull : referenceLaw (Sᶜ) = 0 := by
      rw [ae_iff] at hS
      exact hS
    obtain ⟨N, hSN, hNm, hN⟩ := exists_measurable_superset_of_null hnull
    have hNfull : ∀ᵐ x ∂referenceLaw, x ∈ Nᶜ := by
      rw [ae_iff]
      change referenceLaw (Nᶜ)ᶜ = 0
      simpa only [compl_compl] using hN
    have hsub : Nᶜ ⊆ S := by simpa only [compl_compl] using compl_subset_compl.mpr hSN
    filter_upwards [subcritical_upper Nᶜ hNm.compl hNfull (by linarith : 0 < κ) hκ₁ ha n hn δ hδ]
      with L hL
    obtain ⟨Q, sites, hQ, hvalues, hallowed, hcard, hread, htime⟩ := hL
    exact ⟨Q, sites, hQ, hvalues, fun x hx => ⟨hsub (hallowed x hx).1, (hallowed x hx).2⟩,
      hcard, hread, htime⟩

end D5.S3.Weil.ZetaTail.TailSubcriticalJointSites
