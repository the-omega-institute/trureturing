/- GID: D5 / S3 / Weil / ZetaTail / TailQuarterJointSites
   generality: I
   mirror - B: D5 / B / S3 / Weil / ZetaTail / TailQuarterJointSites
   mirror - E: none(waiver:noncomputational - measure - construction)
   anchors: []
   utility: none
   digest: Exact atoms and ordered grids give the joint site budget at lower ordinate cutoffs. -/

import D5.S3.Weil.ZetaTail.TailSubcriticalJointSites
import D5.S3.Weil.ZeroData.CumulativeRiemannVonMangoldt

/-! Preserve the low atoms exactly and estimate both costs in the remaining tail. -/

namespace D5.S3.Weil.ZetaTail.TailQuarterJointSites

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw count_on_window)
open D5.S3.Weil.ZetaAnalytic.RiemannPoissonDensity (zeroCountingMeasure)
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
  (zetaZeroData zetaZeroData_isNontrivial zetaZeroData_multiplicity_pos)
open D5.S3.Weil.ZeroData.CumulativeRiemannVonMangoldt (cumulative_count_asymptotic)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)
open D5.S3.Weil.ZetaTail.TailCriticalJointSites
  (sectorCost sectorTime referenceLaw_tail_critical_sites_joint)
open D5.S3.Weil.ZetaTail.TailFiniteSites (tail_integrable_and_finite strict_mass_uniform_upper)
open D5.S3.Weil.ZetaTail.TailAdaptiveSites (reference_moment_upper)
open D5.S3.Weil.ZetaTail.TailSubcriticalJointSites (third_tendsto_atTop paired_band_integrals
  piecewise_tail_integral readout_integrable_finite_range sector_integrable)
open D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower (inverseSquare_far sqrt_relative_lower)

private theorem referenceLaw_support :
    ∀ᵐ x ∂referenceLaw, x ∈ range (fun k : ℕ => (zetaZeroData.zero k).im) := by
  have hγ : ∀ᵐ x ∂zeroCountingMeasure zetaZeroData,
      x ∈ range (fun k : ℕ => (zetaZeroData.zero k).im) := by
    unfold zeroCountingMeasure
    apply Measure.ae_sum_iff.mpr
    intro k
    exact Measure.ae_smul_measure (ae_dirac_iff (Set.countable_range _).measurableSet |>.2
      ⟨k, rfl⟩) _
  unfold referenceLaw
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae hγ)

private theorem exact_band_sites (S : Set ℝ) (hS : ∀ᵐ x ∂referenceLaw, x ∈ S)
    (H R : ℝ) : ∃ sites : Finset ℝ,
      sites.card ≤ Zeta23.Ncount H R ∧ (∀ x ∈ sites, x ∈ S ∩ Ioc H R) ∧
        ∀ᵐ x ∂referenceLaw.restrict (Ioc H R), x ∈ sites := by
  classical
  let γ := fun k : ℕ => (zetaZeroData.zero k).im
  let J := {k | γ k ∈ Ioc H R}
  have hJ : J.Finite := ((Zeta23.zerosIn_finite H R).preimage
    zetaZeroData.zero_injective.injOn).subset (fun k hk => ⟨zetaZeroData_isNontrivial k,
      hk.1, hk.2⟩)
  let I := hJ.toFinset
  let A := I.image γ
  let sites := A.filter (fun x => x ∈ S)
  have hcount : (I.card : ℝ≥0∞) ≤ zeroCountingMeasure zetaZeroData (Ioc H R) := by
    rw [zeroCountingMeasure, Measure.sum_apply _ measurableSet_Ioc]
    rw [show (I.card : ℝ≥0∞) = ∑ _ ∈ I, (1 : ℝ≥0∞) by simp]
    apply le_trans (Finset.sum_le_sum ?_) (ENNReal.sum_le_tsum _)
    intro i hi
    have himem : (zetaZeroData.zero i).im ∈ Ioc H R := hJ.mem_toFinset.mp hi
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem himem, smul_eq_mul, mul_one]
    exact_mod_cast zetaZeroData_multiplicity_pos i
  have hraw : zeroCountingMeasure zetaZeroData (Ioc H R) =
      (Zeta23.Ncount H R : ℝ≥0∞) := count_on_window _ _ _
  rw [hraw] at hcount
  refine ⟨sites, (Finset.card_filter_le _ _).trans
    ((Finset.card_image_le).trans (by exact_mod_cast hcount)), ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, hxS⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hxS, hJ.mem_toFinset.mp hk⟩
  · filter_upwards [ae_restrict_of_ae hS, ae_restrict_of_ae referenceLaw_support,
      ae_restrict_mem (μ := referenceLaw) measurableSet_Ioc] with x hxS hxRange hxBand
    obtain ⟨k, rfl⟩ := hxRange
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, hJ.mem_toFinset.mpr hxBand, rfl⟩, hxS⟩

private theorem cumulative_ordinate_count_upper :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      (Zeta23.Ncount 0 R : ℝ) ≤ M * (R * Real.log R) := by
  let M := 1 / (2 * Real.pi) + 1
  have hM : 1 / (2 * Real.pi) < M := by dsimp [M]; linarith
  have hlim : Tendsto (fun R : ℝ => (Zeta23.Ncount 0 R : ℝ) / (R * Real.log R))
      atTop (𝓝 (1 / (2 * Real.pi))) := by
    simpa only [Zeta23.zetaZeroConfig_N] using cumulative_count_asymptotic
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  filter_upwards [hlim.eventually_lt_const hM, eventually_gt_atTop (1 : ℝ)] with R hcount hR
  exact ((div_lt_iff₀ (mul_pos (zero_lt_one.trans hR) (Real.log_pos hR))).mp hcount).le

private theorem quarter_transition {κ : ℝ} (hκ : κ ≤ 1 / 4) :
    ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (κ * L)
      let R := Real.exp (L / 4) * L ^ ((1 : ℝ) / 4)
      let T := Real.exp (L / 3)
      let D := Real.exp (L / 4) * L ^ ((5 : ℝ) / 4)
      1 ≤ D ∧ H ≤ R ∧ R ≤ T ∧ L / 4 ≤ Real.log R ∧ Real.log R ≤ L ∧
      R * L = D ∧ (Real.log T - Real.log R) / (1 / L ^ 2) ≤ L ^ 3 ∧ R ^ 4 = Real.exp L * L ∧
      L ^ 3 ≤ D ∧ L ^ 2 * (Real.log L) ^ 2 ≤ D := by
  have hsmall := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 : ℝ) / 4) (1 / 12)
    (by norm_num)
  have hpoly := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (1 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hsmall.eventually_lt_const (show (0 : ℝ)<1 by norm_num),
    hpoly.eventually_lt_const (show (0 : ℝ)<1 by norm_num)] with L hL hsmallL hpolyL
  dsimp only
  let R := Real.exp (L / 4) * L ^ ((1 : ℝ) / 4)
  let T := Real.exp (L / 3)
  let D := Real.exp (L / 4) * L ^ ((5 : ℝ) / 4)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : 1 ≤ L ^ ((1 : ℝ) / 4) := Real.one_le_rpow hL (by norm_num)
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hRsmall : R ≤ T := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hsmallL
    dsimp [R, T]
    calc
      _ ≤ Real.exp (L / 4) * Real.exp (1 / 12 * L) :=
        mul_le_mul_of_nonneg_left hsmallL.le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hRlog : L / 4 ≤ Real.log R := by
    have h := Real.log_le_log (Real.exp_pos (L / 4))
      (le_mul_of_one_le_right (Real.exp_pos (L / 4)).le hp)
    rwa [Real.log_exp] at h
  have hD : R * L = D := by
    dsimp [R, D]
    rw [mul_assoc]
    congr 1
    calc
      L ^ ((1 : ℝ) / 4) * L = L ^ ((1 : ℝ) / 4) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL0]; congr 1; norm_num
  have hL4 : L ^ 4 ≤ Real.exp (L / 4) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, neg_mul, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hpolyL
    convert hpolyL.le using 1
    congr 1
    push_cast
    ring
  have heD : Real.exp (L / 4) ≤ D :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL (by norm_num))
  have hlog := Real.log_le_log hR0 hRsmall
  have hlogT : Real.log T = L / 3 := Real.log_exp _
  rw [hlogT] at hlog
  have hgap : (Real.log T - Real.log R) / (1 / L ^ 2) ≤ L ^ 3 := by
    rw [div_div_eq_mul_div, div_one, hlogT]
    calc
      _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by ring
  refine ⟨(Real.one_le_exp (by positivity)).trans heD,
    (Real.exp_le_exp.mpr (by nlinarith only [hκ, hL0])).trans
      (le_mul_of_one_le_right (by positivity) hp),
    hRsmall, hRlog, (hlog.trans (by linarith)), hD, hgap, ?_, ?_, ?_⟩
  · rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_mul_natCast hL0.le]
    congr 1 <;> norm_num [div_eq_mul_inv]
    ring
  · exact (pow_le_pow_right₀ hL (by norm_num : 3 ≤ 4)).trans (hL4.trans heD)
  · have hlogL := Real.log_le_self hL0.le
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hL) hlogL 2
    refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact hL4.trans heD

private theorem integral_patch_identity {μ : Measure ℝ} {H R : ℝ} (hHR : H ≤ R)
    (sites : Finset ℝ) (hsite : (sites : Set ℝ) ⊆ Ioc H R)
    (hfull : ∀ᵐ x ∂μ.restrict (Ioc H R), x ∈ sites)
    (Q : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (hzero : ∀ x, C x x = 0)
    (hi : IntegrableOn (fun x => C x (Q x)) (Ioi R) μ) :
    (∫ x in Ioi H, C x ((sites : Set ℝ).piecewise id Q x) ∂μ) =
      ∫ x in Ioi R, C x (Q x) ∂μ := by
  let P := fun x => (sites : Set ℝ).piecewise id Q x
  have hleft : (fun x => C x (P x)) =ᵐ[μ.restrict (Ioc H R)] fun _ => 0 := by
    filter_upwards [hfull] with x hx
    rw [show P x = x from piecewise_eq_of_mem _ _ _ hx, hzero]
  have hright : (fun x => C x (P x)) =ᵐ[μ.restrict (Ioi R)] fun x => C x (Q x) := by
    filter_upwards [ae_restrict_mem (μ := μ) (s := Ioi R) measurableSet_Ioi] with x hx
    rw [show P x = Q x from piecewise_eq_of_notMem _ _ _ (fun h => (not_le_of_gt hx) (hsite h).2)]
  have hl : IntegrableOn (fun x => C x (P x)) (Ioc H R) μ :=
    (integrable_zero ℝ ℝ (μ.restrict (Ioc H R))).congr hleft.symm
  change (∫ x in Ioi H, C x (P x) ∂μ) = _
  rw [← Ioc_union_Ioi_eq_Ioi hHR,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl (hi.congr hright.symm),
    integral_congr_ae hleft, integral_congr_ae hright, integral_zero, zero_add]

open Classical in
/-- Keeping the lowest atoms gives a joint upper bound at or below the quarter cutoff. -/
theorem referenceLaw_tail_quarter_sites_joint_upper (S : Set ℝ) (hS : MeasurableSet S)
    (hFull : ∀ᵐ x ∂referenceLaw, x ∈ S) {κ a B : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 4)
    (ha : 0 < a) (n : ℝ → ℕ)
    (hn : Tendsto (fun L => (n L : ℝ) / (Real.exp (L / 4) * L ^ ((5 : ℝ) / 4))) atTop atTop) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (κ * L)
      let F := fun x : ℝ => x / Real.log x ^ (3 : ℝ)
      ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
        (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧ sites.card ≤ n L ∧
        (∫ x in Ioi H, |F x - F (Q x)| ∂referenceLaw) ≤ δ / L ^ 2 ∧
        (∫ x in Ioi H, sectorCost a B x (Q x) ∂referenceLaw) ≤ δ * Real.exp (-L) / L := by
  let m := fun L : ℝ => (n L / 3) / 3
  let H := fun L : ℝ => Real.exp (κ * L)
  let R := fun L : ℝ => Real.exp (L / 4) * L ^ ((1 : ℝ) / 4)
  let T := fun L : ℝ => Real.exp (L / 3)
  let D := fun L : ℝ => Real.exp (L / 4) * L ^ ((5 : ℝ) / 4)
  let F := fun x : ℝ => x / Real.log x ^ (3 : ℝ)
  let read (x y : ℝ) := |F x - F y|
  let time := sectorCost a B
  have hFmeas : Measurable F := by unfold F; fun_prop
  have hTransition := quarter_transition hκ₁
  have hD : ∀ᶠ L in atTop, 1 ≤ D L := hTransition.mono (fun _ h => h.1)
  have hshare := third_tendsto_atTop (fun L => n L / 3) D hD (third_tendsto_atTop n D hD hn)
  have hHlim : Tendsto H atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hκ).mpr tendsto_id)
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_mono' _ (hTransition.mono (fun _ h => h.2.1)) hHlim
  obtain ⟨A, G, _, _, hMoment⟩ := reference_moment_upper (s := 3) (by norm_num)
  obtain ⟨U, M, _, _, hMass⟩ := strict_mass_uniform_upper
  obtain ⟨W, hW, hCount⟩ := cumulative_ordinate_count_upper
  have hcrit : Tendsto (fun L : ℝ => (m L : ℝ) / (L ^ 2 * (Real.log L) ^ 2)) atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [hshare.eventually_ge_atTop c, hTransition, eventually_gt_atTop (Real.exp 1)]
      with L hm ht hL
    have hlog : 0 < Real.log L := Real.log_pos ((Real.one_le_exp (by norm_num)).trans_lt hL)
    have hLp : 0 < L := (Real.exp_pos 1).trans hL
    exact hm.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (sq_pos_of_pos
      hLp) (sq_pos_of_pos hlog)) ht.2.2.2.2.2.2.2.2.2)
  intro δ hδ
  have hc :=
    referenceLaw_tail_critical_sites_joint S hFull m hcrit (B := B) ha (δ / 2) (by positivity)
  filter_upwards [hTransition, hc,
    hHlim.eventually (tail_integrable_and_finite 3 (by norm_num)),
    hRlim.eventually (eventually_ge_atTop G), hRlim.eventually (eventually_ge_atTop U),
    hRlim.eventually (eventually_ge_atTop (Real.exp 3)), hRlim.eventually hCount,
    hshare.eventually_ge_atTop (max (max 4 W) (M * B ^ 2 / δ)),
    eventually_ge_atTop (max 1 (16 * A / δ))] with L ht hfar hfin hG hU hR3 hcnt hbudget hL
  obtain ⟨hD1, hHR, hRT, hLogLow, hLogUp, hRD, hspan, hR4, hCube, _⟩ := ht
  change R L * L = D L at hRD
  change (R L) ^ 4 = Real.exp L * L at hR4
  have hL1 := (le_max_left _ _).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hH0 : 0 < H L := Real.exp_pos _
  have hR0 : 0 < R L := hH0.trans_le hHR
  have hT0 : 0 < T L := Real.exp_pos _
  have hLog3 : 3 ≤ Real.log (R L) := (Real.le_log_iff_exp_le hR0).mpr hR3
  let d := 1 / L ^ 2
  have hd : 0 < d := by positivity
  have hd₁ : d ≤ 1 := (div_le_one (sq_pos_of_pos hL0)).mpr (one_le_pow₀ hL1)
  have hmc : 4 * D L ≤ (m L : ℝ) :=
    (le_div_iff₀ (zero_lt_one.trans_le hD1)).mp
      ((le_max_left _ _).trans ((le_max_left _ _).trans hbudget))
  have hm : 0 < m L := by
    exact_mod_cast (show 0 < (m L : ℝ) from lt_of_lt_of_le (by positivity) hmc)
  have hspanCard : ⌈(Real.log (T L) - Real.log (R L)) / d⌉₊ + 2 ≤ m L := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    have helm : 0 ≤ (Real.log (T L) - Real.log (R L)) / d := by
      exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hR0 hRT)) hd.le
    have he := Nat.ceil_lt_add_one helm
    dsimp [d] at he
    dsimp [d]
    linarith only [he, hspan, hCube, hmc, hD1]
  obtain ⟨P, far, hP, hPmem, hPs, hPcard, hPr, hPt⟩ := hfar
  have hanchor : P 0 ∈ S ∩ Ioi (R L) := by
    obtain ⟨hS, hpos⟩ := hPs _ (hPmem 0)
    exact ⟨hS, hRT.trans_lt hpos⟩
  let : IsFiniteMeasure (referenceLaw.restrict (Ioi (H L))) := hfin.2
  have hsubR : Ioi (R L) ⊆ Ioi (H L) := Ioi_subset_Ioi hHR
  have hsubT : Ioi (T L) ⊆ Ioi (R L) := Ioi_subset_Ioi hRT
  have hsubBand : Ioc (R L) (T L) ⊆ Ioi (R L) := Ioc_subset_Ioi_self
  let : IsFiniteMeasure (referenceLaw.restrict (Ioi (R L))) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hsubR le_rfl)
  let : IsFiniteMeasure (referenceLaw.restrict (Ioi (T L))) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hsubT le_rfl)
  let : IsFiniteMeasure (referenceLaw.restrict (Ioc (R L) (T L))) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hsubBand le_rfl)
  obtain ⟨N, near, hN, hNmem, hNs, hNcard, hNr, hNt⟩ :=
    paired_band_integrals S hS hFull (R := T L) (B := B)
    hanchor hR0 hLog3 hd hd₁ ha (m L) hm inferInstance (hfin.1.mono_set hsubR)
  obtain ⟨exactSites, hexCard, hexSite, hexFull⟩ := exact_band_sites S hFull (H L) (R L)
  have hExactCard : exactSites.card ≤ m L := by
    have hadd : Zeta23.Ncount 0 (R L) = Zeta23.Ncount 0 (H L) + Zeta23.Ncount (H L) (R L) :=
      Zeta23.Ncount_add hH0.le hHR
    have hCountLe : Zeta23.Ncount (H L) (R L) ≤ Zeta23.Ncount 0 (R L) := by omega
    have hcntR : (Zeta23.Ncount 0 (R L) : ℝ) ≤ W * (R L * Real.log (R L)) := hcnt
    have hpay : W * D L ≤ (m L : ℝ) := (le_div_iff₀ (zero_lt_one.trans_le hD1)).mp
      ((le_max_right _ _).trans ((le_max_left _ _).trans hbudget))
    apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.cast_le.mpr (hexCard.trans hCountLe)).trans (hcntR.trans ?_)
    refine le_trans ?_ hpay
    rw [← hRD]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogUp hR0.le) hW.le
  let Q₁ := (Ioc (R L) (T L)).piecewise N P
  let sites₁ := near ∪ far
  have hQ₁ : Measurable Q₁ := hN.piecewise measurableSet_Ioc hP
  have hValues₁ (x : ℝ) : Q₁ x ∈ sites₁ := by
    by_cases hx : x ∈ Ioc (R L) (T L)
    · rw [show Q₁ x = N x from piecewise_eq_of_mem _ _ _ hx]
      exact Finset.mem_union_left _ (hNmem _)
    · rw [show Q₁ x = P x from piecewise_eq_of_notMem _ _ _ hx]
      exact Finset.mem_union_right _ (hPmem _)
  let Q := (exactSites : Set ℝ).piecewise id Q₁
  refine ⟨Q, exactSites ∪ sites₁, measurable_id.piecewise exactSites.finite_toSet.measurableSet hQ₁,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ exactSites
    · rw [show Q x = x from piecewise_eq_of_mem _ _ _ hx]
      exact Finset.mem_union_left _ hx
    · rw [show Q x = Q₁ x from piecewise_eq_of_notMem _ _ _ hx]
      exact Finset.mem_union_right _ (hValues₁ _)
  · intro x hx
    rcases Finset.mem_union.mp hx with he | hnew
    · exact ⟨(hexSite x he).1, (hexSite x he).2.1⟩
    rcases Finset.mem_union.mp hnew with hn | hf
    · exact ⟨(hNs x hn).1, hHR.trans_lt (hNs x hn).2⟩
    · exact ⟨(hPs x hf).1, (hHR.trans hRT).trans_lt (hPs x hf).2⟩
  · have hsum₁ := Finset.card_union_le near far
    have hsum := Finset.card_union_le exactSites sites₁
    change near.card ≤ ⌈(Real.log (T L) - Real.log (R L)) / d⌉₊ + m L + 2 at hNcard
    change (exactSites ∪ sites₁).card ≤ n L
    dsimp only [sites₁] at hsum ⊢
    have h4m : 4 * m L ≤ n L := by dsimp [m]; omega
    omega
  · have hi : IntegrableOn (fun x => read x (Q₁ x)) (Ioi (R L)) referenceLaw :=
      readout_integrable_finite_range F Q₁ hFmeas hQ₁ (hfin.1.mono_set hsubR) sites₁ hValues₁
    change (∫ x in Ioi (H L), read x (Q x) ∂referenceLaw) ≤ _
    rw [integral_patch_identity hHR exactSites (fun x hx => (hexSite x hx).2) hexFull Q₁ read
      (fun x => by simp [read]) hi]
    have hs := piecewise_tail_integral hRT (μ := referenceLaw) read N P
      (readout_integrable_finite_range F N hFmeas hN ((hfin.1.mono_set hsubR).mono_set
        hsubBand) near hNmem)
      (readout_integrable_finite_range F P hFmeas hP ((hfin.1.mono_set hsubR).mono_set
        hsubT) far hPmem)
    dsimp only at hs
    rw [hs]
    have hMomentR := (hMoment (R L) hG).2
    rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv] at hMomentR
    have hAL : 16 * A / δ ≤ L := (le_max_right _ _).trans hL
    have hsum : 2 * d * (A / Real.log (R L)) ≤ (δ / 2) / L ^ 2 := by
      have hlog0 : 0 < Real.log (R L) := by linarith
      have hbase := (div_le_iff₀ hδ).mp hAL
      have hmul : δ * L / 4 ≤ δ * Real.log (R L) := by
        nlinarith only [mul_le_mul_of_nonneg_left hLogLow hδ.le]
      dsimp [d]
      apply (le_div_iff₀ (sq_pos_of_pos hL0)).2
      field_simp
      nlinarith [hbase, hmul]
    exact (add_le_add (hNr.trans ((mul_le_mul_of_nonneg_left hMomentR (by positivity)).trans hsum))
      hPr).trans_eq (by ring)
  · have hi : IntegrableOn (fun x => time x (Q₁ x)) (Ioi (R L)) referenceLaw :=
    sector_integrable ha hQ₁
    change (∫ x in Ioi (H L), time x (Q x) ∂referenceLaw) ≤ _
    rw [integral_patch_identity hHR exactSites (fun x hx => (hexSite x hx).2) hexFull Q₁ time
      (fun x => by simp [time, sectorCost]) hi]
    have hs := piecewise_tail_integral hRT (μ := referenceLaw) time N P
      (sector_integrable (B := B) ha hN) (sector_integrable (B := B) ha hP)
    dsimp only at hs
    rw [hs]
    have htime : B ^ 2 / (2 * (R L) ^ 2 * (m L : ℝ)) * (M * (Real.log (R L) / R L)) ≤
        (δ / 2) * Real.exp (-L) / L := by
      have hm0 : 0 < (m L : ℝ) := by exact_mod_cast hm
      have hδm : M * B ^ 2 * D L ≤ δ * (m L : ℝ) := by
        have hraw := (le_div_iff₀ (zero_lt_one.trans_le hD1)).mp ((le_max_right _ _).trans hbudget)
        calc
          _ = (M * B ^ 2 / δ * D L) * δ := by field_simp
          _ ≤ _ := (mul_le_mul_of_nonneg_right hraw hδ.le).trans_eq (by ring)
      calc
        _ ≤ B ^ 2 / (2 * (R L) ^ 2 * (m L : ℝ)) * (M * (L / R L)) := by gcongr
        _ = (M * B ^ 2 * D L) / (m L : ℝ) / (2 * (R L) ^ 4) := by rw [← hRD]; field_simp
        _ ≤ δ / (2 * (R L) ^ 4) :=
          div_le_div_of_nonneg_right ((div_le_iff₀ hm0).mpr hδm) (by positivity)
        _ = _ := by rw [hR4, Real.exp_neg]; field_simp
    exact (add_le_add (hNt.trans ((mul_le_mul_of_nonneg_left (hMass (R L) hU) (by
      positivity)).trans htime))
      hPt).trans_eq (by ring)

private theorem separated_atomic_cost_lower (μ : Measure ℝ)
    (U : Set ℝ) (atoms sites : Finset ℝ) (Q g : ℝ → ℝ)
    (d m c : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hsupp : ∀ x ∈ atoms, x ∈ U)
    (hsep : ∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y → d ≤ |g x - g y|)
    (hQ : ∀ x, Q x ∈ sites)
    (hmass : ∀ x ∈ atoms, m ≤ μ.real {x})
    (cost : ℝ → ℝ)
    (hi : IntegrableOn cost U μ) (hnonneg : ∀ x, 0 ≤ cost x)
    (hcost : ∀ x ∈ atoms, d / 2 ≤ |g x - g (Q x)| → c ≤ cost x) :
    ((atoms.card : ℝ) - sites.card) * m * c ≤ ∫ x in U, cost x ∂μ := by
  classical
  let near := atoms.filter (fun x => |g x - g (Q x)| < d / 2)
  let far := atoms.filter (fun x => ¬ |g x - g (Q x)| < d / 2)
  have hn : near.card ≤ sites.card := by
    apply Finset.card_le_card_of_injOn Q
    · intro x hx
      exact hQ x
    · intro x hx y hy hxy
      by_contra hne
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hxy' := hsep x hx'.1 y hy'.1 hne
      have ht : |g x - g y| ≤ |g x - g (Q x)| + |g y - g (Q y)| := by
        calc
          _ = |(g x - g (Q x))+(g (Q y) - g y)| := by rw [hxy]; ring_nf
          _ ≤ |g x - g (Q x)| + |g (Q y) - g y| := abs_add_le _ _
          _ = _ := by rw [abs_sub_comm (g (Q y)) (g y)]
      linarith
  have hcount : near.card + far.card = atoms.card := Finset.card_filter_add_card_filter_not _
  have hfcount : (atoms.card : ℝ) - sites.card ≤ far.card := by
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (by omega : atoms.card ≤ far.card + sites.card))
  have hsub : (far : Set ℝ) ⊆ U := fun x hx => hsupp x (Finset.mem_filter.mp hx).1
  have hmono := setIntegral_mono_set hi (ae_of_all _ hnonneg) hsub.eventuallyLE
  change (∫ x in (far : Set ℝ), cost x ∂μ) ≤ ∫ x in U, cost x ∂μ at hmono
  rw [setIntegral_finset far (hi.mono_set hsub)] at hmono
  calc
    _ ≤ (far.card : ℝ) * m * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfcount hm) hc
    _ = ∑ x ∈ far, m * c := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ far, μ.real {x} • cost x := by
      apply Finset.sum_le_sum
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      rw [smul_eq_mul]
      exact mul_le_mul (hmass x hx'.1) (hcost x hx'.1 (le_of_not_gt hx'.2)) hc
        (hm.trans (hmass x hx'.1))
    _ ≤ _ := hmono

private theorem referenceLaw_positive_atom (k : ℕ) (hx : 0 < (zetaZeroData.zero k).im)
    (hbound : referenceLaw {(zetaZeroData.zero k).im} ≠ ∞) :
    (2 / firstLiMass) / ((zetaZeroData.zero k).im ^ 2 + 1 / 4) ≤
      referenceLaw.real {(zetaZeroData.zero k).im} := by
  let x := (zetaZeroData.zero k).im
  let μ := zeroCountingMeasure zetaZeroData
  have hxmem : x ∈ Ioi (0 : ℝ) := hx
  have hmass : 1 ≤ μ {x} := by
    rw [show μ = zeroCountingMeasure zetaZeroData by rfl, zeroCountingMeasure,
      Measure.sum_apply _ (measurableSet_singleton x)]
    calc
      _ ≤ ((zetaZeroData.multiplicity k : ℝ≥0∞) • Measure.dirac x) {x} := by
        rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton x),
          smul_eq_mul, mul_one]
        exact_mod_cast zetaZeroData_multiplicity_pos k
      _ ≤ _ := ENNReal.le_tsum (f := fun i : ℕ =>
        ((zetaZeroData.multiplicity i : ℝ≥0∞) • Measure.dirac (zetaZeroData.zero i).im) {x}) k
  apply (ENNReal.ofReal_le_iff_le_toReal hbound).mp
  rw [referenceLaw, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.restrict_apply (measurableSet_singleton x), singleton_inter_of_mem hxmem]
  change ENNReal.ofReal ((2 / firstLiMass) / (x ^ 2+1 / 4)) ≤
    ENNReal.ofReal ((2 / firstLiMass) * (1 / (x ^ 2+1 / 4))) * μ {x}
  rw [← div_eq_mul_one_div]
  simpa only [mul_one] using mul_le_mul_right hmass (ENNReal.ofReal ((2 / firstLiMass) / (x
    ^ 2+1 / 4)))

private theorem reciprocal_square_separation {R d x y : ℝ} (hR : 0 < R)
    (hx : x ∈ Ioc R (2 * R)) (hy : y ∈ Ioc R (2 * R)) (hd : 0 ≤ d) (hdR : d ≤ R)
    (hgap : d ≤ |x - y|) : d / (81 * R ^ 3) ≤ |x⁻¹ ^ 2 - y⁻¹ ^ 2| := by
  have hscaled : d / R ≤ |x / R - y / R| := by
    rw [← sub_div, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right hgap hR.le
  have h := inverseSquare_far (x := x / R) (y := y / R) (r := d / R)
    ((le_div_iff₀ hR).mpr (by simpa using hx.1.le))
    ((div_le_iff₀ hR).mpr hx.2) ((le_div_iff₀ hR).mpr (by simpa using hy.1.le))
    (div_nonneg hd hR.le) ((div_le_one hR).mpr hdR) hscaled
  have hinv (z : ℝ) : (z / R)⁻¹ ^ 2 = R ^ 2 * z⁻¹ ^ 2 := by
    rw [inv_div, div_pow, div_eq_mul_inv, inv_pow]
  simp only [hinv, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg R)] at h
  have he : d / (81 * R ^ 3) = (d / R / 81) / R ^ 2 := by field_simp
  rw [he]
  exact (div_le_iff₀ (by positivity : 0 < R ^ 2)).2 (by simpa only [mul_comm] using h)

private theorem sector_cost_of_reciprocal_separation {a B x y t : ℝ}
    (ha : 0 < a) (hx : 1 ≤ x) (hy : 1 ≤ y) (ht : t ≤ |x⁻¹ ^ 2 - y⁻¹ ^ 2|) :
    B ^ 2 * t / (2 * (1+B ^ 2)) ≤ sectorCost a B x y := by
  have hdom (z : ℝ) (hz : 1 ≤ z) : B ^ 2 * z⁻¹ ^ 2 ≤ B ^ 2 := by
    have hpos : 0 < z := zero_lt_one.trans_le hz
    have hi : z⁻¹ ≤ 1 := by simpa using inv_anti₀ (show (0 : ℝ)<1 by norm_num) hz
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hi 2)
      (sq_nonneg B)).trans_eq (by ring)
  unfold sectorCost sectorTime
  have h := sqrt_relative_lower (p := B ^ 2 * x⁻¹ ^ 2) (q := B ^ 2 * y⁻¹ ^ 2)
    (M := B ^ 2) ha (by positivity) (by positivity) (hdom x hx) (hdom y hy)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg B)] at h
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg B))
      (by positivity)).trans h

private theorem separated_ordinate_band_floor
    {H R d a B : ℝ} (hH : 1 ≤ H) (hHR : H ≤ R) (hd : 0 ≤ d) (hdR : d ≤ R)
    (ha : 0 < a) (hfinite : IsFiniteMeasure (referenceLaw.restrict (Ioi H)))
    (atoms sites : Finset ℝ) (Q : ℝ → ℝ) (hQm : Measurable Q)
    (hBand : ∀ x ∈ atoms, x ∈ Ioc R (2 * R))
    (hActual : ∀ x ∈ atoms, ∃ k : ℕ, (zetaZeroData.zero k).im = x)
    (hSep : ∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y → d ≤ |x - y|)
    (hQ : ∀ x, Q x ∈ sites) (hSites : ∀ y ∈ sites, H ≤ y) :
    ((atoms.card : ℝ) - sites.card) * ((2 / firstLiMass) / (5 * R ^ 2)) *
      (B ^ 2 * (d / (81 * R ^ 3) / 2) / (2 * (1+B ^ 2))) ≤
      ∫ x in Ioi H, sectorCost a B x (Q x) ∂referenceLaw := by
  let := hfinite
  have hR : 1 ≤ R := hH.trans hHR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hsupp (x : ℝ) (hx : x ∈ atoms) : x ∈ Ioi H :=
    hHR.trans_lt (hBand x hx).1
  have hmass (x : ℝ) (hx : x ∈ atoms) :
      (2 / firstLiMass) / (5 * R ^ 2) ≤ referenceLaw.real {x} := by
    have hsubset : ({x} : Set ℝ) ⊆ Ioi H := singleton_subset_iff.mpr (hsupp x hx)
    have hf : referenceLaw (Ioi H) ≠ ∞ := by
      simpa only [Measure.restrict_apply_univ] using measure_ne_top (referenceLaw.restrict
        (Ioi H)) univ
    have hxtop := ne_top_of_le_ne_top hf (measure_mono hsubset)
    obtain ⟨k, hk⟩ := hActual x hx
    have hpos : 0 < x := (zero_lt_one.trans_le hH).trans (hsupp x hx)
    have hatom := referenceLaw_positive_atom k (by rwa [hk]) (by rwa [hk])
    rw [hk] at hatom
    refine (div_le_div_of_nonneg_left (by positivity [firstLiMass_pos]) (by positivity)
      ?_).trans hatom
    have hxR := (hBand x hx).2
    have hx2 := pow_le_pow_left₀ hpos.le hxR 2
    have hR2 := one_le_pow₀ hR (n := 2)
    nlinarith only [hx2, hR2]
  have hsep' := fun x hx y hy hne =>
    reciprocal_square_separation hR0 (hBand x hx) (hBand y hy) hd hdR (hSep x hx y hy hne)
  refine separated_atomic_cost_lower referenceLaw (Ioi H) atoms sites Q (fun x => x⁻¹ ^ 2)
    (d / (81 * R ^ 3)) _ _ (by positivity [firstLiMass_pos]) (by positivity)
    hsupp hsep' hQ hmass (fun x => sectorCost a B x (Q x)) (sector_integrable ha hQm) ?_ ?_
  · intro x
    unfold sectorCost sectorTime
    positivity
  · intro x hx hfar
    exact sector_cost_of_reciprocal_separation ha (hH.trans (hsupp x hx).le)
      (hH.trans (hSites _ (hQ x))) hfar

private theorem quarter_height_arithmetic (A L : ℝ) (hA : 1 ≤ A) (hL : 1 ≤ L) :
    let R := A * Real.exp (L / 4) * L ^ ((1 : ℝ) / 4)
    1 ≤ R ∧ L / 4 ≤ Real.log R ∧
    R * Real.log R ≥ A / 4 * (Real.exp (L / 4) * L ^ ((5 : ℝ) / 4)) ∧
    R ^ 4 = A ^ 4 * Real.exp L * L := by
  dsimp only
  let T := Real.exp (L / 4)
  let p := L ^ ((1 : ℝ) / 4)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hT : 1 ≤ T := Real.one_le_exp (by positivity)
  have hp : 1 ≤ p := Real.one_le_rpow hL (by norm_num)
  have hR : 1 ≤ A * T * p := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA hT) hp
  have hTle : T ≤ A * T * p := by
    calc
      T ≤ A * T := le_mul_of_one_le_left (by positivity) hA
      _ ≤ A * T * p := le_mul_of_one_le_right (by positivity) hp
  have hlog : L / 4 ≤ Real.log (A * T * p) := by
    have h := Real.log_le_log (Real.exp_pos _) hTle
    rwa [Real.log_exp] at h
  refine ⟨hR, hlog, ?_, ?_⟩
  · have hpow : p * L = L ^ ((5 : ℝ) / 4) := by
      calc
        p * L = p * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hL0]; norm_num [p]
    calc
      _ ≥ (A * T * p) * (L / 4) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = A / 4 * T * (p * L) := by ring
      _ = _ := by rw [hpow]; ring
  · have hT4 : T ^ 4 = Real.exp L := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hp4 : p ^ 4 = L := by
      change (L ^ ((1 : ℝ) / 4)) ^ 4 = L
      rw [← Real.rpow_mul_natCast hL0.le]
      norm_num
    rw [mul_pow, mul_pow, hT4, hp4]

private theorem quarter_sector_floor_of_separated_ordinates
    {κ a B K s : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 4)
    (ha : 0 < a) (hB : 0 < B) (hs : 0 < s)
    (hpack : ∀ᶠ R : ℝ in atTop, ∃ atoms : Finset ℝ,
      s * R * Real.log R ≤ atoms.card ∧
      (∀ x ∈ atoms, x ∈ Ioc R (2 * R)) ∧
      (∀ x ∈ atoms, ∃ k : ℕ, (zetaZeroData.zero k).im = x) ∧
      (∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y → 1 / Real.log R ≤ |x - y|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (κ * L)
      ∀ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q →
        (∀ x, Q x ∈ sites) → (∀ x ∈ sites, H ≤ x) →
        (sites.card : ℝ) ≤ K * (Real.exp (L / 4) * L ^ ((5 : ℝ) / 4)) →
        C * Real.exp (-L) / L ≤ ∫ x in Ioi H, sectorCost a B x (Q x) ∂referenceLaw := by
  let A := max 1 (8 * K / s)
  let R (L : ℝ) := A * Real.exp (L / 4) * L ^ ((1 : ℝ) / 4)
  let H (L : ℝ) := Real.exp (κ * L)
  let C := (s / 2) * ((2 / firstLiMass) / 5) * (B ^ 2 / (324 * (1+B ^ 2))) / A ^ 4
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hsA : 8 * K ≤ A * s := (div_le_iff₀ hs).mp (le_max_right _ _)
  have hHlim : Tendsto H atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hκ).mpr tendsto_id)
  have hRlim : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_exp_atTop).comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 :
        ℝ)<1 / 4)).mpr tendsto_id))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hpow : 1 ≤ L ^ ((1 : ℝ) / 4) := Real.one_le_rpow hL (by norm_num)
    change Real.exp ((1 / 4 : ℝ) * L) ≤ R L
    rw [show (1 / 4 : ℝ) * L = L / 4 by ring]
    exact (le_mul_of_one_le_left (Real.exp_pos _).le hA).trans
      (le_mul_of_one_le_right (by positivity) hpow)
  refine ⟨C, by positivity [firstLiMass_pos], ?_⟩
  filter_upwards [hRlim.eventually hpack, eventually_ge_atTop (4 : ℝ),
    hHlim.eventually (tail_integrable_and_finite 3 (by norm_num))] with L hpackL hL hfinite
  dsimp only
  intro Q sites hQm hQ hSites hcard
  have hL1 : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 4).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hH : 1 ≤ H L := Real.one_le_exp (mul_nonneg hκ.le hL0.le)
  obtain ⟨hR, hlog, hheight, hR4⟩ := quarter_height_arithmetic A L hA hL1
  have hHR : H L ≤ R L := by
    have hp : 1 ≤ L ^ ((1 : ℝ) / 4) := Real.one_le_rpow hL1 (by norm_num)
    change Real.exp (κ * L) ≤ A * Real.exp (L / 4) * L ^ ((1 : ℝ) / 4)
    calc
      _ ≤ Real.exp (L / 4) := Real.exp_le_exp.mpr (by nlinarith only [hκ₁, hL0])
      _ ≤ A * Real.exp (L / 4) := le_mul_of_one_le_left (Real.exp_pos _).le hA
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
  have hlog1 : 1 ≤ Real.log (R L) := (show 1 ≤ L / 4 by linarith).trans hlog
  have hlog0 : 0 < Real.log (R L) := zero_lt_one.trans_le hlog1
  have hR0 : 0 < R L := zero_lt_one.trans_le hR
  obtain ⟨atoms, hatoms, hBand, hActual, hSep⟩ := hpackL
  have hsites : (sites.card : ℝ) ≤ s / 2 * (R L * Real.log (R L)) := by
    let D := Real.exp (L / 4) * L ^ ((5 : ℝ) / 4)
    have hD : 0 ≤ D := by positivity
    have hAcoeff : K ≤ (s / 2) * (A / 4) := by nlinarith only [hsA]
    calc
      _ ≤ K * D := hcard
      _ ≤ ((s / 2) * (A / 4)) * D := mul_le_mul_of_nonneg_right hAcoeff hD
      _ = (s / 2) * ((A / 4) * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hheight (by positivity)
  have hdiff : s / 2 * (R L * Real.log (R L)) ≤ (atoms.card : ℝ) - sites.card := by
    have he : s * R L * Real.log (R L) = 2 * (s / 2 * (R L * Real.log (R L))) := by ring
    rw [he] at hatoms
    linarith
  have hd : 1 / Real.log (R L) ≤ R L := ((div_le_one hlog0).mpr hlog1).trans hR
  have hcost := separated_ordinate_band_floor (B := B) hH hHR (div_nonneg zero_le_one hlog0.le)
    hd ha hfinite.2 atoms sites Q hQm hBand hActual hSep hQ hSites
  refine le_trans ?_ hcost
  calc
    _ = (s / 2 * (R L * Real.log (R L))) * ((2 / firstLiMass) / (5 * (R L) ^ 2)) *
      (B ^ 2 * ((1 / Real.log (R L)) / (81 * (R L) ^ 3) / 2) / (2 * (1+B ^ 2))) := by
        have hR4' : (R L) ^ 4 = A ^ 4 * Real.exp L * L := hR4
        rw [show Real.exp (-L) = (Real.exp L)⁻¹ by exact Real.exp_neg _]
        have he : 0 < 1+B ^ 2 := by positivity
        have hF := firstLiMass_pos.ne'

        calc
          _ = ((s / 2) * ((2 / firstLiMass) / 5) * (B ^ 2 / (324 * (1+B ^ 2)))) /
              (A ^ 4 * Real.exp L * L) := by dsimp only [C]; field_simp
          _ = ((s / 2) * ((2 / firstLiMass) / 5) * (B ^ 2 / (324 * (1+B ^ 2)))) /
              ((R L) ^ 4) := by rw [hR4']
          _ = _ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiff (by positivity [firstLiMass_pos])) (by positivity)

private theorem quarter_budget_necessary
    {κ a B s : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 4) (ha : 0 < a) (hB : 0 < B) (hs : 0 < s)
    (hpack : ∀ᶠ R : ℝ in atTop, ∃ atoms : Finset ℝ,
      s * R * Real.log R ≤ atoms.card ∧
      (∀ x ∈ atoms, x ∈ Ioc R (2 * R)) ∧
      (∀ x ∈ atoms, ∃ k : ℕ, (zetaZeroData.zero k).im = x) ∧
      (∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y → 1 / Real.log R ≤ |x - y|))
    (n : ℝ → ℕ)
    (hApprox : ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (κ * L)
      ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
        (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, H < x) ∧ sites.card ≤ n L ∧
        (∫ x in Ioi H, sectorCost a B x (Q x) ∂referenceLaw) ≤ δ * Real.exp (-L) / L) :
    Tendsto (fun L => (n L : ℝ) / (Real.exp (L / 4) * L ^ ((5 : ℝ) / 4))) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let K := max b 1
  obtain ⟨C, hC, hFloor⟩ := quarter_sector_floor_of_separated_ordinates hκ hκ₁ ha hB hs hpack
  filter_upwards [hFloor, hApprox (C / 2) (by positivity), eventually_ge_atTop (1 : ℝ)]
    with L hfloor hclose hL
  let D := Real.exp (L / 4) * L ^ ((5 : ℝ) / 4)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hD : 0 < D := by dsimp [D]; positivity
  have hratio : K < (n L : ℝ) / D := by
    by_contra! h
    obtain ⟨Q, sites, hQ, hvalues, hsite, hcard, herror⟩ := hclose
    have hbudget : (sites.card : ℝ) ≤ K * D :=
      (by exact_mod_cast hcard : (sites.card : ℝ) ≤ n L).trans ((div_le_iff₀ hD).mp h)
    have hfloor' := hfloor Q sites hQ hvalues (fun x hx => (hsite x hx).le) hbudget
    have hlt : (C / 2) * Real.exp (-L) / L < C * Real.exp (-L) / L :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)) hL0
    exact (not_le_of_gt hlt) (hfloor'.trans herror)
  exact (le_max_left b 1).trans hratio.le

/-- Uniform packing of the actual ordinates makes the unconditional upper budget sharp. -/
theorem referenceLaw_tail_quarter_sites_joint_iff
    (S : Set ℝ) (hS : ∀ᵐ x ∂referenceLaw, x ∈ S) {κ a B s : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 4) (ha : 0 < a) (hB : 0 < B) (hs : 0 < s)
    (hpack : ∀ᶠ R : ℝ in atTop, ∃ atoms : Finset ℝ,
      s * R * Real.log R ≤ atoms.card ∧
      (∀ x ∈ atoms, x ∈ Ioc R (2 * R)) ∧
      (∀ x ∈ atoms, ∃ k : ℕ, (zetaZeroData.zero k).im = x) ∧
      (∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y → 1 / Real.log R ≤ |x - y|))
    (n : ℝ → ℕ) :
    (∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (κ * L)
      let F := fun x : ℝ => x / Real.log x ^ (3 : ℝ)
      ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
        (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧ sites.card ≤ n L ∧
        (∫ x in Ioi H, |F x - F (Q x)| ∂referenceLaw) ≤ δ / L ^ 2 ∧
        (∫ x in Ioi H, sectorCost a B x (Q x) ∂referenceLaw) ≤ δ * Real.exp (-L) / L) ↔
      Tendsto (fun L => (n L : ℝ) / (Real.exp (L / 4) * L ^ ((5 : ℝ) / 4))) atTop atTop := by
  constructor
  · intro hjoint
    apply quarter_budget_necessary hκ hκ₁ ha hB hs hpack n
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
    filter_upwards [referenceLaw_tail_quarter_sites_joint_upper Nᶜ hNm.compl hNfull
      hκ hκ₁ ha n hn δ hδ] with L hL
    obtain ⟨Q, sites, hQ, hvalues, hallowed, hcard, hread, htime⟩ := hL
    exact ⟨Q, sites, hQ, hvalues, fun x hx => ⟨hsub (hallowed x hx).1, (hallowed x hx).2⟩,
      hcard, hread, htime⟩

end D5.S3.Weil.ZetaTail.TailQuarterJointSites
