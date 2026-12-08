/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapDerivative
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapDerivative
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.LocalExtr.Basic]
   utility: none
   digest: The attained quadratic-gap coefficient has strictly negative derivative at all interior scales. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingLowGapComparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapDerivative

open AnchoredSamplingUniqueness (normalizedCost)
open AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open AnchoredSamplingOptimizerPaths (costPair)
open PositiveScaleAnalytic (optimizer_analytic_at_positive)
open ZeroScaleAnalytic (costPair_analytic)

private theorem deriv_eq_of_local_contact {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (heq : f t = g t) (hle : ∀ᶠ u in 𝓝 t, f u ≤ g u) :
    deriv f t = deriv g t := by
  have hmin : IsLocalMin (fun u => g u - f u) t := by
    change ∀ᶠ u in 𝓝 t, g t - f t ≤ g u - f u
    rw [heq, sub_self]
    filter_upwards [hle] with u hu
    exact sub_nonneg.mpr hu
  have hz := hmin.deriv_eq_zero
  rw [(hg.hasDerivAt.fun_sub hf.hasDerivAt).deriv] at hz
  exact (sub_eq_zero.mp hz).symm

private theorem envelope_derivative {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hne : b t ≠ a t) :
    let K := fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)
    let G := fun u => quadraticGapQuotient (normalizedCost u) (a u) (b t)
    DifferentiableAt ℝ K t ∧ DifferentiableAt ℝ G t ∧ deriv K t = deriv G t := by
  dsimp only
  let K := fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)
  let G := fun u => quadraticGapQuotient (normalizedCost u) (a u) (b t)
  change DifferentiableAt ℝ K t ∧ DifferentiableAt ℝ G t ∧ deriv K t = deriv G t
  have ht' : t ∈ Ioc 0 1 := Ioo_subset_Ioc_self ht
  obtain ⟨U, A, B, H, hU, hUt, hA, hB, hH, hresult⟩ := optimizer_analytic_at_positive t ht'
  have hboth : U ∩ Ioc (0 : ℝ) 1 ∈ 𝓝 t :=
    inter_mem (hU.mem_nhds hUt) (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ioc_self)
  have heA : A =ᶠ[𝓝 t] a := by
    filter_upwards [hboth] with u hu
    exact ((hresult u hu).2.1 (a u) (b u) (ha u hu.2).1 (hb u hu.2).1
      (ha u hu.2).2 (hb u hu.2).2).1
  have heH : H =ᶠ[𝓝 t] K := by
    filter_upwards [hboth, heA] with u hu heu
    obtain ⟨_, hunique, hvalue⟩ := hresult u hu
    have heB := (hunique (a u) (b u) (ha u hu.2).1 (hb u hu.2).1 (ha u hu.2).2 (hb u hu.2).2).2
    simpa only [K, heu, heB] using hvalue
  have hK := (hH t hUt).differentiableAt.congr_of_eventuallyEq heH.symm
  have ha₀ : A t = a t := heA.eq_of_nhds
  have hAm : A t ∈ Ioo 0 1 := ha₀.symm ▸ (ha t ht').1
  have hbm := (hb t ht').1
  have hpositive {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < 1 - t * x :=
    sub_pos.mpr ((mul_le_of_le_one_left hx.1.le ht.2.le).trans_lt hx.2)
  have hAt : ContDiffAt ℝ ω A t := (hA t hUt).contDiffAt
  have hpA : ContDiffAt ℝ ω (fun u => normalizedCost u (A u)) t := by
    change ContDiffAt ℝ ω (costPair ∘ fun u => (u, A u)) t
    exact (costPair_analytic (p := (t, A t)) hAm (hpositive hAm)).comp t (contDiffAt_id.prodMk hAt)
  have hpB : ContDiffAt ℝ ω (fun u => normalizedCost u (b t)) t := by
    change ContDiffAt ℝ ω (costPair ∘ fun u => (u, b t)) t
    exact (costPair_analytic (p := (t, b t)) hbm (hpositive hbm)).comp t
      (contDiffAt_id.prodMk (contDiffAt_const (c := b t)))
  have hne' : b t ≠ A t := by rwa [ha₀]
  have hne'' : (b t - A t)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne')
  have hOff : ∀ᶠ u in 𝓝 t, b t ≠ A u := by
    have hcont : ContinuousAt (fun u => b t - A u) t :=
      continuousAt_const.sub hAt.continuousAt
    have hz : ∀ᶠ u in 𝓝 t, b t - A u ≠ 0 :=
      hcont (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne'))
    exact hz.mono fun _ hu => sub_ne_zero.mp hu
  let Goff := fun u => (normalizedCost u (b t) - normalizedCost u (A u)) / (b t - A u)^2
  have hGoff : ContDiffAt ℝ ω Goff t := by
    unfold Goff
    fun_prop
  have heG : Goff =ᶠ[𝓝 t] G := by
    filter_upwards [heA, hOff] with u haU hU
    simp [Goff, G, quadraticGapQuotient, ← haU, hU]
  have hG := (hGoff.differentiableAt (by simp)).congr_of_eventuallyEq heG.symm
  have hle : ∀ᶠ u in 𝓝 t, K u ≤ G u := by
    filter_upwards [hboth] with u hu
    exact (hb u hu.2).2 hbm
  exact ⟨hK, hG, deriv_eq_of_local_contact hK hG rfl hle⟩


open AnchoredSamplingWideGapComparison (Cell bound_actual_a bound_actual_b fixed_b_slope)
open AnchoredSamplingOptimizerPaths (gapStationaryEquation)

private theorem cell_derivative {c : Cell} (hv : c.Valid)
    (hnt : c.scales.lo < c.scales.hi)
    (hradial : ∀ {t : ℝ}, c.scales.Holds t →
      deriv (normalizedCost t) c.anchors.lo < 0 ∧ 0 < deriv (normalizedCost t) c.anchors.hi)
    (hstationary : ∀ {t a : ℝ}, c.scales.Holds t → c.anchors.Holds a →
      0 < gapStationaryEquation (fun _ => a) (t, c.ratios.lo) ∧
      gapStationaryEquation (fun _ => a) (t, c.ratios.hi) < 0)
    (hslope : ∀ {t a b : ℝ}, c.scales.Holds t → c.anchors.Holds a → c.ratios.Holds b →
      IsMinOn (normalizedCost t) (Ioo 0 1) a →
      0 < deriv (deriv (normalizedCost t)) a ∧
      (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b)^2 + 2*(normalizedCost t b-normalizedCost t a) *
          deriv (fun u => deriv (normalizedCost u) a) t /
            ((a-b)^3 * deriv (deriv (normalizedCost t)) a) < 0)
    {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (htc : c.scales.Holds t) :
    deriv (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)) t < 0 := by
  have hs := Cell.scale_mem hv htc
  obtain ⟨hax, ham⟩ := ha t hs
  obtain ⟨hbx, hbm⟩ := hb t hs
  have hbBox := bound_actual_b hv hradial hstationary htc hax hbx ham hbm
  have hne : b t ≠ a t := by
    have haBox := bound_actual_a hv hradial htc hax ham
    exact (Cell.ratio_lt_anchor hv haBox hbBox).ne
  obtain ⟨_, hg, hderiv⟩ := envelope_derivative ha hb ht hne
  obtain ⟨m, hm, hdm⟩ := fixed_b_slope hv hradial hslope ha htc hbBox
  have hu := (uniqueDiffOn_Icc (show (c.scales.lo : ℝ) < c.scales.hi by exact_mod_cast hnt)) t htc
  have he := hg.hasDerivAt.hasDerivWithinAt.derivWithin hu
  rw [hdm.derivWithin hu] at he
  exact (hderiv.trans he.symm) ▸ hm

open AnchoredSamplingIntermediateGapComparison
  (Row chainCheck chain_append check lowerRows_verified middleRows_verified)

-- Keep the strict endpoint inequality needed for uniqueness of the within-cell derivative.
private theorem chain_covers {first last : ℕ} {rows : List Row}
    (hc : chainCheck last first rows = true) {t : ℝ}
    (ht : t ∈ Ico ((first : ℝ) / 102400) ((last : ℝ) / 102400)) :
    ∃ row ∈ rows, check row = true ∧ row.tLo < row.tHi ∧ row.scales.Holds t := by
  induction rows generalizing first with
  | nil =>
    have he : first = last := by simpa [chainCheck] using hc
    subst first
    exact False.elim ((not_lt_of_ge ht.1) ht.2)
  | cons row rest ih =>
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, hlt⟩, hcheck⟩, hrest⟩ := hc
    by_cases h : t ≤ (row.tHi : ℝ)/102400
    · refine ⟨row, List.mem_cons_self, hcheck, hlt, ?_⟩
      change (↑((row.tLo : ℚ)/102400) : ℝ) ≤ t ∧ t ≤ (↑((row.tHi : ℚ)/102400) : ℝ)
      push_cast
      exact ⟨ht.1, h⟩
    · obtain ⟨r, hr, hcheck, hrow, hs⟩ := ih hrest ⟨(lt_of_not_ge h).le, ht.2⟩
      exact ⟨r, List.mem_cons_of_mem _ hr, hcheck, hrow, hs⟩

private theorem middle_cell_derivative {c : Row} (hc : check c = true)
    (hnt : c.tLo < c.tHi)
    {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (htc : c.scales.Holds t) :
    deriv (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)) t < 0 := by
  obtain ⟨q, hq0, hqt⟩ := exists_rat_btwn ht.1
  let floor := max q c.scales.lo
  have hfloor : 0 < floor := (by exact_mod_cast hq0 : 0 < q).trans_le (le_max_left _ _)
  have hfloor_ge : c.scales.lo ≤ floor := le_max_right _ _
  have hfloor_le : (floor : ℝ) ≤ t := by
    dsimp [floor]
    push_cast
    exact max_le hqt.le htc.1
  let box := c.cell floor
  have hv : box.Valid := AnchoredSamplingIntermediateGapComparison.valid_of_check hc hfloor
  have horiginal {u : ℝ} (hu : box.scales.Holds u) : c.scales.Holds u :=
    ⟨(show (c.scales.lo : ℝ) ≤ floor by exact_mod_cast hfloor_ge).trans hu.1, hu.2⟩
  have hpos : c.scales.lo < c.scales.hi := by
    change ((c.tLo : ℚ) / 102400) < (c.tHi : ℚ) / 102400
    exact div_lt_div_of_pos_right (by exact_mod_cast hnt) (by norm_num)
  have hlt : box.scales.lo < box.scales.hi := by
    change max q c.scales.lo < c.scales.hi
    apply max_lt
    · exact_mod_cast hqt.trans_le htc.2
    · exact hpos
  exact cell_derivative hv hlt
    (fun hu => AnchoredSamplingIntermediateGapComparison.radial_signs hc hfloor (horiginal hu))
    (fun hu huA => AnchoredSamplingIntermediateGapComparison.stationary_signs hc hfloor (horiginal hu) huA)
    (fun hu huA huB hm =>
      AnchoredSamplingIntermediateGapComparison.slope_sign hc hfloor (horiginal hu) huA huB (Cell.scale_mem hv hu).1 hm)
    ha hb ht ⟨hfloor_le, htc.2⟩

private def gridPoint (n : ℕ) : ℝ := (AnchoredSamplingWideGapComparison.endpoint n : ℝ)

private theorem grid_covers {t : ℝ} {n : ℕ} (ht : t ∈ Ico (gridPoint 0) (gridPoint n)) :
    ∃ i < n, t ∈ Icc (gridPoint i) (gridPoint (i + 1)) := by
  induction n with
  | zero => exact False.elim (not_lt_of_ge ht.1 ht.2)
  | succ n ih =>
    by_cases h : t < gridPoint n
    · obtain ⟨i, hi, hit⟩ := ih ⟨ht.1, h⟩
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hit⟩
    · exact ⟨n, Nat.lt_succ_self _, le_of_not_gt h, ht.2.le⟩

private theorem wide_derivative {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (htwide : 99/100 ≤ t) :
    deriv (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)) t < 0 := by
  have hzero : gridPoint 0 = 99/100 := by
    change (↑((12672 + (0 : ℕ)) / 12800 : ℚ) : ℝ) = 99/100
    norm_num
  have hone : gridPoint 128 = 1 := by
    change (↑((12672 + (128 : ℕ)) / 12800 : ℚ) : ℝ) = 1
    norm_num
  obtain ⟨i, hi, hit⟩ := grid_covers (n := 128) ⟨hzero.symm ▸ htwide, hone.symm ▸ ht.2⟩
  have hi' : i < AnchoredSamplingWideGapComparison.rows.length := AnchoredSamplingWideGapComparison.rows_length.symm ▸ hi
  let c := AnchoredSamplingWideGapComparison.rows[i]
  have hc : AnchoredSamplingWideGapComparison.check c = true :=
    (List.all_eq_true.mp AnchoredSamplingWideGapComparison.rows_check) c (List.getElem_mem hi')
  have hidx : c.index = i := AnchoredSamplingWideGapComparison.get_row_index i hi'
  let box := c.cell
  have hbox : box.scales.Holds t := by
    change t ∈ Icc (gridPoint (c.index)) (gridPoint (c.index + 1))
    simpa only [hidx] using hit
  have hlt : box.scales.lo < box.scales.hi := by
    change (12672 + ((c.index : ℕ) : ℚ)) / 12800 <
      (12672 + ((c.index + 1 : ℕ) : ℚ)) / 12800
    simp only [Nat.cast_add, Nat.cast_one]
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  exact cell_derivative (AnchoredSamplingWideGapComparison.valid_of_check hc) hlt
    (fun hu => AnchoredSamplingWideGapComparison.radial_signs hc hu)
    (fun hu hA => AnchoredSamplingWideGapComparison.stationary_signs hc hu hA)
    (fun hu hA hB _ => AnchoredSamplingWideGapComparison.slope_sign hc hu hA hB) ha hb ht hbox

private theorem attained_gap_deriv_neg_of_global_minimizers {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t))
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)) t < 0 := by
  by_cases hw : 99 / 100 ≤ t
  · exact wide_derivative ha hb ht hw
  · have hAll := chain_append AnchoredSamplingLowGapComparison.rows_verified
      (chain_append lowerRows_verified middleRows_verified)
    have hmem : t ∈ Ico ((0 : ℕ) / (102400 : ℝ)) ((101376 : ℕ) / (102400 : ℝ)) := by
      norm_num at ⊢
      exact ⟨ht.1.le, by linarith⟩
    obtain ⟨r, _, hr, hlt, hrt⟩ := chain_covers hAll hmem
    exact middle_cell_derivative hr hlt ha hb ht hrt

/-- The attained coefficient has strictly negative derivative at any interior scale
where both paths select the respective minima throughout a neighborhood. -/
theorem attained_gap_deriv_neg :
    let profile := normalizedCost
    ∀ {a b : ℝ → ℝ} {t : ℝ}, t ∈ Ioo 0 1 →
      (∀ᶠ u in 𝓝 t,
        (a u ∈ Ioo 0 1 ∧ IsMinOn (profile u) (Ioo 0 1) (a u)) ∧
        (b u ∈ Ioo 0 1 ∧ IsMinOn (quadraticGapQuotient (profile u) (a u)) (Ioo 0 1) (b u))) →
      deriv (fun u => quadraticGapQuotient (profile u) (a u) (b u)) t < 0 := by
  dsimp only
  intro a b t ht hlocal
  have hchoices (u : ℝ) : ∃ x y : ℝ, u ∈ Ioc 0 1 →
      (x ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) x) ∧
      (y ∈ Ioo 0 1 ∧ IsMinOn (quadraticGapQuotient (normalizedCost u) x) (Ioo 0 1) y) := by
    by_cases hu : u ∈ Ioc 0 1
    · obtain ⟨U, A, B, _, _, hU, _, _, _, hbranch⟩ := optimizer_analytic_at_positive u hu
      obtain ⟨hA, hB, hminA, hminB⟩ := (hbranch u ⟨hU, hu⟩).1
      exact ⟨A u, B u, fun _ => ⟨⟨hA, hminA⟩, ⟨hB, hminB⟩⟩⟩
    · exact ⟨0, 0, fun h => (hu h).elim⟩
  choose a₀ b₀ hmin using hchoices
  have hglobal := attained_gap_deriv_neg_of_global_minimizers
    (a := a₀) (b := b₀) (fun u hu => (hmin u hu).1) (fun u hu => (hmin u hu).2) ht
  have hagree : (fun u => quadraticGapQuotient (normalizedCost u) (a₀ u) (b₀ u)) =ᶠ[𝓝 t]
      (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht, hlocal] with u hu hopt
    have hu' := Ioo_subset_Ioc_self hu
    obtain ⟨U, A, B, _, _, hU, _, _, _, hbranch⟩ := optimizer_analytic_at_positive u hu'
    have huUnique := (hbranch u ⟨hU, hu'⟩).2.1
    obtain ⟨hA, hB⟩ := huUnique (a u) (b u) hopt.1.1 hopt.2.1 hopt.1.2 hopt.2.2
    have hopt₀ := hmin u hu'
    obtain ⟨hA₀, hB₀⟩ := huUnique (a₀ u) (b₀ u) hopt₀.1.1 hopt₀.2.1 hopt₀.1.2 hopt₀.2.2
    rw [← hA, ← hB, ← hA₀, ← hB₀]
  exact hagree.deriv_eq ▸ hglobal

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapDerivative
