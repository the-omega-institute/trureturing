/- GID: D5/S3/Weil/ZetaTail/TailSubcriticalSectorLower
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/TailSubcriticalSectorLower
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: A bounded subcritical budget leaves a positive normalized sector-time error. -/

import D5.S3.Weil.ZetaTail.TailCriticalJointSites
import D5.S3.Weil.ZetaTail.TailCriticalSitesLower
import Batteries.Tactic.OpenPrivate

/-! The discrete cumulative count controls the mass removed from a short
strict ordinate band around any finite family of proposed sites. -/

namespace D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower

open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
open D5.S3.Weil.ZetaAnalytic.RiemannPoissonDensity (zeroCountingMeasure)
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData (zetaZeroData)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)
open private interval_count_upper from D5.S3.Weil.ZetaTail.TailCriticalSitesLower
open MeasureTheory Filter Set
open scoped ENNReal

private theorem probability_window {u v : ℝ} (hu : 0 < u) :
    referenceLaw.real (Ioc u v) ≤
      (2 / firstLiMass) / u^2 * (Zeta23.Ncount u v : ℝ) := by
  let c := 2 / firstLiMass
  let f := fun x : ℝ => ENNReal.ofReal (c * (1 / (x ^ 2 + 1 / 4)))
  let ν := zeroCountingMeasure zetaZeroData
  have hμ : referenceLaw = (ν.restrict (Ioi 0)).withDensity f := rfl
  have hc : 0 ≤ c := by dsimp [c]; positivity [firstLiMass_pos]
  have hb : 0 ≤ c / u^2 := by positivity
  have hsubset : Ioc u v ⊆ Ioi (0 : ℝ) := fun x hx => hu.trans hx.1
  have hbound : referenceLaw (Ioc u v) ≤
      ENNReal.ofReal (c/u^2) * (Zeta23.Ncount u v : ℝ≥0∞) := by
    rw [hμ, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsubset]
    calc
      _ ≤ ∫⁻ _ in Ioc u v, ENNReal.ofReal (c/u^2) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioc] with x hx
        have hsq : u^2 ≤ x^2 + 1/4 := by
          linarith [pow_le_pow_left₀ hu.le hx.1.le 2]
        apply ENNReal.ofReal_le_ofReal
        rw [div_eq_mul_one_div c]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hsq) hc
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        change ENNReal.ofReal (c/u^2) * zeroCountingMeasure zetaZeroData (Ioc u v) = _
        rw [zeroCountingMeasure, count_on_window]
  have hfinite : ENNReal.ofReal (c/u^2) * (Zeta23.Ncount u v : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  have hreal := ENNReal.toReal_mono hfinite hbound
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb, ENNReal.toReal_natCast] using hreal

private theorem window_mass_uniform :
    ∃ U C : ℝ, 1 < U ∧ 0 < C ∧ ∀ u v, U ≤ u → u ≤ v → v ≤ 2*u →
      referenceLaw.real (Ioc u v) ≤
        C * ((v-u) * Real.log u / u^2 + (Real.log u)^2/u^2) := by
  obtain ⟨U, D, hU, hD, hcount⟩ := interval_count_upper
  let V := max U 2
  let c := 2 / firstLiMass
  let C := max (c / Real.pi) (4 * c * D)
  have hc : 0 < c := by dsimp [c]; positivity [firstLiMass_pos]
  have hC : 0 < C := (div_pos hc Real.pi_pos).trans_le (le_max_left _ _)
  refine ⟨V, C, hU.trans_le (le_max_left _ _), hC, ?_⟩
  intro u v hu huv hv
  have hu' := (le_max_left U (2:ℝ)).trans hu
  have hu2 := (le_max_right U (2:ℝ)).trans hu
  have hu0 : 0 < u := by linarith
  have hl : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlv : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have hlogs : Real.log v ≤ 2*Real.log u := by
    have h := Real.log_le_log (hu0.trans_le huv) hv
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hu0.ne'] at h
    linarith only [h, Real.log_le_log (by norm_num : (0:ℝ) < 2) hu2]
  have hN := hcount u v hu' huv
  refine (probability_window hu0).trans ?_
  change c/u^2 * (Zeta23.Ncount u v : ℝ) ≤ _
  have ha := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlogs (sub_nonneg.mpr huv)) (by positivity : 0 ≤ 2 * Real.pi)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlv hlogs 2) hD
  have hc' : (Zeta23.Ncount u v : ℝ) ≤ (v-u)*Real.log u/Real.pi + 4*D*(Real.log u)^2 := by
    apply hN.trans
    convert add_le_add ha hb using 1
    ring
  calc
    _ ≤ c/u^2 * ((v-u)*Real.log u/Real.pi + 4*D*(Real.log u)^2) :=
      mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = c/Real.pi * ((v-u)*Real.log u/u^2) + (4*c*D) * ((Real.log u)^2/u^2) := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))


private theorem clipped_window_mass :
    ∃ U C : ℝ, 2 ≤ U ∧ 0 < C ∧ ∀ H ≥ U, ∀ r : ℝ, 0 ≤ r → ∀ y : ℝ,
      referenceLaw.real (Ioc (max H (y-r*H)) (min (2*H) (y+r*H))) ≤
        C * (r * Real.log H / H + (Real.log H)^2 / H^2) := by
  obtain ⟨U, C, hU, hC, hwin⟩ := window_mass_uniform
  refine ⟨max U 2, 4*C, le_max_right _ _, by positivity, ?_⟩
  intro H hH r hr y
  let u := max H (y-r*H)
  let v := min (2*H) (y+r*H)
  have hH2 := (le_max_right U (2:ℝ)).trans hH
  have hH0 : 0 < H := by linarith
  have hHu : H ≤ u := le_max_left _ _
  have hv2 : v ≤ 2*H := min_le_left _ _
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  change referenceLaw.real (Ioc u v) ≤ _
  by_cases huv : u ≤ v
  · have hUu := ((le_max_left U (2:ℝ)).trans hH).trans hHu
    have hvu : v ≤ 2*u := by linarith
    have hlogs : Real.log u ≤ 2*Real.log H := by
      have hl := Real.log_le_log (hH0.trans_le hHu) (huv.trans hv2)
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hH0.ne'] at hl
      linarith only [hl, Real.log_le_log (by norm_num : (0:ℝ) < 2) hH2]
    have hlogu := hlogH.trans (Real.log_le_log hH0 hHu)
    have hlen : v-u ≤ 2*r*H := by
      linarith only [min_le_right (2*H) (y+r*H), le_max_right H (y-r*H)]
    have hsq := pow_le_pow_left₀ hH0.le hHu 2
    have hlin : (v-u) * Real.log u / u^2 ≤ (2*r*H) * (2*Real.log H) / H^2 :=
      (div_le_div_of_nonneg_right (mul_le_mul hlen hlogs hlogu (by positivity)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
    have hquad : (Real.log u)^2 / u^2 ≤ (2*Real.log H)^2 / H^2 :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlogu hlogs 2) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
    calc
      _ ≤ C * ((v-u) * Real.log u / u^2 + (Real.log u)^2/u^2) :=
        hwin u v hUu huv hvu
      _ ≤ C * ((2*r*H) * (2*Real.log H) / H^2 + (2*Real.log H)^2/H^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hlin hquad) hC.le
      _ = _ := by field_simp; ring
  · rw [Ioc_eq_empty (fun h => huv h.le), measureReal_empty]
    positivity

open Set MeasureTheory

private theorem inverseSquare_far {x y r : ℝ} (hx : 1 ≤ x) (hx₂ : x ≤ 2)
    (hy : 1 ≤ y) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hgap : r ≤ |x - y|) :
    r / 81 ≤ |x⁻¹ ^ 2 - y⁻¹ ^ 2| := by
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := by linarith
  by_cases hy₃ : y ≤ 3
  · have hid : x⁻¹ ^ 2 - y⁻¹ ^ 2 = (y - x) * (x + y) / (x^2 * y^2) := by
      field_simp [hx₀.ne', hy₀.ne']
      ring
    have hnum : r ≤ |y - x| * (x + y) := by
      rw [abs_sub_comm y x]
      exact hgap.trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
    have hden : x^2 * y^2 ≤ 81 := by
      calc
        _ ≤ (3 : ℝ)^2 * 3^2 := by
          gcongr
          linarith
        _ = _ := by norm_num
    rw [hid, abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + y),
      abs_of_nonneg (by positivity : 0 ≤ x^2 * y^2)]
    exact (div_le_div_of_nonneg_left hr (by positivity) hden).trans
      (div_le_div_of_nonneg_right hnum (by positivity))
  · have h₁ : (1 / 2 : ℝ)^2 ≤ x⁻¹ ^ 2 := by
      apply pow_le_pow_left₀ (by norm_num)
      simpa only [one_div] using inv_anti₀ hx₀ hx₂
    have h₂ : y⁻¹ ^ 2 ≤ (1 / 3 : ℝ)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3) (le_of_not_ge hy₃)
    refine (show r / 81 ≤ x⁻¹ ^ 2 - y⁻¹ ^ 2 by linarith).trans (le_abs_self _)

private theorem sqrt_relative_lower {p q M a : ℝ} (ha : 0 < a)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpM : p ≤ M) (hqM : q ≤ M) :
    |p - q| / (2 * (1 + M)) ≤
      |a * Real.sqrt (1 + p) - a * Real.sqrt (1 + q)| /
        max (a * Real.sqrt (1 + p)) (a * Real.sqrt (1 + q)) := by
  let s := Real.sqrt (1 + p)
  let t := Real.sqrt (1 + q)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hsmax : s ≤ Real.sqrt (1 + M) := Real.sqrt_le_sqrt (by linarith)
  have htmax : t ≤ Real.sqrt (1 + M) := Real.sqrt_le_sqrt (by linarith)
  have hden : (s + t) * max s t ≤ 2 * (1 + M) := by
    calc
      _ ≤ (Real.sqrt (1 + M) + Real.sqrt (1 + M)) * Real.sqrt (1 + M) :=
        mul_le_mul (add_le_add hsmax htmax) (max_le hsmax htmax) (le_max_of_le_left hs.le)
          (by positivity)
      _ = _ := by rw [← two_mul, mul_assoc, Real.mul_self_sqrt (by linarith)]
  have hdiff : p - q = (s - t) * (s + t) := by
    rw [mul_comm, ← sq_sub_sq]
    dsimp [s, t]
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  change _ ≤ |a * s - a * t| / max (a * s) (a * t)
  rw [← mul_sub, abs_mul, abs_of_pos ha, ← mul_max_of_nonneg _ _ ha.le, mul_div_mul_left _ _ ha.ne']
  calc
    _ ≤ |p - q| / ((s + t) * max s t) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (add_pos hs ht) (hs.trans_le (le_max_left _ _))) hden
    _ = _ := by
      rw [hdiff, abs_mul, abs_of_pos (add_pos hs ht), mul_comm (s + t), mul_div_mul_right _ _ (add_pos hs ht).ne']


open private sectorCost sectorTime from D5.S3.Weil.ZetaTail.TailCriticalJointSites

private theorem sectorCost_outside_window {H x y r a B : ℝ}
    (hH : 1 ≤ H) (hx : x ∈ Ioc H (2*H)) (hy : H ≤ y)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (ha : 0 < a)
    (hfar : x ∉ Ioc (max H (y-r*H)) (min (2*H) (y+r*H))) :
    (B^2 / (162*(1+B^2))) * r / H^2 ≤ sectorCost a B x y := by
  have hH₀ : 0 < H := by linarith
  have hx₀ : 0 < x := hH₀.trans hx.1
  have hy₀ : 0 < y := hH₀.trans_le hy
  have hgap : r*H ≤ |x-y| := by
    by_contra! h
    have habs := abs_lt.mp h
    apply hfar
    exact ⟨max_lt hx.1 (by linarith only [habs.1]), le_min hx.2 (by linarith only [habs.2])⟩
  have hratio : r ≤ |x/H - y/H| := by
    rw [← sub_div, abs_div, abs_of_pos hH₀]
    exact (le_div_iff₀ hH₀).mpr hgap
  have hdiff := inverseSquare_far
    ((le_div_iff₀ hH₀).mpr (by simpa using hx.1.le))
    ((div_le_iff₀ hH₀).mpr hx.2)
    ((le_div_iff₀ hH₀).mpr (by simpa using hy)) hr hr₁ hratio
  have hinv (z : ℝ) : (z/H)⁻¹^2 = H^2 * z⁻¹^2 := by rw [inv_div, div_pow, div_eq_mul_inv, inv_pow]
  simp only [hinv, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg H)] at hdiff
  have hscaled : r / (81 * H^2) ≤ |x⁻¹^2 - y⁻¹^2| := by
    rw [← div_div]
    apply (div_le_iff₀ (by positivity : 0 < H^2)).mpr
    simpa only [mul_comm (H^2)] using hdiff
  have hdom (z : ℝ) (hz : H ≤ z) : B^2 * z⁻¹^2 ≤ B^2 := by
    have hz₀ := hH₀.trans_le hz
    have hi : z⁻¹ ≤ 1 := by
      simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1) (hH.trans hz)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hz₀.le) hi 2)
      (sq_nonneg B)).trans_eq (by ring)
  unfold sectorCost sectorTime
  have hsector := sqrt_relative_lower (p := B^2 * x⁻¹^2) (q := B^2 * y⁻¹^2)
    (M := B^2) ha (by positivity) (by positivity) (hdom x hx.1.le) (hdom y hy)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg B)] at hsector
  calc
    _ = B^2 * (r / (81 * H^2)) / (2 * (1 + B^2)) := by
      field_simp
      ring
    _ ≤ _ := le_trans (by gcongr) hsector

open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass (referenceLaw_strictMass_twoTerms)
open private strict_mass_comparable from D5.S3.Weil.ZetaTail.TailAnchorDistortion
open private tail_integrable_and_finite from D5.S3.Weil.ZetaTail.TailFiniteSites
open Filter MeasureTheory Set

private theorem core_mass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop,
    c * (Real.log H / H) ≤ referenceLaw.real (Ioc H (2 * H)) := by
  let K := Real.pi * firstLiMass
  have hK : 0 < K := mul_pos Real.pi_pos firstLiMass_pos
  let m := fun u : ℝ => referenceLaw.real (Ioi u)
  have hmass := strict_mass_comparable m K hK referenceLaw_strictMass_twoTerms
  have hscale : Tendsto (fun H : ℝ => 2 * H) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (r := (2 : ℝ)) (by norm_num)).mpr tendsto_id
  refine ⟨1 / (16 * K), by positivity, ?_⟩
  filter_upwards [hmass, hscale.eventually hmass,
    tail_integrable_and_finite 3 (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop (10 * Real.log (2 : ℝ))]
    with H hH h2H htail hlog
  have hHp := zero_lt_one.trans hH.1
  have hlog₂ : Real.log (2 * H) ≤ (11 / 10 : ℝ) * Real.log H := by
    rw [Real.log_mul (by norm_num) hHp.ne']
    linarith
  have h2mass : m (2 * H) ≤ (11 / 16 : ℝ) * (Real.log H / (K * H)) := by
    calc
      m (2 * H) ≤ (5 / 4) * (Real.log (2 * H) / (K * (2 * H))) := h2H.2.2
      _ ≤ (5 / 4) * (((11 / 10) * Real.log H) / (K * (2 * H))) := by gcongr
      _ = _ := by ring
  have hs : Ioc H (2 * H) ∪ Ioi (2 * H) = Ioi H :=
    Ioc_union_Ioi_eq_Ioi (by linarith)
  let : IsFiniteMeasure (referenceLaw.restrict (Ioi H)) := htail.2
  have htop (s : Set ℝ) (hsubset : s ⊆ Ioi H) : referenceLaw s ≠ ⊤ := by
    have hfinite : referenceLaw (Ioi H) ≠ ⊤ := by
      simpa only [Measure.restrict_apply_univ] using measure_ne_top (referenceLaw.restrict (Ioi H)) univ
    exact ne_top_of_le_ne_top hfinite (measure_mono hsubset)
  have hsplit := measureReal_union (μ := referenceLaw)
    (Ioc_disjoint_Ioi_same (a := H) (b := 2 * H)) measurableSet_Ioi
    (htop _ Ioc_subset_Ioi_self) (htop _ (fun x hx => (show H ≤ 2 * H by linarith).trans_lt hx))
  rw [hs] at hsplit
  change m H = referenceLaw.real (Ioc H (2 * H)) + m (2 * H) at hsplit
  calc
    _ = (1 / 16 : ℝ) * (Real.log H / (K * H)) := by ring
    _ ≤ _ := by linarith only [hH.2.1, h2mass, hsplit]

open private uncovered_mass residual_cost from D5.S3.Weil.ZetaTail.TailCriticalSitesLower

private theorem sector_lower_at_cutoff :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ᶠ H : ℝ in atTop,
      ∀ (n : ℕ), ((n : ℝ)+1)*Real.log H/H ≤ η →
      ∀ (a B : ℝ), 0 < a →
      ∀ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q →
        (∀ x, Q x ∈ sites) → (∀ x ∈ sites, H ≤ x) → sites.card ≤ n →
          let k := (B^2/(162*(1+B^2)))
          c*k * Real.log H / (H^3 * ((n : ℝ)+1)) ≤ ∫ x in Ioi H, sectorCost a B x (Q x) ∂referenceLaw := by
  obtain ⟨c, hc, hcore⟩ := core_mass
  obtain ⟨U, C, hU, hC, hwin⟩ := clipped_window_mass
  let η := min 1 (c / (4*C))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨c*η/2, η, by positivity, hη, ?_⟩
  filter_upwards [hcore, eventually_ge_atTop U, tail_integrable_and_finite 3 (by norm_num)]
    with H hcore hHU htail
  intro n hn a B ha Q sites hQ hvalues hsites hcount
  dsimp only
  let m := (n : ℝ) + 1
  let r := η/m
  let t := Real.log H/H
  let core := Ioc H (2*H)
  let win := fun y : ℝ => Ioc (max H (y-r*H)) (min (2*H) (y+r*H))
  let R := core \ ⋃ y ∈ sites, win y
  let k := B^2/(162*(1+B^2))
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hH1) hH0.le
  have hm : 0 < m := by dsimp [m]; positivity
  have hm1 : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hr : 0 < r := div_pos hη hm
  have hr1 : r ≤ 1 := (div_le_one hm).mpr ((min_le_left _ _).trans hm1)
  have hηC : 4*C*η ≤ c := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right 1 (c/(4*C)))
    linarith only [h]
  let : IsFiniteMeasure (referenceLaw.restrict (Ioi H)) := htail.2
  have hfinite : referenceLaw (Ioi H) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (referenceLaw.restrict (Ioi H)) univ
  have htop {s : Set ℝ} (hs : s ⊆ Ioi H) : referenceLaw s ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (measure_mono hs)
  have hCoreSubset : core ⊆ Ioi H := Ioc_subset_Ioi_self
  have hWinSubset (y : ℝ) : win y ⊆ Ioi H :=
    fun _ hx => (le_max_left _ _).trans_lt hx.1
  have hcore' : ENNReal.ofReal (c*t) ≤ referenceLaw core := by
    rw [← ENNReal.ofReal_toReal (htop hCoreSubset)]
    exact ENNReal.ofReal_le_ofReal hcore
  have hwin' (y : ℝ) : referenceLaw (win y) ≤ ENNReal.ofReal (C*(r*t+t^2)) := by
    rw [← ENNReal.ofReal_toReal (htop (hWinSubset y))]
    apply ENNReal.ofReal_le_ofReal
    have hbound := hwin H hHU r hr.le y
    change referenceLaw.real (win y) ≤ _
    have he : C*(r*t+t^2) = C*(r*Real.log H/H+(Real.log H)^2/H^2) := by
      dsimp [t]
      ring
    rw [he]
    exact hbound
  have hn' : m*t ≤ η := by
    dsimp [t, m]
    rwa [← mul_div_assoc]
  have hsites' : (sites.card : ℝ) ≤ m := by
    dsimp [m]
    exact (Nat.cast_le.mpr hcount).trans (by linarith)
  have hrm : m*r = η := by dsimp [r]; field_simp
  have hcover : (sites.card : ℝ) * (C*(r*t+t^2)) ≤ (c*t)/2 := by
    calc
      _ ≤ m*(C*(r*t+t^2)) := mul_le_mul_of_nonneg_right hsites' (by positivity)
      _ = C*t*(m*r + m*t) := by ring
      _ ≤ C*t*(η+η) := by rw [hrm]; gcongr
      _ = (4*C*η)*t/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hηC ht) (by norm_num)
  have hmR : ENNReal.ofReal (c*t/2) ≤ referenceLaw R :=
    uncovered_mass referenceLaw core sites win (by positivity) hcore' (fun y _ => hwin' y) hcover
  have hRsub : R ⊆ Ioi H := fun _ hx => hCoreSubset hx.1
  have hmRreal : c*t/2 ≤ referenceLaw.real R := by
    have hlo := ENNReal.toReal_mono (htop hRsub) hmR
    simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ c*t/2)] using hlo
  have hR : MeasurableSet R := measurableSet_Ioc.diff
    (MeasurableSet.biUnion sites.countable_toSet (fun _ _ => measurableSet_Ioc))
  let f := fun x => sectorCost a B x (Q x)
  have hf : Measurable f := by
    unfold f sectorCost sectorTime
    fun_prop
  have hnonneg (x : ℝ) : 0 ≤ f x := by
    unfold f sectorCost sectorTime
    positivity
  have hbounded (x : ℝ) : f x ≤ 1 := by
    let u := sectorTime a B x
    let v := sectorTime a B (Q x)
    have hu : 0 < u := by dsimp [u, sectorTime]; positivity
    have hv : 0 < v := by dsimp [v, sectorTime]; positivity
    apply (div_le_one (hu.trans_le (le_max_left u v))).mpr
    exact abs_le.mpr ⟨by linarith [le_max_right u v], by linarith [le_max_left u v]⟩
  have hInt : IntegrableOn f (Ioi H) referenceLaw := by
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hnonneg x)]; exact hbounded x
  have hfar (x : ℝ) (hx : x ∈ R) : k*r/H^2 ≤ f x := by
    exact sectorCost_outside_window hH1 hx.1 (hsites _ (hvalues x)) hr.le hr1 ha
      (fun hmem => hx.2 (mem_iUnion.2 ⟨Q x, mem_iUnion.2 ⟨hvalues x, hmem⟩⟩))
  let : IsFiniteMeasure (referenceLaw.restrict R) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hRsub le_rfl)
  have hmono : k*r/H^2 * referenceLaw.real R ≤ ∫ x in R, f x ∂referenceLaw := by
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using
      setIntegral_mono_on (integrable_const (k*r/H^2)) (hInt.mono_set hRsub) hR hfar
  calc
    _ = k*r/H^2 * (c*t/2) := by
      change c*η/2*k*Real.log H/(H^3*m) = k*(η/m)/H^2*(c*(Real.log H/H)/2)
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmRreal (by positivity)).trans
      (hmono.trans (setIntegral_mono_set hInt (ae_of_all _ hnonneg) hRsub.eventuallyLE))

open scoped Topology

private theorem bounded_budget_remainder {κ K η : ℝ} (hκ₀ : 1/4 < κ)
    (hκ₁ : κ < 1/3) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
      (n : ℝ) ≤ K * (Real.exp ((1-3*κ)*L) * L^2) →
      (n : ℝ)+1 ≤ (K+1) * (Real.exp ((1-3*κ)*L) * L^2) ∧
      ((n : ℝ)+1)*Real.log (Real.exp (κ*L))/Real.exp (κ*L) ≤ η := by
  have hrate : 0 < 4*κ-1 := by linarith
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (4*κ-1) hrate).const_mul ((K+1)*κ)
  rw [mul_zero] at hlim
  filter_upwards [eventually_ge_atTop (1:ℝ), hlim.eventually_lt_const hη] with L hL hdecay
  intro n hn
  have hL0 : 0 ≤ L := by linarith
  have hb : 1 ≤ Real.exp ((1-3*κ)*L) * L^2 := by
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (mul_nonneg (by linarith) hL0)) (one_le_pow₀ hL)
  have hn' : (n : ℝ)+1 ≤ (K+1) * (Real.exp ((1-3*κ)*L) * L^2) := by
    rw [add_mul, one_mul]
    linarith only [hn, hb]
  refine ⟨hn', ?_⟩
  have hκL : 0 ≤ κ*L := by positivity
  rw [Real.log_exp]
  calc
    _ ≤ (K+1)*(Real.exp ((1-3*κ)*L)*L^2)*(κ*L)/Real.exp (κ*L) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn' hκL) (by positivity)
    _ = ((K+1)*κ)*(L^(3:ℝ)*Real.exp (-(4*κ-1)*L)) := by
      rw [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
      have hex : Real.exp ((1-3*κ)*L) / Real.exp (κ*L) = Real.exp (-(4*κ-1)*L) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [← hex]
      ring
    _ ≤ _ := hdecay.le


/-- A fixed budget multiple below the critical cutoff leaves a positive
normalized relative sector-time distortion. -/
theorem referenceLaw_tail_subcritical_sector_lower {κ K a B : ℝ} (hκ₀ : 1/4 < κ)
    (hκ₁ : κ < 1/3) (hK : 0 < K) (ha : 0 < a) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ n : ℕ, (n : ℝ) ≤ K*(Real.exp ((1-3*κ)*L)*L^2) →
      ∀ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q →
        (∀ x, Q x ∈ sites) → (∀ x ∈ sites, Real.exp (κ*L) ≤ x) →
        sites.card ≤ n →
          let w := fun u : ℝ => a * Real.sqrt (1 + B^2 * u⁻¹ ^ 2)
          C * Real.exp (-L) / L ≤ ∫ x in Ioi (Real.exp (κ*L)),
            |w x - w (Q x)| / max (w x) (w (Q x)) ∂referenceLaw := by
  obtain ⟨c, η, hc, hη, hcut⟩ := sector_lower_at_cutoff
  let k := B^2/(162*(1+B^2))
  have hκ : 0 < κ := by linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hK1 : 0 < K+1 := by linarith
  refine ⟨c*k*κ/(K+1), by positivity, ?_⟩
  have hH : Tendsto (fun L : ℝ => Real.exp (κ*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hκ).mpr tendsto_id)
  filter_upwards [hH.eventually hcut, bounded_budget_remainder (K := K) hκ₀ hκ₁ hη,
    eventually_ge_atTop (1:ℝ)] with L hcut' hrem hL
  intro n hn Q sites hQ hvalues hsites hcard
  obtain ⟨hcount, hsmall⟩ := hrem n hn
  have hbound := hcut' n hsmall a B ha Q sites hQ hvalues hsites hcard
  dsimp only at hbound
  have hL0 : 0 < L := by linarith
  have hExp : Real.exp (κ*L)^3 * Real.exp ((1-3*κ)*L) = Real.exp L := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hden : Real.exp (κ*L)^3 * ((n : ℝ)+1) ≤ (K+1)*Real.exp L*L^2 := by
    refine (mul_le_mul_of_nonneg_left hcount (by positivity)).trans_eq ?_
    calc
      _ = (K+1)*(Real.exp (κ*L)^3 * Real.exp ((1-3*κ)*L))*L^2 := by ring
      _ = _ := by rw [hExp]
  change _ ≤ ∫ x in Ioi (Real.exp (κ*L)), sectorCost a B x (Q x) ∂referenceLaw
  refine le_trans ?_ hbound
  rw [Real.log_exp]
  calc
    _ = (c*k*(κ*L))/((K+1)*Real.exp L*L^2) := by
      rw [Real.exp_neg]
      field_simp [hL0.ne', hK1.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower
