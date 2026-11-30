/- GID: D5/S3/Observer/Hilbert/NymanPowerPhase
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanPowerPhase
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: The unique minimizing phase pi gives the sharp power-supported Nyman bound for integer bases at least 289. -/

import D5.S3.Observer.Hilbert.NymanPowerSymbol
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-! First-harmonic dominance for the power-supported Nyman synthesis symbol. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanPowerPhase

open Set MeasureTheory
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open D5.S3.Observer.Hilbert.NymanPowerSymbol
open scoped Interval

private theorem abs_sin_nat_mul_le (n : ℕ) (x : ℝ) :
    |Real.sin ((n : ℝ) * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by rw [add_mul, one_mul]; exact add_le_add ih le_rfl)

private theorem one_sub_cos_nat_mul_le (n : ℕ) (x : ℝ) :
    1 - Real.cos ((n : ℝ) * x) ≤ (n : ℝ)^2 * (1 - Real.cos x) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_nat_mul_le n (x / 2)) 2
  rw [sq_abs, mul_pow, sq_abs] at h
  have hcos (y : ℝ) : 1 - Real.cos y = 2 * Real.sin (y / 2)^2 := by
    have hdouble := Real.cos_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring] at hdouble
    linarith [Real.sin_sq_add_cos_sq (y / 2)]
  rw [hcos ((n : ℝ) * x), hcos x, show (n : ℝ) * x / 2 = n * (x/2) by ring]
  calc
    _ ≤ 2 * ((n : ℝ)^2 * Real.sin (x / 2)^2) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring


private theorem power_phase_threshold (p L : ℝ) (hp : 289 ≤ p) (hL : 0 ≤ L) :
    8 * (1 + L) / (p - 8) < (1 + L) / (2 * Real.sqrt p) := by
  have hp0 : 0 ≤ p := by linarith
  have hsqrt : 17 ≤ Real.sqrt p := by
    calc
      17 = Real.sqrt 289 := by
        rw [show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17)]
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hp
  have hgap : 16 * Real.sqrt p < p - 8 := by
    have hsq := Real.sq_sqrt hp0
    have hprod := mul_nonneg (sub_nonneg.mpr hsqrt) (show 0 ≤ Real.sqrt p + 1 by positivity)
    nlinarith
  have hpos : 0 < 2 * Real.sqrt p := by positivity
  have hd : 0 < p - 8 := by linarith
  rw [div_lt_div_iff₀ hd hpos]
  have hmul := mul_lt_mul_of_pos_left hgap (show 0 < 1 + L by positivity)
  nlinarith


private theorem even_tail_control (p L : ℝ) (hp : 8 < p) (hL : 0 ≤ L) (c : ℕ → ℝ)
    (hnonneg : ∀ j, 0 ≤ c j)
    (hbound : ∀ j : ℕ, c (2 * (j + 1)) ≤ p⁻¹ ^ (j + 1) * (2 + 2 * ((j : ℝ) + 1) * L)) :
    (∑' j : ℕ, (2 * ((j : ℝ) + 1)) ^ 2 * c (2 * (j + 1))) ≤ 8 * (1 + L) / (p - 8) ∧
    Summable (fun j : ℕ => (2 * ((j : ℝ) + 1)) ^ 2 * c (2 * (j + 1))) := by
  let major (j : ℕ) := (8 * (1 + L) / p) * (8 / p) ^ j
  have hp0 : 0 < p := by linarith
  have h8 : (8 : ℝ) / p < 1 := (div_lt_one hp0).mpr hp
  have hsum : Summable major :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ (8 : ℝ) / p) h8).mul_left _
  have hnat (j : ℕ) : (j : ℝ) + 1 ≤ 2 ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show (0 : ℝ) ≤ j by positivity]
  have hterm (j : ℕ) : (2 * ((j : ℝ) + 1)) ^ 2 * c (2 * (j + 1)) ≤ major j := by
    have hcube := pow_le_pow_left₀ (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity) (hnat j) 3
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (2 : ℝ)^3 = 8 by norm_num] at hcube
    have hLterm : (2 : ℝ) + 2 * ((j : ℝ) + 1) * L ≤ 2 * ((j : ℝ) + 1) * (1 + L) := by
      nlinarith [show (0 : ℝ) ≤ j by positivity]
    calc
      _ ≤ (2 * ((j : ℝ) + 1)) ^ 2 * (p⁻¹ ^ (j + 1) *
          (2 + 2 * ((j : ℝ) + 1) * L)) :=
        mul_le_mul_of_nonneg_left (hbound j) (sq_nonneg _)
      _ ≤ (2 * ((j : ℝ) + 1)) ^ 2 * (p⁻¹ ^ (j + 1) * (2 * ((j : ℝ) + 1) * (1 + L))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hLterm (by positivity)) (sq_nonneg _)
      _ = ((j : ℝ) + 1)^3 * (8 * (1 + L) * p⁻¹ ^ (j + 1)) := by ring
      _ ≤ (8 : ℝ)^j * (8 * (1 + L) * p⁻¹ ^ (j + 1)) :=
        mul_le_mul_of_nonneg_right hcube (by positivity)
      _ = major j := by
        simp only [major, pow_succ, div_eq_mul_inv, mul_pow]
        ring
  have htail := hsum.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (hnonneg _)) hterm
  refine ⟨?_, htail⟩
  calc
    _ ≤ ∑' j, major j := htail.tsum_le_tsum hterm hsum
    _ = _ := by
      simp only [major, tsum_mul_left, tsum_geometric_of_lt_one (by positivity : 0 ≤ (8 : ℝ) / p) h8]
      have hd : p - 8 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
      field_simp


set_option maxHeartbeats 600000 in
private theorem cosine_gap_at_pi (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hs : Summable c)
    (heven : Summable (fun j : ℕ => (2 * ((j : ℝ) + 1)) ^ 2 * c (2 * (j + 1)))) (x : ℝ) :
    (c 1 - ∑' j : ℕ, (2 * ((j : ℝ) + 1)) ^ 2 * c (2 * (j + 1))) *
        (1 - Real.cos x) ≤
      ∑' n : ℕ, c n * (Real.cos ((n : ℝ) * (x + Real.pi)) - Real.cos ((n : ℝ) * Real.pi)) := by
  let d (n : ℕ) := c n *
    (Real.cos ((n : ℝ) * (x + Real.pi)) - Real.cos ((n : ℝ) * Real.pi))
  have hd : Summable d := by
    apply (hs.mul_left 2).of_norm_bounded
    intro n
    rw [show ‖d n‖ = c n *
        |Real.cos ((n : ℝ) * (x + Real.pi)) - Real.cos ((n : ℝ) * Real.pi)| by
      simp [d, abs_of_nonneg (hc n)] ]
    have hcos : |Real.cos ((n : ℝ) * (x + Real.pi)) - Real.cos ((n : ℝ) * Real.pi)| ≤ 2 := by
      calc
        _ ≤ |Real.cos ((n : ℝ) * (x + Real.pi))| + |Real.cos ((n : ℝ) * Real.pi)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    exact (mul_le_mul_of_nonneg_left hcos (hc n)).trans_eq (mul_comm _ _)
  have hsE : Summable (fun j : ℕ => d (2 * j)) :=
    hd.comp_injective (i := fun j : ℕ => 2 * j) (by intro a b h; change 2*a = 2*b at h; omega)
  have hsO : Summable (fun j : ℕ => d (2 * j + 1)) :=
    hd.comp_injective (i := fun j : ℕ => 2 * j + 1) (by intro a b h; change 2*a+1 = 2*b+1 at h; omega)
  have hsE' := (summable_nat_add_iff 1).mpr hsE
  have hsO' := (summable_nat_add_iff 1).mpr hsO
  have hsplit : (∑' n, d n) = (∑' j : ℕ, d (2 * j)) + (∑' j : ℕ, d (2 * j + 1)) :=
    (tsum_even_add_odd hsE hsO).symm
  have hdelta (n : ℕ) : d n = c n * ((-1 : ℝ)^n * (Real.cos ((n : ℝ) * x) - 1)) := by
    unfold d
    rw [mul_add, Real.cos_add_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  have hE (j : ℕ) : d (2 * j) = c (2 * j) * (Real.cos ((↑(2 * j) : ℝ) * x) - 1) := by
    rw [hdelta, pow_mul]
    norm_num
  have hO (j : ℕ) : d (2 * j + 1) = c (2 * j + 1) * (1 - Real.cos ((↑(2 * j + 1) : ℝ) * x)) := by
    rw [hdelta, pow_add, pow_mul]
    norm_num
  have hOdd : c 1 * (1 - Real.cos x) ≤ ∑' j : ℕ, d (2 * j + 1) := by
    rw [tsum_eq_zero_add' hsO']
    have hhead : d (2 * 0 + 1) = c 1 * (1 - Real.cos x) := by
      simpa only [mul_zero, zero_add, Nat.cast_one, one_mul] using hO 0
    rw [hhead]
    apply le_add_of_nonneg_right
    apply tsum_nonneg
    intro j
    rw [hO]
    exact mul_nonneg (hc _) (sub_nonneg.mpr (Real.cos_le_one _))
  have hEven : -(∑' j : ℕ, (2 * ((j : ℝ) + 1)) ^ 2 * c (2 * (j + 1))) *
      (1 - Real.cos x) ≤ ∑' j : ℕ, d (2 * j) := by
    have hsplitE : (∑' j : ℕ, d (2 * j)) = d (2 * 0) + ∑' j : ℕ, d (2 * (j + 1)) :=
      tsum_eq_zero_add' (f := fun j : ℕ => d (2 * j)) hsE'
    have hhead : d (2 * 0) = 0 := by rw [hE]; norm_num
    rw [hsplitE, hhead, zero_add, neg_mul, ← tsum_mul_right, ← tsum_neg]
    refine (heven.mul_right (1 - Real.cos x)).neg.tsum_le_tsum ?_ hsE'
    intro j
    rw [hE]
    have hcos := one_sub_cos_nat_mul_le (2 * (j + 1)) x
    push_cast at hcos ⊢
    have hmul := mul_le_mul_of_nonneg_left hcos (hc (2 * (j + 1)))
    ring_nf at hmul ⊢
    linarith only [hmul]
  change _ ≤ ∑' n, d n
  rw [hsplit, sub_mul]
  linarith only [hOdd, hEven]

private noncomputable def density (p : ℕ) (t : ℝ) : ℝ :=
  Int.fract t * Int.fract ((p : ℝ)⁻¹ * t) / t ^ 2

private theorem density_nonneg (p : ℕ) (t : ℝ) : 0 ≤ density p t :=
  div_nonneg (mul_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _)) (sq_nonneg _)

private theorem density_reciprocal (p : ℕ) {t : ℝ} (ht0 : 0 < t) (htp : t < p) :
    density p t = (p : ℝ)⁻¹ * (Int.fract t / t) := by
  have hp : 0 < (p : ℝ) := ht0.trans htp
  have hfract : Int.fract ((p : ℝ)⁻¹ * t) = (p : ℝ)⁻¹ * t := by
    refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
    rw [inv_mul_eq_div, div_lt_one hp]
    exact htp
  rw [density, hfract]
  field_simp

private theorem density_unit (p : ℕ) (hp : 1 ≤ p) :
    (∫ t in Ioo (0 : ℝ) 1, density p t) = (p : ℝ)⁻¹ := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (p : ℝ)⁻¹) ?_]
  · simp
  · intro t ht
    have ht' : t < p := ht.2.trans_le hp'
    rw [density_reciprocal p ht.1 ht', Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩,
      div_self ht.1.ne', mul_one]

private theorem density_cell (p n : ℕ) (hn : 1 ≤ n) (hnp : n < p)
    (hint : IntegrableOn (density p) (Ioi (0 : ℝ))) :
    (p : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹ / 2 ≤
      ∫ t in (n : ℝ)..(n + 1 : ℝ), density p t := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hnp' : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
  have hends : (n : ℝ) ≤ n + 1 := by linarith
  let g (t : ℝ) := ((p : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹) * (t - n)
  have hg : IntervalIntegrable g volume n (n + 1 : ℝ) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsplit (t : ℝ) (ht : t ∈ Ioo (n : ℝ) (n + 1 : ℝ)) : g t ≤ density p t := by
    have ht0 := hn0.trans ht.1
    have hfract : Int.fract t = t - (n : ℝ) := by
      rw [← Int.fract_sub_natCast, Int.fract_eq_self]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [density_reciprocal p ht0 (ht.2.trans_le hnp'), hfract]
    have h_inv : (n + 1 : ℝ)⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 ht.2.le
    unfold g
    rw [mul_assoc, div_eq_mul_inv, mul_comm (t - (n : ℝ)) _]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_inv (sub_nonneg.mpr ht.1.le))
      (by positivity)
  have hf : IntegrableOn (density p) (Ioo (n : ℝ) (n + 1 : ℝ)) :=
    hint.mono_set (fun _ hx => hn0.trans hx.1)
  have hg' : IntegrableOn g (Ioo (n : ℝ) (n + 1 : ℝ)) :=
    hg.1.mono_set Ioo_subset_Ioc_self
  have hcalc : (∫ t in (n : ℝ)..(n + 1 : ℝ), g t) =
      (p : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹ / 2 := by
    simp only [g, intervalIntegral.integral_const_mul]
    have hid : IntervalIntegrable (fun t : ℝ => t) volume n (n + 1 : ℝ) := continuous_id.intervalIntegrable _ _
    have hconst : IntervalIntegrable (fun _ : ℝ => (n : ℝ)) volume n (n + 1 : ℝ) := continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hid hconst,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [← hcalc, intervalIntegral.integral_of_le hends, intervalIntegral.integral_of_le hends,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_on hg' hf measurableSet_Ioo hsplit


private theorem density_integrable (p : ℕ) :
    IntegrableOn (density p) (Ioi (0 : ℝ)) := by
  have hm : Measurable (density p) := by
    unfold density
    fun_prop
  have hc : IntervalIntegrable (fun _ : ℝ => (p : ℝ)⁻¹) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hfront : IntegrableOn (density p) (Ioc (0 : ℝ) 1) := by
    refine hc.1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (density_nonneg p t), density]
    have hfract (u : ℝ) (hu : 0 ≤ u) : Int.fract u ≤ u := by
      have hfloor : (0 : ℝ) ≤ (⌊u⌋ : ℤ) := by exact_mod_cast (Int.floor_nonneg.mpr hu)
      exact sub_le_self _ hfloor
    apply (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr
    calc
      _ ≤ t * ((p : ℝ)⁻¹ * t) :=
        mul_le_mul (hfract t ht.1.le) (hfract _ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) ht.1.le))
          (Int.fract_nonneg _) ht.1.le
      _ = _ := by ring
  have htail : IntegrableOn (density p) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := (zero_lt_one : (0 : ℝ) < 1).trans ht
    rw [Real.norm_of_nonneg (density_nonneg p t), density, Real.rpow_neg ht0.le, Real.rpow_two,
      ← one_div]
    have hnum : Int.fract t * Int.fract ((p : ℝ)⁻¹ * t) ≤ (1 : ℝ) := by
      simpa only [one_mul] using mul_le_mul (Int.fract_lt_one t).le
        (Int.fract_lt_one ((p : ℝ)⁻¹ * t)).le (Int.fract_nonneg _) zero_le_one
    simpa only [one_div] using div_le_div_of_nonneg_right hnum (sq_nonneg t)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hfront.union htail

private theorem density_mid (p n : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p) :
    (p : ℝ)⁻¹ * ((harmonic n : ℝ) - 1) / 2 ≤ ∫ t in (1 : ℝ)..(n : ℝ), density p t := by
  have hI {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (density p) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((density_integrable p).mono_set fun _ hx => ha.trans hx.1)
  induction n, hn using Nat.le_induction with
  | base => simp [harmonic]
  | succ n hn ih =>
    have hmid := ih (Nat.le_of_succ_le hnp)
    have hcell := density_cell p n hn hnp (density_integrable p)
    have hI₁ : IntervalIntegrable (density p) volume 1 (n : ℝ) :=
      hI zero_lt_one (by exact_mod_cast hn)
    have hI₂ : IntervalIntegrable (density p) volume (n : ℝ) ((n : ℝ) + 1) :=
      hI (by exact_mod_cast (zero_lt_one.trans_le hn)) (by linarith)
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
    linarith only [hmid, hcell]

private theorem reciprocal_density_lower (p : ℕ) (hp : 1 ≤ p) :
    (1 + Real.log p) / (2 * p) ≤ ∫ t in Ioi (0 : ℝ), density p t := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p : ℝ) := zero_lt_one.trans_le hp'
  have hint := density_integrable p
  have hf : IntegrableOn (density p) (Ioc (0 : ℝ) 1) := hint.mono_set Ioc_subset_Ioi_self
  have hm : IntegrableOn (density p) (Ioc (1 : ℝ) (p : ℝ)) :=
    hint.mono_set (fun _ hx => zero_lt_one.trans hx.1)
  have hunion : Disjoint (Ioc (0 : ℝ) 1) (Ioc (1 : ℝ) (p : ℝ)) := by
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1
  have hlog : Real.log p ≤ (harmonic p : ℝ) := by
    simpa using log_le_harmonic_floor (p : ℝ) hpos.le
  calc
    _ = (p : ℝ)⁻¹ + (p : ℝ)⁻¹ * (Real.log p - 1) / 2 := by field_simp; ring
    _ ≤ (p : ℝ)⁻¹ + (p : ℝ)⁻¹ * ((harmonic p : ℝ) - 1) / 2 := by
      gcongr
    _ ≤ (∫ t in Ioc (0 : ℝ) 1, density p t) + (∫ t in Ioc (1 : ℝ) (p : ℝ), density p t) := by
      rw [integral_Ioc_eq_integral_Ioo, density_unit p hp, ← intervalIntegral.integral_of_le hp']
      exact add_le_add_right (density_mid p p hp le_rfl) _
    _ = ∫ t in Ioc (0 : ℝ) (p : ℝ), density p t := by
      rw [← setIntegral_union hunion measurableSet_Ioc hf hm, Ioc_union_Ioc_eq_Ioc zero_le_one hp']
    _ ≤ _ := setIntegral_mono_set hint
      (Filter.Eventually.of_forall (density_nonneg p)) Ioc_subset_Ioi_self.eventuallySubset

private theorem phase_powerCoeff_one_lower (p : ℕ) (hp : 1 ≤ p) :
    (1 + Real.log p) / (2 * Real.sqrt p) ≤ powerCoeff p 1 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp'
  have hr : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  unfold powerCoeff
  rw [pow_one]
  have hl := mul_le_mul_of_nonneg_left (reciprocal_density_lower p hp) hr.le
  change Real.sqrt (p : ℝ) * ((1 + Real.log p) / (2 * p)) ≤
    Real.sqrt (p : ℝ) * autocorrelation ((p : ℝ)⁻¹) at hl
  convert hl using 1
  field_simp
  linarith only [Real.sq_sqrt hp0.le]

private theorem phase_symbol_diff (p : ℕ) (hp : 2 ≤ p) (x : ℝ) :
    (∑' n : ℕ, powerCoeff p n *
      (Real.cos ((n : ℝ) * (x + Real.pi)) - Real.cos ((n : ℝ) * Real.pi))) =
      (symbol p (x + Real.pi) - symbol p Real.pi) / 2 := by
  let d (n : ℕ) := powerCoeff p n *
    (Real.cos ((n : ℝ) * (x + Real.pi)) - Real.cos ((n : ℝ) * Real.pi))
  have hs (θ : ℝ) : Summable (fun k : ℕ => powerCoeff p (k + 1) * Real.cos ((k + 1 : ℕ) * θ)) := by
    refine ((summable_nat_add_iff 1).mpr (powerCoeff_summable p hp)).of_norm_bounded ?_
    intro k
    simpa only [Nat.cast_add, Nat.cast_one] using cosineTerm_bound p (k + 1) θ
  have hd : Summable (fun n : ℕ => d (n + 1)) := by
    simpa only [d, Nat.cast_add, Nat.cast_one, mul_sub] using (hs (x + Real.pi)).sub (hs Real.pi)
  change (∑' n, d n) = _
  rw [tsum_eq_zero_add' (f := d) hd, show d 0 = 0 by simp [d], zero_add, symbol, symbol]
  simp only [d, mul_sub]
  rw [(hs (x + Real.pi)).tsum_sub (hs Real.pi)]
  ring

private theorem power_symbol_strict_min_pi (p : ℕ) (hp : 289 ≤ p) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) (hne : θ ≠ Real.pi) :
    symbol p Real.pi < symbol p θ := by
  have hp' : (289 : ℝ) ≤ p := by exact_mod_cast hp
  have hp2 : 2 ≤ p := by omega
  have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hL : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hUp (j : ℕ) : powerCoeff p (2 * (j + 1)) ≤
    (p : ℝ)⁻¹ ^ (j + 1) * (2 + 2 * ((j : ℝ) + 1) * Real.log p) := by
    have h := powerCoeff_le p (2 * (j + 1)) hp2
    rw [pow_mul, inv_pow, Real.sq_sqrt hp0] at h
    push_cast at h
    exact h
  obtain ⟨hle, hsum⟩ := even_tail_control p (Real.log p) (by linarith) hL
    (powerCoeff p) (powerCoeff_nonneg p) hUp
  have hfirst := phase_powerCoeff_one_lower p (by omega)
  have hstrict := hle.trans_lt ((power_phase_threshold p (Real.log p) hp' hL).trans_le hfirst)
  let x := θ - Real.pi
  have hrange₁ : -(2 * Real.pi) < x := by dsimp [x]; linarith [hθ.1, Real.pi_pos]
  have hrange₂ : x < 2 * Real.pi := by dsimp [x]; linarith [hθ.2, Real.pi_pos]
  have hx : x ≠ 0 := sub_ne_zero.mpr hne
  have hcos : 0 < 1 - Real.cos x := by
    apply sub_pos.mpr
    exact lt_of_le_of_ne (Real.cos_le_one _) (fun he => hx ((Real.cos_eq_one_iff_of_lt_of_lt hrange₁ hrange₂).mp he))
  have hgap := cosine_gap_at_pi _ (powerCoeff_nonneg p) (powerCoeff_summable p hp2) hsum x
  rw [phase_symbol_diff p hp2 x, show x + Real.pi = θ by dsimp [x]; ring] at hgap
  have hpos := mul_pos (sub_pos.mpr hstrict) hcos
  linarith only [hpos, hgap]

/-- For sufficiently large integer bases, the sharp synthesis constant is the symbol at the
unique minimizing phase π. -/
theorem power_synthesis_sharp_at_pi (p : ℕ) (hp : 289 ≤ p) :
    (∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), θ ≠ Real.pi → symbol p Real.pi < symbol p θ) ∧
    IsGreatest {m : ℝ | ∀ N (c : EuclideanSpace ℂ (Fin N)), SupportsPower p N c →
      m * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤ ‖synthesis N c‖ ^ 2}
      (symbol p Real.pi) := by
  have hstrict (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) (hne : θ ≠ Real.pi) :=
    power_symbol_strict_min_pi p hp hθ hne
  have hπ : Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨θ, hθ, hmin, hgreat⟩ := (power_synthesis_sharp p (by omega)).2.2
  have heq : θ = Real.pi := by
    by_contra hne
    exact (not_lt_of_ge (hmin hπ)) (hstrict θ hθ hne)
  exact ⟨hstrict, heq ▸ hgreat⟩

#print axioms power_synthesis_sharp_at_pi

end D5.S3.Observer.Hilbert.NymanPowerPhase
