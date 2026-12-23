/- GID: D5/S3/Weil/ZeroData/MeanSpacingOrdinatePacking
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/MeanSpacingOrdinatePacking
   mirror-E: none(waiver:noncomputational-separation-estimate)
   anchors: []
   utility: none
   digest: A bounded triangular pair average yields many separated actual ordinates. -/

import D5.S3.Analytic.Oscillation.MontgomeryWindow
import D5.S3.Weil.ZeroData.CumulativeRvmError
import D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
import D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Normalize the pair average with multiplicity and extract separated ordinates. -/

namespace D5.S3.Weil.ZeroData.MeanSpacingOrdinatePacking

open Filter Set
variable (rh : RiemannHypothesis)
open D5.S3.Analytic.Oscillation.MontgomeryWindow (montgomery)
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum (zetaSpectrum)
open scoped BigOperators Topology
open D5.S3.Weil.ZeroData.CumulativeRvmError (short_window_count_lower)
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
  (zetaZeroData zetaZeroData_exhaustiveUnique)

open Finset

private theorem weight_collision {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (label : α → β) (weight : α → ℝ) (ht : ∀ i ∈ s, label i ∈ t) :
    (∑ i ∈ s, weight i)^2 ≤ t.card *
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j => label j = label i), weight i * weight j := by
  let mass := fun b => ∑ i ∈ s.filter (fun i => label i = b), weight i
  have hmass : ∑ b ∈ t, mass b = ∑ i ∈ s, weight i :=
    Finset.sum_fiberwise_of_maps_to ht weight
  have henergy :
      ∑ b ∈ t, mass b ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s.filter (fun j => label j = label i), weight i * weight j := by
    calc
      _ = ∑ b ∈ t, ∑ i ∈ s.filter (fun i => label i = b), weight i * mass (label i) := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [pow_two, mass, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i ∈ s, weight i * mass (label i) :=
        Finset.sum_fiberwise_of_maps_to ht _
      _ = _ := by simp only [mass, Finset.mul_sum]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) mass
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hmass, henergy] using hC

private theorem finite_weighted_separation {α : Type*} (s : Finset α) (height weight : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ weight i) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ centers : Finset ℝ, (∀ c ∈ centers, ∃ i ∈ s, height i = c) ∧
      (∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → ε < |x - y|) ∧
      (∑ i ∈ s, weight i)^2 ≤ centers.card *
        ∑ i ∈ s, ∑ j ∈ s.filter (fun j => |height i - height j| ≤ 2 * ε),
          weight i * weight j := by
  classical
  let points : Finset ℝ := s.image height
  let candidates := points.powerset.filter fun t =>
    ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ε < |x - y|
  have hnonempty : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates]
  obtain ⟨centers, hc, hmax⟩ := Finset.exists_max_image candidates Finset.card hnonempty
  obtain ⟨hcsub, hcsep⟩ := Finset.mem_filter.mp hc
  have hchoose (i : α) (hi : i ∈ s) : ∃ x ∈ centers, |height i - x| ≤ ε := by
    by_contra! hfar
    have hmissing : height i ∉ centers := by
      intro h
      have := hfar (height i) h
      simp [sub_self, abs_zero, not_lt.mpr hε] at this
    have hinsert : insert (height i) centers ∈ candidates := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_image_of_mem height hi, Finset.mem_powerset.mp hcsub⟩), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (hab rfl).elim
        · exact hfar _ hb
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · rw [abs_sub_comm]
          exact hfar _ ha
        · exact hcsep _ ha _ hb hab
    have := hmax _ hinsert
    rw [Finset.card_insert_of_notMem hmissing] at this
    omega
  let label (i : α) : ℝ := if hi : i ∈ s then (hchoose i hi).choose else 0
  have hl (i : α) (hi : i ∈ s) :
      label i ∈ centers ∧ |height i - label i| ≤ ε := by
    simpa [label, hi] using (hchoose i hi).choose_spec
  refine ⟨centers, ?_, hcsep, ?_⟩
  · intro x hx
    exact Finset.mem_image.mp (Finset.mem_powerset.mp hcsub hx)
  · have hC := weight_collision s centers label weight fun i hi => (hl i hi).1
    refine hC.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    apply Finset.sum_le_sum fun i hi => ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨hj, hjlabel⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hj, ?_⟩
      have hsum := abs_add_le (height i - label i) (label j - height j)
      rw [hjlabel, show height i - label i + (label i - height j) = height i - height j by ring,
        abs_sub_comm (label i) (height j)] at hsum
      have hj' := (hl j hj).2
      rw [hjlabel] at hj'
      exact hsum.trans (by simpa only [two_mul] using add_le_add (hl i hi).2 hj')
    · intro j hj _
      exact mul_nonneg (hw i hi) (hw j (Finset.mem_filter.mp hj).1)

private noncomputable def window (R : ℝ) : Finset ℂ :=
  (Zeta23.zerosIn_finite R (2 * R)).toFinset

private theorem window_multiplicity_sum (R : ℝ) :
    (∑ ρ ∈ window R, (Zeta23.zeroMult ρ : ℝ)) = (Zeta23.Ncount R (2 * R) : ℝ) := by
  rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite R (2 * R))]
  simp only [window, Nat.cast_sum]

private theorem eventual_window_count_lower :
    ∀ᶠ R : ℝ in atTop, 0 < R * Real.log R ∧
      (1 / (8 * Real.pi)) * (R * Real.log R) ≤
        ∑ ρ ∈ window R, (Zeta23.zeroMult ρ : ℝ) := by
  obtain ⟨U, K, hU, hK, hcount⟩ := short_window_count_lower
  have hlog := Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop
    (show 0 < 1 / K by positivity)
  filter_upwards [hlog, eventually_ge_atTop U] with R hR hRU
  have hR1 : 1 < R := hU.trans_le hRU
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hl0 : 0 < Real.log R := Real.log_pos hR1
  simp only [Real.norm_eq_abs, abs_of_pos hl0, id_eq, abs_of_pos hR0] at hR
  have hW : K * Real.log R ≤ R := by
    have h := (le_div_iff₀ hK).mp (hR.trans_eq (by ring : 1 / K * R = R / K))
    simpa only [mul_comm K] using h
  refine ⟨mul_pos hR0 hl0, ?_⟩
  rw [window_multiplicity_sum]
  have hh := hcount R (2 * R) hRU (by linarith) le_rfl
  convert hh using 1
  ring

private theorem actual_packing_of_close_pairs (hclose : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
    ∑ ρ ∈ window R, ∑ σ ∈ (window R).filter
        (fun σ => |ρ.im - σ.im| ≤ 2 * (1 / Real.log R)),
      (Zeta23.zeroMult ρ : ℝ) * Zeta23.zeroMult σ ≤ C * (R * Real.log R)) :
    ∃ s > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∃ atoms : Finset ℝ,
      s * R * Real.log R ≤ atoms.card ∧
      (∀ x ∈ atoms, x ∈ Ioc R (2 * R)) ∧
      (∀ x ∈ atoms, ∃ k : ℕ, (zetaZeroData.zero k).im = x) ∧
      (∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y → 1 / Real.log R ≤ |x - y|) := by
  obtain ⟨C, hC0, hC⟩ := hclose
  let c : ℝ := 1 / (8 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c ^ 2 / C, by positivity, ?_⟩
  filter_upwards [hC, eventual_window_count_lower, eventually_gt_atTop (1 : ℝ)] with R hcloseR hcount hR
  obtain ⟨hscale, hmass⟩ := hcount
  obtain ⟨atoms, hactual, hsep, hcollision⟩ :=
    finite_weighted_separation (window R) Complex.im (fun ρ => (Zeta23.zeroMult ρ : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (div_nonneg zero_le_one (Real.log_pos hR).le)
  refine ⟨atoms, ?_, ?_, ?_, fun x hx y hy hxy => (hsep x hx y hy hxy).le⟩
  · have hsq := pow_le_pow_left₀ (mul_nonneg hc.le hscale.le) hmass 2
    have hsq' := hsq.trans (hcollision.trans (mul_le_mul_of_nonneg_left hcloseR (Nat.cast_nonneg _)))
    have hmul : c ^ 2 * (R * Real.log R) ≤ (atoms.card : ℝ) * C := by
      apply le_of_mul_le_mul_right _ hscale
      calc
        _ = (c * (R * Real.log R)) ^ 2 := by ring
        _ ≤ _ := hsq'.trans_eq (by ring)
    calc
      _ = (c ^ 2 * (R * Real.log R)) / C := by ring
      _ ≤ _ := (div_le_iff₀ hC0).mpr hmul
  · intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := hactual x hx
    exact ((Zeta23.zerosIn_finite R (2 * R)).mem_toFinset.mp hρ).2
  · intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := hactual x hx
    obtain ⟨k, hk, _⟩ := zetaZeroData_exhaustiveUnique
      ((Zeta23.zerosIn_finite R (2 * R)).mem_toFinset.mp hρ).1
    exact ⟨k, congrArg Complex.im hk⟩

private theorem sinc_square_bounded_below :
    ∃ c > (0 : ℝ), ∀ x : ℝ, |x| ≤ 2 → c ≤ Real.sinc x ^ 2 := by
  have hne : (Icc (-2 : ℝ) 2).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (Real.continuous_sinc.pow 2).continuousOn
  have hxpos : 0 < Real.sinc x :=
    Real.sinc_pos ((abs_le.mpr hx).trans_lt (by linarith [Real.pi_gt_three]))
  refine ⟨Real.sinc x ^ 2, by positivity, fun y hy => hmin (abs_le.mp hy)⟩

private theorem close_lorentz_sinc_lower :
    ∃ c > (0 : ℝ), ∀ R : ℝ, Real.exp 1 ≤ R → ∀ d : ℝ, |d| ≤ 2 / Real.log R →
      c ≤ (4 / (4 + d ^ 2)) * Real.sinc (d * Real.log (2 * R) / 2) ^ 2 := by
  obtain ⟨c, hc, hsinc⟩ := sinc_square_bounded_below
  refine ⟨c / 2, by positivity, ?_⟩
  intro R hR d hd
  have hR2 : 2 ≤ R := by
    have he := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hRpos : 0 < R := by positivity
  have hlog1 : 1 ≤ Real.log R := (Real.le_log_iff_exp_le hRpos).mpr hR
  have hlogR : 0 < Real.log R := zero_lt_one.trans_le hlog1
  have hlog2 : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by nlinarith)
  have hlogBound : Real.log (2 * R) ≤ 2 * Real.log R := by
    rw [Real.log_mul (by norm_num) hRpos.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR2]
  have hd2 : |d| ≤ 2 := hd.trans ((div_le_iff₀ hlogR).mpr (by linarith))
  have hs : |d * Real.log (2 * R) / 2| ≤ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hlog2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ (2 / Real.log R) * (2 * Real.log R) :=
        mul_le_mul hd hlogBound hlog2 (by positivity)
      _ = _ := by field_simp
  have hLorentz : (1 / 2 : ℝ) ≤ 4 / (4 + d ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 + d ^ 2)).mpr
    have hdSq := pow_le_pow_left₀ (abs_nonneg d) hd2 2
    rw [sq_abs] at hdSq
    linarith
  calc
    _ = (1 / 2) * c := by ring
    _ ≤ _ := mul_le_mul hLorentz (hsinc _ hs) hc.le (by positivity)

private theorem pair_count_of_kernel_mass
    (h : ∃ C > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∑ ρ ∈ (Zeta23.zerosIn_finite 0 (2 * R)).toFinset,
        ∑ σ ∈ (Zeta23.zerosIn_finite 0 (2 * R)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * Zeta23.zeroMult σ *
            (4 / (4 + (ρ.im - σ.im) ^ 2) *
            Real.sinc ((ρ.im - σ.im) * Real.log (2 * R) / 2) ^ 2) ≤
              C * (R * Real.log R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∑ ρ ∈ window R, ∑ σ ∈ (window R).filter
          (fun σ => |ρ.im - σ.im| ≤ 2 * (1 / Real.log R)),
        (Zeta23.zeroMult ρ : ℝ) * Zeta23.zeroMult σ ≤ C * (R * Real.log R) := by
  classical
  obtain ⟨C, hC, hmass⟩ := h
  obtain ⟨c, hc, hkernel⟩ := close_lorentz_sinc_lower
  refine ⟨C / c, by positivity, ?_⟩
  filter_upwards [hmass, eventually_ge_atTop (Real.exp 1)] with R hmassR hR
  let all := (Zeta23.zerosIn_finite 0 (2 * R)).toFinset
  let kernel (ρ σ : ℂ) : ℝ :=
    (4 / (4 + (ρ.im - σ.im) ^ 2)) *
      Real.sinc ((ρ.im - σ.im) * Real.log (2 * R) / 2) ^ 2
  let w (ρ : ℂ) : ℝ := Zeta23.zeroMult ρ
  have hw (ρ : ℂ) : 0 ≤ w ρ := Nat.cast_nonneg _
  have hsub : window R ⊆ all := by
    intro ρ hρ
    obtain ⟨hz, hlo, hhi⟩ := (Zeta23.zerosIn_finite R (2 * R)).mem_toFinset.mp hρ
    exact (Zeta23.zerosIn_finite 0 (2 * R)).mem_toFinset.mpr
      ⟨hz, ((Real.exp_pos 1).trans_le hR).trans hlo, hhi⟩
  change ∑ ρ ∈ all, ∑ σ ∈ all, w ρ * w σ * kernel ρ σ ≤ _ at hmassR
  change ∑ ρ ∈ window R, ∑ σ ∈ (window R).filter
    (fun σ => |ρ.im - σ.im| ≤ 2 * (1 / Real.log R)), w ρ * w σ ≤ _
  have hnonneg (ρ σ : ℂ) : 0 ≤ w ρ * w σ * kernel ρ σ := by
    dsimp only [kernel]
    positivity [hw ρ, hw σ]
  have hsum :
      (∑ ρ ∈ window R, ∑ σ ∈ (window R).filter
        (fun σ => |ρ.im - σ.im| ≤ 2 * (1 / Real.log R)), w ρ * w σ) * c ≤
      ∑ ρ ∈ all, ∑ σ ∈ all, w ρ * w σ * kernel ρ σ := by
    simp only [Finset.sum_mul]
    refine (Finset.sum_le_sum (fun ρ _ => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun ρ _ _ => Finset.sum_nonneg fun σ _ => hnonneg ρ σ))
    calc
      _ ≤ ∑ σ ∈ (window R).filter (fun σ => |ρ.im - σ.im| ≤ 2 * (1 / Real.log R)),
          w ρ * w σ * kernel ρ σ := by
        refine Finset.sum_le_sum (fun σ hσ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw ρ) (hw σ)))
        apply hkernel R hR
        exact (Finset.mem_filter.mp hσ).2.trans_eq (by ring)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans hsub) (fun σ _ _ => hnonneg ρ σ)
  rw [show C / c * (R * Real.log R) = C * (R * Real.log R) / c by ring]
  exact (le_div_iff₀ hc).mpr (hsum.trans hmassR)

private theorem triangle_cos_as_sinc_square (z : ℝ) :
    (∫ r in (0 : ℝ)..1, 2 * (1 - r) * Real.cos (r * z)) = Real.sinc (z / 2) ^ 2 := by
  by_cases hz : z = 0
  · subst z
    simp only [mul_zero, Real.cos_zero, mul_one, zero_div, Real.sinc_zero, one_pow]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun r : ℝ => r)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    norm_num [integral_id]
  let primitive (r : ℝ) :=
    2 * (1 - r) * Real.sin (r * z) / z - 2 * Real.cos (r * z) / z ^ 2
  have hdiff (r : ℝ) :
      HasDerivAt primitive (2 * (1 - r) * Real.cos (r * z)) r := by
    have ha := (((hasDerivAt_const r 1).sub (hasDerivAt_id r)).const_mul 2)
    have hb := ((hasDerivAt_id r).mul_const z).sin
    have hc := (((hasDerivAt_id r).mul_const z).cos.const_mul 2).div_const (z ^ 2)
    apply (((ha.mul hb).div_const z).sub hc).congr_deriv
    simp only [Pi.sub_apply, id_eq, zero_sub, one_mul]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hdiff r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [Real.sinc_of_ne_zero (div_ne_zero hz two_ne_zero)]
  dsimp only [primitive]
  norm_num
  have hc : Real.cos z = 1 - 2 * Real.sin (z / 2) ^ 2 := by
    rw [show Real.cos z = Real.cos (2 * (z / 2)) by congr 1; ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (z / 2)]
  rw [hc]
  field_simp
  ring

private theorem triangular_pair_integral {I : Type*} (J : Finset I)
    (height : I → ℝ) (coeff : I → I → ℝ) (t : ℝ) :
    (∫ α in (0 : ℝ)..1,
      2 * (1 - α) * ∑ i ∈ J, ∑ j ∈ J, coeff i j *
        Real.cos (α * ((height i - height j) * t))) =
    ∑ i ∈ J, ∑ j ∈ J, coeff i j * Real.sinc ((height i - height j) * t / 2) ^ 2 := by
  let f (i j : I) (α : ℝ) :=
    coeff i j * (2 * (1 - α) * Real.cos (α * ((height i - height j) * t)))
  have hf (i j : I) : IntervalIntegrable (f i j) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  have hsum (i : I) : IntervalIntegrable (fun α => ∑ j ∈ J, f i j α)
      MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  have hrepr :
    (fun α : ℝ => 2 * (1 - α) * ∑ i ∈ J, ∑ j ∈ J, coeff i j *
        Real.cos (α * ((height i - height j) * t))) =
      (fun α => ∑ i ∈ J, ∑ j ∈ J, f i j α) := by
    funext α
    simp only [Finset.mul_sum, f]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hrepr, intervalIntegral.integral_finsetSum (fun i _ => hsum i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => hf i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show f i j = (fun α => coeff i j *
      (2 * (1 - α) * Real.cos (α * ((height i - height j) * t)))) by rfl,
    intervalIntegral.integral_const_mul, triangle_cos_as_sinc_square]

/-- The ordered ordinate pair sum, weighted by analytic multiplicity and the Lorentz
factor, with Montgomery normalization. -/
private noncomputable def normalizedOrdinatePairSum (T α : ℝ) : ℝ :=
  (2 * Real.pi / (T * Real.log T)) *
    ∑ ρ ∈ (Zeta23.zerosIn_finite 0 T).toFinset,
      ∑ σ ∈ (Zeta23.zerosIn_finite 0 T).toFinset,
        ((Zeta23.zeroMult ρ : ℝ) * Zeta23.zeroMult σ *
          (4 / (4 + (ρ.im - σ.im) ^ 2))) *
          Real.cos (α * ((ρ.im - σ.im) * Real.log T))

private theorem montgomery_eq_ordinate_pair_sum (T α : ℝ) :
    montgomery (zetaSpectrum rh) α T = normalizedOrdinatePairSum T α := by
  classical
  let S := zetaSpectrum rh
  let J := (Zeta23.zerosIn_finite 0 T).toFinset
  have sum_cutoff (f : ℂ → ℝ) :
      ∑ j ∈ S.cut T, f j.val = ∑ ρ ∈ J, f ρ := by
    apply Finset.sum_bij (fun j _ => j.val)
    · intro j hj
      apply (Zeta23.zerosIn_finite 0 T).mem_toFinset.mpr
      exact ⟨j.property.1, j.property.2, (S.finite_le T).mem_toFinset.mp hj⟩
    · intro j _ k _ h
      exact Subtype.ext h
    · intro ρ hρ
      obtain ⟨hzero, hpos, hT⟩ := (Zeta23.zerosIn_finite 0 T).mem_toFinset.mp hρ
      exact ⟨⟨ρ, hzero, hpos⟩, (S.finite_le T).mem_toFinset.mpr hT, rfl⟩
    · intros
      rfl
  let summand (ρ σ : ℂ) : ℝ :=
    ((Zeta23.zeroMult ρ : ℝ) * Zeta23.zeroMult σ * (4 / (4 + (ρ.im - σ.im) ^ 2))) *
      Real.cos (α * ((ρ.im - σ.im) * Real.log T))
  have hterms (j k : S.index) :
      (S.mult j : ℝ) * (S.mult k : ℝ) *
          Real.cos (α * Real.log T * (S.gamma j - S.gamma k)) *
          (4 / (4 + (S.gamma j - S.gamma k) ^ 2)) = summand j.val k.val := by
    change (Zeta23.zeroMult j.val : ℝ) * (Zeta23.zeroMult k.val : ℝ) *
        Real.cos (α * Real.log T * (j.val.im - k.val.im)) *
        (4 / (4 + (j.val.im - k.val.im) ^ 2)) = _
    dsimp only [summand]
    rw [show α * Real.log T * (j.val.im - k.val.im) =
      α * ((j.val.im - k.val.im) * Real.log T) by ring]
    ring
  unfold montgomery normalizedOrdinatePairSum
  apply congrArg (fun x => 2 * Real.pi / (T * Real.log T) * x)
  change (∑ j ∈ S.cut T, ∑ k ∈ S.cut T,
      (S.mult j : ℝ) * (S.mult k : ℝ) *
        Real.cos (α * Real.log T * (S.gamma j - S.gamma k)) *
        (4 / (4 + (S.gamma j - S.gamma k) ^ 2))) = _
  calc
    _ = ∑ j ∈ S.cut T, ∑ k ∈ S.cut T, summand j.val k.val := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      exact hterms j k
    _ = ∑ j ∈ S.cut T, ∑ σ ∈ J, summand j.val σ := by
      apply Finset.sum_congr rfl
      intro j _
      exact sum_cutoff (summand j.val)
    _ = _ := sum_cutoff (fun ρ => ∑ σ ∈ J, summand ρ σ)

private theorem average_expansion (T : ℝ) :
    (∫ α in (0 : ℝ)..1, 2 * (1 - α) * montgomery (zetaSpectrum rh) α T) =
      (2 * Real.pi / (T * Real.log T)) *
        ∑ ρ ∈ (Zeta23.zerosIn_finite 0 T).toFinset,
          ∑ σ ∈ (Zeta23.zerosIn_finite 0 T).toFinset,
            ((Zeta23.zeroMult ρ : ℝ) * Zeta23.zeroMult σ *
              (4 / (4 + (ρ.im - σ.im) ^ 2))) *
              Real.sinc ((ρ.im - σ.im) * Real.log T / 2) ^ 2 := by
  simp_rw [montgomery_eq_ordinate_pair_sum rh]
  unfold normalizedOrdinatePairSum
  let J := (Zeta23.zerosIn_finite 0 T).toFinset
  let coeff (ρ σ : ℂ) : ℝ :=
    (Zeta23.zeroMult ρ : ℝ) * Zeta23.zeroMult σ * (4 / (4 + (ρ.im - σ.im) ^ 2))
  let k := 2 * Real.pi / (T * Real.log T)
  let pairSum (α : ℝ) :=
    ∑ ρ ∈ J, ∑ σ ∈ J, coeff ρ σ * Real.cos (α * ((ρ.im - σ.im) * Real.log T))
  change (∫ α in (0 : ℝ)..1, 2 * (1 - α) * (k * pairSum α)) = _
  have hcomm : (fun α : ℝ => 2 * (1 - α) * (k * pairSum α)) =
      (fun α : ℝ => k * (2 * (1 - α) * pairSum α)) := by
    funext α
    ring
  rw [hcomm, intervalIntegral.integral_const_mul]
  exact congrArg (fun x => k * x) (triangular_pair_integral J Complex.im coeff (Real.log T))

/-- The uniform upper estimate on the unit band gives a bounded triangular average. -/
theorem bounded_triangular_average_of_uniform_pair_upper
    (hUpper : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      ∀ α ∈ Icc (0 : ℝ) 1,
        montgomery (zetaSpectrum rh) α T ≤
          Real.exp (-(2 * Real.log T) * α) * (Real.log T + A) +
            α + B / Real.sqrt (Real.log T)) :
    ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      (∫ α in (0 : ℝ)..1, 2 * (1 - α) * montgomery (zetaSpectrum rh) α T) ≤ C := by
  obtain ⟨A, B, hA, hB, hUpper⟩ := hUpper
  refine ⟨1 + A + 2 * (1 + B), by linarith, ?_⟩
  filter_upwards [hUpper, eventually_ge_atTop (Real.exp 1)] with T hT hT1
  have hpos : 0 < T := (Real.exp_pos _).trans_le hT1
  let L := Real.log T
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hpos).mpr hT1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hSqrt : 1 ≤ Real.sqrt L := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hBpos : B / Real.sqrt L ≤ B := (div_le_iff₀ (by positivity)).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hSqrt hB)
  let g (α : ℝ) := 2 * ((L + A) * Real.exp (-(2 * L) * α)) + 2 * (1 + B)
  have hExp : (∫ α in (0 : ℝ)..1, Real.exp (-(2 * L) * α)) =
      (1 - Real.exp (-(2 * L))) / (2 * L) := by
    let primitive (α : ℝ) := Real.exp (-(2 * L) * α) / (-(2 * L))
    have hDeriv (α : ℝ) : HasDerivAt primitive (Real.exp (-(2 * L) * α)) α := by
      have hd := (((hasDerivAt_id α).const_mul (-(2 * L))).exp).div_const (-(2 * L))
      apply hd.congr_deriv
      dsimp only [id_eq]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hDeriv α)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [primitive]
    simp only [mul_one, mul_zero, Real.exp_zero, div_neg]
    ring
  have hG : (∫ α in (0 : ℝ)..1, g α) ≤ 1 + A + 2 * (1 + B) := by
    unfold g
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hExp]
    norm_num
    have hc : L + A ≤ (1 + A) * L := by nlinarith only [mul_nonneg hA (sub_nonneg.mpr hL)]
    have hpre : 2 * ((L + A) * ((1 - Real.exp (-(2 * L))) / (2 * L))) ≤ 1 + A := by
      calc
        _ ≤ 2 * ((L + A) * (1 / (2 * L))) := by
          gcongr
          linarith [Real.exp_pos (-(2 * L))]
        _ = (L + A) / L := by ring
        _ ≤ _ := (div_le_iff₀ hL0).mpr hc
    linarith
  refine le_trans ?_ hG
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (Continuous.intervalIntegrable (by unfold montgomery; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)
  intro α hα
  have hweight0 : 0 ≤ 2 * (1 - α) := by linarith [hα.2]
  have hweight2 : 2 * (1 - α) ≤ 2 := by linarith [hα.1]
  have hE : 0 ≤ (L + A) * Real.exp (-(2 * L) * α) := by positivity
  have hUpper' : montgomery (zetaSpectrum rh) α T ≤
      (L + A) * Real.exp (-(2 * L) * α) + (1 + B) := by
    have ht := hT α hα
    change montgomery (zetaSpectrum rh) α T ≤
      Real.exp (-(2 * L) * α) * (L + A) + α + B / Real.sqrt L at ht
    rw [mul_comm] at ht
    linarith [hα.2]
  calc
    _ ≤ 2 * (1 - α) * ((L + A) * Real.exp (-(2 * L) * α) + (1 + B)) :=
      mul_le_mul_of_nonneg_left hUpper' hweight0
    _ ≤ 2 * ((L + A) * Real.exp (-(2 * L) * α) + (1 + B)) :=
      mul_le_mul_of_nonneg_right hweight2 (by positivity)
    _ = g α := by simp [g]; ring

/-- A bounded triangular average of the normalized pair sum supplies a uniform
mean-spacing packing in every sufficiently high dyadic band. -/
theorem actual_ordinate_packing_of_bounded_triangular_average (hAvg : ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
    (∫ α in (0 : ℝ)..1, 2 * (1 - α) * montgomery (zetaSpectrum rh) α T) ≤ C) :
    ∃ s > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∃ atoms : Finset ℝ,
      s * R * Real.log R ≤ atoms.card ∧
      (∀ x ∈ atoms, x ∈ Ioc R (2 * R)) ∧
      (∀ x ∈ atoms, ∃ k : ℕ, (zetaZeroData.zero k).im = x) ∧
      (∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y → 1 / Real.log R ≤ |x - y|) := by
  apply actual_packing_of_close_pairs
  apply pair_count_of_kernel_mass
  obtain ⟨C, hC, hCavg⟩ := hAvg
  refine ⟨C * (4 / (2 * Real.pi)), by positivity, ?_⟩
  have h2 : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id
  filter_upwards [h2.eventually hCavg, eventually_ge_atTop (2 : ℝ)] with R hRavg hR
  have hRpos : 0 < R := by linarith
  have hlog2 : 0 < Real.log (2 * R) := Real.log_pos (by linarith)
  have hlogB : Real.log (2 * R) ≤ 2 * Real.log R := by
    rw [Real.log_mul (by norm_num) hRpos.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR]
  rw [average_expansion rh] at hRavg
  have hnorm : 0 < 2 * Real.pi / ((2 * R) * Real.log (2 * R)) := by positivity
  rw [← mul_comm] at hRavg
  have h := (le_div_iff₀ hnorm).mpr hRavg
  calc
    _ ≤ C / (2 * Real.pi / ((2 * R) * Real.log (2 * R))) := by
      simpa only [mul_assoc] using h
    _ = (C / (2 * Real.pi)) * ((2 * R) * Real.log (2 * R)) := by
      field_simp
    _ ≤ (C / (2 * Real.pi)) * ((2 * R) * (2 * Real.log R)) := by gcongr
    _ = _ := by ring

end D5.S3.Weil.ZeroData.MeanSpacingOrdinatePacking
