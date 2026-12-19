/- GID: D5/S3/Weil/ZetaTail/TailAdaptiveSites
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/TailAdaptiveSites
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Adaptive logarithmic bands give a uniform site budget on the strict ordinate tail. -/

import D5.S3.Weil.ZetaTail.TailAnchorDistortion
import D5.S3.Weil.ZetaTail.TailOrdinateBandGrid

namespace D5.S3.Weil.ZetaTail.TailAdaptiveSites

open Filter Finset MeasureTheory Set
open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
open D5.S3.Weil.ZetaTail.TailAnchorDistortion
open D5.S3.Weil.ZetaTail.TailOrdinateBandGrid (construct_ordinate_band_grid)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)

private theorem dyadic_power_sum {b p : ℝ} (hb : 0 < b) (N : ℕ) :
    (∑ j ∈ range N, (b * (2 : ℝ) ^ j) ^ p) * ((2 : ℝ) ^ p - 1)
      = (b * (2 : ℝ) ^ N) ^ p - b ^ p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ, ← mul_assoc,
      Real.mul_rpow (by positivity : 0 ≤ b * (2 : ℝ) ^ N) (by norm_num : (0 : ℝ) ≤ 2)]
    ring

private theorem adaptive_band_exponents {s b Y θ : ℝ} (hb : 0 < b)
    (hY : 0 < Y) (hθ : 0 < θ) :
    let r := (s - 1) / 2
    let p := (3 - s) / 2
    let d := θ * (b / Y) ^ r
    b / d = (Y ^ r / θ) * b ^ p ∧
      d * b ^ (2 - s) = (θ / Y ^ r) * b ^ p := by
  dsimp
  have hr : (b / Y) ^ ((s - 1) / 2) = b ^ ((s - 1) / 2) / Y ^ ((s - 1) / 2) :=
    Real.div_rpow hb.le hY.le _
  rw [hr]
  constructor
  · have hp : b ^ ((3 - s) / 2) * b ^ ((s - 1) / 2) = b := by
      rw [← Real.rpow_add hb, show (3 - s) / 2 + (s - 1) / 2 = 1 by ring, Real.rpow_one]
    have hb' := (Real.rpow_pos_of_pos hb ((s - 1) / 2)).ne'
    have hY' := (Real.rpow_pos_of_pos hY ((s - 1) / 2)).ne'
    have hd := (mul_pos hθ (div_pos (Real.rpow_pos_of_pos hb ((s - 1) / 2)) (Real.rpow_pos_of_pos hY ((s - 1) / 2)))).ne'
    apply (div_eq_iff hd).mpr
    calc
      b = b ^ ((3 - s) / 2) * b ^ ((s - 1) / 2) := hp.symm
      _ = Y ^ ((s - 1) / 2) / θ * b ^ ((3 - s) / 2) *
          (θ * (b ^ ((s - 1) / 2) / Y ^ ((s - 1) / 2))) := by
        field_simp [hb', hY', hθ.ne']
  · have hp : b ^ ((s - 1) / 2) * b ^ (2 - s) = b ^ ((3 - s) / 2) := by
      rw [← Real.rpow_add hb, show (s - 1) / 2 + (2 - s) = (3 - s) / 2 by ring]
    rw [← hp]
    ring

private theorem exists_dyadic_cut {b Y : ℝ} (hb : 0 < b) (hY : b ≤ Y) :
    ∃ N : ℕ, Y ≤ b * (2 : ℝ) ^ N ∧ b * (2 : ℝ) ^ N ≤ 2 * Y ∧
      ∀ j < N, b * (2 : ℝ) ^ j < Y := by
  have hex : ∃ N : ℕ, Y ≤ b * (2 : ℝ) ^ N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Y / b) (by norm_num : (1 : ℝ) < 2)
    exact ⟨N, ((div_le_iff₀ hb).mp hN.le).trans_eq (mul_comm _ _)⟩
  let N := Nat.find hex
  have hN := Nat.find_spec hex
  have hminimal (j : ℕ) (hj : j < N) : b * (2 : ℝ) ^ j < Y :=
    lt_of_not_ge (Nat.find_min hex hj)
  refine ⟨N, hN, ?_, hminimal⟩
  rcases eq_or_ne N 0 with hzero | hzero
  · rw [hzero, pow_zero, mul_one]
    linarith
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have hlt := hminimal k (by omega)
    rw [hk, pow_succ, ← mul_assoc]
    linarith

private theorem dyadic_power_sum_bound {b p Y : ℝ} (hb : 0 < b) (hp : 0 < p)
    (N : ℕ) (hN : b * (2 : ℝ) ^ N ≤ 2 * Y) :
    ∑ j ∈ range N, (b * (2 : ℝ) ^ j) ^ p ≤
      ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * Y ^ p := by
  have hscale : 0 < (2 : ℝ) ^ p - 1 := by
    exact sub_pos.mpr (Real.one_lt_rpow (by norm_num) hp)
  apply le_of_mul_le_mul_right _ hscale
  calc
    (∑ j ∈ range N, (b * (2 : ℝ) ^ j) ^ p) * ((2 : ℝ) ^ p - 1)
        = (b * (2 : ℝ) ^ N) ^ p - b ^ p := dyadic_power_sum hb N
    _ ≤ (2 * Y) ^ p := (sub_le_self _ (Real.rpow_nonneg hb.le _)).trans
      (Real.rpow_le_rpow (by positivity) hN hp.le)
    _ = ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * Y ^ p * ((2 : ℝ) ^ p - 1) := by
      have hY : 0 ≤ Y := by
        have hnonneg : 0 ≤ b * (2 : ℝ) ^ N := by positivity
        linarith
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hY]
      field_simp [hscale.ne']

private theorem adaptive_budget_totals {s Hlog Y θ : ℝ} {N : ℕ}
    (hs : 2 < s) (hs3 : s < 3) (hHlog : 1 ≤ Hlog) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hY : Hlog ≤ Y) (hN : Hlog * (2 : ℝ) ^ N ≤ 2 * Y)
    (hbands : ∀ j < N, Hlog * (2 : ℝ) ^ j < Y) :
    let r := (s - 1) / 2
    let p := (3 - s) / 2
    let K := (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)
    let b := fun j : ℕ => Hlog * (2 : ℝ) ^ j
    let d := fun j => θ * (b j / Y) ^ r
    (∀ j < N, 0 < d j ∧ d j ≤ 1) ∧
      (↑(∑ j ∈ range N, ⌈b j / d j⌉₊) : ℝ) ≤ 2 * K * Y / θ ∧
      (∑ j ∈ range N, d j * (b j) ^ (2 - s)) ≤ K * θ * Y ^ (2 - s) := by
  dsimp
  let r := (s - 1) / 2
  let p := (3 - s) / 2
  let K := (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)
  let b := fun j : ℕ => Hlog * (2 : ℝ) ^ j
  let d := fun j => θ * (b j / Y) ^ r
  change (∀ j < N, 0 < d j ∧ d j ≤ 1) ∧
    (↑(∑ j ∈ range N, ⌈b j / d j⌉₊) : ℝ) ≤ 2 * K * Y / θ ∧
    (∑ j ∈ range N, d j * (b j) ^ (2 - s)) ≤ K * θ * Y ^ (2 - s)
  have hH0 : 0 < Hlog := zero_lt_one.trans_le hHlog
  have hY0 := hH0.trans_le hY
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hp : 0 < p := by dsimp [p]; linarith
  have hb (j : ℕ) : Hlog ≤ b j := by
    change Hlog ≤ Hlog * (2 : ℝ) ^ j
    exact le_mul_of_one_le_right hH0.le (one_le_pow₀ (by norm_num))
  have hd (j : ℕ) (hj : j < N) : 0 < d j ∧ d j ≤ 1 := by
    change 0 < θ * (b j / Y) ^ r ∧ θ * (b j / Y) ^ r ≤ 1
    have hratio := div_pos (hH0.trans_le (hb j)) hY0
    have hpow := Real.rpow_le_one hratio.le ((div_le_one hY0).mpr (hbands j hj).le) hr
    exact ⟨mul_pos hθ (Real.rpow_pos_of_pos hratio _), (mul_le_of_le_one_right hθ.le hpow).trans hθ1⟩
  have hx (j : ℕ) : b j / d j = (Y ^ r / θ) * b j ^ p ∧
      d j * b j ^ (2 - s) = (θ / Y ^ r) * b j ^ p :=
    adaptive_band_exponents (s := s) (hH0.trans_le (hb j)) hY0 hθ
  have hsum : ∑ j ∈ range N, b j ^ p ≤ K * Y ^ p := dyadic_power_sum_bound hH0 hp N hN
  refine ⟨hd, ?_, ?_⟩
  · push_cast
    calc
      (∑ j ∈ range N, (⌈b j / d j⌉₊ : ℝ)) ≤
          ∑ j ∈ range N, (2 * (Y ^ r / θ)) * b j ^ p := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hpos, hle⟩ := hd j (mem_range.mp hj)
        have hbd : 1 ≤ b j / d j := (one_le_div hpos).mpr (hle.trans (hHlog.trans (hb j)))
        have hceil := Nat.ceil_lt_add_one (show 0 ≤ b j / d j by linarith)
        rw [mul_assoc, ← (hx j).1]
        linarith
      _ ≤ (2 * (Y ^ r / θ)) * (K * Y ^ p) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * K * Y / θ := by
        have hpow : Y ^ r * Y ^ p = Y := by
          rw [← Real.rpow_add hY0, show r + p = 1 by dsimp [r, p]; ring, Real.rpow_one]
        calc
          _ = 2 * K * (Y ^ r * Y ^ p) / θ := by ring
          _ = _ := by rw [hpow]
  · calc
      (∑ j ∈ range N, d j * (b j) ^ (2 - s)) =
          (θ / Y ^ r) * (∑ j ∈ range N, b j ^ p) := by
        simp_rw [fun j => (hx j).2, Finset.mul_sum]
      _ ≤ (θ / Y ^ r) * (K * Y ^ p) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = K * θ * Y ^ (2 - s) := by
        have hpow : Y ^ r * Y ^ (2 - s) = Y ^ p := by
          rw [← Real.rpow_add hY0, show r + (2 - s) = p by dsimp [r, p]; ring]
        rw [← hpow]
        have hne := (Real.rpow_pos_of_pos hY0 r).ne'
        calc
          _ = K * θ * (Y ^ r * Y ^ (2 - s) / Y ^ r) := by ring
          _ = _ := by rw [mul_comm (Y ^ r), mul_div_cancel_right₀ _ hne]

/-- Integrability and a strict first-moment upper bound for the reference law. -/
theorem reference_moment_upper {s : ℝ} (hs : 2 < s) :
    ∃ A T : ℝ, 0 < A ∧ Real.exp 1 ≤ T ∧ ∀ t ≥ T,
      let F := fun x : ℝ => x / Real.log x ^ s
      IntegrableOn F (Ioi t) referenceLaw ∧
        (∫ x in Ioi t, F x ∂referenceLaw) ≤ A * Real.log t ^ (2 - s) := by
  obtain ⟨G, hG, hmoment⟩ := referenceLaw_logMomentTail.2
  let A := (2 / firstLiMass) * (1 / Real.pi) * (1 + 1 / ((s - 2) * Real.log 2))
  have h2 : 0 < (s - 2) * Real.log 2 := mul_pos (sub_pos.mpr hs) (Real.log_pos (by norm_num))
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (by positivity [firstLiMass_pos, Real.pi_pos]) (by positivity)
  refine ⟨A, max G (Real.exp 1), hA, le_max_right _ _, ?_⟩
  intro t ht
  dsimp only
  let F := fun x : ℝ => x / Real.log x ^ s
  have hF : Measurable F := by unfold F; fun_prop
  have htl : 1 ≤ Real.log t := by
    have htexp := (le_max_right G _).trans ht
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) htexp
  have hl := ((hmoment t ((le_max_left G _).trans ht) s (by linarith)).1 hs).2
  change (∫⁻ x in Ioi t, ENNReal.ofReal (F x) ∂referenceLaw) ≤ _ at hl
  have hFpos : ∀ᵐ x ∂referenceLaw.restrict (Ioi t), 0 ≤ F x := by
    filter_upwards [ae_restrict_mem (μ := referenceLaw) (s := Ioi t) measurableSet_Ioi] with x hx
    have hxt : t < x := hx
    have ht0 := (Real.exp_pos 1).trans_le ((le_max_right G _).trans ht)
    exact div_nonneg (ht0.trans hxt).le
      (Real.rpow_nonneg ((zero_le_one.trans htl).trans (Real.log_le_log ht0 hxt.le)) _)
  have hfin : (∫⁻ x in Ioi t, ENNReal.ofReal (F x) ∂referenceLaw) ≠ ⊤ :=
    (lt_of_le_of_lt hl (by finiteness)).ne
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hFpos).mp hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hFpos hF.aestronglyMeasurable]
  have hK : 0 ≤ 2 / firstLiMass := by positivity [firstLiMass_pos]
  have hπ : 0 ≤ 1 / Real.pi := by positivity
  have ht' : Real.log t ^ (1 - s) ≤ Real.log t ^ (2 - s) :=
    Real.rpow_le_rpow_of_exponent_le htl (by linarith)
  have hbd := ENNReal.toReal_mono (by finiteness) hl
  have hInside : 0 ≤ 1 / Real.pi *
      (Real.log t ^ (1 - s) + Real.log t ^ (2 - s) / ((s - 2) * Real.log 2)) :=
    mul_nonneg hπ (add_nonneg (Real.rpow_nonneg (zero_le_one.trans htl) _) (div_nonneg (Real.rpow_nonneg (zero_le_one.trans htl) _) h2.le))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal hInside] at hbd
  refine hbd.trans ?_
  calc
    _ ≤ (2 / firstLiMass) * (1 / Real.pi *
        (Real.log t ^ (2 - s) + Real.log t ^ (2 - s) / ((s - 2) * Real.log 2))) := by gcongr
    _ = A * Real.log t ^ (2 - s) := by dsimp [A]; ring

private theorem construct_adaptive_grid {μ : Measure ℝ} {s H Y θ A B : ℝ}
    (hs : 2 < s) (hs3 : s < 3) (hH : 0 < H) (hsH : s ≤ Real.log H)
    (hY : Real.log H ≤ Y) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 0 < A) (hB : 0 < B)
    (S : Set ℝ) (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hMoment : ∀ t ≥ H, let F := fun x : ℝ => x / Real.log x ^ s
      IntegrableOn F (Ioi t) μ ∧ (∫ x in Ioi t, F x ∂μ) ≤ A * Real.log t ^ (2 - s))
    (hAnchor : ∀ t ≥ H, let F := fun x : ℝ => x / Real.log x ^ s
      ∃ v ∈ S ∩ Ioi t, (∫ x in Ioi t, |F x - F v| ∂μ) ≤ B * Real.log t ^ (2 - s)) :
    let p := (3 - s) / 2
    let K := (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)
    let F := fun x : ℝ => x / Real.log x ^ s
    ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
      (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
      (sites.card : ℝ) ≤ 2 * K * Y / θ + 1 ∧
      (∫ x in Ioi H, |F x - F (Q x)| ∂μ) ≤ (2 * A * K * θ + B) * Y ^ (2 - s) := by
  dsimp only
  let p := (3 - s) / 2
  let K := (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)
  have hH1 : 1 ≤ Real.log H := by linarith
  have hH0 := zero_lt_one.trans_le hH1
  obtain ⟨N, hNY, hN2Y, hbands⟩ := exists_dyadic_cut hH0 hY
  let b (j : ℕ) := Real.log H * (2 : ℝ) ^ j
  let d (j : ℕ) := θ * (b j / Y) ^ ((s - 1) / 2)
  obtain ⟨hd, hn, hsum⟩ := adaptive_budget_totals hs hs3 hH1 hθ hθ1 hY hN2Y hbands
  obtain ⟨Q, sites, hQ, hvalues, hallowed, hcard, hcost⟩ :=
    construct_ordinate_band_grid N d hs hH hsH hd S hS hMoment hAnchor
  have hcard0 : sites.card ≤ (∑ j ∈ range N, ⌈b j / d j⌉₊) + 1 := hcard
  have hcard' : (sites.card : ℝ) ≤ (↑(∑ j ∈ range N, ⌈b j / d j⌉₊) : ℝ) + 1 := by
    exact_mod_cast hcard0
  have hpow : b N ^ (2 - s) ≤ Y ^ (2 - s) :=
    Real.rpow_le_rpow_of_nonpos (hH0.trans_le hY) hNY (by linarith)
  refine ⟨Q, sites, hQ, hvalues, hallowed, hcard'.trans (add_le_add_left hn 1), ?_⟩
  calc
    _ ≤ _ := hcost
    _ ≤ 2 * A * (K * θ * Y ^ (2 - s)) + B * Y ^ (2 - s) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_left hpow hB.le)
    _ = _ := by ring

/-- Adaptive logarithmic cells attain a uniform finite-site bound on the strict tail. -/
theorem referenceLaw_tail_adaptive_sites_upper (s : ℝ) (hs : 2 < s) (hs3 : s < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set ℝ), (∀ᵐ x ∂referenceLaw, x ∈ S) →
      ∀ᶠ H : ℝ in atTop,
        ∀ (Y θ : ℝ), Real.log H ≤ Y → 0 < θ → θ ≤ 1 →
          let F := fun x : ℝ => x / Real.log x ^ s
          ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
            (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
            (sites.card : ℝ) ≤ C * Y / θ + 1 ∧
            (∫ x in Ioi H, |F x - F (Q x)| ∂referenceLaw) ≤ C * (1 + θ) * Y ^ (2 - s) := by
  obtain ⟨A, T₀, hA, _, hMoment⟩ := reference_moment_upper hs
  let p := (3 - s) / 2
  let K := (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)
  let E := 5 / (Real.pi * firstLiMass)
  let B := A + E
  let C := max (2 * K) (max (2 * A * K) B)
  have hp : 0 < p := by dsimp [p]; linarith
  have hK : 0 < K :=
    div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hp))
  have hE : 0 < E := by dsimp [E]; positivity [firstLiMass_pos]
  have hB : 0 < B := add_pos hA hE
  have hC : 0 < C := (mul_pos (by norm_num) hK).trans_le (le_max_left _ _)
  have hCB : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCA : 2 * A * K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro S hS
  obtain ⟨U, hU⟩ := eventually_atTop.mp (referenceLaw_tail_anchor_bounds s hs S hS)
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop U,
    eventually_ge_atTop (Real.exp s)] with H hTH hUH hExp
  intro Y θ hY hθ hθ1
  dsimp only
  have hH := (Real.exp_pos s).trans_le hExp
  have hsH : s ≤ Real.log H := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos s) hExp
  have hAnch (t : ℝ) (ht : H ≤ t) :
      let F := fun x : ℝ => x / Real.log x ^ s
      ∃ v ∈ S ∩ Ioi t,
        (∫ x in Ioi t, |F x - F v| ∂referenceLaw) ≤ B * Real.log t ^ (2 - s) := by
    dsimp only
    obtain ⟨v, hv, hvCost⟩ := (hU t (hUH.trans ht)).2
    have hl : 1 ≤ Real.log t := (by linarith : 1 ≤ s).trans
      (hsH.trans (Real.log_le_log hH ht))
    have hp : Real.log t ^ (1 - s) ≤ Real.log t ^ (2 - s) :=
      Real.rpow_le_rpow_of_exponent_le hl (by linarith)
    refine ⟨v, ⟨hv.1, hv.2.1⟩, hvCost.trans ?_⟩
    calc
      _ ≤ A * Real.log t ^ (2 - s) + E * Real.log t ^ (2 - s) :=
        add_le_add (hMoment t (hTH.trans ht)).2 (mul_le_mul_of_nonneg_left hp hE.le)
      _ = _ := by simp [B, add_mul]
  obtain ⟨Q, sites, hQ, hvalues, hallowed, hcard, hcost⟩ :=
    construct_adaptive_grid hs hs3 hH hsH hY hθ hθ1 hA hB S hS
      (fun t ht => hMoment t (hTH.trans ht)) hAnch
  have hY0 : 0 ≤ Y := by linarith [hsH.trans hY]
  refine ⟨Q, sites, hQ, hvalues, hallowed, hcard.trans ?_, hcost.trans ?_⟩
  · have hCk : 2 * K ≤ C := le_max_left _ _
    gcongr
  · have hcoef : 2 * A * K * θ + B ≤ C * (1 + θ) := by
      calc
        _ ≤ C * θ + C := add_le_add (mul_le_mul_of_nonneg_right hCA hθ.le) hCB
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hY0 _)

end D5.S3.Weil.ZetaTail.TailAdaptiveSites
