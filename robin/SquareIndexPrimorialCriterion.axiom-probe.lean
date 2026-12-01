/- GID: D5/S3/Arith/Robin/SquareIndexPrimorialCriterion
   generality: I
   mirror-B: D5/B/S3/Arith/Robin/SquareIndexPrimorialCriterion
   mirror-E: none(waiver:general-asymptotic-analysis)
   anchors: []
   utility: none
   digest: Characterize RH by one side of the primorial slope at square-indexed primes. -/
import D5.S3.Arith.Robin.PrimorialRobinSlope
import D5.S3.Arith.Robin.SquareIndexThetaSampling
import D5.S3.Weil.Mertens.Cryptids.Schoenfeld
import D5.S3.Weil.Mertens.PsiPowerExcursions
import D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction

/-! One-sided Robin slope bounds along square-indexed primes characterize RH. -/

open Filter Set
open scoped BigOperators Interval Topology

namespace D5.S3.Arith.Robin.PrimorialRobinSlope

noncomputable section

set_option autoImplicit false

/-- The corresponding criterion in terms of the literal primorial slope. -/
def SampledSlopeBound (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    let p := (squareIndexPrime j : ℝ)
    η * (p ^ 2 * Real.log p * slope (squareIndexPrime j)) ≤
      C * (Real.sqrt p * Real.log p ^ 2)

theorem sampledSlopeBound_iff_sampledThetaBound {η : ℝ}
    (hη : η = 1 ∨ η = -1) : SampledSlopeBound η ↔ SampledThetaBound η := by
  have hηabs : |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
  obtain ⟨A, hA, hAspec⟩ := slope_signed_asymptotic
  have hAlo : ∀ᶠ p : ℕ in atTop, (1 / 2 : ℝ) < A p :=
    (tendsto_order.1 hA).1 _ (by norm_num)
  have hAhi : ∀ᶠ p : ℕ in atTop, A p < 2 :=
    (tendsto_order.1 hA).2 _ (by norm_num)
  have hlog : ∀ᶠ p : ℕ in atTop, 1 ≤ Real.log (p : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hdata : ∀ᶠ j : ℕ in atTop,
      let p := (squareIndexPrime j : ℝ)
      let a := A (squareIndexPrime j)
      let E := η * (Chebyshev.theta p - p)
      let S := η * (p ^ 2 * Real.log p * slope (squareIndexPrime j))
      (1 / 2 : ℝ) < a ∧ a < 2 ∧
        0 ≤ Real.sqrt p * Real.log p ^ 2 ∧
        Real.log p ≤ Real.sqrt p * Real.log p ^ 2 ∧
        |S - a * E| ≤ 3 * Real.log p := by
    filter_upwards [squareIndexPrime_tendsto.eventually hAlo,
      squareIndexPrime_tendsto.eventually hAhi, squareIndexPrime_tendsto.eventually hAspec,
      squareIndexPrime_tendsto.eventually hlog] with j hlo hhi hspec hlogj
    dsimp only
    let p := (squareIndexPrime j : ℝ)
    have hp : (squareIndexPrime j).Prime := Nat.prime_nth_prime _
    have hp1 : 1 ≤ p := by
      change (1 : ℝ) ≤ (squareIndexPrime j : ℝ)
      exact_mod_cast hp.one_lt.le
    have hs : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp1
    have hlogj' : 1 ≤ Real.log p := hlogj
    have hscale : Real.log p ≤ Real.sqrt p * Real.log p ^ 2 := calc
      _ ≤ Real.log p ^ 2 := by nlinarith only [hlogj']
      _ = 1 * Real.log p ^ 2 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    have herr := (hspec hp).2
    refine ⟨hlo, hhi, by positivity, hscale, ?_⟩
    rw [show η * (p ^ 2 * Real.log p * slope (squareIndexPrime j)) -
      A (squareIndexPrime j) * (η * (Chebyshev.theta p - p)) =
      η * (p ^ 2 * Real.log p * slope (squareIndexPrime j) -
        A (squareIndexPrime j) * (Chebyshev.theta p - p)) by ring,
      abs_mul η, hηabs, one_mul]
    exact herr
  constructor
  · rintro ⟨C, hC, hS⟩
    refine ⟨2 * (C + 3), by positivity, ?_⟩
    filter_upwards [hS, hdata] with j hSj hd
    dsimp only at hSj hd ⊢
    let p := (squareIndexPrime j : ℝ)
    let a := A (squareIndexPrime j)
    let E := η * (Chebyshev.theta p - p)
    let S := η * (p ^ 2 * Real.log p * slope (squareIndexPrime j))
    let H := Real.sqrt p * Real.log p ^ 2
    obtain ⟨hal, _, hH, hlog, he⟩ := hd
    have he' := (abs_le.mp he).1
    have ha : 0 < a := by linarith only [hal]
    have hE : a * E ≤ (C + 3) * H := by
      change -(3 * Real.log p) ≤ S - a * E at he'
      change S ≤ C * H at hSj
      change Real.log p ≤ H at hlog
      linarith only [he', hSj, hlog]
    change E ≤ 2 * (C + 3) * H
    have hCh : 0 ≤ (C + 3) * H := mul_nonneg (by linarith) hH
    have hdouble : 0 ≤ 2 * (C + 3) * H := by linarith only [hCh]
    have hmul : (C + 3) * H ≤ a * (2 * (C + 3) * H) := calc
      _ = (1 / 2 : ℝ) * (2 * (C + 3) * H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hal.le hdouble
    apply (mul_le_mul_iff_left₀ ha).mp
    rw [mul_comm E a, mul_comm (2 * (C + 3) * H) a]
    exact hE.trans hmul
  · rintro ⟨C, hC, hE⟩
    refine ⟨2 * C + 3, by positivity, ?_⟩
    filter_upwards [hE, hdata] with j hEj hd
    dsimp only at hEj hd ⊢
    let p := (squareIndexPrime j : ℝ)
    let a := A (squareIndexPrime j)
    let E := η * (Chebyshev.theta p - p)
    let S := η * (p ^ 2 * Real.log p * slope (squareIndexPrime j))
    let H := Real.sqrt p * Real.log p ^ 2
    obtain ⟨hal, hah, hH, hlog, he⟩ := hd
    have he' := (abs_le.mp he).2
    have ha : 0 ≤ a := by linarith only [hal]
    change E ≤ C * H at hEj
    have hent := (mul_le_mul_of_nonneg_left hEj ha).trans
      (mul_le_mul_of_nonneg_right hah.le (mul_nonneg hC hH))
    change S - a * E ≤ 3 * Real.log p at he'
    change Real.log p ≤ H at hlog
    change S ≤ (2 * C + 3) * H
    linarith only [he', hent, hlog]

private theorem thetaScale_lt_power {σ C : ℝ} (hσ : 1 / 2 < σ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * thetaScale x ≤ x ^ σ := by
  have hp := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (sub_pos.mpr hσ)).tendsto_div_nhds_zero
  have hlim : Tendsto (fun x : ℝ => thetaScale x / x ^ σ) atTop (𝓝 0) := by
    refine hp.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hpow : x ^ σ = Real.sqrt x * x ^ (σ - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      congr 1
      ring
    rw [Real.rpow_two, hpow, thetaScale]
    field_simp [(Real.sqrt_pos.2 hx0).ne',
      (Real.rpow_pos_of_pos hx0 _).ne']
  have hC1 : 0 < C + 1 := by linarith
  have hsmall : ∀ᶠ x : ℝ in atTop, thetaScale x / x ^ σ < 1 / (C + 1) :=
    (tendsto_order.1 hlim).2 _ (by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall] with x hx h
  have hx0 : 0 < x := by linarith
  have hxσ : 0 < x ^ σ := Real.rpow_pos_of_pos hx0 _
  have hm : (C + 1) * thetaScale x < x ^ σ := by
    have hb := (div_lt_iff₀ hxσ).mp h
    have hb' : thetaScale x < x ^ σ / (C + 1) :=
      hb.trans_eq (by simp [div_eq_mul_inv, mul_comm])
    rw [mul_comm]
    exact (lt_div_iff₀ hC1).mp hb'
  have hnonneg : 0 ≤ thetaScale x := by unfold thetaScale; positivity
  linarith only [hm, hnonneg]

private theorem sampledThetaBound_of_RH {η : ℝ} (hη : η = 1 ∨ η = -1)
    (hRH : RiemannHypothesis) : SampledThetaBound η := by
  obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hηabs : |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hcast : Tendsto (fun j : ℕ => (squareIndexPrime j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp squareIndexPrime_tendsto
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  refine ⟨7 / 8 + |B|, by positivity, ?_⟩
  filter_upwards [hcast.eventually (eventually_ge_atTop (5000 : ℝ)), hlog] with j hj hl
  dsimp only
  let p := (squareIndexPrime j : ℝ)
  have hlogp : 1 ≤ Real.log p := hl
  have hψ : |Chebyshev.psi p - p| ≤ (7 / 8 : ℝ) * thetaScale p := by
    simpa only [ConjectureMachines.Semantics.Riemann.SchoenfeldPsiBound,
      thetaScale, mul_assoc, p] using
      ConjectureMachines.Semantics.Riemann.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le hRH hj
  have ht0 : 0 ≤ Chebyshev.psi p - Chebyshev.theta p :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi p)
  have ht : Chebyshev.psi p - Chebyshev.theta p ≤ |B| * Real.sqrt p :=
    (hB p).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg p))
  have ht' : |Chebyshev.theta p - Chebyshev.psi p| ≤ |B| * thetaScale p := by
    rw [abs_sub_comm, abs_of_nonneg ht0]
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg B))
    unfold thetaScale
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1 ≤ Real.log p ^ 2 by nlinarith only [hlogp])
        (Real.sqrt_nonneg p)
  change η * (Chebyshev.theta p - p) ≤ (7 / 8 + |B|) * thetaScale p
  calc
    _ ≤ |η * (Chebyshev.theta p - p)| := le_abs_self _
    _ = |Chebyshev.theta p - p| := by rw [abs_mul, hηabs, one_mul]
    _ ≤ |Chebyshev.theta p - Chebyshev.psi p| + |Chebyshev.psi p - p| := by
      simpa only [sub_add_sub_cancel] using
        (abs_add_le (Chebyshev.theta p - Chebyshev.psi p) (Chebyshev.psi p - p))
    _ ≤ _ := by linarith only [ht', hψ]

/-- For either fixed sign, the square-index primorial slope criterion
is equivalent to Mathlib's Riemann hypothesis. -/
theorem riemannHypothesis_iff_sampledSlopeBound {η : ℝ} (hη : η = 1 ∨ η = -1) :
    RiemannHypothesis ↔ SampledSlopeBound η := by
  refine ⟨fun h => (sampledSlopeBound_iff_sampledThetaBound hη).2
    (sampledThetaBound_of_RH hη h), ?_⟩
  intro hh
  obtain ⟨C, hC, hpsi⟩ := sampledThetaBound_realPsi hη
    ((sampledSlopeBound_iff_sampledThetaBound hη).1 hh)
  apply D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction.golden_right_half_strip_implies_rh
  intro ρ hzero hρ hρlt
  let σ := (1 / 2 + ρ.re) / 2
  have hσ : 1 / 2 < σ := by dsimp [σ]; linarith only [hρ]
  have hσρ : σ < ρ.re := by dsimp [σ]; linarith only [hρ]
  have hglobal : ∀ᶠ x : ℝ in atTop, η * (Chebyshev.psi x - x) ≤ x ^ σ := by
    filter_upwards [hpsi, thetaScale_lt_power hσ hC] with x h1 h2
    exact h1.trans h2
  obtain ⟨X, hX⟩ := eventually_atTop.1 hglobal
  obtain ⟨hp, hm⟩ := PsiPowerExcursions.psi_two_sided_power_excursions_of_off_line_zero
      (by linarith : 0 < σ) hσρ hρlt hzero 1 one_pos X
  rcases hη with rfl | rfl
  · obtain ⟨u, hu, hv⟩ := hp
    have hb := hX u hu.le
    linarith only [hb, hv]
  · obtain ⟨v, hv, hw⟩ := hm
    have hb := hX v hv.le
    linarith only [hb, hw]

end

end D5.S3.Arith.Robin.PrimorialRobinSlope
#print axioms D5.S3.Arith.Robin.PrimorialRobinSlope.riemannHypothesis_iff_sampledSlopeBound
