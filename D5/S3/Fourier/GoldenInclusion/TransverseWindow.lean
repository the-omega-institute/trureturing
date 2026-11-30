/- GID: D5/S3/Fourier/GoldenInclusion/TransverseWindow
   generality: G
   mirror-B: D5/B/S3/Fourier/GoldenInclusion/TransverseWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quadratic norm approximation gives transverse return windows for a periodic defect. -/

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
Omega original.

A quadratic approximation of a periodic defect by a coercive seminorm gives inner and
outer windows for the nearest integer indices of small real shifts.
-/

namespace Omega.Fourier.GoldenInclusion

open Metric Set

private theorem exists_transverse_minimum (α : ℝ) (D : Seminorm ℝ (ℝ × ℝ))
    {c C : ℝ} (hc : 0 < c) (hlower : ∀ z, c * ‖z‖ ≤ D z)
    (hupper : ∀ z, D z ≤ C * ‖z‖) :
    ∃ s₀ : ℝ, 0 < D (s₀, α * s₀ + 1) ∧ ∀ s : ℝ, D (s₀, α * s₀ + 1) ≤ D (s, α * s + 1) := by
  let upperConstant : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hD : Continuous D := by
    apply Seminorm.continuous_of_le (q := upperConstant • normSeminorm ℝ (ℝ × ℝ))
    · change Continuous (fun z : ℝ × ℝ => (upperConstant : ℝ) * ‖z‖)
      exact continuous_norm.const_mul _
    · intro z
      rw [smul_apply, coe_normSeminorm, NNReal.smul_def]
      exact (hupper z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  let R := D (0, 1) / c
  have hR : 0 ≤ R := div_nonneg (apply_nonneg D _) hc.le
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR, hR⟩
  have hcont : Continuous (fun s : ℝ => D (s, α * s + 1)) :=
    hD.comp (continuous_id.prodMk ((continuous_const.mul continuous_id).add continuous_const))
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  refine ⟨s₀, ?_, fun s => ?_⟩
  · apply lt_of_lt_of_le (mul_pos hc (norm_pos_iff.mpr ?_)) (hlower _)
    intro h
    have hs : s₀ = 0 := congrArg Prod.fst h
    have ht : α * s₀ + 1 = 0 := congrArg Prod.snd h
    simp [hs] at ht
  · by_cases hs : s ∈ Icc (-R) R
    · exact hmin hs
    · have habs : R ≤ |s| := by
        by_contra! h
        obtain ⟨hleft, hright⟩ := abs_lt.mp h
        exact hs ⟨hleft.le, hright.le⟩
      calc
        D (s₀, α * s₀ + 1) ≤ D (0, α * 0 + 1) := hmin h0
        _ = c * R := by rw [mul_zero, zero_add]; exact (mul_div_cancel₀ _ hc.ne').symm
        _ ≤ c * |s| := mul_le_mul_of_nonneg_left habs hc.le
        _ ≤ c * ‖(s, α * s + 1)‖ := by
          rw [Prod.norm_mk, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le
        _ ≤ D (s, α * s + 1) := hlower _

private theorem small_sublevel_rounding {Ψ : ℝ × ℝ → ℝ} (D : Seminorm ℝ (ℝ × ℝ))
    (hΨ : Continuous Ψ) (hnonneg : ∀ z, 0 ≤ Ψ z)
    (hperiod : ∀ (z : ℝ × ℝ) (n m : ℤ), Ψ (z + ((n : ℝ), (m : ℝ))) = Ψ z)
    (hzero : ∀ z, Ψ z = 0 → ∃ n m : ℤ, z = (↑n, ↑m))
    {c M r : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hr : 0 < r)
    (hlower : ∀ z, c * ‖z‖ ≤ D z)
    (happrox : ∀ z, ‖z‖ ≤ r → |Ψ z - D z| ≤ M * ‖z‖ ^ 2) :
    ∃ εloc > 0, ∀ (ε : ℝ), ε < εloc → ∀ x y : ℝ, Ψ (x, y) ≤ ε →
      ‖(x - ↑(round x), y - ↑(round y))‖ ≤ (2 / c) * ε := by
  let ρ := min r (c / (2 * (M + 1)))
  have hρ : 0 < ρ := lt_min hr (div_pos hc (by positivity))
  have hρr : ρ ≤ r := min_le_left _ _
  have hρM : M * ρ ≤ c / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (M + 1) by positivity)).mp
      (min_le_right r (c / (2 * (M + 1))))
    nlinarith
  have hlocal (z : ℝ × ℝ) (hz : ‖z‖ < ρ) : (c / 2) * ‖z‖ ≤ Ψ z := by
    have herror := (abs_le.mp (happrox z (hz.le.trans hρr))).1
    have hM' := mul_le_mul_of_nonneg_left hz.le hM
    have hquad := mul_le_mul_of_nonneg_right (hM'.trans hρM) (norm_nonneg z)
    linarith [hlower z, show M * ‖z‖ ^ 2 = M * ‖z‖ * ‖z‖ by ring]
  -- The centered fundamental cell meets the integer lattice only at the origin.
  let K := closedBall (0 : ℝ × ℝ) (1 / 2) \ ball 0 ρ
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hpositive (z : ℝ × ℝ) (hz : z ∈ K) : 0 < Ψ z := by
    apply lt_of_le_of_ne (hnonneg z)
    intro heq
    obtain ⟨n, m, rfl⟩ := hzero z heq.symm
    have hhalf : max |(n : ℝ)| |(m : ℝ)| ≤ 1 / 2 := by
      simpa only [mem_closedBall, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs] using hz.1
    have int_eq_zero (k : ℤ) (hk : |(k : ℝ)| ≤ 1 / 2) : k = 0 := by
      have hlt : |(k : ℝ)| < 1 := hk.trans_lt (by norm_num)
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hlt
      exact hlt
    have hn := int_eq_zero n ((le_max_left _ _).trans hhalf)
    have hm := int_eq_zero m ((le_max_right _ _).trans hhalf)
    exact hz.2 (by simpa [hn, hm] using mem_ball_self (x := (0 : ℝ × ℝ)) hρ)
  have hgap : ∃ q > 0, ∀ z ∈ K, q ≤ Ψ z := by
    by_cases hne : K.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hΨ.continuousOn
      exact ⟨Ψ z, hpositive z hz, fun _ hw => hmin hw⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨εloc, hεloc, hgap⟩ := hgap
  refine ⟨εloc, hεloc, fun ε hε x y hxy => ?_⟩
  let z : ℝ × ℝ := (x - ↑(round x), y - ↑(round y))
  have hcell : z ∈ closedBall (0 : ℝ × ℝ) (1 / 2) := by
    simpa only [z, mem_closedBall, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs, max_le_iff]
      using And.intro (abs_sub_round x) (abs_sub_round y)
  have hzε : Ψ z ≤ ε := by
    have heq : z + ((round x : ℝ), (round y : ℝ)) = (x, y) := by simp [z]
    rw [← hperiod z (round x) (round y), heq]
    exact hxy
  have hzρ : ‖z‖ < ρ := by
    by_contra! hz
    have hzK : z ∈ K := ⟨hcell, by simpa only [mem_ball, dist_zero_right, not_lt] using hz⟩
    exact (not_lt_of_ge (hgap z hzK)) (hzε.trans_lt hε)
  have hbound : ‖z‖ ≤ ε / (c / 2) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (hlocal z hzρ).trans hzε)
  calc
    ‖z‖ ≤ ε / (c / 2) := hbound
    _ = (2 / c) * ε := by rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm ε]

/-- Small sublevels of the defect along the line of slope `α` are bracketed by nearest
integer return errors of radius `ε / κ ± B * ε ^ 2`. The inner window constructs a real
shift using the attained transverse minimizer. The outer window controls every real shift
in the closed sublevel by the same uniform displacement bound `A * ε`. -/
theorem transverse_window_sandwich (α : ℝ) {Ψ : ℝ × ℝ → ℝ} (D : Seminorm ℝ (ℝ × ℝ))
    (hΨ : Continuous Ψ) (hnonneg : ∀ z, 0 ≤ Ψ z)
    (hperiod : ∀ (z : ℝ × ℝ) (n m : ℤ), Ψ (z + ((n : ℝ), (m : ℝ))) = Ψ z)
    (hzero : ∀ z, Ψ z = 0 → ∃ n m : ℤ, z = (↑n, ↑m))
    {c C M r : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hr : 0 < r)
    (hlower : ∀ z, c * ‖z‖ ≤ D z) (hupper : ∀ z, D z ≤ C * ‖z‖)
    (happrox : ∀ z, ‖z‖ ≤ r → |Ψ z - D z| ≤ M * ‖z‖ ^ 2) :
    ∃ s₀ κ A B ε₀ : ℝ, κ = D (s₀, α * s₀ + 1) ∧ 0 < κ ∧
      (∀ s : ℝ, κ ≤ D (s, α * s + 1)) ∧ 0 < A ∧ 0 < B ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (∀ n : ℤ,
          let δ := α * (n : ℝ) - ↑(round (α * (n : ℝ)))
          let τ := (n : ℝ) + s₀ * δ
          |δ| ≤ ε / κ - B * ε ^ 2 →
            Ψ (τ, α * τ) ≤ ε ∧ |τ - (n : ℝ)| ≤ A * ε ∧ round τ = n) ∧
        (∀ τ : ℝ, Ψ (τ, α * τ) ≤ ε →
          let n := round τ
          |τ - (n : ℝ)| ≤ A * ε ∧
            |α * (n : ℝ) - ↑(round (α * (n : ℝ)))| ≤ ε / κ + B * ε ^ 2) := by
  obtain ⟨s₀, hκ, hmin⟩ := exists_transverse_minimum α D hc hlower hupper
  obtain ⟨εloc, hεloc, hloc⟩ := small_sublevel_rounding D hΨ hnonneg hperiod hzero hc hM hr
    hlower happrox
  let v : ℝ × ℝ := (s₀, α * s₀ + 1)
  let κ := D v
  change 0 < κ at hκ
  change ∀ s : ℝ, κ ≤ D (s, α * s + 1) at hmin
  have htransverse (s δ : ℝ) : κ * |δ| ≤ D (s, α * s + δ) := by
    by_cases hδ : δ = 0
    · simpa only [hδ, abs_zero, mul_zero, add_zero] using apply_nonneg D (s, α * s)
    · have hscale : δ • (s / δ, α * (s / δ) + 1) = (s, α * s + δ) := by
        ext
        · change δ * (s / δ) = s
          field_simp
        · change δ * (α * (s / δ) + 1) = α * s + δ
          field_simp
      rw [← hscale, map_smul_eq_mul, Real.norm_eq_abs, mul_comm κ]
      exact mul_le_mul_of_nonneg_left (hmin (s / δ)) (abs_nonneg δ)
  let A := 2 / c + ‖v‖ / κ + 1
  have hA₁ : 2 / c ≤ A := by
    dsimp only [A]
    linarith [div_nonneg (norm_nonneg v) hκ.le]
  have hA₂ : ‖v‖ / κ ≤ A := by
    dsimp only [A]
    linarith [div_pos (show (0 : ℝ) < 2 by norm_num) hc]
  have hA : 0 < A := (div_pos (by norm_num) hc).trans_le hA₁
  let B := (M * A ^ 2 + 1) / κ
  have hB : 0 < B := by dsimp only [B]; positivity
  have hB' : M * A ^ 2 ≤ κ * B := by
    rw [show κ * B = M * A ^ 2 + 1 by dsimp only [B]; field_simp]
    linarith
  let ε₀ := min εloc (min r (1 / 2) / A)
  refine ⟨s₀, κ, A, B, ε₀, rfl, hκ, hmin, hA, hB,
    lt_min hεloc (div_pos (lt_min hr (by norm_num)) hA), fun ε hε hε₀ => ?_⟩
  have hAε : A * ε < min r (1 / 2) := by
    rw [mul_comm]
    apply (lt_div_iff₀ hA).mp
    exact hε₀.trans_le (min_le_right _ _)
  have herror (z : ℝ × ℝ) (hz : ‖z‖ ≤ A * ε) :
      |Ψ z - D z| ≤ κ * B * ε ^ 2 := by
    have hsmall : ‖z‖ ≤ r := hz.trans (hAε.le.trans (min_le_left _ _))
    have hsq : ‖z‖ ^ 2 ≤ (A * ε) ^ 2 := by
      nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
    calc
      |Ψ z - D z| ≤ M * ‖z‖ ^ 2 := happrox z hsmall
      _ ≤ M * (A * ε) ^ 2 := mul_le_mul_of_nonneg_left hsq hM
      _ = M * A ^ 2 * ε ^ 2 := by ring
      _ ≤ κ * B * ε ^ 2 := mul_le_mul_of_nonneg_right hB' (sq_nonneg ε)
  constructor
  · intro n
    let m := round (α * (n : ℝ))
    let δ := α * (n : ℝ) - (m : ℝ)
    let τ := (n : ℝ) + s₀ * δ
    change |δ| ≤ ε / κ - B * ε ^ 2 → Ψ (τ, α * τ) ≤ ε ∧
      |τ - (n : ℝ)| ≤ A * ε ∧ round τ = n
    intro hδ
    have hδ' : |δ| ≤ ε / κ := hδ.trans (sub_le_self _ (mul_nonneg hB.le (sq_nonneg ε)))
    have hz : ‖δ • v‖ ≤ A * ε := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |δ| * ‖v‖ ≤ (ε / κ) * ‖v‖ := mul_le_mul_of_nonneg_right hδ' (norm_nonneg v)
        _ = (‖v‖ / κ) * ε := by ring
        _ ≤ A * ε := mul_le_mul_of_nonneg_right hA₂ hε.le
    have hshift : δ • v + ((n : ℝ), (m : ℝ)) = (τ, α * τ) := by
      ext
      · change δ * s₀ + (n : ℝ) = (n : ℝ) + s₀ * δ
        ring
      · change δ * (α * s₀ + 1) + (m : ℝ) = α * ((n : ℝ) + s₀ * δ)
        dsimp only [δ]
        ring
    have hτ : |τ - (n : ℝ)| ≤ A * ε := by
      have hfst : ‖(δ • v).1‖ ≤ ‖δ • v‖ := le_max_left _ _
      rw [Real.norm_eq_abs] at hfst
      have heq : (δ • v).1 = τ - (n : ℝ) := by
        change δ * s₀ = (n : ℝ) + s₀ * δ - (n : ℝ)
        ring
      rw [heq] at hfst
      exact hfst.trans hz
    refine ⟨?_, hτ, ?_⟩
    · rw [← hshift, hperiod]
      have hupperΨ := (abs_le.mp (herror (δ • v) hz)).2
      rw [map_smul_eq_mul, Real.norm_eq_abs] at hupperΨ
      change Ψ (δ • v) - |δ| * κ ≤ _ at hupperΨ
      have hlinear := mul_le_mul_of_nonneg_right hδ hκ.le
      rw [sub_mul, div_mul_cancel₀ _ hκ.ne'] at hlinear
      nlinarith only [hupperΨ, hlinear]
    · have hhalf := abs_lt.mp (hτ.trans_lt (hAε.trans_le (min_le_right _ _)))
      exact round_eq_iff.mpr ⟨by linarith [hhalf.1], by linarith [hhalf.2]⟩
  · intro τ hτ
    let n := round τ
    let m := round (α * τ)
    let s := τ - (n : ℝ)
    let δ := α * (n : ℝ) - (m : ℝ)
    let z : ℝ × ℝ := (s, α * s + δ)
    have hz' : α * s + δ = α * τ - (m : ℝ) := by dsimp only [s, δ]; ring
    have hz : ‖z‖ ≤ A * ε := by
      have heq : z = (τ - ↑(round τ), α * τ - ↑(round (α * τ))) :=
        Prod.ext rfl hz'
      rw [heq]
      exact (hloc ε (hε₀.trans_le (min_le_left _ _)) τ (α * τ) hτ).trans
        (mul_le_mul_of_nonneg_right hA₁ hε.le)
    have hshift : z + ((n : ℝ), (m : ℝ)) = (τ, α * τ) := by
      apply Prod.ext
      · change τ - (n : ℝ) + (n : ℝ) = τ
        ring
      · change α * s + δ + (m : ℝ) = α * τ
        rw [hz']
        ring
    have hΨz : Ψ z ≤ ε := by rwa [← hperiod z n m, hshift]
    have hs : |s| ≤ A * ε := (le_max_left |s| |α * s + δ|).trans hz
    have hδ : κ * |δ| ≤ ε + κ * B * ε ^ 2 := by
      have hlowΨ := (abs_le.mp (herror z hz)).1
      linarith [htransverse s δ]
    change |s| ≤ A * ε ∧ |α * (n : ℝ) - ↑(round (α * (n : ℝ)))| ≤ ε / κ + B * ε ^ 2
    refine ⟨hs, (round_le (α * (n : ℝ)) m).trans ?_⟩
    calc
      |δ| ≤ (ε + κ * B * ε ^ 2) / κ :=
        (le_div_iff₀ hκ).mpr (by rw [mul_comm]; exact hδ)
      _ = ε / κ + B * ε ^ 2 := by field_simp

end Omega.Fourier.GoldenInclusion
