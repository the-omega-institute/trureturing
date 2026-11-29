/- GID: D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Optimize the affine inverse-moment bound and control the cutoff tail. -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-! Scalar measure statements for §§21–22 of Ordinary Petz Marginal Noise and
Boundary Testing. In the manuscript's notation, `ν = J μ`, so the moments
here are unnormalized and the affine maximum includes the factor `J`. -/

compile_only_with_mathlib

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace D5.S3.Quantum.Recovery.DefectMoments.PetzDefectMomentCertificate

private lemma integrable_power (ν : Measure ℝ) [IsFiniteMeasure ν] {B : ℝ}
    (hB : ∀ᵐ u ∂ν, 0 < u ∧ u ≤ B) (k : ℕ) :
    Integrable (fun u : ℝ => u ^ k) ν := by
  have hmeas : Measurable (fun u : ℝ => u ^ k) := measurable_id.pow_const k
  refine (integrable_const (B ^ k)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hB] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu.1.le k)]
  exact pow_le_pow_left₀ hu.1.le hu.2 k

private lemma integral_cubic (ν : Measure ℝ) [IsFiniteMeasure ν] {B : ℝ}
    (hB : ∀ᵐ u ∂ν, 0 < u ∧ u ≤ B) (a b c d : ℝ) :
    Integrable (fun u : ℝ => a + b * u + c * u ^ 2 + d * u ^ 3) ν ∧
      (∫ u : ℝ, (a + b * u + c * u ^ 2 + d * u ^ 3) ∂ν) =
        a * ν.real univ + b * (∫ u : ℝ, u ∂ν) +
          c * (∫ u : ℝ, u ^ 2 ∂ν) + d * (∫ u : ℝ, u ^ 3 ∂ν) := by
  let f : ℝ → ℝ := fun _ => a
  let g : ℝ → ℝ := fun u => b * u
  let h : ℝ → ℝ := fun u => c * u ^ 2
  let i : ℝ → ℝ := fun u => d * u ^ 3
  have ha : Integrable f ν := integrable_const a
  have hb : Integrable g ν := by
    simpa only [pow_one] using (integrable_power ν hB 1).const_mul b
  have hc : Integrable h ν := (integrable_power ν hB 2).const_mul c
  have hd : Integrable i ν := (integrable_power ν hB 3).const_mul d
  refine ⟨((ha.add hb).add hc).add hd, ?_⟩
  change (∫ u, (f + g + h + i) u ∂ν) = _
  rw [integral_add' ((ha.add hb).add hc) hd, integral_add' (ha.add hb) hc, integral_add' ha hb]
  simp only [f, h, i, integral_const_mul, integral_const, smul_eq_mul, mul_comm (ν.real univ) a]
  rw [show (∫ u, g u ∂ν) = b * (∫ u : ℝ, u ∂ν) from integral_const_mul b id]

/-- The exact integrated gap for an affine trial and its equality criterion. Purely
almost-everywhere positivity allows the spectral support to accumulate at zero. -/
theorem affine_variational_gap (ν : Measure ℝ) [IsFiniteMeasure ν] {B : ℝ}
    (hB : ∀ᵐ u ∂ν, 0 < u ∧ u ≤ B) (hinv : Integrable (fun u : ℝ => 1 / u) ν)
    (a b : ℝ) :
    let m₀ := ν.real univ
    let m₁ := ∫ u : ℝ, u ∂ν
    let m₂ := ∫ u : ℝ, u ^ 2 ∂ν
    let m₃ := ∫ u : ℝ, u ^ 3 ∂ν
    let Q := 2 * (m₀ * a + m₁ * b) - (m₁ * a ^ 2 + 2 * m₂ * a * b + m₃ * b ^ 2)
    let Δ := ∫ u : ℝ, (1 / u) ∂ν
    Q = (∫ u : ℝ, (2 * (a + b * u) - u * (a + b * u) ^ 2) ∂ν) ∧
      Δ - Q = (∫ u : ℝ, ((1 - u * (a + b * u)) ^ 2 / u) ∂ν) ∧
      Q ≤ Δ ∧ (Δ = Q ↔ ∀ᵐ u ∂ν, u * (a + b * u) = 1) := by
  intro m₀ m₁ m₂ m₃ Q Δ
  let trial (u : ℝ) : ℝ := 2 * (a + b * u) - u * (a + b * u) ^ 2
  let gap (u : ℝ) : ℝ := (1 - u * (a + b * u)) ^ 2 / u
  have htrial := integral_cubic ν hB (2 * a) (2 * b - a ^ 2) (-2 * a * b) (-b ^ 2)
  have hpoly : (fun u : ℝ => 2 * a + (2 * b - a ^ 2) * u +
      (-2 * a * b) * u ^ 2 + (-b ^ 2) * u ^ 3) = trial := by
    funext u
    dsimp only [trial]
    ring
  rw [hpoly] at htrial
  have hQ : (∫ u, trial u ∂ν) = Q := htrial.2.trans (by
    change 2 * a * m₀ + (2 * b - a ^ 2) * m₁ +
      (-2 * a * b) * m₂ + (-b ^ 2) * m₃ = Q
    dsimp only [Q]
    ring)
  have hgap : (fun u : ℝ => 1 / u - trial u) =ᵐ[ν] gap := by
    filter_upwards [hB] with u hu
    dsimp only [trial, gap]
    field_simp [hu.1.ne']
    ring
  have hgap_int : Integrable gap ν := (hinv.sub htrial.1).congr hgap
  have hgap_nonneg : 0 ≤ᵐ[ν] gap := hB.mono fun u hu =>
    div_nonneg (sq_nonneg (1 - u * (a + b * u))) hu.1.le
  have hid : Δ - Q = ∫ u, gap u ∂ν := by
    rw [← hQ]
    exact (integral_sub hinv htrial.1).symm.trans (integral_congr_ae hgap)
  have hbound : Q ≤ Δ := sub_nonneg.mp (by
    rw [hid]
    exact integral_nonneg_of_ae hgap_nonneg)
  refine ⟨hQ.symm, hid, hbound, ?_⟩
  rw [← sub_eq_zero, hid, integral_eq_zero_iff_of_nonneg_ae hgap_nonneg hgap_int]
  constructor
  · intro h
    filter_upwards [hB, h] with u hu hz
    change (1 - u * (a + b * u)) ^ 2 / u = 0 at hz
    have hs := (div_eq_zero_iff.mp hz).resolve_right hu.1.ne'
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hs)).symm
  · intro h
    filter_upwards [h] with u hu
    change (1 - u * (a + b * u)) ^ 2 / u = 0
    simp [hu]

/-- The affine maximum, including the singular Gram case. `L` uses the basis centered
at the mean for `u dν`. Its constant-trial term is `m₀²/m₁`. -/
theorem degree_one_certificate (ν : Measure ℝ) [IsFiniteMeasure ν] [NeZero ν] {B : ℝ}
    (hB : ∀ᵐ u ∂ν, 0 < u ∧ u ≤ B) (hinv : Integrable (fun u : ℝ => 1 / u) ν) :
    let m₀ := ν.real univ
    let m₁ := ∫ u : ℝ, u ∂ν
    let m₂ := ∫ u : ℝ, u ^ 2 ∂ν
    let m₃ := ∫ u : ℝ, u ^ 3 ∂ν
    let Q := fun c : ℝ × ℝ => 2 * (m₀ * c.1 + m₁ * c.2) -
      (m₁ * c.1 ^ 2 + 2 * m₂ * c.1 * c.2 + m₃ * c.2 ^ 2)
    let D := m₁ * m₃ - m₂ ^ 2
    let L := if D = 0 then m₀ ^ 2 / m₁ else
      m₀ ^ 2 / m₁ + (m₁ - m₀ * (m₂ / m₁)) ^ 2 / (D / m₁)
    let Δ := ∫ u : ℝ, (1 / u) ∂ν
    0 < m₁ ∧ 0 ≤ D ∧ (D = 0 ↔ ∀ᵐ u ∂ν, u = m₁ / m₀) ∧
      IsGreatest (range Q) L ∧ L ≤ Δ ∧
      (D = 0 → L = Δ) ∧ (0 < D → m₀ ^ 2 / m₁ < L) := by
  intro m₀ m₁ m₂ m₃ Q D L Δ
  have hm₀ : 0 < m₀ := measureReal_univ_pos
  have h₁ : Integrable (fun u : ℝ => u) ν := by
    simpa only [pow_one] using integrable_power ν hB 1
  have hnonneg : 0 ≤ᵐ[ν] (fun u : ℝ => u) := hB.mono fun _ hu => hu.1.le
  have hm₁ : 0 < m₁ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) ?_
    intro h
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg h₁).mp h.symm
    obtain ⟨u, hu, he⟩ := (hB.and hz).exists
    exact hu.1.ne' he
  let r := m₂ / m₁
  have hconst (c : ℝ) (hc : ∀ᵐ u ∂ν, u = c) :
      m₁ = m₀ * c ∧ m₂ = m₀ * c ^ 2 ∧ m₃ = m₀ * c ^ 3 := by
    refine ⟨?_, ?_, ?_⟩
    · exact (integral_congr_ae hc).trans (by rw [integral_const, smul_eq_mul])
    · exact (integral_congr_ae (hc.mono fun _ hu => congrArg (fun x : ℝ => x ^ 2) hu)).trans
        (by rw [integral_const, smul_eq_mul])
    · exact (integral_congr_ae (hc.mono fun _ hu => congrArg (fun x : ℝ => x ^ 3) hu)).trans
        (by rw [integral_const, smul_eq_mul])
  have hconst_D (c : ℝ) (hc : ∀ᵐ u ∂ν, u = c) : D = 0 := by
    obtain ⟨hfirst, hsecond, hthird⟩ := hconst c hc
    dsimp only [D]
    rw [hfirst, hsecond, hthird]
    ring
  -- Weighted variance computes the Gram determinant divided by the first moment.
  have hw := integral_cubic ν hB 0 (r ^ 2) (-2 * r) 1
  have hwpoly : (fun u : ℝ => 0 + r ^ 2 * u + (-2 * r) * u ^ 2 + 1 * u ^ 3) =
      (fun u : ℝ => u * (u - r) ^ 2) := by
    funext u
    ring
  rw [hwpoly] at hw
  have hwval : (∫ u : ℝ, (u * (u - r) ^ 2) ∂ν) = D / m₁ := hw.2.trans (by
    change 0 * m₀ + r ^ 2 * m₁ + (-2 * r) * m₂ + 1 * m₃ = D / m₁
    dsimp only [r, D]
    field_simp [hm₁.ne']
    ring)
  have hwn : 0 ≤ᵐ[ν] (fun u : ℝ => u * (u - r) ^ 2) :=
    hB.mono fun u hu => mul_nonneg hu.1.le (sq_nonneg (u - r))
  have hD : 0 ≤ D := by
    have hn : 0 ≤ D / m₁ := by rw [← hwval]; exact integral_nonneg_of_ae hwn
    simpa only [zero_mul] using (le_div_iff₀ hm₁).mp hn
  have hDzero : D = 0 ↔ ∀ᵐ u ∂ν, u = m₁ / m₀ := by
    constructor
    · intro hd
      have hwzero : (∫ u : ℝ, (u * (u - r) ^ 2) ∂ν) = 0 := by rw [hwval, hd, zero_div]
      have hz := (integral_eq_zero_iff_of_nonneg_ae hwn hw.1).mp hwzero
      have hr : ∀ᵐ u ∂ν, u = r := by
        filter_upwards [hB, hz] with u hu he
        change u * (u - r) ^ 2 = 0 at he
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hu.1.ne'))
      have hrval : r = m₁ / m₀ := (eq_div_iff hm₀.ne').mpr (by
        calc
          r * m₀ = m₀ * r := mul_comm _ _
          _ = m₁ := (hconst r hr).1.symm)
      simpa only [hrval] using hr
    · exact hconst_D (m₁ / m₀)
  have hQle (a b : ℝ) : Q (a, b) ≤ Δ := (affine_variational_gap ν hB hinv a b).2.2.1
  refine ⟨hm₁, hD, hDzero, ?_⟩
  by_cases hz : D = 0
  · have hvalue : Q (m₀ / m₁, 0) = m₀ ^ 2 / m₁ := by
      dsimp only [Q, Prod.fst, Prod.snd]
      field_simp [hm₁.ne']
      ring
    have hL : L = Q (m₀ / m₁, 0) := by
      dsimp only [L]
      rw [ite_eq_left hz, hvalue]
    have hexact : Δ = Q (m₀ / m₁, 0) := by
      apply (affine_variational_gap ν hB hinv (m₀ / m₁) 0).2.2.2.mpr
      filter_upwards [hDzero.mp hz] with u hu
      rw [hu]
      field_simp [hm₀.ne', hm₁.ne']
      ring
    have hLΔ : L = Δ := hL.trans hexact.symm
    refine ⟨⟨⟨(m₀ / m₁, 0), hL.symm⟩, ?_⟩, hLΔ.le, fun _ => hLΔ, ?_⟩
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      rw [hLΔ]
      exact hQle a b
    · intro hp
      exact ((ne_of_gt hp) hz).elim
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hz)
    let q := D / m₁
    let k := m₁ - m₀ * r
    have hq : 0 < q := div_pos hDpos hm₁
    have hdiag (a b : ℝ) :
        Q (a, b) = m₀ ^ 2 / m₁ - m₁ * (a + r * b - m₀ / m₁) ^ 2 +
          (2 * k * b - q * b ^ 2) := by
      dsimp only [Q, Prod.fst, Prod.snd, k, q, r, D]
      field_simp [hm₁.ne']
      ring
    have hline (b : ℝ) : 2 * k * b - q * b ^ 2 = k ^ 2 / q - q * (b - k / q) ^ 2 := by
      field_simp [hq.ne']
      ring
    have hL : L = m₀ ^ 2 / m₁ + k ^ 2 / q := ite_eq_right hz
    let b := k / q
    let a := m₀ / m₁ - r * b
    have hbest : Q (a, b) = L := by
      rw [hdiag, hline, hL]
      dsimp only [a, b]
      ring
    refine ⟨⟨⟨(a, b), hbest⟩, ?_⟩, ?_, fun hd => (hz hd).elim, ?_⟩
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      rw [hdiag, hline, hL]
      exact add_le_add (sub_le_self _ (mul_nonneg hm₁.le (sq_nonneg _)))
        (sub_le_self _ (mul_nonneg hq.le (sq_nonneg _)))
    · rw [← hbest]
      exact hQle a b
    · intro _
      -- A vanishing correction makes the ordinary variance zero as well.
      have hk : k ≠ 0 := by
        intro hk
        have hb : m₁ = m₀ * r := sub_eq_zero.mp hk
        have hr : r * m₁ = m₂ := div_mul_cancel₀ _ hm₁.ne'
        have hratio : m₂ = m₁ ^ 2 / m₀ := (eq_div_iff hm₀.ne').mpr (by
          calc
            m₂ * m₀ = (r * m₁) * m₀ := by rw [hr]
            _ = (m₀ * r) * m₁ := by ring
            _ = m₁ ^ 2 := by rw [← hb, pow_two])
        let c := m₁ / m₀
        have hv := integral_cubic ν hB (c ^ 2) (-2 * c) 1 0
        have hvpoly : (fun u : ℝ => c ^ 2 + (-2 * c) * u + 1 * u ^ 2 + 0 * u ^ 3) =
            (fun u : ℝ => (u - c) ^ 2) := by
          funext u
          ring
        rw [hvpoly] at hv
        have hvzero : (∫ u : ℝ, ((u - c) ^ 2) ∂ν) = 0 := hv.2.trans (by
          change c ^ 2 * m₀ + (-2 * c) * m₁ + 1 * m₂ + 0 * m₃ = 0
          rw [hratio]
          dsimp only [c]
          field_simp [hm₀.ne']
          ring)
        have he := (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg (u - c)) hv.1).mp hvzero
        apply hz
        apply hDzero.mpr
        filter_upwards [he] with u hu
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hu)
      rw [hL]
      exact lt_add_of_pos_right _ (div_pos (sq_pos_of_ne_zero hk) hq)

/-- The three environmental scales with weights `1/1000`, `131/250`, `19/40`
and likelihoods `50`, `0`, `2`. The moments are computed using the diagonal
binomial formula. Six times the constant and affine values straddle the residual. -/
theorem diagonal_rational_separation :
    let M (j : ℕ) : ℝ := ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) *
      ((1 / 1000 : ℝ) * 49 ^ (k + 2) + (131 / 250 : ℝ) * (-1) ^ (k + 2) + 19 / 40) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2))
    let D := M 1 * M 3 - (M 2) ^ 2
    let N : ℝ := (2 * (131 / 250)) ^ 2
    let L₀ := (M 0) ^ 2 / M 1
    let L₁ := L₀ + (M 1 - M 0 * (M 2 / M 1)) ^ 2 / (D / M 1)
    M 0 = 17 / 10 ∧ M 1 = 213 / 10 ∧ M 2 = 31283 / 60 ∧ M 3 = 1562571 / 100 ∧
      0 < D ∧ 6 * L₀ = 289 / 355 ∧ N = 17161 / 15625 ∧
      6 * L₁ = 9214191666 / 5488833845 ∧ 6 * L₀ < N ∧ N < 6 * L₁ := by
  intro M D N L₀ L₁
  have h₀ : M 0 = 17 / 10 := by norm_num [M, Finset.sum_range_succ, Nat.choose]
  have h₁ : M 1 = 213 / 10 := by norm_num [M, Finset.sum_range_succ, Nat.choose]
  have h₂ : M 2 = 31283 / 60 := by norm_num [M, Finset.sum_range_succ, Nat.choose]
  have h₃ : M 3 = 1562571 / 100 := by norm_num [M, Finset.sum_range_succ, Nat.choose]
  refine ⟨h₀, h₁, h₂, h₃, ?_⟩
  norm_num [D, N, L₀, L₁, h₀, h₁, h₂, h₃]

/-- At the cutoff `δ`, the forward skew kernel retains at least a quarter of
the inverse moment on `(0, δ]`. The input bound is the scalar forward branch. -/
theorem cutoff_tail_le_of_forward_skew (ν : Measure ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ᵐ u ∂ν, 0 < u) (hinv : Integrable (fun u : ℝ => 1 / u) ν)
    (hforward : (∫ u : ℝ, (δ ^ 2 / (u * (u + δ) ^ 2)) ∂ν) ≤ Real.log (1 + δ)) :
    (∫ u in Ioc (0 : ℝ) δ, (1 / u) ∂ν) ≤ 4 * Real.log (1 + δ) ∧
      4 * Real.log (1 + δ) ≤ 4 * δ := by
  let kernel (u : ℝ) : ℝ := δ ^ 2 / (u * (u + δ) ^ 2)
  have hshift : Measurable (fun u : ℝ => u + δ) := measurable_id.add measurable_const
  have hmeas : Measurable kernel := measurable_const.div (measurable_id.mul (hshift.pow_const 2))
  have hk (u : ℝ) (hu : 0 < u) : 0 ≤ kernel u :=
    div_nonneg (sq_nonneg δ) (mul_nonneg hu.le (sq_nonneg _))
  have hkint : Integrable kernel ν := by
    refine hinv.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hpos] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hk u hu)]
    change δ ^ 2 / (u * (u + δ) ^ 2) ≤ 1 / u
    have hsum : 0 < u + δ := add_pos hu hδ
    have hsq : δ ^ 2 ≤ (u + δ) ^ 2 := pow_le_pow_left₀ hδ.le (by linarith) 2
    apply (div_le_div_iff₀ (mul_pos hu (sq_pos_of_pos hsum)) hu).mpr
    simpa only [one_mul, mul_one, mul_comm] using mul_le_mul_of_nonneg_left hsq hu.le
  have hcompare : (∫ u in Ioc (0 : ℝ) δ, (1 / u) ∂ν) ≤ 4 * (∫ u, kernel u ∂ν) := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_const_mul]
    refine integral_mono_ae (hinv.indicator measurableSet_Ioc) (hkint.const_mul 4) ?_
    filter_upwards [hpos] with u hu
    change (Ioc (0 : ℝ) δ).indicator (fun x : ℝ => 1 / x) u ≤ 4 * kernel u
    by_cases hmem : u ∈ Ioc (0 : ℝ) δ
    · rw [indicator_of_mem hmem]
      change 1 / u ≤ 4 * (δ ^ 2 / (u * (u + δ) ^ 2))
      rw [← mul_div_assoc]
      have hsum : 0 < u + δ := add_pos hu hδ
      have hsq : (u + δ) ^ 2 ≤ 4 * δ ^ 2 := by
        calc
          (u + δ) ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ hsum.le (by linarith [hmem.2]) 2
          _ = 4 * δ ^ 2 := by ring
      apply (div_le_div_iff₀ hu (mul_pos hu (sq_pos_of_pos hsum))).mpr
      simpa only [one_mul, mul_one, mul_comm] using mul_le_mul_of_nonneg_left hsq hu.le
    · rw [indicator_of_notMem hmem]
      exact mul_nonneg (by norm_num) (hk u hu)
  refine ⟨hcompare.trans (mul_le_mul_of_nonneg_left hforward (by norm_num)), ?_⟩
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + δ from by linarith)
  linarith

end D5.S3.Quantum.Recovery.DefectMoments.PetzDefectMomentCertificate
