/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanUniformSignedCriticalGapMass
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanUniformSignedCriticalGapMass
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Control the signed critical mass and its integrated absolute residual uniformly. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapFixedTailCorrection
import D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass

/-! # Uniform signed fourth-gap critical mass -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanUniformSignedCriticalGapMass

open NymanFiniteGapMovingDepth NymanCriticalPairing
open NymanThreeGapSplitting (rate)
open NymanApproachingTail (approachingTripleGapVector)
open NymanHigherGapCorrections (higherRemainderMass higherRemainder_integrable gapRemainder)
open NymanUniformDepthDeficit (normalizedRemainder_uniform_deficit)
open NymanUniformCriticalGapMass (criticalKernel criticalKernel_nonneg
  integrable_criticalKernel gap_scale_at_cutoff)
open NymanSignedCriticalGapMass (gapFraction gapFraction_bounds integrate_signed_approximation
  signedCriticalProduct depth_gap_fraction signed_depth_estimate)
open NymanUniformFourthGapSpectralCorrection (tetrahedron_weighted_caps shifted_face_spectral)
open NymanUniformFourthGapFixedTailCorrection (fourthGap_uniform_fixed_tail_signed_correction)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplexCoords)
open MeasureTheory Set
open scoped BigOperators

local notation "P" => positiveRemainder
local notation "R" => reciprocalProduct
local notation "W" => binomialWeight

/-- One error constant controls the signed mass and the integrated absolute
residual for every subcritical gap vector with a common positive margin. -/
theorem critical_mass_uniform_signed_correction (m N : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hcrit : b * v = 1) (d : ℕ) {D : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ D))
    (htail : ∀ t ∈ D, t < b)
    (α β γ δ : ℝ) (hδ : 0 < δ) :
    let exponents : Fin 3 → ℝ := ![α, β, γ]
    let depthTail := D.map (· / b)
    let MD := R depthTail (-1)
    let μD := (depthTail.map fun t => t / (1 - t)).sum
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Fin N → ℝ), (∀ i, (q i) ^ 2 / v ≤ 1 - δ) →
      ∀ (k : ℕ) (lam : ℝ), 0 < k → 0 ≤ lam → lam ≤ (k : ℝ) →
      let gapTail := List.ofFn fun i => (q i) ^ 2 / v
      let MG := R gapTail (-1)
      let μG := (gapTail.map fun t => t / (1 - t)).sum
      let n := N + 3
      let j := n + k + 1
      let r := 1 - lam / (k : ℝ)
      let p := approachingTripleGapVector v α β γ (fun _ => r) q k
      let w := (d : ℝ) / ((j : ℝ) + d)
      let A := fun t : Fin 3 → ℝ => (∑ i, t i * exponents i) - lam * (1 - ∑ i, t i)
      let Q := fun t : Fin 3 → ℝ => ((∑ i, t i * (exponents i) ^ 2) - (A t) ^ 2) / 2
      let I := ∫ t in simplexCoords 4, Real.exp (A t)
      let L := ∫ t in simplexCoords 4, Real.exp (A t) * (6 + Q t)
      let face := ∫ t : Fin 2 → ℝ in simplexCoords 3,
        Real.exp (β * t 0 + γ * t 1 - lam * (1 - (t 0 + t 1)))
      let H := α * I + face
      let c := (a ^ m)⁻¹ * b ^ (n + 1)
      let den := W d j * (k : ℝ) ^ 3
      let F : ℝ → ℝ := fun u => gapRemainder k n p u * depthRemainder m j a (u ^ 2) / den
      let Z := c * (MD * (MG * I) + MD * MG * ((L - μG * H) / k) -
        (MG * I) * MD * (μD + 1) * w)
      let B := c * (-MD * MG * H / k + (MG * I) * MD * w)
      (∫ u in Ioi (0 : ℝ), |F u - (Z + B * gapFraction v u) * criticalKernel b v u|) ≤
        C / ((k : ℝ) ^ 2 * (1 + lam)) ∧
      |higherRemainderMass m k n a p / (W d j * (k : ℝ) ^ 3) -
        (a ^ m)⁻¹ * b ^ (n + 1) * MD * MG / Real.sqrt b *
          (I + (L - (μG + 1 / 4) * H) / k - I * (μD + 3 / 4) * w)| ≤
        C / ((k : ℝ) ^ 2 * (1 + lam)) := by
  dsimp only
  have hb1 : 1 ≤ b := by
    have hmem : (1 : ℝ) ∈ depthRates m a := by simp [depthRates]
    rcases List.mem_append.mp (hdepth.mem_iff.mp hmem) with hmax | htailmem
    · exact (List.eq_of_mem_replicate hmax).le
    · exact (htail 1 htailmem).le
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hv : 0 < v := by rw [eq_inv_of_mul_eq_one_right hcrit]; positivity
  have hD (t : ℝ) (ht : t ∈ D) : 0 ≤ t ∧ t < b :=
    ⟨depthRates_nonneg m ha t (hdepth.mem_iff.mpr (List.mem_append_right _ ht)), htail t ht⟩
  let n := N + 3
  let T := D.map (· / b)
  let MD := R T (-1)
  let μD := (T.map fun t => t / (1 - t)).sum
  let c := (a ^ m)⁻¹ * b ^ (n + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hMD : 0 < MD := reciprocalProduct_subcritical_pos (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact (div_lt_one hb).2 (hD x hx).2)
  obtain ⟨Cd, hCd, hsdBound⟩ := signed_depth_estimate hb hD d
  obtain ⟨Ud, _, _, hUd, _, _, _, huDepth⟩ := normalizedRemainder_uniform_deficit hb hD d
  let exponents : Fin 3 → ℝ := ![α, β, γ]
  obtain ⟨Cg, hCg, hsgBound⟩ :=
    fourthGap_uniform_fixed_tail_signed_correction exponents δ hδ N
  obtain ⟨CI, hCI, hcapI⟩ := tetrahedron_weighted_caps exponents
  obtain ⟨CF, hCF, hcapF⟩ := shifted_face_spectral β γ
  let η := min δ 1
  have hη : 0 < η := lt_min hδ zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  let Mmax := (η⁻¹)^N
  let μmax := (N : ℝ) * ((1 - η) / η)
  have hMmax : 0 ≤ Mmax := by dsimp [Mmax]; positivity
  have hμmax : 0 ≤ μmax := by dsimp [μmax]; positivity
  let Hmax := |α| * CI + CF
  let Ug := Mmax * (CI + (μmax + 1) * Hmax)
  let E := MD * Cg + Mmax * CI * Cd + Ud * Ug
  have hE : 0 ≤ E := by dsimp [E, Ug, Hmax]; positivity
  let C := c * E * (Real.sqrt b)⁻¹ * max 1 (Real.pi / 4)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left ..))
  refine ⟨C, hC, ?_⟩
  intro q hq k lam hk hlam hlamk
  let U := List.ofFn fun i => (q i) ^ 2 / v
  let MG := R U (-1)
  let μG := (U.map fun t => t / (1 - t)).sum
  have hlen : U.length = N := List.length_ofFn
  have hU : ∀ t ∈ U, 0 ≤ t ∧ t ≤ 1 - δ := by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨div_nonneg (sq_nonneg _) hv.le, hq i⟩
  have hdenU (t : ℝ) (ht : t ∈ U) : η ≤ 1 - t := by
    have hh := (hU t ht).2
    have hh' : η ≤ δ := min_le_left _ _
    linarith
  have hMG : 0 < MG :=
    reciprocalProduct_subcritical_pos fun t ht => by linarith [hη, hdenU t ht]
  have hprodU : (U.map fun t => (1 - t)⁻¹).prod = MG := by
    simp [MG, reciprocalProduct, sub_eq_add_neg]
  have hMGmax : MG ≤ Mmax := by
    rw [← hprodU]
    dsimp only [Mmax]
    rw [← hlen]
    calc
      _ ≤ (U.map fun _ => η⁻¹).prod :=
        List.prod_map_le_prod_map₀ _ _ (fun t ht => inv_nonneg.mpr (hη.le.trans (hdenU t ht)))
          (fun t ht => inv_anti₀ hη (hdenU t ht))
      _ = _ := by simp [List.prod_replicate]
  have hμG : 0 ≤ μG := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact div_nonneg (hU t ht).1 (hη.le.trans (hdenU t ht))
  have hμGmax : μG ≤ μmax := by
    dsimp only [μG, μmax]
    rw [← hlen]
    rw [← List.length_map (f := fun t : ℝ => t / (1-t)) (as := U), ← nsmul_eq_mul]
    apply List.sum_le_length_nsmul
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have hden := hdenU t ht
    exact (div_le_div_of_nonneg_left (hU t ht).1 hη hden).trans
      (div_le_div_of_nonneg_right (by linarith only [hden]) hη.le)
  let j := n + k + 1
  let r := 1 - lam / (k : ℝ)
  let w := (d : ℝ) / ((j : ℝ) + d)
  let p := approachingTripleGapVector v α β γ (fun _ => r) q k
  let rates := [r, rate α k, rate β k, rate γ k]
  let A := fun t : Fin 3 → ℝ => (∑ i, t i * exponents i) - lam * (1 - ∑ i, t i)
  let Q := fun t : Fin 3 → ℝ => ((∑ i, t i * (exponents i) ^ 2) - (A t) ^ 2) / 2
  let I := ∫ t in simplexCoords 4, Real.exp (A t)
  let L := ∫ t in simplexCoords 4, Real.exp (A t) * (6 + Q t)
  let face := ∫ t : Fin 2 → ℝ in simplexCoords 3,
    Real.exp (β * t 0 + γ * t 1 - lam * (1 - (t 0 + t 1)))
  let H := α * I + face
  let den := W d j * (k : ℝ) ^ 3
  let F : ℝ → ℝ := fun u => gapRemainder k n p u * depthRemainder m j a (u ^ 2) / den
  let Z := c * (MD * (MG * I) + MD * MG * ((L - μG * H) / k) -
    (MG * I) * MD * (μD + 1) * w)
  let B := c * (-MD * MG * H / k + (MG * I) * MD * w)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hk0).2 hlamk)
  let weight := 1 + lam
  have hweight : 0 < weight := by dsimp [weight]; linarith
  have hcaps : weight * |I| ≤ CI ∧ weight * |L| ≤ CI :=
    hcapI k lam hk hlam hlamk
  have hface : weight * |face| ≤ CF :=
    (hcapF k lam 0 hk hlam hlamk le_rfl).2
  have hH : weight * |H| ≤ Hmax := by
    calc
      _ ≤ weight * (|α * I| + |face|) :=
        mul_le_mul_of_nonneg_left (abs_add_le ..) hweight.le
      _ = |α| * (weight * |I|) + weight * |face| := by rw [abs_mul]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcaps.1 (abs_nonneg _)) hface
  have hF : IntegrableOn F (Ioi (0 : ℝ)) :=
    (higherRemainder_integrable m k n ha p).div_const den
  have hK := integrable_criticalKernel hb1 hv.le
  have hpoint : ∀ u > 0, |F u - (Z + B * gapFraction v u) * criticalKernel b v u| ≤
      (c * E / ((k : ℝ) ^ 2 * weight)) * criticalKernel b v u := by
    intro u hu
    let sd := u ^ 2
    let sg := (u ^ 2)⁻¹
    let qD := b * sd / (1 + b * sd)
    let qG := gapFraction v u
    let xd := P (depthRates m a) j sd / (b ^ j * W d j)
    let yg := P (U ++ rates) k (v * sg) / (k : ℝ) ^ 3
    let x := (1 + b * sd) * xd
    let y := (1 + v * sg) * yg
    let depth := -MD * (μD + qD) * w
    let gap := MG * ((L - (μG + qG) * H) / k)
    have hsd : 0 ≤ sd := sq_nonneg _
    have hsg : 0 ≤ sg := inv_nonneg.mpr (sq_nonneg _)
    have hxs := ((normalizedRemainder_limit_and_bound hb hD d hdepth sd hsd).2 j)
    change 0 ≤ xd ∧ xd ≤ MD / (1 + b * sd) at hxs
    have hpd : 0 < 1 + b * sd := by positivity
    have hpg : 0 < 1 + v * sg := by positivity
    have hx : 0 ≤ x := mul_nonneg hpd.le hxs.1
    have hxMD : x ≤ MD := by
      dsimp only [x]
      rw [mul_comm]
      exact (le_div_iff₀ hpd).1 hxs.2
    have hkj : (k : ℝ) ≤ (j : ℝ) + 1 := by
      have hnk : k ≤ j := by dsimp [j]; omega
      have hcast : (k : ℝ) ≤ j := by exact_mod_cast hnk
      linarith
    have hdepth0 : |x - MD| ≤ Ud / k := by
      have h := huDepth _ hdepth j sd hsd
      change 0 ≤ MD - x ∧ MD - x ≤ Ud / ((j : ℝ) + 1) ∧ _ at h
      rw [abs_sub_comm, abs_of_nonneg h.1]
      exact h.2.1.trans (div_le_div_of_nonneg_left hUd hk0 hkj)
    have hdepth1 : |x - MD - depth| ≤ Cd / (k : ℝ) ^ 2 := by
      have h := hsdBound _ hdepth j sd hsd
      change |MD - x - MD * (μD + qD) * w| ≤ Cd / ((j : ℝ) + 1) ^ 2 at h
      have heq : x - MD - depth = -(MD - x - MD * (μD + qD) * w) := by dsimp [depth]; ring
      rw [heq, abs_neg]
      exact h.trans (div_le_div_of_nonneg_left hCd (sq_pos_of_pos hk0)
        (pow_le_pow_left₀ hk0.le hkj 2))
    have hgap0 : |weight * gap| ≤ Ug / (k : ℝ) := by
      obtain ⟨hq0, hq1⟩ := gapFraction_bounds hv.le u
      have hμ : |μG + qG| ≤ μmax + 1 := by
        rw [abs_of_nonneg (add_nonneg hμG hq0)]
        exact add_le_add hμGmax hq1
      have hcoef : weight * |L - (μG + qG) * H| ≤ CI + (μmax + 1) * Hmax := by
        calc
          _ ≤ weight * (|L| + |(μG + qG) * H|) :=
            mul_le_mul_of_nonneg_left (abs_sub ..) hweight.le
          _ = weight * |L| + |μG + qG| * (weight * |H|) := by rw [abs_mul]; ring
          _ ≤ _ := add_le_add hcaps.2 (mul_le_mul hμ hH (by positivity) (by positivity))
      calc
        _ = MG * (weight * |L - (μG + qG) * H|) / k := by
          dsimp only [gap]
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hweight, abs_of_pos hMG, abs_of_pos hk0]
          ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul hMGmax hcoef (by positivity) hMmax) hk0.le
    have hgap1 : |weight * y - weight * (MG * I) - weight * gap| ≤ Cg / (k : ℝ) ^ 2 := by
      have h := hsgBound U hlen hU k 0 lam (v * sg) hk (Nat.zero_le _) hlam hlamk
        (mul_nonneg hv.le hsg)
      dsimp only at h
      rw [hprodU] at h
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero, one_pow, mul_one] at h
      have heq : weight * y - weight * (MG * I) - weight * gap = weight *
          ((1 + v * sg) * P (U ++ rates) k (v * sg) / (k : ℝ) ^ 3 -
          MG * (I + (L - (qG + μG) * H) / (k : ℝ))) := by
        dsimp only [y, yg, gap]
        ring
      rw [heq, abs_mul, abs_of_pos hweight]
      exact h
    have hProd := signedCriticalProduct hk0 le_rfl hx hxMD hCd hUd hdepth1 hgap1 hdepth0 hgap0
    have hGI : |weight * (MG * I)| ≤ Mmax * CI := by
      rw [abs_mul, abs_mul, abs_of_pos hweight, abs_of_pos hMG, mul_left_comm]
      exact mul_le_mul hMGmax hcaps.1 (by positivity) hMmax
    have hProd := hProd.trans (div_le_div_of_nonneg_right
      (show MD * Cg + |weight * (MG * I)| * Cd + Ud * Ug ≤ E from
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hGI hCd)) le_rfl)
      (sq_nonneg (k : ℝ)))
    have hFact : x * (weight * y) -
        (MD * (weight * (MG * I)) + MD * (weight * gap) + (weight * (MG * I)) * depth) =
        weight * (x * y - (MD * (MG * I) + MD * gap + (MG * I) * depth)) := by ring
    rw [hFact, abs_mul, abs_of_pos hweight] at hProd
    have hProd' : |x * y - (MD * (MG * I) + MD * gap + (MG * I) * depth)| ≤
        E / ((k : ℝ) ^ 2 * weight) := by
      rw [← div_div]
      exact (le_div_iff₀ hweight).2 (by simpa only [mul_comm] using hProd)
    have hscale : F u = c * (xd * yg) := by
      have hrate : b ^ j * v ^ k = b ^ (n + 1) := by
        dsimp only [j]
        rw [show n + k + 1=(n + 1) + k by omega, pow_add, mul_assoc, ← mul_pow, hcrit, one_pow, mul_one]
      have hrate' : v ^ k = b ^ (n + 1) / b ^ j :=
        (eq_div_iff (pow_ne_zero _ hb.ne')).mpr (by rw [mul_comm, hrate])
      dsimp only [F, xd, yg, den, c, sd, sg]
      rw [gapRemainder_eq_positiveRemainder k n p u hu,
        gap_scale_at_cutoff hv hr α β γ q k hsg, depthRemainder, hrate']
      ring
    have heq : F u - (Z + B * qG) * criticalKernel b v u =
        (c * criticalKernel b v u) * (x * y - (MD * (MG * I) + MD * gap + (MG * I) * depth)) := by
      have hfrac : qD = 1-qG := depth_gap_fraction hb hcrit hu
      rw [hscale]
      dsimp only [depth] at ⊢
      rw [hfrac]
      dsimp only [Z, B, gap, x, y, criticalKernel, sd, sg]
      field_simp [hpd.ne', hpg.ne']
      ring
    have hKn := criticalKernel_nonneg hb.le hv.le u
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hc hKn)]
    calc
      _ ≤ (c * criticalKernel b v u) * (E / ((k : ℝ) ^ 2 * weight)) :=
        mul_le_mul_of_nonneg_left hProd' (mul_nonneg hc hKn)
      _ = _ := by ring
  let approx := fun u => (Z + B * gapFraction v u) * criticalKernel b v u
  have happrox : IntegrableOn approx (Ioi (0 : ℝ)) := by
    apply (hK.const_mul (|Z| + |B|)).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp only [approx, gapFraction, criticalKernel]
      fun_prop
    · filter_upwards [] with u
      obtain ⟨hq0, hq1⟩ := gapFraction_bounds hv.le u
      have hKn := criticalKernel_nonneg hb.le hv.le u
      have htriangle : |Z + B * gapFraction v u| ≤ |Z| + |B| := by
        refine (abs_add_le ..).trans (add_le_add_right ?_ _)
        rw [abs_mul, abs_of_nonneg hq0]
        exact mul_le_of_le_one_right (abs_nonneg _) hq1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKn]
      exact mul_le_mul_of_nonneg_right htriangle hKn
  have hKval : (∫ u in Ioi (0 : ℝ), criticalKernel b v u) =
      (Real.pi / 4) * (Real.sqrt b)⁻¹ := by
    have hh := criticalKernel_integral hb hcrit
    change (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), criticalKernel b v u) = _ at hh
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 hb).ne'] at hh ⊢
    linear_combination hh
  have hraw : (∫ u in Ioi (0 : ℝ), |F u - approx u|) ≤ C / ((k : ℝ) ^ 2 * weight) := by
    have hadd : IntegrableOn (fun u => |F u - approx u|) (Ioi (0 : ℝ)) :=
      (hF.sub happrox).abs
    calc
      _ ≤ ∫ u in Ioi (0 : ℝ), (c * E / ((k : ℝ) ^ 2 * weight)) * criticalKernel b v u := by
        refine integral_mono_ae hadd (hK.const_mul _) ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
        exact hpoint u hu
      _ = (c * E * (Real.sqrt b)⁻¹ * (Real.pi / 4)) / ((k : ℝ) ^ 2 * weight) := by
        rw [integral_const_mul, hKval]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)) (by positivity)
  refine ⟨hraw, ?_⟩
  have hi := integrate_signed_approximation hb hv.le hcrit hK F hF hpoint
  have hFmass : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), F u) =
      higherRemainderMass m k n a p / den := by
    rw [higherRemainderMass]
    dsimp only [F]
    rw [integral_div]
    ring
  rw [hFmass] at hi
  change |higherRemainderMass m k n a p / den -
    c * MD * MG / Real.sqrt b *
      (I + (L - (μG + 1 / 4) * H) / k - I * (μD + 3 / 4) * w)| ≤
    C / ((k : ℝ) ^ 2 * weight)
  have hlead : (Z + B / 4) * (Real.sqrt b)⁻¹ =
      c * MD * MG / Real.sqrt b *
        (I + (L - (μG + 1 / 4) * H) / k - I * (μD + 3 / 4) * w) := by
    dsimp only [Z, B]
    ring
  rw [hlead] at hi
  refine hi.trans ?_
  calc
    _ = (c * E * (Real.sqrt b)⁻¹ * 1) / ((k : ℝ) ^ 2 * weight) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)) (by positivity)

end D5.S3.Analytic.ShiftedXiPoisson.NymanUniformSignedCriticalGapMass
