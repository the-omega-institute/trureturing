/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedSignedCriticalGapMass
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanBoundedSignedCriticalGapMass
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Bound the signed joint critical mass uniformly at bounded fourth-gap scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection
import D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass

/-! # Signed critical mass at bounded fourth-gap scale -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedSignedCriticalGapMass

open NymanFiniteGapMovingDepth NymanCriticalPairing
open NymanThreeGapSplitting (rate)
open NymanApproachingTail (approachingTripleGapVector)
open NymanHigherGapCorrections (higherRemainderMass higherRemainder_integrable gapRemainder)
open NymanUniformDepthDeficit (normalizedRemainder_uniform_deficit)
open NymanUniformCriticalGapMass (criticalKernel criticalKernel_nonneg
  integrable_criticalKernel gap_scale_at_cutoff)
open NymanSignedCriticalGapMass (gapFraction gapFraction_bounds integrate_signed_approximation
  signedCriticalProduct depth_gap_fraction signed_depth_estimate)
open NymanBoundedFourthGapSpectralCorrection (tetrahedron_integral_caps shifted_face_zero)
open NymanBoundedFourthGapFixedTailCorrection (fourthGap_bounded_fixed_tail_signed_correction)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplexCoords)
open MeasureTheory Set
open scoped BigOperators

local notation "P" => positiveRemainder
local notation "R" => reciprocalProduct
local notation "W" => binomialWeight

/-- One inverse-square error bound for the signed paired mass on the whole
bounded scale, including the unit fourth-gap rate at zero scale. -/
theorem critical_mass_bounded_signed_correction (m N : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hcrit : b * v = 1) (d : ℕ) {D : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ D))
    (htail : ∀ t ∈ D, t < b)
    (α β γ : ℝ) (q : Fin N → ℝ) (hq : ∀ j, (q j) ^ 2 < v)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let exponents : Fin 3 → ℝ := ![α, β, γ]
    let depthTail := D.map (· / b)
    let gapTail := List.ofFn fun j => (q j) ^ 2 / v
    let MD := R depthTail (-1)
    let MG := R gapTail (-1)
    let μD := (depthTail.map fun t => t / (1 - t)).sum
    let μG := (gapTail.map fun t => t / (1 - t)).sum
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam : ℝ), 0 < k →
      0 ≤ lam → lam ≤ Λ → lam ≤ (k : ℝ) →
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
      |higherRemainderMass m k n a p / (W d j * (k : ℝ) ^ 3) -
        (a ^ m)⁻¹ * b ^ (n + 1) * MD * MG / Real.sqrt b *
          (I + (L - (μG + 1 / 4) * H) / k - I * (μD + 3 / 4) * w)| ≤
        C / (k : ℝ) ^ 2 := by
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
  let U := List.ofFn fun j => (q j) ^ 2 / v
  let MD := R T (-1)
  let MG := R U (-1)
  let μD := (T.map fun t => t / (1 - t)).sum
  let μG := (U.map fun t => t / (1 - t)).sum
  let c := (a ^ m)⁻¹ * b ^ (n + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hU : ∀ t ∈ U, 0 ≤ t ∧ t < 1 := by
    intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨div_nonneg (sq_nonneg _) hv.le, (div_lt_one hv).2 (hq j)⟩
  have hMD : 0 < MD := reciprocalProduct_subcritical_pos (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact (div_lt_one hb).2 (hD x hx).2)
  have hMG : 0 < MG := reciprocalProduct_subcritical_pos fun t ht => (hU t ht).2
  obtain ⟨Cd, hCd, hsdBound⟩ := signed_depth_estimate hb hD d
  obtain ⟨Ud, _, _, hUd, _, _, _, huDepth⟩ := normalizedRemainder_uniform_deficit hb hD d
  let exponents : Fin 3 → ℝ := ![α, β, γ]
  obtain ⟨Cg, hCg, hsgBound⟩ :=
    fourthGap_bounded_fixed_tail_signed_correction exponents Λ hΛ U hU
  let M := Λ + (|α| + |β| + |γ|)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have he (i : Fin 3) : |exponents i| ≤ M := by
    have hα := abs_nonneg α
    have hβ := abs_nonneg β
    have hγ := abs_nonneg γ
    fin_cases i <;> simp [exponents, M] <;> linarith
  have hΛM : Λ ≤ M := le_add_of_nonneg_right (by positivity)
  let Imax := Real.exp M / 6
  let Lmax := Real.exp M * (6 + M ^ 2) / 6
  let Hmax := |α| * Imax + Real.exp M / 2
  let Ug := MG * (Lmax + (|μG| + 1) * Hmax)
  let E := MD * Cg + MG * Imax * Cd + Ud * Ug
  have hUg : 0 ≤ Ug := by dsimp [Ug, Lmax, Hmax, Imax]; positivity
  have hE : 0 ≤ E := by dsimp [E, Imax]; positivity
  refine ⟨c * E * (Real.sqrt b)⁻¹, by positivity, ?_⟩
  intro k lam hk hlam hlamΛ hlamk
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
  have hlamM := hlamΛ.trans hΛM
  have hcaps : |I| ≤ Imax ∧ |L| ≤ Lmax := tetrahedron_integral_caps exponents he hlam hlamM
  have hface : |face| ≤ Real.exp M / 2 :=
    (shifted_face_zero hM (he 1) (he 2) hk hlam hlamM hlamk).2
  have hH : |H| ≤ Hmax := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hface)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hcaps.1 (abs_nonneg _)
  have hF : IntegrableOn F (Ioi (0 : ℝ)) :=
    (higherRemainder_integrable m k n ha p).div_const den
  have hK := integrable_criticalKernel hb1 hv.le
  have hpoint : ∀ u > 0, |F u - (Z + B * gapFraction v u) * criticalKernel b v u| ≤
      (c * E / (k : ℝ) ^ 2) * criticalKernel b v u := by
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
    have hgap0 : |gap| ≤ Ug / (k : ℝ) := by
      obtain ⟨hq0, hq1⟩ := gapFraction_bounds hv.le u
      have hqabs : |qG| ≤ 1 := by simpa only [qG, abs_of_nonneg hq0] using hq1
      have hμ : |μG + qG| ≤ |μG| + 1 :=
        (abs_add_le ..).trans (add_le_add le_rfl hqabs)
      have hcoef : |L - (μG + qG) * H| ≤ Lmax + (|μG| + 1) * Hmax := by
        refine (abs_sub ..).trans (add_le_add hcaps.2 ?_)
        rw [abs_mul]
        exact mul_le_mul hμ hH (abs_nonneg _) (by positivity)
      dsimp only [gap, Ug]
      rw [abs_mul, abs_of_pos hMG, abs_div, abs_of_pos hk0, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcoef hk0.le) hMG.le
    have hgap1 : |y - MG * I - gap| ≤ Cg / (k : ℝ) ^ 2 := by
      have h := hsgBound k 0 lam (v * sg) hk (Nat.zero_le _) hlam hlamΛ hlamk
        (mul_nonneg hv.le hsg)
      have hprod : (U.map fun t => (1 - t)⁻¹).prod = MG := by
        simp [MG, reciprocalProduct, sub_eq_add_neg]
      dsimp only at h
      rw [hprod] at h
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero, one_pow, mul_one] at h
      have heq : y - MG * I - gap = (1 + v * sg) * P (U ++ rates) k (v * sg) /
          (k : ℝ) ^ 3 - MG * (I + (L - (qG + μG) * H) / (k : ℝ)) := by
        dsimp only [y, yg, gap]
        ring
      rw [heq]
      exact h
    have hProd := signedCriticalProduct hk0 le_rfl hx hxMD hCd hUd hdepth1 hgap1 hdepth0 hgap0
    have hGI : |MG * I| ≤ MG * Imax := by
      rw [abs_mul, abs_of_pos hMG]
      exact mul_le_mul_of_nonneg_left hcaps.1 hMG.le
    have hProd := hProd.trans (div_le_div_of_nonneg_right
      (show MD * Cg + |MG * I| * Cd + Ud * Ug ≤ E from
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hGI hCd)) le_rfl)
      (sq_nonneg (k : ℝ)))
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
      _ ≤ (c * criticalKernel b v u) * (E / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hProd (mul_nonneg hc hKn)
      _ = _ := by ring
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
    c * E * (Real.sqrt b)⁻¹ / (k : ℝ) ^ 2
  have hlead : (Z + B / 4) * (Real.sqrt b)⁻¹ =
      c * MD * MG / Real.sqrt b *
        (I + (L - (μG + 1 / 4) * H) / k - I * (μD + 3 / 4) * w) := by
    dsimp only [Z, B]
    ring
  rw [hlead] at hi
  exact hi.trans_eq (by ring)

end D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedSignedCriticalGapMass
