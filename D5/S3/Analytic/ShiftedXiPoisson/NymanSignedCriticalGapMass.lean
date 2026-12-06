/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanSignedCriticalGapMass
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanSignedCriticalGapMass
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Integrate the signed depth and gap corrections against the same critical kernel. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection
import D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit

/-! # Signed first correction for the fourth-gap critical mass -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass

open NymanFiniteGapMovingDepth NymanCriticalPairing
open NymanThreeGapSplitting (rate triangle simplexExp)
open NymanApproachingTail (approachingTripleGapVector)
open NymanHigherGapCorrections (higherRemainderMass higherRemainder_integrable gapRemainder)
open NymanSignedDepthDeficit (normalizedRemainder_signed_deficit)
open NymanUniformDepthDeficit (normalizedRemainder_uniform_deficit)
open NymanFourthGapFixedTailCorrection (fourthGap_fixed_tail_first_correction)
open NymanUniformCriticalGapMass (criticalKernel criticalKernel_nonneg integrable_criticalKernel gap_scale_at_cutoff)
open NymanZeroDepthResolventCorrection (profile profile_moment profile_pow_integrable)
open MeasureTheory Set

local notation "P" => positiveRemainder
local notation "R" => reciprocalProduct
local notation "W" => binomialWeight

private noncomputable def gapFraction (v u : ℝ) : ℝ :=
  (v * (u ^ 2)⁻¹) / (1 + v * (u ^ 2)⁻¹)

private theorem gapFraction_bounds {v : ℝ} (hv : 0 ≤ v) (u : ℝ) :
    0 ≤ gapFraction v u ∧ gapFraction v u ≤ 1 := by
  unfold gapFraction
  have h : 0 ≤ v * (u ^ 2)⁻¹ := by positivity
  exact ⟨div_nonneg h (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩

private theorem kernel_gap_moment {b v : ℝ} (hb : 0 < b) (hcrit : b * v = 1) :
    (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), criticalKernel b v u * gapFraction v u) =
      (Real.sqrt b)⁻¹ / 4 := by
  let f := fun x : ℝ => profile x ^ 2 - profile x ^ 3
  have hroot := Real.sqrt_pos.2 hb
  have hval : (∫ x in Ioi (0 : ℝ), f x) = Real.pi / 16 := by
    have h2 : (∫ x in Ioi (0 : ℝ), profile x ^ 2) = Real.pi / 4 := by
      have h := profile_moment 1
      norm_num [show Nat.centralBinom 1 = 2 by decide] at h
      linarith only [h]
    have h3 : (∫ x in Ioi (0 : ℝ), profile x ^ 3) = 3 * Real.pi / 16 := by
      have h := profile_moment 2
      norm_num [show Nat.centralBinom 2 = 6 by decide] at h
      linarith only [h]
    dsimp only [f]
    rw [integral_sub (profile_pow_integrable 1).integrableOn (profile_pow_integrable 2).integrableOn,
      h2, h3]
    ring
  have heq : (∫ u in Ioi (0 : ℝ), criticalKernel b v u * gapFraction v u) =
      ∫ u in Ioi (0 : ℝ), f (Real.sqrt b * u) := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hu0 := mem_Ioi.mp hu
    have hx : 0 < b * u ^ 2 := mul_pos hb (sq_pos_of_pos hu0)
    have hsq : (Real.sqrt b * u) ^ 2 = b * u ^ 2 := by rw [mul_pow, Real.sq_sqrt hb.le]
    have harg : v * (u ^ 2)⁻¹ = (b * u ^ 2)⁻¹ := by
      rw [eq_inv_of_mul_eq_one_right hcrit, mul_inv_rev, mul_comm]
    dsimp only [f, profile, criticalKernel, gapFraction]
    rw [hsq, harg]
    field_simp [hx.ne', (by positivity : 0 < 1 + b * u ^ 2).ne',
      (by positivity : 0 < 1 + (b * u ^ 2)⁻¹).ne']
    ring
  rw [heq, integral_comp_mul_left_Ioi f 0 hroot, mul_zero, hval, smul_eq_mul]
  field_simp [Real.pi_ne_zero, hroot.ne']
  norm_num

private theorem integrable_kernel_gap {b v : ℝ} (hb : 0 < b) (hv : 0 ≤ v)
    (hK : IntegrableOn (criticalKernel b v) (Ioi (0 : ℝ))) :
    IntegrableOn (fun u => criticalKernel b v u * gapFraction v u) (Ioi (0 : ℝ)) := by
  refine hK.mono' (Measurable.aestronglyMeasurable (by unfold criticalKernel gapFraction; fun_prop)) ?_
  filter_upwards [] with u
  have hKn := criticalKernel_nonneg hb.le hv u
  have hq := gapFraction_bounds hv u
  rw [Real.norm_of_nonneg (mul_nonneg hKn hq.1)]
  exact mul_le_of_le_one_right hKn hq.2

/-- Integrate a pointwise error against the critical kernel and its gap weight. -/
private theorem integrate_signed_approximation {b v A B E : ℝ} (hb : 0 < b) (hv : 0 ≤ v)
    (hcrit : b * v = 1) (hK : IntegrableOn (criticalKernel b v) (Ioi (0 : ℝ)))
    (F : ℝ → ℝ) (hF : IntegrableOn F (Ioi (0 : ℝ)))
    (herror : ∀ u > 0, |F u - (A + B * gapFraction v u) * criticalKernel b v u| ≤ E * criticalKernel b v u) :
    |(4 / Real.pi) * (∫ u in Ioi (0 : ℝ), F u) - (A + B / 4) * (Real.sqrt b)⁻¹| ≤
      E * (Real.sqrt b)⁻¹ := by
  let g := fun u => (A + B * gapFraction v u) * criticalKernel b v u
  have hKq := integrable_kernel_gap hb hv hK
  have hg_eq : g = (fun u => A * criticalKernel b v u + B * (criticalKernel b v u * gapFraction v u)) := by
    funext u
    dsimp [g]
    ring
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    rw [hg_eq]
    exact (hK.const_mul A).add (hKq.const_mul B)
  have hKval : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), criticalKernel b v u) = (Real.sqrt b)⁻¹ :=
    criticalKernel_integral hb hcrit
  have hgval : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), g u) = (A + B / 4) * (Real.sqrt b)⁻¹ := by
    rw [hg_eq, integral_add (hK.const_mul A) (hKq.const_mul B), integral_const_mul, integral_const_mul]
    have hqval := kernel_gap_moment hb hcrit
    linear_combination A * hKval + B * hqval
  have hDom : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ‖F u - g u‖ ≤ E * criticalKernel b v u := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact herror u hu
  have hnorm := norm_integral_le_of_norm_le (hK.const_mul E) hDom
  rw [integral_sub hF hg, integral_const_mul, Real.norm_eq_abs] at hnorm
  have hpi : 0 ≤ 4 / Real.pi := by positivity
  calc
    _ = (4 / Real.pi) * |(∫ u in Ioi (0 : ℝ), F u) - (∫ u in Ioi (0 : ℝ), g u)| := by
      rw [← hgval, ← mul_sub, abs_mul, abs_of_nonneg hpi]
    _ ≤ (4 / Real.pi) * (E * ∫ u in Ioi (0 : ℝ), criticalKernel b v u) :=
      mul_le_mul_of_nonneg_left hnorm hpi
    _ = _ := by rw [← hKval]; ring

/-- Multiply two signed expansions whose cutoff scales satisfy 0 < lam ≤ k. -/
private theorem signedCriticalProduct {lam k x y M G depth gap Cd Cg Ud Ug : ℝ}
    (hlam : 0 < lam) (hlamk : lam ≤ k) (hx₀ : 0 ≤ x) (hxM : x ≤ M)
    (hCd : 0 ≤ Cd) (hUd : 0 ≤ Ud)
    (hdepth : |x - M - depth| ≤ Cd / k ^ 2)
    (hgap : |y - G - gap| ≤ Cg / lam ^ 2)
    (hdepth₀ : |x - M| ≤ Ud / k) (hgap₀ : |gap| ≤ Ug / lam) :
    |x * y - (M * G + M * gap + G * depth)| ≤
      (M * Cg + |G| * Cd + Ud * Ug) / lam ^ 2 := by
  have hk : 0 < k := hlam.trans_le hlamk
  have hCd' : Cd / k ^ 2 ≤ Cd / lam ^ 2 :=
    div_le_div_of_nonneg_left hCd (sq_pos_of_pos hlam)
      (pow_le_pow_left₀ hlam.le hlamk 2)
  have hUd' : Ud / k ≤ Ud / lam := div_le_div_of_nonneg_left hUd hlam hlamk
  have hgap₁ : 0 ≤ Cg / lam ^ 2 := (abs_nonneg _).trans hgap
  have hgap₂ : 0 ≤ Ug / lam := (abs_nonneg _).trans hgap₀
  have heq : x * y - (M * G + M * gap + G * depth) =
      x * (y - G - gap) + G * (x - M - depth) + (x - M) * gap := by ring
  rw [heq]
  calc
    _ ≤ |x * (y - G - gap) + G * (x - M - depth)| + |(x - M) * gap| := abs_add_le ..
    _ ≤ (|x * (y - G - gap)| + |G * (x - M - depth)|) + |(x - M) * gap| :=
      add_le_add (abs_add_le ..) le_rfl
    _ ≤ M * (Cg / lam ^ 2) + |G| * (Cd / lam ^ 2) + (Ud / lam) * (Ug / lam) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx₀]
      exact add_le_add
        (add_le_add (mul_le_mul hxM hgap (abs_nonneg _) (hx₀.trans hxM))
          (mul_le_mul_of_nonneg_left (hdepth.trans hCd') (abs_nonneg _)))
        (mul_le_mul (hdepth₀.trans hUd') hgap₀ (abs_nonneg _) (by positivity))
    _ = _ := by field_simp [hlam.ne']

private theorem depth_gap_fraction {b v u : ℝ} (hb : 0 < b) (hcrit : b * v = 1) (hu : 0 < u) :
    b * u ^ 2 / (1 + b * u ^ 2) = 1 - gapFraction v u := by
  have hx : 0 < b * u ^ 2 := mul_pos hb (sq_pos_of_pos hu)
  have hv : v * (u ^ 2)⁻¹ = (b * u ^ 2)⁻¹ := by
    rw [eq_inv_of_mul_eq_one_right hcrit, mul_inv_rev, mul_comm]
  rw [gapFraction, hv]
  field_simp [hx.ne', (by positivity : 0 < 1 + b * u ^ 2).ne',
    (by positivity : 0 < 1 + (b * u ^ 2)⁻¹).ne']
  ring

private theorem gap_term_bound {k r S D H mu t : ℝ} (hk : 0 < k)
    (hr : 0 ≤ r) (hr' : r < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(S / 2 - r / (1 - r) * D - (mu + t) * H) / k| ≤
      (|S| / 2 + |D| + (|mu| + 1) * |H|) / (k * (1 - r)) := by
  have hrp : 0 < 1 - r := sub_pos.mpr hr'
  have hscale : 0 < k * (1 - r) := mul_pos hk hrp
  have hp : 0 ≤ r / (1 - r) := div_nonneg hr hrp.le
  have hmu : |mu + t| ≤ |mu| + 1 :=
    (abs_add_le ..).trans (add_le_add le_rfl (by rwa [abs_of_nonneg ht]))
  have hcoef : 0 ≤ |S| / 2 + (|mu| + 1) * |H| := by positivity
  have hmul : (|S| / 2 + (|mu| + 1) * |H|) * (1 - r) ≤ |S| / 2 + (|mu| + 1) * |H| :=
    mul_le_of_le_one_right hcoef (by linarith)
  have hrD : r * |D| ≤ |D| := mul_le_of_le_one_left (abs_nonneg _) hr'.le
  rw [abs_div, abs_of_pos hk]
  apply (div_le_div_iff₀ hk hscale).2
  have htri : |S / 2 - r / (1 - r) * D - (mu + t) * H| ≤
      |S| / 2 + r / (1 - r) * |D| + (|mu| + 1) * |H| := by
    calc
      _ ≤ |S / 2 - r / (1 - r) * D| + |(mu + t) * H| := abs_sub ..
      _ ≤ (|S / 2| + |r / (1 - r) * D|) + |(mu + t) * H| :=
        add_le_add (abs_sub ..) le_rfl
      _ ≤ _ := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg hp, abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hmu (abs_nonneg _))
  apply (mul_le_mul_of_nonneg_right htri hscale.le).trans
  calc
    _ = k * ((|S| / 2 + (|mu| + 1) * |H|) * (1 - r) + r * |D|) := by
      field_simp [hrp.ne']
      ring
    _ ≤ k * ((|S| / 2 + (|mu| + 1) * |H|) + |D|) :=
      mul_le_mul_of_nonneg_left (add_le_add hmul hrD) hk.le
    _ = _ := by ring

private theorem signed_depth_estimate {T : List ℝ} {b : ℝ}
    (hb : 0 < b) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < b) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : List ℝ),
      D.Perm (List.replicate (d + 1) b ++ T) → ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
        let T' := T.map (· / b)
        let M := R T' (-1)
        let μ := (T'.map fun t => t / (1 - t)).sum
        |M - (1 + b * s) * (P D n s / (b ^ n * W d n)) -
          M * (μ + b * s / (1 + b * s)) * ((d : ℝ) / ((n : ℝ) + d))| ≤
            C / ((n : ℝ) + 1) ^ 2 := by
  cases d with
  | zero =>
    obtain ⟨_, A, ρ, _, hA, hρ, hρ', hbound⟩ := normalizedRemainder_uniform_deficit hb hT 0
    have hsum := summable_pow_mul_geometric_of_norm_lt_one 2
      (r := ρ) (by simpa [Real.norm_of_nonneg hρ.le] using hρ')
    let K := ∑' l : ℕ, (l : ℝ) ^ 2 * ρ ^ l
    have hK : 0 ≤ K := tsum_nonneg fun l => by positivity
    refine ⟨A * (K / ρ), by positivity, ?_⟩
    intro D hp n s hs
    have h := hbound D hp n s hs
    have hterm : ((n : ℝ) + 1) ^ 2 * ρ ^ n ≤ K / ρ := by
      apply (le_div_iff₀ hρ).2
      simpa [K, Nat.cast_succ, pow_succ, mul_assoc] using
        hsum.sum_le_tsum ({n + 1} : Finset ℕ) (fun l _ => by positivity)
    have hn : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    simp only [Nat.cast_zero, zero_div, mul_zero, sub_zero, abs_of_nonneg h.1]
    refine (h.2.2 rfl).trans ((le_div_iff₀ hn).2 ?_)
    calc
      A * ρ ^ n * ((n : ℝ) + 1) ^ 2 = A * (((n : ℝ) + 1) ^ 2 * ρ ^ n) := by ring
      _ ≤ A * (K / ρ) := mul_le_mul_of_nonneg_left hterm hA
  | succ d =>
    simpa only [Nat.cast_succ, add_assoc] using normalizedRemainder_signed_deficit hb hT d

/-- Joint signed depth and gap expansion at a paired critical radius. -/
theorem critical_mass_signed_correction (m N : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hcrit : b * v = 1) (d : ℕ) {D : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ D))
    (htail : ∀ t ∈ D, t < b)
    (α β γ : ℝ) (q : Fin N → ℝ) (hq : ∀ j, (q j) ^ 2 < v) :
    let A := ∫ z in triangle, simplexExp α β γ z
    let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x * t + y * (1-t))
    let S := L α β + L β γ + L γ α
    let Dgap := L α β + γ * A
    let H := α * A + L β γ
    let depthTail := D.map (· / b)
    let gapTail := List.ofFn fun j => (q j) ^ 2 / v
    let MD := R depthTail (-1)
    let MG := R gapTail (-1)
    let μD := (depthTail.map fun t => t / (1 - t)).sum
    let μG := (gapTail.map fun t => t / (1 - t)).sum
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r < 1 →
      let n := N + 3
      let j := n + k + 1
      let lam := (k : ℝ) * (1 - r)
      let p := approachingTripleGapVector v α β γ (fun _ => r) q k
      let w := (d : ℝ) / ((j : ℝ) + d)
      |(1 - r) * higherRemainderMass m k n a p / (W d j * (k : ℝ) ^ 2) -
        (a ^ m)⁻¹ * b ^ (n + 1) * MD * MG / Real.sqrt b * (A + (S / 2 - r / (1-r) * Dgap - (μG + 1 / 4) * H) / k - A * (μD + 3 / 4) * w)| ≤
        C / lam ^ 2 := by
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
  let A := ∫ z in triangle, simplexExp α β γ z
  let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x * t + y * (1-t))
  let S := L α β + L β γ + L γ α
  let Dgap := L α β + γ * A
  let H := α * A + L β γ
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
  obtain ⟨Cg, hCg, hsgBound⟩ := fourthGap_fixed_tail_first_correction α β γ U hU
  let Ug := MG * (|S| / 2 + |Dgap| + (|μG| + 1) * |H|)
  let E := MD * Cg + |MG * A| * Cd + Ud * Ug
  have hUg : 0 ≤ Ug := by dsimp [Ug]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨c * E * (Real.sqrt b)⁻¹, by positivity, ?_⟩
  intro k r hk hr hr'
  let j := n + k + 1
  let lam := (k : ℝ) * (1 - r)
  let w := (d : ℝ) / ((j : ℝ) + d)
  let p := approachingTripleGapVector v α β γ (fun _ => r) q k
  let Q := [r, rate α k, rate β k, rate γ k]
  let den := W d j * (k : ℝ) ^ 2
  let F : ℝ → ℝ := fun u => (1-r) * ((gapRemainder k n p u * depthRemainder m j a (u ^ 2)) / den)
  let Z := c * (MD * (MG * A) + MD * MG * ((S / 2 - r / (1-r) * Dgap - μG * H) / k) -
    (MG * A) * MD * (μD + 1) * w)
  let B := c * (-MD * MG * H / k + (MG * A) * MD * w)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlam : 0 < lam := mul_pos hk0 (sub_pos.mpr hr')
  have hlamk : lam ≤ (k : ℝ) := mul_le_of_le_one_right hk0.le (by linarith)
  have hF : IntegrableOn F (Ioi (0 : ℝ)) :=
    ((higherRemainder_integrable m k n ha p).div_const den).const_mul (1-r)
  have hK := integrable_criticalKernel hb1 hv.le
  have hpoint : ∀ u > 0, |F u - (Z + B * gapFraction v u) * criticalKernel b v u| ≤
      (c * E / lam ^ 2) * criticalKernel b v u := by
    intro u hu
    let sd := u ^ 2
    let sg := (u ^ 2)⁻¹
    let qD := b * sd / (1 + b * sd)
    let qG := gapFraction v u
    let xd := P (depthRates m a) j sd / (b ^ j * W d j)
    let yg := (1-r) * P (U ++ Q) k (v * sg) / (k : ℝ) ^ 2
    let x := (1 + b * sd) * xd
    let y := (1 + v * sg) * yg
    let depth := -MD * (μD + qD) * w
    let gap := MG * ((S / 2 - r / (1-r) * Dgap - (μG + qG) * H) / k)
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
    have hgap0 : |gap| ≤ Ug / lam := by
      obtain ⟨hq0, hq1⟩ := gapFraction_bounds hv.le u
      have h := gap_term_bound (S := S) (D := Dgap) (H := H) (mu := μG) hk0 hr hr' hq0 hq1
      dsimp only [gap, Ug]
      rw [abs_mul, abs_of_pos hMG, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h hMG.le
    have hgap1 : |y - MG * A - gap| ≤ Cg / lam ^ 2 := by
      have h := hsgBound k 0 r (v * sg) hk (Nat.zero_le _) hr hr' (mul_nonneg hv.le hsg)
      have hprod : (U.map fun t => (1-t)⁻¹).prod = MG := by
        simp [MG, reciprocalProduct, sub_eq_add_neg]
      dsimp only at h
      rw [hprod] at h
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero, zero_add, one_pow, mul_one] at h
      have hy : y = (1-r) * (1 + v * sg) * P (U++Q) k (v * sg) / (k:ℝ) ^ 2 := by dsimp only [y, yg]; ring
      have heq : y - MG * A - gap = (1-r) * (1 + v * sg) * P (U++Q) k (v * sg) / (k:ℝ) ^ 2 -
          MG * (A + (S / 2 - r / (1-r) * Dgap - qG * H - μG * H) / (k:ℝ)) := by
        rw [← hy]
        dsimp only [gap]
        ring
      rw [heq]
      exact h
    have hProd := signedCriticalProduct hlam hlamk hx hxMD hCd hUd hdepth1 hgap1 hdepth0 hgap0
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
        (c * criticalKernel b v u) * (x * y - (MD * (MG * A) + MD * gap + (MG * A) * depth)) := by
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
      _ ≤ (c * criticalKernel b v u) * (E / lam ^ 2) :=
        mul_le_mul_of_nonneg_left hProd (mul_nonneg hc hKn)
      _ = _ := by ring
  have hi := integrate_signed_approximation hb hv.le hcrit hK F hF hpoint
  have hFmass : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), F u) =
      (1-r) * higherRemainderMass m k n a p / den := by
    rw [higherRemainderMass]
    dsimp only [F]
    rw [integral_const_mul, integral_div]
    ring
  rw [hFmass] at hi
  change |(1-r) * higherRemainderMass m k n a p / den -
    c * MD * MG / Real.sqrt b * (A + (S / 2 - r / (1-r) * Dgap - (μG + 1 / 4) * H) / (k:ℝ) -
      A * (μD + 3 / 4) * w)| ≤ c * E * (Real.sqrt b)⁻¹ / lam ^ 2
  have hlead : (Z + B / 4) * (Real.sqrt b)⁻¹ =
      c * MD * MG / Real.sqrt b * (A + (S / 2 - r / (1-r) * Dgap - (μG + 1 / 4) * H) / (k:ℝ) -
      A * (μD + 3 / 4) * w) := by
    dsimp only [Z, B]
    ring
  rw [hlead] at hi
  exact hi.trans_eq (by ring)

end D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass
