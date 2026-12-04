/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.DominatedConvergence]
   utility: none
   digest: Determine the first correction to the three-node weighted resolvent integral. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The first correction is governed by the second moment of the rescaled resolvent
kernel. At a derivative zero, the same correction appears in the normalized pole balance. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection

private def weightedShape (r w : ℝ) : ℝ :=
  (1 + r) * (w ^ 2 / (r ^ 2 + w ^ 2)) * (1 + w ^ 2)⁻¹

private theorem weightedShape_le {r : ℝ} (hr : r ∈ Ioo 0 1) (w : ℝ) :
    0 ≤ weightedShape r w ∧ weightedShape r w ≤ 2 * (1 + w ^ 2)⁻¹ := by
  have hr₀ : 0 < r := hr.1
  have hden : 0 < r ^ 2 + w ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr₀) (sq_nonneg w)
  have hratio : w ^ 2 / (r ^ 2 + w ^ 2) ≤ 1 :=
    (div_le_one hden).2 (le_add_of_nonneg_left (sq_nonneg r))
  have htwo : 1 + r ≤ 2 := by linarith [hr.2]
  unfold weightedShape
  refine ⟨by positivity, ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (1 + r) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ _ := by simpa only [mul_one] using htwo

private theorem weightedShape_mass {r : ℝ} (hr : r ∈ Ioo 0 1) :
    (∫ w in Ioi (0 : ℝ), weightedShape r w) = Real.pi / 2 := by
  have hr₀ : 0 < r := hr.1
  have hr₁ : r < 1 := hr.2
  have hgap : 1 - r ≠ 0 := sub_ne_zero.mpr hr₁.ne'
  have hsplit (w : ℝ) : weightedShape r w =
      (1 - r)⁻¹ * ((1 + w ^ 2)⁻¹ - (1 + (r⁻¹ * w) ^ 2)⁻¹) := by
    have hden : 0 < r ^ 2 + w ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr₀) (sq_nonneg w)
    have hden₁ : 0 < (1 : ℝ) + w ^ 2 := by positivity
    have hden₂ : 0 < (1 : ℝ) + (r⁻¹ * w) ^ 2 := by positivity
    unfold weightedShape
    field_simp [hr₀.ne', hgap, hden.ne', hden₁.ne', hden₂.ne']
    ring
  have hf := integrable_inv_one_add_sq.integrableOn (s := Ioi (0 : ℝ))
  have hg := (integrable_inv_one_add_mul_sq (inv_pos.mpr hr₀).ne').integrableOn
    (s := Ioi (0 : ℝ))
  simp_rw [hsplit]
  rw [integral_const_mul, integral_sub hf hg, integral_comp_mul_left_Ioi
    (fun w : ℝ => (1+w^2)⁻¹) 0 (inv_pos.mpr hr₀)]
  simp only [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, mul_zero, inv_inv, smul_eq_mul]
  field_simp [hgap]

private def smoothDifferenceFactor (k : ℕ) (a s : ℝ) : ℝ :=
  (a * (a + s))⁻¹ * (∑ i ∈ Finset.range (k+1), a⁻¹ ^ i * (a+s)⁻¹ ^ (k-i)) +
    (1+s)⁻¹ * (1+(1+s)⁻¹) * (a+s)⁻¹ ^ (k+1)

private theorem smoothDifferenceFactor_eq (k : ℕ) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    a⁻¹ ^ (k+1) - ((1+s)⁻¹)^2 * (a+s)⁻¹ ^ (k+1) =
      s * smoothDifferenceFactor k a s := by
  have has : 0 < a+s := add_pos_of_pos_of_nonneg ha hs
  have h1s : 0 < 1+s := add_pos_of_pos_of_nonneg zero_lt_one hs
  have hinv : a⁻¹ - (a+s)⁻¹ = s * (a*(a+s))⁻¹ := by
    field_simp [ha.ne', has.ne']
    ring
  have h₁ : 1 - ((1+s)⁻¹)^2 = s * ((1+s)⁻¹ * (1+(1+s)⁻¹)) := by
    field_simp [h1s.ne']
    ring
  have hg := geom_sum₂_mul a⁻¹ (a+s)⁻¹ (k+1)
  rw [Nat.add_sub_cancel, hinv] at hg
  unfold smoothDifferenceFactor
  calc
    _ = (a⁻¹ ^ (k+1) - (a+s)⁻¹ ^ (k+1)) +
      (1 - ((1+s)⁻¹)^2) * (a+s)⁻¹ ^ (k+1) := by ring
    _ = _ := by rw [← hg,h₁]; ring

private theorem smoothDifferenceFactor_zero (k : ℕ) {a : ℝ} :
    smoothDifferenceFactor k a 0 = 2 * a⁻¹ ^ (k+1) + (k+1 : ℕ) * a⁻¹ ^ (k+2) := by
  unfold smoothDifferenceFactor
  simp only [add_zero, inv_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
  have h := geom_sum₂_self a⁻¹ (k+1)
  rw [Nat.add_sub_cancel] at h
  rw [h, ← pow_two a, ← inv_pow, pow_add (a⁻¹) k 2]
  ring

private theorem smoothDifferenceFactor_continuousAt (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ContinuousAt (fun t : ℝ × ℝ => smoothDifferenceFactor k t.1 t.2) (a,0) := by
  unfold smoothDifferenceFactor
  fun_prop (disch := simp [ha.ne'])

private theorem smoothDifferenceFactor_bound (k : ℕ) {a s : ℝ} (ha : 1/2 ≤ a)
    (hs : 0 ≤ s) :
    0 ≤ smoothDifferenceFactor k a s ∧
      smoothDifferenceFactor k a s ≤ (2 : ℝ)^(k+2)*((k : ℝ)+2) := by
  have ha₀ : 0 < a := by linarith
  have has : 0 < a + s := add_pos_of_pos_of_nonneg ha₀ hs
  have ha₂ : a⁻¹ ≤ 2 := by
    simpa using inv_anti₀ (show (0 : ℝ) < 1/2 by norm_num) ha
  have hw₂ : (a+s)⁻¹ ≤ 2 :=
    (inv_anti₀ ha₀ (le_add_of_nonneg_right hs)).trans ha₂
  have hA₁ : (1+s)⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ (zero_lt_one : (0 : ℝ) < 1)
      (le_add_of_nonneg_right hs)
  have hA₀ : (0 : ℝ) ≤ (1+s)⁻¹ := by positivity
  have hden₄ : (a*(a+s))⁻¹ ≤ 4 := by
    have hmul : (1/4 : ℝ) ≤ a*(a+s) := by
      have htwo : 1/2 ≤ a+s := by linarith
      nlinarith only [mul_le_mul ha htwo (by norm_num : (0:ℝ) ≤ 1/2) ha₀.le]
    simpa using inv_anti₀ (show (0 : ℝ) < 1/4 by norm_num) hmul
  have hsum : (∑ i ∈ Finset.range (k+1), a⁻¹ ^ i * (a+s)⁻¹ ^ (k-i)) ≤
      ((k : ℝ)+1)*2^k := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (k+1), (2 : ℝ)^k := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ (2 : ℝ)^i * (2 : ℝ)^(k-i) := by gcongr
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      _ = _ := by simp
  unfold smoothDifferenceFactor
  refine ⟨by positivity, ?_⟩
  have hleft : (a * (a + s))⁻¹ *
      (∑ i ∈ Finset.range (k+1), a⁻¹ ^ i * (a+s)⁻¹ ^ (k-i)) ≤
      4*(((k : ℝ)+1)*2^k) := by gcongr
  have hright : (1+s)⁻¹ * (1+(1+s)⁻¹) * (a+s)⁻¹ ^ (k+1) ≤
      1*(1+1)*(2 : ℝ)^(k+1) := by gcongr
  refine (add_le_add hleft hright).trans ?_
  rw [show k+2 = (k+1)+1 by omega, pow_succ (2 : ℝ) (k+1), pow_succ (2 : ℝ) k]
  ring_nf
  rfl

private theorem weightedShape_times_factor_integrable {r a : ℝ}
    (hr : r ∈ Ioo 0 1) (ha : 1/2 ≤ a) (k : ℕ) (q : ℝ) :
    Integrable (fun w => weightedShape r w * smoothDifferenceFactor k a ((q*w)^2)) := by
  let C : ℝ := (2 : ℝ)^(k+2)*((k : ℝ)+2)
  have hmeas : Measurable (fun w => weightedShape r w * smoothDifferenceFactor k a ((q*w)^2)) := by
    unfold weightedShape smoothDifferenceFactor
    fun_prop
  refine (integrable_inv_one_add_sq.const_mul (2*C)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  have hs := (weightedShape_le hr w)
  have hf := smoothDifferenceFactor_bound k ha (sq_nonneg (q*w))
  rw [Real.norm_of_nonneg (mul_nonneg hs.1 hf.1)]
  calc
    _ ≤ (2*(1+w^2)⁻¹)*C := mul_le_mul hs.2 hf.2 hf.1 (by positivity)
    _ = _ := by rw [mul_right_comm]

private theorem weighted_correction_limit (k : ℕ) {a₀ : ℝ} (ha₀ : 1/2 < a₀)
    (r a q : ℝ → ℝ) (hr : ∀ᶠ e in 𝓝[>] (0 : ℝ), r e ∈ Ioo 0 1)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 a₀)) (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => ∫ w in Ioi (0 : ℝ),
      weightedShape (r e) w * smoothDifferenceFactor k (a e) ((q e*w)^2)) (𝓝[>] 0)
      (𝓝 ((Real.pi/2) * smoothDifferenceFactor k a₀ 0)) := by
  let C : ℝ := (2 : ℝ)^(k+2)*((k : ℝ)+2)
  let D := smoothDifferenceFactor k a₀ 0
  let g := fun (e w : ℝ) =>
    weightedShape (r e) w * (smoothDifferenceFactor k (a e) ((q e*w)^2) - D)
  let b := fun w : ℝ => (2*C)*(1+w^2)⁻¹
  have ha' := ha.eventually (Ioi_mem_nhds ha₀)
  have hD : 0 ≤ D ∧ D ≤ C := smoothDifferenceFactor_bound k ha₀.le le_rfl
  have h_meas : ∀ᶠ e : ℝ in 𝓝[>] 0, AEStronglyMeasurable (g e)
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply Eventually.of_forall
    intro e
    have h : Measurable (g e) := by dsimp only [g, weightedShape, smoothDifferenceFactor]; fun_prop
    exact h.aestronglyMeasurable
  have h_bound : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᵐ w ∂volume.restrict (Ioi (0 : ℝ)),
      ‖g e w‖ ≤ b w := by
    filter_upwards [hr,ha'] with e he hea
    apply ae_of_all
    intro w
    have hw := weightedShape_le he w
    have hea' : 1/2 ≤ a e := (show 1/2 < a e from hea).le
    have hF := smoothDifferenceFactor_bound k hea' (sq_nonneg (q e*w))
    have hd : |smoothDifferenceFactor k (a e) ((q e*w)^2) - D| ≤ C :=
      abs_le.mpr ⟨by linarith only [hF.1,hD.2], by linarith only [hF.2,hD.1]⟩
    dsimp only [g,b]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1]
    calc
      _ ≤ (2*(1+w^2)⁻¹)*C := mul_le_mul hw.2 hd (abs_nonneg _) (by positivity)
      _ = _ := by rw [mul_right_comm]
  have h_lim : ∀ᵐ w ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun e => g e w) (𝓝[>] 0) (𝓝 0) := by
    apply ae_of_all
    intro w
    have hq' : Tendsto (fun e => (q e*w)^2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0)] using (hq.mul_const w).pow 2
    have hc := (smoothDifferenceFactor_continuousAt k
      (show 0 < a₀ by linarith)).tendsto.comp (ha.prodMk_nhds hq')
    have hd : Tendsto (fun e => smoothDifferenceFactor k (a e) ((q e*w)^2) - D)
        (𝓝[>] 0) (𝓝 0) := by simpa [D] using hc.sub_const D
    have hn : Tendsto (fun e => (2*(1+w^2)⁻¹) *
        ‖smoothDifferenceFactor k (a e) ((q e*w)^2) - D‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [norm_zero,mul_zero] using hd.norm.const_mul (2*(1+w^2)⁻¹)
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [hr] with e he
    have hw := weightedShape_le he w
    dsimp only [g]
    rw [norm_mul, Real.norm_of_nonneg hw.1]
    exact mul_le_mul_of_nonneg_right hw.2 (norm_nonneg _)
  have hI := tendsto_integral_filter_of_dominated_convergence b h_meas h_bound
    ((integrable_inv_one_add_sq.const_mul (2*C)).integrableOn : Integrable b
      (volume.restrict (Ioi (0 : ℝ)))) (f := fun _ => (0 : ℝ)) h_lim
  have hI₀ : Tendsto (fun e => ∫ w in Ioi (0 : ℝ), g e w) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_zero] using hI
  have hsum : Tendsto (fun e => (∫ w in Ioi (0 : ℝ), g e w) + D*(Real.pi/2)) (𝓝[>] 0)
      (𝓝 ((Real.pi/2)*D)) := by
    simpa only [zero_add,mul_comm (Real.pi/2) D] using hI₀.add_const (D*(Real.pi/2))
  refine hsum.congr' ?_
  filter_upwards [hr,ha'] with e he hea
  have hf := (weightedShape_times_factor_integrable he (show 1/2 < a e from hea).le k
    (q e)).integrableOn (s := Ioi (0 : ℝ))
  have hW : Integrable (weightedShape (r e)) :=
    (integrable_inv_one_add_sq.const_mul (2 : ℝ)).mono'
      (show Measurable (weightedShape (r e)) by unfold weightedShape; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (weightedShape_le he w).1]
        exact (weightedShape_le he w).2)
  have hg (w : ℝ) : g e w = weightedShape (r e) w *
      smoothDifferenceFactor k (a e) ((q e*w)^2) - D*weightedShape (r e) w := by
    dsimp only [g]
    ring
  simp_rw [hg]
  rw [integral_sub hf (hW.const_mul D).integrableOn, integral_const_mul, weightedShape_mass he]
  ring

open D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
open D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale

private theorem root_tendsto_zero (k : ℕ) (hk : Odd k)
    (p q z : ℝ → ℝ) (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e)
    (hz : ∀ᶠ e in 𝓝[>] (0 : ℝ), z e ∈ Ioo 0 (clusterDepth (q e) 1) ∧
      derivative (p e) (q e) k 1 (z e) = 0) :
    Tendsto z (𝓝[>] 0) (𝓝 0) := by
  have hzActual : ∀ᶠ e : ℝ in 𝓝[>] 0, z e ∈ Ioo 0 (1-(q e)^2) ∧
      iteratedDeriv k (D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.residual
        ({1,1-(p e)^2,1-(q e)^2} : Finset ℝ)) (z e) = 0 := by
    simpa [clusterDepth, derivative, cluster] using hz
  have hlead := varying_threshold_scale k p q hq hpq hk z hzActual
  have hp : Tendsto p (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (hpq.mono fun _ h => h.1.le) (hpq.mono fun _ h => h.2.le) hq
  have hN : Tendsto (fun e => p e*q e*(p e+q e)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hp.mul hq).mul (hp.add hq)
  have hprod : Tendsto (fun e => (z e)^(k+2)/(p e*q e*(p e+q e)) *
      (p e*q e*(p e+q e))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hlead.mul hN
  have hpow : Tendsto (fun e => (z e)^(k+2)) (𝓝[>] 0) (𝓝 0) := by
    refine hprod.congr' ?_
    filter_upwards [hpq] with e he
    have hp' := he.1
    have hq' := hp'.trans he.2
    exact div_mul_cancel₀ _ (by positivity)
  apply tendsto_order.2
  refine ⟨fun l hl => hz.mono (fun _ h => hl.trans h.1.1), fun u hu => ?_⟩
  filter_upwards [hpow.eventually (Iio_mem_nhds (pow_pos hu (k+2)))] with e he
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hu.le h (k+2))) he

private theorem pole_balance_at_root {p q z : ℝ} (hp : 0 < p) (hpq : p < q)
    (k : ℕ) (hk : Odd k) (hz : z ∈ Ioo 0 (clusterDepth q 1))
    (hzero : derivative p q k 1 z = 0) :
    p*q*(p+q) * scaledPole p q k (1,z) / z^(k+2) =
    p*q*(p+q) * scaledIntegral p q k (1,z) := by
  have h := scaled_balance hp hpq zero_lt_one k hk hz
  simp only [hzero, mul_zero, one_pow, one_mul] at h
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hf)
  have hn : z^(k+2) ≠ 0 := pow_ne_zero _ hz.1.ne'
  apply (div_eq_iff hn).2
  rw [he]
  ring


private def nodeProductInv (p q u : ℝ) : ℝ :=
  ((u^2+p^2)*(u^2+q^2))⁻¹

private theorem scaledIntegral_correction_identity (k : ℕ) {p q x : ℝ}
    (hp : 0 < p) (hpq : p < q) (hx : x ≤ 1/2) :
    (2*((1-x)⁻¹)^(k+1) - p*q*(p+q) * scaledIntegral p q k (1,x)) / (p*q) =
      (4/Real.pi) * ∫ w in Ioi (0 : ℝ),
        weightedShape (p/q) w * smoothDifferenceFactor k (1-x) ((q*w)^2) := by
  let r := p/q
  let a := 1-x
  let L := a⁻¹ ^ (k+1)
  let N := p*q*(p+q)
  let Q := q*(p+q)
  let f := fun w => weightedShape r w * smoothDifferenceFactor k a ((q*w)^2)
  let g := fun u => Q⁻¹ * f (q⁻¹*u)
  let A := nodeProductInv p q
  have hq := hp.trans hpq
  have hr : r ∈ Ioo 0 1 := ⟨div_pos hp hq, (div_lt_one hq).2 hpq⟩
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hhalf : 1/2 ≤ a := by dsimp [a]; linarith
  have ha : 0 < a := by linarith
  have hf : Integrable f := weightedShape_times_factor_integrable hr hhalf k q
  have hg : Integrable g := (hf.comp_mul_left' (inv_pos.mpr hq).ne').const_mul _
  have hm : (∫ u in Ioi (0 : ℝ), A u) = Real.pi/(2*N) := by
    simpa only [A,nodeProductInv,N,mul_assoc] using shape_integral p q hp hpq
  have hA : IntegrableOn A (Ioi 0) :=
    Integrable.of_integral_ne_zero (hm ▸ (div_ne_zero Real.pi_ne_zero (by positivity)))
  have hG (u : ℝ) : g u = u^2 * A u * smoothDifferenceFactor k a (u^2) := by
    have hcu : q*(q⁻¹*u) = u := by rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    dsimp only [g,f]
    rw [hcu, ← mul_assoc]
    apply congrArg (fun t : ℝ => t * smoothDifferenceFactor k a (u^2))
    have h₁ : 0 < u^2+p^2 := by positivity
    have h₂ : 0 < u^2+q^2 := by positivity
    have h₃ : 0 < (p/q)^2 + (q⁻¹*u)^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (div_pos hp hq)) (sq_nonneg _)
    have h₄ : 0 < 1+(q⁻¹*u)^2 := by positivity
    have h₅ : 0 < p+q := add_pos hp hq
    dsimp [r,Q,A,weightedShape,nodeProductInv]
    field_simp [hp.ne',hq.ne',h₁.ne',h₂.ne',h₃.ne',h₄.ne',h₅.ne']
    ring
  have hK (u : ℝ) : scaledKernel p q k (1,x) u = L*A u - g u := by
    have hs := smoothDifferenceFactor_eq k ha (sq_nonneg u)
    rw [hG]
    simp only [scaledKernel,one_mul,A,nodeProductInv,mul_inv_rev]
    have he : a+u^2 = 1+u^2-x := by dsimp [a]; ring
    rw [he] at hs
    dsimp only [L,a] at hs ⊢
    linear_combination - ((u^2+p^2)⁻¹ * (u^2+q^2)⁻¹) * hs
  have hIntG : (∫ u in Ioi (0 : ℝ), g u) = (p+q)⁻¹ * (∫ w in Ioi (0 : ℝ), f w) := by
    dsimp only [g]
    rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hq)]
    simp only [mul_zero, smul_eq_mul, inv_inv, Q]
    field_simp [hq.ne', (add_pos hp hq).ne']
  change (2*L - N * scaledIntegral p q k (1,x))/(p*q) =
    (4/Real.pi) * (∫ w in Ioi 0, f w)
  unfold scaledIntegral
  simp_rw [hK]
  rw [integral_sub (hA.const_mul L) hg.integrableOn, integral_const_mul, hm, hIntG]
  dsimp only [N]
  field_simp [hp.ne', hq.ne', (add_pos hp hq).ne', Real.pi_ne_zero]
  ring

/-- The first correction to the normalized resolvent integral for independently shrinking gaps. -/
theorem scaled_integral_first_correction (k : ℕ) :
    let I := fun p q x : ℝ => scaledIntegral p q k (1,x)
    ∀ {x₀ : ℝ}, x₀ < 1/2 → ∀ (p q x : ℝ → ℝ),
    Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
    Tendsto x (𝓝[>] 0) (𝓝 x₀) →
    Tendsto (fun e =>
      (2*((1-x e)⁻¹)^(k+1) -
        p e*q e*(p e+q e) * I (p e) (q e) (x e)) / (p e*q e))
      (𝓝[>] 0)
      (𝓝 (2 * (2*((1-x₀)⁻¹)^(k+1) + (k+1 : ℕ)*((1-x₀)⁻¹)^(k+2)))) := by
  dsimp only
  intro x₀ hx₀ p q x hq hpq hx
  have hr : ∀ᶠ e in 𝓝[>] (0 : ℝ), p e / q e ∈ Ioo 0 1 := by
    filter_upwards [hpq] with e he
    have hqe := he.1.trans he.2
    exact ⟨div_pos he.1 hqe, (div_lt_one hqe).2 he.2⟩
  have hlim := (weighted_correction_limit k (show 1/2 < 1-x₀ by linarith)
    (fun e => p e/q e) (fun e => 1-x e) q hr (hx.const_sub 1) hq).const_mul (4/Real.pi)
  rw [smoothDifferenceFactor_zero, ← mul_assoc,
    show (4/Real.pi)*(Real.pi/2) = 2 by (field_simp [Real.pi_ne_zero]; norm_num)] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpq,hx.eventually (Iio_mem_nhds hx₀)] with e he hxe
  exact (scaledIntegral_correction_identity k he.1 he.2 (show x e < 1/2 from hxe).le).symm

private theorem odd_of_eligible_root {p q z : ℝ} (hp : 0 < p) (hpq : p < q)
    (k : ℕ) (hz : z ∈ Ioo 0 (clusterDepth q 1))
    (hzero : derivative p q k 1 z = 0) : Odd k := by
  let B := cluster p q 1
  have hB_eq : B = {1, 1-p^2, 1-q^2} := by simp [B, cluster, clusterDepth]
  have hq : 0 < q := hp.trans hpq
  have hqp : 1-q^2 < 1-p^2 := by
    nlinarith [mul_pos (sub_pos.mpr hpq) (add_pos hq hp)]
  have hp₁ : 1-p^2 < 1 := by linarith [sq_pos_of_pos hp]
  have hq₁ := hqp.trans hp₁
  have hzq : z < 1-q^2 := by simpa [clusterDepth] using hz.2
  have hB : ∀ b ∈ B, z < b ∧ b ≤ 1 := by
    rw [hB_eq]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨hzq.trans hq₁, le_rfl⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨hzq.trans hqp, hp₁.le⟩
    rw [Finset.mem_singleton.mp hb]
    exact ⟨hzq, hq₁.le⟩
  have hcard : B.card = 3 := by
    rw [hB_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hqp.ne']
    · simp [hp₁.ne', hq₁.ne']
  by_contra hk
  obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hk
  have ho : Odd (B.card + k) := ⟨j+1, by omega⟩
  have hb := NymanPrescribedUpperBlock.residual_odd_bound
    ⟨hz.1, hzq.trans hq₁⟩ hB ⟨hz.1, le_rfl⟩ k ho
  change derivative p q k 1 z ≤ -2*(k.factorial : ℝ) at hb
  rw [hzero] at hb
  have hf : (0 : ℝ) < k.factorial := by positivity
  linarith

/-- At an eligible derivative zero, the pole balance has the same first correction. -/
theorem pole_balance_first_correction (k : ℕ) :
    let P := fun p q z : ℝ => scaledPole p q k (1,z)
    ∀ (p q z : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), z e ∈ Ioo 0 (clusterDepth (q e) 1) ∧
      derivative (p e) (q e) k 1 (z e) = 0) →
    Tendsto (fun e =>
      (2*((1-z e)⁻¹)^(k+1) -
        p e*q e*(p e+q e) * P (p e) (q e) (z e) / (z e)^(k+2)) / (p e*q e))
      (𝓝[>] 0) (𝓝 (2*((k : ℝ)+3))) := by
  dsimp only
  intro p q z hq hpq hz
  obtain ⟨e, he, hze⟩ := (hpq.and hz).exists
  have hk := odd_of_eligible_root he.1 he.2 k hze.1 hze.2
  have hz₀ := root_tendsto_zero k hk p q z hq hpq hz
  have hlim := scaled_integral_first_correction k (x₀ := 0) (by norm_num) p q z hq hpq hz₀
  simp only [sub_zero, inv_one, one_pow, mul_one, Nat.cast_add, Nat.cast_one] at hlim
  rw [show (2:ℝ)+(↑k+1) = ↑k+3 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpq,hz] with e he hze
  rw [pole_balance_at_root he.1 he.2 k hk hze.1 hze.2]

end D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection
