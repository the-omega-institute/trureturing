/- GID: D5/S3/Geometry/Lorentz/StaggeredUnequalMassBranch
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/StaggeredUnequalMassBranch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Geometry/Lorentz/StaggeredMassiveCubic]
   utility: none
   digest: A unique small staggered resonance at fixed unequal masses. -/

import D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! Exact staggered phases and a quantitative bound on the small longitudinal resonance. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped BigOperators Topology

namespace D5.S3.Geometry.Lorentz.StaggeredUnequalMassBranch

open D5.S3.Geometry.Lorentz.StaggeredMassiveCubic

private theorem acute_phase_iff_quadratic (h l q : ℝ)
    (hl : 0 < l) (hql : 0 < q) (hqh : q < h) (hh : h < 1)
    (hlq : l + q < 1) (hsign : 0 < h - l - 2 * h * q) :
    (h - l)^2 - 4 * h * q * (1 - l - q) = 0 ↔
      Real.arcsin (Real.sqrt h) =
        Real.arcsin (Real.sqrt (l + q)) + Real.arcsin (Real.sqrt q) := by
  have hh0 : 0 ≤ h := (hql.trans hqh).le
  have hq0 : 0 ≤ q := hql.le
  have hq1 : q < 1 := hqh.trans hh
  have hh1 : 0 ≤ 1 - h := by linarith
  have hq1' : 0 ≤ 1 - q := by linarith
  have hsqrt_h : Real.sqrt h < 1 := (Real.sqrt_lt hh0 (by norm_num)).mpr (by simpa using hh)
  have hsqrt_q : Real.sqrt q < 1 := (Real.sqrt_lt hq0 (by norm_num)).mpr (by simpa using hq1)
  have hsqrt_lq : Real.sqrt (l + q) < 1 :=
    (Real.sqrt_lt (by positivity) (by norm_num)).mpr (by simpa using hlq)
  let a := Real.sqrt h * Real.sqrt (1 - q)
  let b := Real.sqrt q * Real.sqrt (1 - h)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha2 : a ^ 2 = h * (1 - q) := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt hh0, Real.sq_sqrt hq1']
  have hb2 : b ^ 2 = q * (1 - h) := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt hh1]
  have hsin : Real.sin (Real.arcsin (Real.sqrt h) - Real.arcsin (Real.sqrt q)) = a - b := by
    rw [Real.sin_sub, Real.sin_arcsin (by linarith [Real.sqrt_nonneg h]) hsqrt_h.le,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg q]) hsqrt_q.le,
      Real.cos_arcsin, Real.cos_arcsin,
      Real.sq_sqrt hh0, Real.sq_sqrt hq0]
    simp only [a, b, mul_comm (Real.sqrt q) (Real.sqrt (1 - h))]
  have hsin_lq : Real.sin (Real.arcsin (Real.sqrt (l + q))) = Real.sqrt (l + q) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (l + q)]) hsqrt_lq.le
  constructor
  · intro hpoly
    have hcross2 : (2 * a * b) ^ 2 = (h - l - 2 * h * q) ^ 2 := by
      calc
        (2 * a * b) ^ 2 = 4 * (a ^ 2) * (b ^ 2) := by ring
        _ = (h - l - 2 * h * q) ^ 2 := by rw [ha2, hb2]; linear_combination -hpoly
    have hcross : 2 * a * b = h - l - 2 * h * q := by
      have hproduct : 0 ≤ 2 * a * b := by positivity
      simpa only [abs_of_nonneg hproduct, abs_of_pos hsign] using
        (sq_eq_sq_iff_abs_eq_abs _ _).mp hcross2
    have hdiff2 : (a - b) ^ 2 = l + q := by
      linear_combination ha2 + hb2 - hcross
    have hab : b ≤ a := by
      by_contra! hab
      have hsq := (sq_lt_sq₀ ha hb).mpr hab
      rw [ha2, hb2] at hsq
      linarith
    have hdiff : a - b = Real.sqrt (l + q) := by
      have hsqrt2 := Real.sq_sqrt (show 0 ≤ l + q by positivity)
      have hpos := Real.sqrt_pos.2 (add_pos hl hql)
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hdiff2.trans hsqrt2.symm)).resolve_right (by linarith)
    have hangle_pos : 0 ≤ Real.arcsin (Real.sqrt h) - Real.arcsin (Real.sqrt q) := by
      exact sub_nonneg.mpr (Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hqh.le))
    have hangle_le : Real.arcsin (Real.sqrt h) - Real.arcsin (Real.sqrt q) ≤ Real.pi / 2 := by
      have hnonneg : 0 ≤ Real.arcsin (Real.sqrt q) := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
      linarith [Real.arcsin_le_pi_div_two (Real.sqrt h)]
    have hmem :
        Real.arcsin (Real.sqrt h) - Real.arcsin (Real.sqrt q) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hangle_le⟩
    have hd := Real.injOn_sin hmem (Real.arcsin_mem_Icc _)
      (hsin.trans (hdiff.trans hsin_lq.symm))
    linarith
  · intro hphase
    have hsub : Real.arcsin (Real.sqrt h) - Real.arcsin (Real.sqrt q) =
        Real.arcsin (Real.sqrt (l + q)) := by linarith only [hphase]
    have hdiff : a - b = Real.sqrt (l + q) :=
      hsin.symm.trans ((congrArg Real.sin hsub).trans hsin_lq)
    have hdiff2 : (a - b) ^ 2 = l + q := by
      rw [hdiff, Real.sq_sqrt (by positivity)]
    have hcross : 2 * a * b = h - l - 2 * h * q := by
      linear_combination ha2 + hb2 - hdiff2
    have hcross2 := congrArg (fun x : ℝ => x ^ 2) hcross
    change (2 * a * b) ^ 2 = (h - l - 2 * h * q) ^ 2 at hcross2
    rw [show (2 * a * b) ^ 2 = 4 * (a ^ 2) * (b ^ 2) by ring, ha2, hb2] at hcross2
    linear_combination -hcross2

private theorem small_quadratic_root (base s u : ℝ)
    (hbase : 0 < base) (hs : 0 < s) (hu : 0 < u)
    (hsmall : 2 * s * (2 * u + base) < 1) :
    ∃! U : ℝ, U ∈ Ioo u (2 * u) ∧ u - U + s * U * (U + base) = 0 := by
  let f := fun x : ℝ => u - x + s * x * (x + base)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hlow : 0 < f u := by dsimp [f]; rw [sub_self, zero_add]; positivity
  have hupp : f (2 * u) < 0 := by
    have hstep := mul_lt_mul_of_pos_left hsmall hu
    dsimp [f]
    nlinarith only [hstep]
  obtain ⟨U, hU, hroot⟩ := intermediate_value_Icc' (by linarith : u ≤ 2 * u)
    hf.continuousOn (show (0 : ℝ) ∈ Icc (f (2 * u)) (f u) from ⟨hupp.le, hlow.le⟩)
  have hopen : U ∈ Ioo u (2 * u) := by
    constructor
    · refine lt_of_le_of_ne hU.1 ?_
      intro eq
      rw [← eq] at hroot
      linarith
    · refine lt_of_le_of_ne hU.2 ?_
      intro eq
      rw [eq] at hroot
      linarith
  refine ⟨U, ⟨hopen, hroot⟩, ?_⟩
  intro V hV
  have hvroot : f V = 0 := hV.2
  have hsum : s * (V + U + base) < 1 := by
    have hx : V + U + base < 2 * (2 * u + base) := by linarith [hV.1.2, hopen.2]
    have hy := mul_lt_mul_of_pos_left hx hs
    nlinarith only [hy, hsmall]
  have hfactor : (V - U) * (s * (V + U + base) - 1) = 0 := by
    change u - V + s * V * (V + base) = 0 at hvroot
    change u - U + s * U * (U + base) = 0 at hroot
    linear_combination hvroot - hroot
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (by linarith))

private theorem physical_quadratic_radius (A B : ℝ) (hA : 0 < A) (hAB : A < B) :
    let u := (B - A) ^ 2 / (4 * B)
    0 < u ∧ 2 * u < B ∧ 4 * B * u = (B - A) ^ 2 := by
  have hB : 0 < B := hA.trans hAB
  have hgap : 0 < B - A := sub_pos.mpr hAB
  have hd : (B - A) ^ 2 < B^2 :=
    (sq_lt_sq₀ hgap.le hB.le).mpr (by linarith)
  dsimp
  refine ⟨by positivity, ?_, ?_⟩
  · have h : (B - A) ^ 2 / (4 * B) < B / 2 := by
      apply (div_lt_iff₀ (by positivity : 0 < 4 * B)).mpr
      nlinarith only [hd, sq_pos_of_pos hB]
    linarith
  · field_simp

private theorem physical_phase_iff_quadratic (A B s : ℝ) (hA : 0 < A) (hAB : A < B)
    (hs : 0 < s) (hBsmall : s * B < 1)
    (hAsmall : s * (A + 2 * ((B - A) ^ 2 / (4 * B))) < 1)
    (hsign : 4 * s * B * ((B - A) ^ 2 / (4 * B)) < B - A) (U : ℝ)
    (hU : U ∈ Ioo ((B - A) ^ 2 / (4 * B)) (2 * ((B - A) ^ 2 / (4 * B)))) :
    (B - A) ^ 2 / (4 * B) - U + s * U * (U + A) = 0 ↔
      Real.arcsin (Real.sqrt (s * B)) =
        Real.arcsin (Real.sqrt (s * (A + U))) + Real.arcsin (Real.sqrt (s * U)) := by
  set u := (B - A) ^ 2 / (4 * B)
  have hB : 0 < B := hA.trans hAB
  obtain ⟨hu, hub, huval⟩ := physical_quadratic_radius A B hA hAB
  change 0 < u at hu
  change 2 * u < B at hub
  change 4 * B * u = (B - A) ^ 2 at huval
  have hUp : 0 < U := hu.trans hU.1
  have hUB : U < B := hU.2.trans hub
  have hsum : s * A + s * U < 1 := by
    rw [← mul_add]
    exact (mul_lt_mul_of_pos_left (add_lt_add_right hU.2 A) hs).trans hAsmall
  have hunsquare : 0 < s * B - s * A - 2 * (s * B) * (s * U) := by
    have hbound := mul_lt_mul_of_pos_left hU.2 (show 0 < 2 * s * B by positivity)
    have hdelta : 0 < B - A - 2 * s * B * U := by nlinarith only [hbound, hsign]
    have hp := mul_pos hs hdelta
    nlinarith only [hp]
  have hphase := acute_phase_iff_quadratic (s * B) (s * A) (s * U)
    (mul_pos hs hA) (mul_pos hs hUp) (mul_lt_mul_of_pos_left hUB hs) hBsmall hsum hunsquare
  rw [mul_add s A U]
  refine Iff.trans ?_ hphase
  have hfactor :
      (s * B - s * A)^2 - 4 * (s * B) * (s * U) * (1 - s * A - s * U) =
        (4 * B * s^2) * (u - U + s * U * (U + A)) := by
    linear_combination -(s^2) * huval
  rw [hfactor, mul_eq_zero, or_iff_right (ne_of_gt (by positivity))]

private theorem physical_small_branch (A B s : ℝ) (hA : 0 < A) (hAB : A < B)
    (hs : 0 < s)
    (hsmall : 2 * s * (2 * ((B - A) ^ 2 / (4 * B)) + A) < 1)
    (hBsmall : s * B < 1)
    (hsign : 4 * s * B * ((B - A) ^ 2 / (4 * B)) < B - A) :
    let u := (B - A) ^ 2 / (4 * B)
    let resonates := fun U : ℝ => Real.arcsin (Real.sqrt (s * B)) =
      Real.arcsin (Real.sqrt (s * (A + U))) + Real.arcsin (Real.sqrt (s * U))
    ∃ U : ℝ, U ∈ Ioo u (2 * u) ∧ 0 < U - u ∧ U - u ≤ 2 * s * u * (2 * u + A) ∧
      resonates U ∧ ∀ V ∈ Ioo u (2 * u), resonates V → V = U := by
  dsimp only
  set u := (B - A) ^ 2 / (4 * B)
  have hu : 0 < u := (physical_quadratic_radius A B hA hAB).1
  obtain ⟨U, ⟨hU, hroot⟩, huniq⟩ := small_quadratic_root A s u hA hs hu hsmall
  have hAsmall : s * (A + 2 * u) < 1 := by nlinarith only [hsmall]
  have hphase := physical_phase_iff_quadratic A B s hA hAB hs hBsmall hAsmall hsign U hU
  refine ⟨U, hU, sub_pos.mpr hU.1, ?_, hphase.mp hroot, ?_⟩
  · have hUp := hu.trans hU.1
    have hprod : U * (U + A) ≤ (2 * u) * (2 * u + A) :=
      mul_le_mul hU.2.le (add_le_add_left hU.2.le A) (by positivity) (by positivity)
    have hbound := mul_le_mul_of_nonneg_left hprod hs.le
    nlinarith only [hbound, hroot]
  · intro V hV hVr
    have hVphase := physical_phase_iff_quadratic A B s hA hAB hs hBsmall hAsmall hsign V hV
    exact huniq V ⟨hV, hVphase.mpr hVr⟩

/-- Principal Fourier angle for a prescribed scaled squared spatial difference symbol. -/
noncomputable def meshAngle (w scaledSymbolSquare : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt (scaledSymbolSquare / w))

private theorem weight_meshAngle (w x : ℝ) (hw : 0 < w) (hx : 0 ≤ x) (hbound : x < w) :
    w * Real.sin (meshAngle w x / 2)^2 = x := by
  have hd : 0 ≤ x / w := div_nonneg hx hw.le
  have hd' : x / w ≤ 1 := (div_le_iff₀ hw).mpr (by simpa using hbound.le)
  have hs : Real.sqrt (x / w) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by simpa using hd')
  have ha : meshAngle w x / 2 = Real.arcsin (Real.sqrt (x / w)) := by unfold meshAngle; ring
  rw [ha, Real.sin_arcsin (by linarith [Real.sqrt_nonneg (x / w)]) hs, Real.sq_sqrt hd]
  field_simp

private theorem small_mul_eventually_lt (c b : ℝ) (hb : 0 < b) :
    ∀ᶠ s : ℝ in 𝓝 0, s * c < b := by
  have h1 : ContinuousAt (fun s : ℝ => s * c) 0 := by fun_prop
  have h2 : ContinuousAt (fun _ : ℝ => b) 0 := continuousAt_const
  exact h1.eventually_lt h2 (by simpa using hb)

private theorem staggered_symbols (w : Fin 3 → ℝ) (hx : 0 < w 0) (hy : 0 < w 1)
    (x y : ℝ) (hxm : 0 ≤ x) (hxM : x < w 0) (hym : 0 ≤ y) (hyM : y < w 1) :
    let p : Fin 3 → ℝ := ![0, meshAngle (w 1) y, 0]
    let k : Fin 3 → ℝ := ![meshAngle (w 0) x, 0, 0]
    spatialWeight w p = y ∧ spatialWeight w (fun i => k i - p i) = x + y ∧
      spatialWeight w k = x := by
  have h₀ := weight_meshAngle (w 0) x hx hxm hxM
  have h₁ := weight_meshAngle (w 1) y hy hym hyM
  dsimp only
  unfold spatialWeight
  simp [Fin.sum_univ_three, h₀, h₁, neg_div, Real.sin_neg]

/-- Fixed positive masses have a small exact resonance branch with bounded longitudinal symbol. -/
theorem strict_unequal_mass_staggered_small_branch (weight : Fin 3 → ℝ)
    (hx : 0 < weight 0) (hy : 0 < weight 1) (_hz : 0 ≤ weight 2) (hcfl : (∑ i, weight i) < 1)
    (mLight mHeavy transverse : ℝ) (hL : 0 < mLight) (hH : mLight < mHeavy) (hP : 0 < transverse) :
    let A := mLight^2 + transverse^2
    let B := mHeavy^2 + transverse^2
    let u := (B - A) ^ 2 / (4 * B)
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) ε,
      s * mHeavy^2 + (∑ i, weight i) < 1 ∧
      let resonates := fun U : ℝ =>
        let p : Fin 3 → ℝ := ![0, meshAngle (weight 1) (s * transverse^2), 0]
        let k : Fin 3 → ℝ := ![meshAngle (weight 0) (s * U), 0, 0]
        phase weight (s * mHeavy^2) p =
          phase weight (s * mLight^2) (fun i => k i - p i) + phase weight 0 k
      ∃ U : ℝ, U ∈ Ioo u (2 * u) ∧ 0 < U - u ∧ U - u ≤ 2 * s * u * (2 * u + A) ∧
        resonates U ∧ ∀ V ∈ Ioo u (2 * u), resonates V → V = U := by
  dsimp only
  set A := mLight^2 + transverse^2
  set B := mHeavy^2 + transverse^2
  set u := (B - A) ^ 2 / (4 * B)
  have hA : 0 < A := by dsimp [A]; positivity
  have hHeavySq := (sq_lt_sq₀ hL.le (hL.trans hH).le).mpr hH
  have hAB : A < B := add_lt_add_left hHeavySq _
  have hu : 0 < u := (physical_quadratic_radius A B hA hAB).1
  let small : Set ℝ := {s | s * mHeavy^2 < 1 - ∑ i, weight i ∧
    2 * s * (2 * u + A) < 1 ∧ s * B < 1 ∧ 4 * s * B * u < B - A ∧
    s * (2 * u) < weight 0 ∧ s * transverse^2 < weight 1}
  have hsmall : small ∈ 𝓝 (0 : ℝ) := by
    change ∀ᶠ s : ℝ in 𝓝 0, s ∈ small
    filter_upwards [small_mul_eventually_lt (mHeavy^2) (1 - ∑ i, weight i) (sub_pos.mpr hcfl),
      small_mul_eventually_lt (2 * (2 * u + A)) 1 (by norm_num),
      small_mul_eventually_lt B 1 (by norm_num),
      small_mul_eventually_lt (4 * B * u) (B - A) (sub_pos.mpr hAB),
      small_mul_eventually_lt (2 * u) (weight 0) hx,
      small_mul_eventually_lt (transverse^2) (weight 1) hy] with s hc hroot hupper hsign hl ht
    exact ⟨hc, by nlinarith only [hroot], hupper, by nlinarith only [hsign], hl, ht⟩
  obtain ⟨lower, ε, hε, hsubset⟩ := mem_nhds_iff_exists_Ioo_subset.mp hsmall
  refine ⟨ε, hε.2, ?_⟩
  intro s hs
  have hselect := hsubset ⟨hε.1.trans hs.1, hs.2⟩
  obtain ⟨hc, hr, hb, hsign, hxbound, hybound⟩ := hselect
  refine ⟨by linarith only [hc], ?_⟩
  have hsymbols (U : ℝ) (hU : U ∈ Ioo u (2 * u)) :
      (let p : Fin 3 → ℝ := ![0, meshAngle (weight 1) (s * transverse^2), 0]
       let k : Fin 3 → ℝ := ![meshAngle (weight 0) (s * U), 0, 0]
       phase weight (s * mHeavy^2) p =
         phase weight (s * mLight^2) (fun i => k i - p i) + phase weight 0 k) ↔
        Real.arcsin (Real.sqrt (s * B)) =
          Real.arcsin (Real.sqrt (s * (A + U))) + Real.arcsin (Real.sqrt (s * U)) := by
    have hSu : 0 ≤ s * U := mul_nonneg hs.1.le (hu.trans hU.1).le
    have hSt : 0 ≤ s * transverse^2 := mul_nonneg hs.1.le (sq_nonneg _)
    have hXu := (mul_lt_mul_of_pos_left hU.2 hs.1).trans hxbound
    obtain ⟨hp, hq, hk⟩ :=
      staggered_symbols weight hx hy (s * U) (s * transverse^2) hSu hXu hSt hybound
    dsimp only at hp hq hk ⊢
    rw [phase, phase, phase, hp, hq, hk, zero_add]
    have hh' : s * mHeavy^2 + s * transverse^2 = s * B := by dsimp [B]; ring
    have hl' : s * mLight^2 + (s * U + s * transverse^2) = s * (A + U) := by dsimp [A]; ring
    rw [hh', hl']
    constructor <;> intro hh <;> linarith only [hh]
  obtain ⟨U, hU, hUpos, hUbound, hphase, hunique⟩ :=
    physical_small_branch A B s hA hAB hs.1 hr hb hsign
  refine ⟨U, hU, hUpos, hUbound, (hsymbols U hU).mpr hphase, ?_⟩
  intro V hV hVphase
  exact hunique V hV ((hsymbols V hV).mp hVphase)

end D5.S3.Geometry.Lorentz.StaggeredUnequalMassBranch
