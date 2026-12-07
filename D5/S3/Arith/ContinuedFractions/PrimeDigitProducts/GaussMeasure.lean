/- GID: D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure
   generality: G
   mirror-B: D5/B/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Invariance of Gauss measure and its two-digit cylinder masses. -/

import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariance of Gauss measure and its two-digit cylinder masses
-/


section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace PrimeDigitProducts.GaussGeometry

private noncomputable def density (x : ℝ) : ℝ :=
  (Real.log 2 * (1 + x))⁻¹

noncomputable def gaussMeasure : Measure ℝ :=
  (volume.restrict (Ioo 0 1)).withDensity (fun x => ENNReal.ofReal (density x))

private theorem measurable_density : Measurable density := by
  unfold density
  fun_prop

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem density_pos {x : ℝ} (hx : 0 ≤ x) : 0 < density x := by
  unfold density
  exact inv_pos.mpr (mul_pos log_two_pos (by linarith))

private theorem gaussMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    gaussMeasure s = ∫⁻ x in s ∩ Ioo 0 1, ENNReal.ofReal (density x) := by
  rw [gaussMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]

private theorem gaussMeasure_apply_of_subset {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Ioc 0 1) :
    gaussMeasure s = ∫⁻ x in s, ENNReal.ofReal (density x) := by
  rw [gaussMeasure, restrict_Ioo_eq_restrict_Ioc, withDensity_apply _ hs,
    Measure.restrict_restrict_of_subset hsub]

/-- A uniform lower bound on density can use any upper bound on the cylinder points. -/
private theorem gaussMeasure_density_bounds {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Ioc 0 1) {u : ℝ} (hsu : ∀ x ∈ s, x ≤ u) :
    ENNReal.ofReal ((Real.log 2 * (1 + u))⁻¹) * volume s ≤ gaussMeasure s ∧
    gaussMeasure s ≤ ENNReal.ofReal ((Real.log 2)⁻¹) * volume s := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [gaussMeasure_apply_of_subset hs hsub, ← setLIntegral_const, ← setLIntegral_const]
  constructor
  · apply setLIntegral_mono' hs
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    exact inv_anti₀ (mul_pos hl (by linarith [(hsub hx).1])) (mul_le_mul_of_nonneg_left
      (add_le_add_right (hsu x hx) _) hl.le)
  · apply setLIntegral_mono' hs
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply inv_anti₀ hl
    nlinarith [(hsub hx).1, mul_nonneg hl.le (hsub hx).1.le]

/-- Quantitative equivalence with restricted Lebesgue measure on measurable sets. -/
theorem gaussMeasure_lebesgue_bounds {s : Set ℝ} (hs : MeasurableSet s) :
    ENNReal.ofReal ((Real.log 2 * 2)⁻¹) * (volume.restrict (Ioo 0 1)) s ≤
      gaussMeasure s ∧
    gaussMeasure s ≤ ENNReal.ofReal ((Real.log 2)⁻¹) * (volume.restrict (Ioo 0 1)) s := by
  have hsub : s ∩ Ioo (0 : ℝ) 1 ⊆ Ioc 0 1 := inter_subset_right.trans Ioo_subset_Ioc_self
  have hset := hs.inter (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have h := gaussMeasure_density_bounds hset hsub (fun x hx => (hsub hx).2)
  have hcut : gaussMeasure (s ∩ Ioo 0 1) = gaussMeasure s := by
    rw [gaussMeasure_apply_of_subset hset hsub, gaussMeasure_apply hs]
  rw [Measure.restrict_apply hs]
  simpa only [hcut, one_add_one_eq_two] using h

private theorem support_open : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), x ∈ Ioo 0 1 :=
  ae_restrict_mem measurableSet_Ioo

private theorem gaussMeasure_ae_eq_unitVolume :
    ae gaussMeasure = ae (volume.restrict (Ioo (0 : ℝ) 1)) := by
  apply le_antisymm
  · exact (withDensity_absolutelyContinuous _ _).ae_le
  · apply (withDensity_absolutelyContinuous' measurable_density.ennreal_ofReal.aemeasurable ?_).ae_le
    filter_upwards [support_open] with x hx
    exact (ENNReal.ofReal_pos.mpr (density_pos hx.1.le)).ne'

private theorem gaussMeasure_ae_mem_unit : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo 0 1 := by
  rw [gaussMeasure_ae_eq_unitVolume]
  exact support_open

private noncomputable def branchKernel (n : ℕ) (y : ℝ) : ℝ :=
  ((n + 1 + y : ℝ)⁻¹ - (n + 1 + y + 1 : ℝ)⁻¹) / Real.log 2

private theorem measurable_branchKernel (n : ℕ) : Measurable (branchKernel n) := by
  unfold branchKernel
  fun_prop

private theorem branchKernel_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ branchKernel n y := by
  apply div_nonneg _ log_two_pos.le
  exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))

private theorem branchKernel_hasSum {y : ℝ} (hy : 0 ≤ y) :
    HasSum (fun n => branchKernel n y) (density y) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => branchKernel_nonneg n hy) _).mpr
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, branchKernel k y =
      ((1 + y)⁻¹ - ((n : ℝ) + 1 + y)⁻¹) / Real.log 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold branchKernel
      push_cast
      rw [← add_div]
      congr 1
      rw [show (n : ℝ) + 1 + 1 + y = (n : ℝ) + 1 + y + 1 by ring]
      ring
  simp only [hsum]
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + (1 + y)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n : ℕ => ((n : ℝ) + 1 + y)⁻¹) atTop (𝓝 0) := by
    simpa only [add_assoc, Function.comp_def] using tendsto_inv_atTop_zero.comp htop
  have hconst : Tendsto (fun _ : ℕ => (1 + y)⁻¹) atTop (𝓝 ((1 + y)⁻¹)) :=
    tendsto_const_nhds
  have hlim := (hconst.sub hzero).div_const (Real.log 2)
  simpa only [sub_zero, density, div_eq_mul_inv, mul_inv, mul_comm] using hlim

private theorem branchKernel_jacobian (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (abs (-((((n + 1 : ℕ) : ℝ) + y) ^ 2)⁻¹)) *
      ENNReal.ofReal (density (branch (n + 1) y)) = ENNReal.ofReal (branchKernel n y) := by
  rw [abs_neg, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold branchKernel density branch
  push_cast
  have h : 0 < (n : ℝ) + 1 + y := by positivity
  have h' : 0 < (n : ℝ) + 1 + y + 1 := by positivity
  have h'' : 0 < 1 + ((n : ℝ) + 1 + y)⁻¹ := by positivity
  field_simp [h.ne', h'.ne', h''.ne', log_two_pos.ne']
  <;> ring

private def branchPiece (s : Set ℝ) (n : ℕ) : Set ℝ :=
  (gauss ⁻¹' s ∩ Ioc 0 1) ∩ digit ⁻¹' {n + 1}

private theorem measurable_piece {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    MeasurableSet (branchPiece s n) :=
  ((measurable_gauss hs).inter measurableSet_Ioc).inter
    (measurable_digit (measurableSet_singleton _))

private theorem branchPiece_eq_image (s : Set ℝ) (n : ℕ) :
    branchPiece s n = branch (n + 1) '' (s ∩ Ico 0 1) := by
  ext x
  constructor
  · rintro ⟨⟨hx, hunit⟩, hd⟩
    change digit x = n + 1 at hd
    exact ⟨gauss x, ⟨hx, gauss_mem x⟩, by rw [← hd]; exact branch_digit_gauss hunit⟩
  · rintro ⟨y, ⟨hy, hunit⟩, rfl⟩
    exact ⟨⟨by change gauss (branch (n + 1) y) ∈ s; rwa [gauss_branch _ hunit],
      branch_mem (Nat.succ_pos n) hunit⟩, digit_branch _ hunit⟩

private theorem gaussMeasure_piece {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    gaussMeasure (branchPiece s n) =
      ∫⁻ y in s ∩ Ico 0 1, ENNReal.ofReal (branchKernel n y) := by
  rw [gaussMeasure_apply_of_subset (measurable_piece hs n) (fun _ hx => hx.1.2),
    branchPiece_eq_image,
    lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
      (fun _ hy => (branch_hasDerivAt (Nat.succ_pos n) hy.2.1).hasDerivWithinAt)
      ((branch_injOn (n + 1)).mono inter_subset_right)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (hs.inter measurableSet_Ico)]
    with y hy using branchKernel_jacobian n hy.2.1

/-- The Gauss probability is invariant under the exact real fractional-part map. -/
theorem gauss_measurePreserving : MeasurePreserving gauss gaussMeasure gaussMeasure := by
  refine ⟨measurable_gauss, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_gauss hs]
  have hu : (⋃ n, branchPiece s n) = gauss ⁻¹' s ∩ Ioc 0 1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (digit_pos hx.2).ne'
      exact mem_iUnion.mpr ⟨n, hx, hn⟩
  have hd : Pairwise (Disjoint on branchPiece s) := by
    intro m n hmn
    refine disjoint_left.mpr fun x hm hn => hmn ?_
    have hm' : digit x = m + 1 := hm.2
    have hn' : digit x = n + 1 := hn.2
    exact Nat.succ.inj (hm'.symm.trans hn')
  have hrestrict (t : Set ℝ) (ht : MeasurableSet t) :
      gaussMeasure t = ∫⁻ x in t ∩ Ioc 0 1, ENNReal.ofReal (density x) := by
    rw [gaussMeasure, restrict_Ioo_eq_restrict_Ioc, withDensity_apply _ ht,
      Measure.restrict_restrict ht]
  have hpre : gaussMeasure (gauss ⁻¹' s) = gaussMeasure (⋃ n, branchPiece s n) := by
    rw [hu, hrestrict _ (measurable_gauss hs),
      gaussMeasure_apply_of_subset ((measurable_gauss hs).inter measurableSet_Ioc)
        inter_subset_right]
  rw [hpre, measure_iUnion hd (measurable_piece hs)]
  simp_rw [gaussMeasure_piece hs]
  rw [← lintegral_tsum (fun n => (measurable_branchKernel n).ennreal_ofReal.aemeasurable)]
  have htarget : gaussMeasure s =
      ∫⁻ x in s ∩ Ico 0 1, ENNReal.ofReal (density x) := by
    rw [gaussMeasure, restrict_Ioo_eq_restrict_Ico, withDensity_apply _ hs, Measure.restrict_restrict hs]
  rw [htarget]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (hs.inter measurableSet_Ico)] with y hy
  have h := branchKernel_hasSum hy.2.1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => branchKernel_nonneg n hy.2.1) h.summable, h.tsum_eq]

private theorem ae_iterate_mem_unit (n : ℕ) :
    ∀ᵐ x ∂gaussMeasure, gauss^[n] x ∈ Ioo 0 1 := by
  exact (gauss_measurePreserving.iterate n).quasiMeasurePreserving.ae gaussMeasure_ae_mem_unit

end PrimeDigitProducts.GaussGeometry

end


section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace PrimeDigitProducts.GaussGeometry

private noncomputable def mobius (p s q r y : ℝ) : ℝ := (p + s * y) / (q + r * y)

private theorem mobius_hasDerivAt (p s : ℝ) {q r y : ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    (hy : 0 ≤ y) :
    HasDerivAt (mobius p s q r) ((s * q - p * r) / (q + r * y)^2) y := by
  have hden : q + r * y ≠ 0 := (by positivity : 0 < q + r * y).ne'
  have hn := ((hasDerivAt_id y).const_mul s).const_add p
  have hd := ((hasDerivAt_id y).const_mul r).const_add q
  change HasDerivAt ((fun z : ℝ => p + s * z) / (fun z : ℝ => q + r * z)) _ y
  convert hn.div hd hden using 1 <;> simp <;> ring

private theorem mobius_two {a b : ℕ} (hb : 0 < b) {y : ℝ} (hy : 0 ≤ y) :
    wordBranch [a, b] y = mobius b 1 ((a : ℝ) * b + 1) a y := by
  change ((a : ℝ) + ((b : ℝ) + y)⁻¹)⁻¹ = _
  unfold mobius
  have hd : (b : ℝ) + y ≠ 0 := (by positivity : 0 < (b : ℝ) + y).ne'
  have hab : (a : ℝ) * b + 1 + (a : ℝ) * y ≠ 0 :=
    (by positivity : 0 < (a : ℝ) * b + 1 + (a : ℝ) * y).ne'
  have ha' : (a : ℝ) + ((b : ℝ) + y)⁻¹ ≠ 0 :=
    (by positivity : 0 < (a : ℝ) + ((b : ℝ) + y)⁻¹).ne'
  field_simp [hd, hab, ha']
  <;> ring

private theorem wordBranch_two_hasDerivWithinAt {a b : ℕ} (hb : 0 < b)
    {y : ℝ} (hy : y ∈ Ioo 0 1) :
    HasDerivWithinAt (wordBranch [a, b]) (((a : ℝ) * b + 1 + a * y)^2)⁻¹
      (Ioo 0 1) y := by
  have h := mobius_hasDerivAt (b : ℝ) 1 (q := (a : ℝ) * b + 1) (r := a)
      (by positivity) (by positivity) hy.1.le
  rw [show 1 * ((a : ℝ) * b + 1) - (b : ℝ) * a = 1 by ring, one_div] at h
  exact h.hasDerivWithinAt.congr_of_mem (fun _ hz => mobius_two hb hz.1.le) hy

private theorem jacobian_integral {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) :
    (∫⁻ y : ℝ in Ioo 0 1, ENNReal.ofReal (((q + r * y)^2)⁻¹)) =
      ENNReal.ofReal ((q * (q + r))⁻¹) := by
  let f (y : ℝ) : ℝ := ((q + r * y)^2)⁻¹
  let F (y : ℝ) : ℝ := y / (q * (q + r * y))
  have hc : ContinuousOn f (Icc 0 1) := by
    apply ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn.inv₀
    intro x hx
    have hx0 := hx.1
    exact (by positivity : 0 < (q + r * x)^2).ne'
  have hi : IntervalIntegrable f volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  have hF (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : HasDerivAt F (f x) x := by
    have hx0 : 0 ≤ x := (by simpa only [uIcc_of_le zero_le_one] using hx : x ∈ Icc 0 1).1
    have hd : 0 < q + r * x := by positivity
    have h := (hasDerivAt_id x).div
      ((((hasDerivAt_id x).const_mul r).const_add q).const_mul q)
      (mul_pos hq hd).ne'
    convert h using 1
    · rfl
    · simp only [f, mul_one, id_eq]
      field_simp [hq.ne', hd.ne']
      <;> ring
  have hval : (∫ x in (0 : ℝ)..1, f x) = (q * (q + r))⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
    simp [F, one_div]
  change (∫⁻ x in Ioo 0 1, ENNReal.ofReal (f x)) = _
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi.1]
  · rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), hval]
  · exact Filter.Eventually.of_forall fun _ => by dsimp [f]; positivity

private theorem cylinder_volume_from_jacobian {w : List ℕ} (hw : ∀ n ∈ w, 0 < n)
    {q r σ : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (hσ : |σ| = 1)
    (hderiv : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (wordBranch w) (σ * ((q + r * y)^2)⁻¹) (Ioo 0 1) y) :
    volume (cylinder w) = ENNReal.ofReal ((q * (q + r))⁻¹) := by
  change volume (wordBranch w '' Ioo 0 1) = _
  rw [← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
    (wordBranch_injOn w hw) (fun _ => 1)]
  have habs (y : ℝ) : |((q + r * y)^2)⁻¹| = ((q + r * y)^2)⁻¹ :=
    abs_of_nonneg (by positivity)
  simpa only [mul_one, abs_mul, hσ, one_mul, habs] using jacobian_integral hq hr

theorem cylinder_two_volume {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    volume (cylinder [a, b]) =
      ENNReal.ofReal ((((a : ℝ) * b + 1) * ((a : ℝ) * b + 1 + a))⁻¹) := by
  apply cylinder_volume_from_jacobian (σ := 1) (by simp [List.forall_mem_cons, ha, hb])
      (by positivity) (by positivity) (abs_one)
  intro y hy
  simpa only [one_mul] using wordBranch_two_hasDerivWithinAt (a := a) hb hy

/-- Two-digit mass with the sharper lower density bound at x ≤ 1/a. -/
theorem cylinder_two_mass {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let q : ℝ := (a : ℝ) * b + 1
    ENNReal.ofReal ((Real.log 2 * (1 + (a : ℝ)⁻¹))⁻¹ * (q * (q + a))⁻¹) ≤
      gaussMeasure (cylinder [a, b]) ∧
    gaussMeasure (cylinder [a, b]) ≤ ENNReal.ofReal ((Real.log 2)⁻¹ * (q * (q + a))⁻¹) := by
  have hw : ∀ n ∈ [a, b], 0 < n := by simp [List.forall_mem_cons, ha, hb]
  have hs : cylinder [a, b] ⊆ Ioc 0 1 := by
    rintro x ⟨y, hy, rfl⟩
    exact Ioo_subset_Ioc_self (wordBranch_mem_open [a, b] hw hy)
  have hu (x : ℝ) (hx : x ∈ cylinder [a, b]) : x ≤ (a : ℝ)⁻¹ := by
    obtain ⟨y, hy, rfl⟩ := hx
    change ((a : ℝ) + wordBranch [b] y)⁻¹ ≤ (a : ℝ)⁻¹
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right
      (wordBranch_mem_open [b] (by simp [List.forall_mem_cons, hb]) hy).1.le)
  have h := gaussMeasure_density_bounds (measurable_cylinder hw) hs hu
  rw [cylinder_two_volume ha hb, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact h

private theorem selectedDigit_eq_iff_of_prime (j : ℕ) {a : ℕ} (ha : a.Prime) (x : ℝ) :
    selectedDigit j x = a ↔ digit (gauss^[j] x) = a := by
  change (if (digit (gauss^[j] x)).Prime then digit (gauss^[j] x) else 0) = a ↔ _
  split_ifs with hp
  · rfl
  · exact ⟨fun h => False.elim (ha.ne_zero h.symm), fun h => False.elim (hp (h ▸ ha))⟩

private theorem cylinder_two_prime_ae {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    ∀ᵐ x ∂gaussMeasure, x ∈ cylinder [a, b] ↔
      selectedDigit 0 x = a ∧ selectedDigit 1 x = b := by
  have hw : ∀ n ∈ [a, b], 0 < n := by simp [List.forall_mem_cons, ha.pos, hb.pos]
  filter_upwards [gaussMeasure_ae_mem_unit, ae_iterate_mem_unit 1, ae_iterate_mem_unit 2]
    with x hx h1 h2
  rw [mem_cylinder_iff _ hw, selectedDigit_eq_iff_of_prime 0 ha, selectedDigit_eq_iff_of_prime 1 hb]
  simpa [Matches, Function.iterate_succ_apply, hx, show gauss x ∈ Ioo 0 1 by simpa using h1,
    show gauss (gauss x) ∈ Ioo 0 1 by simpa [Function.iterate_succ_apply] using h2]

theorem two_prime_event_mass {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    gaussMeasure {x | selectedDigit 0 x = a ∧ selectedDigit 1 x = b} =
      gaussMeasure (cylinder [a, b]) := by
  apply measure_congr
  filter_upwards [cylinder_two_prime_ae ha hb] with x hx using propext hx.symm

end PrimeDigitProducts.GaussGeometry

end
