/- GID: D5/S3/Observer/Hilbert/NymanZeroTailJumpSharpness
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanZeroTailJumpSharpness
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: Alternating reciprocal cells witness the sharp balanced jump constant. -/

import D5.S3.Observer.Hilbert.NymanZeroTailJump
import D5.S3.Observer.Hilbert.NymanBeurlingConeResidual
import D5.S3.Observer.Hilbert.BalazardReciprocalCells

/-! Finite reciprocal staircases provide strict witnesses for constants below four. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.NymanZeroTailJumpSharpness

open Finset
open MeasureTheory Set
open scoped InnerProductSpace
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open D5.S3.Observer.Hilbert.NymanTailCentering
  (squared_norm_integral tailMoment finite_error_split synthesis_representative)
open D5.S3.Observer.Hilbert.BalazardReciprocalCells
  (reciprocalCell reciprocalCell_norm_sq reciprocalCell_inner reciprocalCell_commonTail_inner
    commonTail dualVector dualVector_synthesis_inner jumpReadout)
open D5.S3.Observer.Hilbert.NymanZeroTailJump (divisorJumpEnergy zero_tail_jump_energy)

private theorem map_positiveMeasure {a : ℝ} (ha : 0 < a) :
    Measure.map (a * ·) positiveMeasure = ENNReal.ofReal a⁻¹ • positiveMeasure := by
  have hpre : (a * ·) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    exact mul_pos_iff_of_pos_left ha
  rw [positiveMeasure, ← hpre, ← Measure.restrict_map (measurable_const_mul a) measurableSet_Ioi]
  rw [hpre, Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), Measure.restrict_smul]

private def dilate (a : ℝ) (ha : 0 < a) (f : Carrier) : Carrier :=
  let hmap : MemLp (f : ℝ → ℂ) 2 (Measure.map (a * ·) positiveMeasure) := by
    rw [map_positiveMeasure ha]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  (hmap.comp_of_map (measurable_const_mul a).aemeasurable).toLp _

private theorem dilate_coe_ae {a : ℝ} (ha : 0 < a) (f : Carrier) :
    (dilate a ha f : ℝ → ℂ) =ᵐ[positiveMeasure] fun x => f (a * x) := by
  unfold dilate
  exact MemLp.coeFn_toLp _

private theorem eventuallyEq_dilate {a : ℝ} (ha : 0 < a) {f g : ℝ → ℂ}
    (h : f =ᵐ[positiveMeasure] g) :
    (fun x => f (a * x)) =ᵐ[positiveMeasure] fun x => g (a * x) := by
  have hq : QuasiMeasurePreserving (a * ·) positiveMeasure positiveMeasure := by
    refine ⟨measurable_const_mul a, ?_⟩
    rw [map_positiveMeasure ha]
    exact Measure.smul_absolutelyContinuous
  exact hq.ae_eq_comp h

private def dilationLinear (a : ℝ) (ha : 0 < a) : Carrier →ₗ[ℂ] Carrier where
  toFun := dilate a ha
  map_add' f g := by
    apply Lp.ext
    filter_upwards [dilate_coe_ae ha (f + g), dilate_coe_ae ha f, dilate_coe_ae ha g,
      Lp.coeFn_add (dilate a ha f) (dilate a ha g),
      eventuallyEq_dilate ha (Lp.coeFn_add f g)] with x hsum hf hg hfg hsource
    simpa only [Pi.add_apply, hsum, hf, hg, hfg] using hsource
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [dilate_coe_ae ha (c • f), dilate_coe_ae ha f,
      Lp.coeFn_smul c (dilate a ha f), eventuallyEq_dilate ha (Lp.coeFn_smul c f)]
      with x hsm hf htarget hsource
    simpa only [RingHom.id_apply, Pi.smul_apply, hsm, hf, htarget] using hsource

private theorem norm_sq_dilate {a : ℝ} (ha : 0 < a) (f : Carrier) :
    ‖dilate a ha f‖ ^ 2 = a⁻¹ * ‖f‖ ^ 2 := by
  rw [squared_norm_integral, squared_norm_integral f]
  calc
    (∫ x, ‖dilate a ha f x‖ ^ 2 ∂positiveMeasure) =
        ∫ x in Ioi (0 : ℝ), ‖f (a * x)‖ ^ 2 :=
      integral_congr_ae ((dilate_coe_ae ha f).mono fun _ h =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
    _ = a⁻¹ * ∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2 := by
      simpa only [mul_zero, smul_eq_mul] using
        integral_comp_mul_left_Ioi (fun x => ‖f x‖ ^ 2) 0 ha

private def naturalDilation (a : ℕ) (ha : 0 < a) : Carrier →L[ℂ] Carrier :=
  let haR : (0 : ℝ) < a := by exact_mod_cast ha
  (dilationLinear (a : ℝ) haR).mkContinuous 1 (by
    intro f
    rw [one_mul]
    change ‖dilate (a : ℝ) haR f‖ ≤ ‖f‖
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq_dilate]
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast ha)))

private theorem naturalDilation_apply (a : ℕ) (ha : 0 < a) (f : Carrier) :
    naturalDilation a ha f = dilate (a : ℝ) (by exact_mod_cast ha) f := rfl

private theorem naturalDilation_source {a : ℕ} (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) :
    naturalDilation a ha (sourceVector k hk) =
      sourceVector (k * a) (Nat.mul_pos (by omega) ha) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  apply Lp.ext
  filter_upwards [dilate_coe_ae haR (sourceVector k hk),
    eventuallyEq_dilate haR (sourceVector_coe_ae k hk),
    sourceVector_coe_ae (k * a) (Nat.mul_pos (by omega) ha)] with x hDilate hSource hProduct
  change dilate (a : ℝ) haR (sourceVector k hk) x = _
  rw [hDilate, hSource, hProduct, Nat.cast_mul, mul_assoc]

private def centeredSource (k : ℕ) : Carrier :=
  sourceVector (k + 1) (by omega) - (((k + 1 : ℕ) : ℂ)⁻¹) • sourceVector 1 (by decide)

private def centeredSpan : Submodule ℂ Carrier := Submodule.span ℂ (Set.range centeredSource)

private theorem centeredSource_mem (k : ℕ) : centeredSource k ∈ centeredSpan :=
  Submodule.subset_span (mem_range_self k)

private theorem correction_formula (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    (∑ i : Fin N, c i • centeredSource i.val) =
      synthesis N c - tailMoment N c • sourceVector 1 (by decide) := by
  simp only [synthesis_apply, tailMoment, centeredSource, smul_sub, smul_smul,
    div_eq_mul_inv, sum_sub_distrib, sum_smul]

private theorem target_in_centered_closure
    (h : target ∈ NymanBeurlingConeResidual.M) : target ∈ centeredSpan.topologicalClosure := by
  change target ∈ (centeredSpan.topologicalClosure : Set Carrier)
  rw [Submodule.topologicalClosure_coe]
  change target ∈ (NymanBeurlingConeResidual.M : Set Carrier) at h
  rw [NymanBeurlingConeResidual.cumulative_eq_closure_union] at h
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let K : ℝ := 1 + ‖sourceVector 1 (by decide)‖
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.mp h (ε / K) (div_pos hε hK)
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hf
  have hfs : f ∈ (synthesis N).range := by rw [synthesis_range]; exact hN
  obtain ⟨c, rfl⟩ := hfs
  let g := ∑ i : Fin N, c i • centeredSource i.val
  have hg : g ∈ centeredSpan := centeredSpan.sum_mem fun i _ =>
    centeredSpan.smul_mem _ (centeredSource_mem i.val)
  have htail : ‖tailMoment N c‖ ≤ ‖target - synthesis N c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [finite_error_split]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hbound : ‖target - g‖ ≤ ‖target - synthesis N c‖ * K := by
    change ‖target - (∑ i : Fin N, c i • centeredSource i.val)‖ ≤ _
    rw [correction_formula, sub_sub_eq_add_sub, add_sub_right_comm]
    calc
      _ ≤ ‖target - synthesis N c‖ + ‖tailMoment N c • sourceVector 1 (by decide)‖ :=
        norm_add_le _ _
      _ ≤ ‖target - synthesis N c‖ * K := by
        rw [norm_smul]
        unfold K
        rw [mul_add, mul_one]
        have hnonneg := norm_nonneg (sourceVector 1 (by decide))
        exact add_le_add_right (mul_le_mul_of_nonneg_right htail hnonneg) _
  refine ⟨g, hg, ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  exact hbound.trans_lt ((lt_div_iff₀ hK).mp hdist)

private theorem centered_dilation_mem {a : ℕ} (ha : 0 < a) (k : ℕ) :
    naturalDilation a ha (centeredSource k) ∈ centeredSpan := by
  let d : ℂ := (((k + 1 : ℕ) : ℂ)⁻¹)
  have hka : 0 < (k + 1) * a := Nat.mul_pos (by omega) ha
  have hprod : (k + 1) * a - 1 + 1 = (k + 1) * a := Nat.sub_add_cancel hka
  have ha' : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have heq : naturalDilation a ha (centeredSource k) =
      centeredSource ((k + 1) * a - 1) - d • centeredSource (a - 1) := by
    simp only [centeredSource, map_sub, map_smul, naturalDilation_source, one_mul,
      hprod, ha', smul_sub, smul_smul, d]
    have hmul : ((((k + 1) * a : ℕ) : ℂ)⁻¹) =
        (((k + 1 : ℕ) : ℂ)⁻¹) * ((a : ℂ)⁻¹) := by
      rw [Nat.cast_mul, mul_inv]
    rw [hmul]
    abel
  rw [heq]
  exact centeredSpan.sub_mem (centeredSource_mem _) (centeredSpan.smul_mem _ (centeredSource_mem _))

private theorem dilation_mem_centered_closure {a : ℕ} (ha : 0 < a) {f : Carrier}
    (hf : f ∈ centeredSpan.topologicalClosure) :
    naturalDilation a ha f ∈ centeredSpan.topologicalClosure := by
  let D := naturalDilation a ha
  have hspan : centeredSpan.map D.toLinearMap ≤ centeredSpan := by
    rw [Submodule.map_le_iff_le_comap, centeredSpan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact centered_dilation_mem ha k
  exact Submodule.topologicalClosure_mono hspan
    (centeredSpan.topologicalClosure_map D ⟨f, hf, rfl⟩)

private def centeredShell (N : ℕ) : Submodule ℂ Carrier :=
  Submodule.span ℂ (Set.range fun i : Fin N => centeredSource i.val)

private theorem centeredShell_monotone : Monotone centeredShell := by
  intro n m hnm
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, i.isLt.trans_le hnm⟩, rfl⟩

private theorem centeredSpan_eq_iSup : centeredSpan = ⨆ N, centeredShell N := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact le_iSup centeredShell (k + 1) <|
      Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
  · apply iSup_le
    intro N
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact centeredSource_mem i.val

private theorem centeredSpan_has_balanced_synthesis {f : Carrier} (hf : f ∈ centeredSpan) :
    ∃ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)), tailMoment N c = 0 ∧ synthesis N c = f := by
  rw [centeredSpan_eq_iSup] at hf
  change f ∈ ((⨆ N, centeredShell N : Submodule ℂ Carrier) : Set Carrier) at hf
  rw [Submodule.coe_iSup_of_directed _ centeredShell_monotone.directed_le] at hf
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hf
  let N := n + 1
  let zero : Fin N := ⟨0, by unfold N; omega⟩
  have hfN : f ∈ centeredShell N := centeredShell_monotone (by unfold N; omega) hn
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hfN
  let c : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 coeff
  let q := EuclideanSpace.single zero (tailMoment N c)
  have hq (i : Fin N) : q i = if i = zero then tailMoment N c else 0 := by
    by_cases hi : i = zero
    · subst i
      simp [q, EuclideanSpace.single]
    · simp [q, EuclideanSpace.single, hi]
  have hqMoment : tailMoment N q = tailMoment N c := by
    unfold tailMoment
    rw [sum_eq_single zero]
    · simp [hq, zero, tailMoment]
    · intro i _ hi
      simp [hq, hi]
    · simp
  have hqSynthesis : synthesis N q = tailMoment N c • sourceVector 1 (by decide) := by
    rw [synthesis_apply, sum_eq_single zero]
    · simp [hq, zero]
    · intro i _ hi
      simp [hq, hi]
    · simp
  refine ⟨N, c - q, ?_, ?_⟩
  · simp only [tailMoment, PiLp.sub_apply, sub_div, sum_sub_distrib]
    change tailMoment N c - tailMoment N q = 0
    rw [hqMoment, sub_self]
  · rw [map_sub, hqSynthesis, ← correction_formula]
    exact hcoeff

private theorem reciprocalCell_dilation (j : ℕ) :
    reciprocalCell j = naturalDilation (j + 1) (by omega) target -
      naturalDilation (j + 2) (by omega) target := by
  let a : ℝ := (j : ℝ) + 1
  let b : ℝ := (j : ℝ) + 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha (by dsimp [a, b]; linarith)
  have hcell : (reciprocalCell j : ℝ → ℂ) =ᵐ[positiveMeasure]
      (Ioc (1 / b) (1 / a)).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hD (r : ℝ) (hr : 0 < r) : (dilate r hr target : ℝ → ℂ) =ᵐ[positiveMeasure]
      (Ioo 0 (1 / r)).indicator (fun _ => (1 : ℂ)) := by
    refine (dilate_coe_ae hr target).trans ((eventuallyEq_dilate hr target_coe_ae).mono ?_)
    intro x hx
    dsimp only at hx ⊢
    rw [hx]
    have hx' : r * x ∈ Ioo (0 : ℝ) 1 ↔ x ∈ Ioo 0 (1 / r) := by
      simp only [Set.mem_Ioo, lt_div_iff₀ hr, mul_comm r x, mul_pos_iff_of_pos_right hr]
    by_cases h : x ∈ Ioo (0 : ℝ) (1 / r)
    · rw [indicator_of_mem (hx'.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (hx'.not.mpr h), indicator_of_notMem h]
  have hsub := Lp.coeFn_sub (dilate a ha target) (dilate b hb target)
  have hda : naturalDilation (j + 1) (by omega) target = dilate a ha target := by
    simp only [naturalDilation_apply, a, Nat.cast_add, Nat.cast_one]
  have hdb : naturalDilation (j + 2) (by omega) target = dilate b hb target := by
    simp only [naturalDilation_apply, b, Nat.cast_add, Nat.cast_ofNat]
  rw [hda, hdb]
  apply Lp.ext
  filter_upwards [hcell, hD a ha, hD b hb, hsub,
    ae_mono Measure.restrict_le_self (volume.ae_ne (1 / a)),
    ae_mono Measure.restrict_le_self (volume.ae_ne (1 / b))]
    with x hc hA hB hS hxa hxb
  simp only [hc, hS, Pi.sub_apply, hA, hB]
  by_cases hl : x < 1 / b
  · have hn : x ∉ Ioc (1 / b) (1 / a) := fun hx => (not_lt_of_ge hl.le) hx.1
    by_cases hx0 : 0 < x
    · have hmA : x ∈ Ioo (0 : ℝ) (1 / a) := ⟨hx0, hl.trans hab⟩
      have hmB : x ∈ Ioo (0 : ℝ) (1 / b) := ⟨hx0, hl⟩
      simp only [indicator_of_notMem hn, indicator_of_mem hmA, indicator_of_mem hmB, sub_self]
    · have hnA : x ∉ Ioo (0 : ℝ) (1 / a) := fun hx => hx0 hx.1
      have hnB : x ∉ Ioo (0 : ℝ) (1 / b) := fun hx => hx0 hx.1
      simp only [indicator_of_notMem hn, indicator_of_notMem hnA, indicator_of_notMem hnB, sub_self]
  · have hxB : 1 / b < x := lt_of_le_of_ne (le_of_not_gt hl) hxb.symm
    have hnB : x ∉ Ioo (0 : ℝ) (1 / b) := fun hx => (not_lt_of_ge hxB.le) hx.2
    by_cases hu : x < 1 / a
    · have hm : x ∈ Ioc (1 / b) (1 / a) := ⟨hxB, hu.le⟩
      have hmA : x ∈ Ioo (0 : ℝ) (1 / a) := ⟨(one_div_pos.mpr hb).trans hxB, hu⟩
      simp only [indicator_of_mem hm, indicator_of_mem hmA, indicator_of_notMem hnB, sub_zero]
    · have hxA : 1 / a < x := lt_of_le_of_ne (le_of_not_gt hu) hxa.symm
      have hn : x ∉ Ioc (1 / b) (1 / a) := fun hx => (not_le_of_gt hxA) hx.2
      have hnA : x ∉ Ioo (0 : ℝ) (1 / a) := fun hx => hu hx.2
      simp only [indicator_of_notMem hn, indicator_of_notMem hnA, indicator_of_notMem hnB, sub_self]

private def alternating (j : ℕ) : ℂ := (-1 : ℂ) ^ j

private theorem alternating_jump (j : ℕ) :
    ‖alternating (j + 1) - alternating j‖ ^ 2 = 4 := by
  have h : alternating (j + 1) - alternating j = (-2 : ℂ) * alternating j := by
    simp only [alternating, pow_succ]
    ring
  rw [h, norm_mul]
  simp only [alternating, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  norm_num

private def cellLength (j : ℕ) : ℝ := 1 / ((j : ℝ) * ((j : ℝ) + 1))

private theorem sum_cellLength {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ j ∈ Ico a b, cellLength j) = (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
  calc
    (∑ j ∈ Ico a b, cellLength j) =
        ∑ j ∈ Ico a b, ((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹) := by
      apply sum_congr rfl
      intro j hj
      have hjPos : 0 < (j : ℝ) := by
        exact_mod_cast ha.trans_le (mem_Ico.mp hj).1
      unfold cellLength
      push_cast
      field_simp [hjPos.ne', show (j : ℝ) + 1 ≠ 0 by positivity]
      ring
    _ = (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
      rw [sum_Ico_eq_sub _ hab, sum_range_sub', sum_range_sub']
      ring

/-- The internal jumps of an alternating block approach four times its energy. -/
private theorem alternating_block_margin (C : ℝ) (hC : C < 4) :
    ∃ M : ℕ, 2 ≤ M ∧
      C * (∑ j ∈ Ico M (2 * M), cellLength j) <
        ∑ j ∈ Ico (M + 1) (2 * M),
          ‖alternating j - alternating (j - 1)‖ ^ 2 / (j : ℝ) ^ 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / (4 - C))
  let M := m + 2
  have hM : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  have hCpos : 0 < 4 - C := by linarith
  have hmargin : 8 < ((M : ℝ) + 1) * (4 - C) := by
    apply (div_lt_iff₀ hCpos).mp
    have hmM : (m : ℝ) ≤ (M : ℝ) + 1 := by simp [M, Nat.cast_add]; linarith
    exact hm.trans_le hmM
  refine ⟨M, hM, ?_⟩
  have hle : (∑ j ∈ Ico (M + 1) (2 * M), 4 * cellLength j) ≤
      ∑ j ∈ Ico (M + 1) (2 * M),
        ‖alternating j - alternating (j - 1)‖ ^ 2 / (j : ℝ) ^ 2 := by
    apply sum_le_sum
    intro j hj
    have hjPos : 0 < j := by have := (mem_Ico.mp hj).1; omega
    have hjR : (0 : ℝ) < j := by exact_mod_cast hjPos
    have hjump := alternating_jump (j - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hjump
    rw [hjump, cellLength, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hjR) (by nlinarith)
  apply lt_of_lt_of_le _ hle
  rw [← mul_sum, sum_cellLength (by omega : 0 < M) (by omega : M ≤ 2 * M),
    sum_cellLength (by omega : 0 < M + 1) (by omega : M + 1 ≤ 2 * M)]
  push_cast
  field_simp [hMpos.ne', show (M : ℝ) + 1 ≠ 0 by positivity]
  nlinarith only [hmargin]

private def alternatingBlock (M : ℕ) : Carrier :=
  ∑ i ∈ Ico M (2 * M), alternating i • reciprocalCell (i - 1)

private theorem alternatingBlock_mem {M : ℕ} (h : target ∈ NymanBeurlingConeResidual.M) :
    alternatingBlock M ∈ centeredSpan.topologicalClosure := by
  have ht := target_in_centered_closure h
  apply centeredSpan.topologicalClosure.sum_mem
  intro i _
  apply centeredSpan.topologicalClosure.smul_mem
  rw [reciprocalCell_dilation]
  exact centeredSpan.topologicalClosure.sub_mem
    (dilation_mem_centered_closure _ ht) (dilation_mem_centered_closure _ ht)

private theorem cell_inner_block {M i : ℕ} (hM : 0 < M) (hi : i ∈ Finset.Ico M (2 * M)) :
    inner ℂ (reciprocalCell (i - 1)) (alternatingBlock M) =
      alternating i * (cellLength i : ℂ) := by
  unfold alternatingBlock
  simp only [inner_sum, inner_smul_right]
  rw [sum_eq_single_of_mem i hi]
  · have hiPos : 1 ≤ i := hM.trans_le (mem_Ico.mp hi).1
    have hiR : (((i - 1 : ℕ) : ℝ)) + 1 = (i : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hiPos
    have hiR' : (((i - 1 : ℕ) : ℝ)) + 2 = (i : ℝ) + 1 := by linarith
    rw [inner_self_eq_norm_sq_to_K]
    change alternating i * (↑‖reciprocalCell (i - 1)‖ : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, reciprocalCell_norm_sq, hiR, hiR', cellLength]
  · intro j hj hji
    have hjPos : 1 ≤ j := hM.trans_le (mem_Ico.mp hj).1
    have hiPos : 1 ≤ i := hM.trans_le (mem_Ico.mp hi).1
    rw [reciprocalCell_inner _ _ (by omega), mul_zero]

private theorem alternatingBlock_norm_sq {M : ℕ} (hM : 0 < M) :
    ‖alternatingBlock M‖ ^ 2 = ∑ i ∈ Ico M (2 * M), cellLength i := by
  rw [@norm_sq_eq_re_inner ℂ]
  change (inner ℂ (alternatingBlock M) (alternatingBlock M)).re = _
  nth_rewrite 1 [alternatingBlock]
  rw [sum_inner, Complex.re_sum]
  apply sum_congr rfl
  intro i hi
  rw [inner_smul_left, cell_inner_block hM hi]
  simp [alternating, ← mul_assoc, ← mul_pow]

private theorem dual_inner_block {M j : ℕ} (hM : 2 ≤ M)
    (hj : j ∈ Finset.Ico (M + 1) (2 * M)) :
    inner ℂ (dualVector (j - 1)) (alternatingBlock M) =
      (alternating (j - 1) - alternating j) / (j : ℂ) := by
  have hj1 := (Finset.mem_Ico.mp hj).1
  have hj2 := (Finset.mem_Ico.mp hj).2
  have hi : j - 1 ∈ Finset.Ico M (2 * M) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hj' : j ∈ Finset.Ico M (2 * M) := Finset.mem_Ico.mpr ⟨by omega, hj2⟩
  have htail : inner ℂ commonTail (alternatingBlock M) = 0 := by
    rw [alternatingBlock, inner_sum]
    apply sum_eq_zero
    intro i _
    rw [inner_smul_right, ← inner_conj_symm, reciprocalCell_commonTail_inner,
      map_zero, mul_zero]
  rw [dualVector, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_smul_left, htail, mul_zero, add_zero, cell_inner_block (by omega) hi,
    cell_inner_block (by omega) hj']
  have hjR : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  have hjC0 : (j : ℂ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hjC1 : (j : ℂ) - 1 ≠ 0 := by
    intro hz
    have hz' := congrArg Complex.re hz
    simp at hz'
    linarith
  have hjC2 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (j : ℝ) + 1 ≠ 0 by positivity)
  simp only [cellLength, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one, map_add, map_sub, map_natCast,
    map_one, map_ofNat]
  field_simp [hjC0, hjC1, hjC2]
  ring

private def finiteJumpEnergy (s : Finset ℕ) (f : Carrier) : ℝ :=
  ∑ j ∈ s, ‖inner ℂ (dualVector (j - 1)) f‖ ^ 2

private theorem finiteJumpEnergy_continuous (s : Finset ℕ) : Continuous (finiteJumpEnergy s) := by
  exact continuous_finsetSum _ fun j _ => (continuous_const.inner continuous_id).norm.pow 2

private theorem finiteJumpEnergy_le_total (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (hc : tailMoment N c = 0) (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j) :
    finiteJumpEnergy s (synthesis N c) ≤ ∑' j, divisorJumpEnergy N c j := by
  classical
  let t := s.image (fun j => j - 1)
  calc
    finiteJumpEnergy s (synthesis N c) = ∑ j ∈ s, divisorJumpEnergy N c (j - 1) := by
      unfold finiteJumpEnergy
      apply sum_congr rfl
      intro j hj
      rw [dualVector_synthesis_inner, jumpReadout, divisorJumpEnergy, norm_div,
        Complex.norm_natCast, div_pow, Nat.cast_add, Nat.cast_one]
    _ = ∑ j ∈ t, divisorJumpEnergy N c j := by
      symm
      apply sum_image
      intro a ha b hb hab
      have ha' := hs a ha
      have hb' := hs b hb
      change a - 1 = b - 1 at hab
      omega
    _ ≤ ∑' j, divisorJumpEnergy N c j :=
      (zero_tail_jump_energy N c hc).1.sum_le_tsum _ (fun j _ => by
        unfold divisorJumpEnergy
        positivity)

/-- If the unit target is in the natural Nyman–Beurling closure, every constant below four
fails for one actual finite zero-moment synthesis. -/
private theorem sharp_of_natural_closure (h : target ∈ NymanBeurlingConeResidual.M)
    (C : ℝ) (hC : C < 4) :
    ∃ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)), tailMoment N c = 0 ∧
      C * ‖synthesis N c‖ ^ 2 < ∑' j, divisorJumpEnergy N c j := by
  obtain ⟨M, hM, hmargin⟩ := alternating_block_margin C hC
  let s := Finset.Ico (M + 1) (2 * M)
  let G := {f : Carrier | C * ‖f‖ ^ 2 < finiteJumpEnergy s f}
  have hG : IsOpen G := isOpen_lt (continuous_const.mul (continuous_norm.pow 2))
    (finiteJumpEnergy_continuous s)
  have hblock : alternatingBlock M ∈ G := by
    change C * ‖alternatingBlock M‖ ^ 2 < finiteJumpEnergy s (alternatingBlock M)
    rw [alternatingBlock_norm_sq (by omega)]
    convert hmargin using 1
    unfold finiteJumpEnergy s
    apply sum_congr rfl
    intro j hj
    rw [dual_inner_block hM hj, norm_div, Complex.norm_natCast, div_pow, norm_sub_rev]
  have hclosure : alternatingBlock M ∈ closure (centeredSpan : Set Carrier) := by
    have hmem : alternatingBlock M ∈ (centeredSpan.topologicalClosure : Set Carrier) :=
      alternatingBlock_mem h
    rwa [Submodule.topologicalClosure_coe] at hmem
  obtain ⟨f, hfg, hfspan⟩ := mem_closure_iff.mp hclosure G hG hblock
  obtain ⟨N, c, hzero, hc⟩ := centeredSpan_has_balanced_synthesis hfspan
  refine ⟨N, c, hzero, lt_of_lt_of_le ?_ (finiteJumpEnergy_le_total N c hzero s ?_)⟩
  · simpa only [hc, G, Set.mem_ofPred_eq] using hfg
  · intro j hj
    have := (Finset.mem_Ico.mp hj).1
    omega

private def twoScaleVector : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -2]

private theorem twoScaleVector_balanced : tailMoment 2 twoScaleVector = 0 := by
  norm_num [tailMoment, twoScaleVector, Fin.sum_univ_two]

private def twoScaleSupport : Set ℝ :=
  Ioc (1 / 2) 1 ∪ (Ioc (1 / 4) (1 / 3) ∪ Ioc 0 (1 / 5))

private theorem twice_fract_eq {y : ℝ} {n : ℤ} (hl : (n : ℝ) ≤ y) (hu : y < n + 1 / 2) :
    Int.fract (y + y) = 2 * Int.fract y := by
  have hy : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hl, by linarith⟩
  have hyy : ⌊y + y⌋ = n + n := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  rw [Int.fract, Int.fract, hy, hyy, Int.cast_add]
  ring

private theorem twoScale_representative : (synthesis 2 twoScaleVector : ℝ → ℂ) =ᵐ[positiveMeasure]
    fun x => ((Int.fract (1 / (2 * x) + 1 / (2 * x)) - 2 * Int.fract (1 / (2 * x)) : ℝ) : ℂ) := by
  filter_upwards [synthesis_representative 2 twoScaleVector] with x hx
  rw [hx]
  norm_num [twoScaleVector, Fin.sum_univ_two, Complex.ofReal_sub, Complex.ofReal_mul]
  have heq : x⁻¹ = x⁻¹ * (1 / 2) + x⁻¹ * (1 / 2) := by ring
  rw [heq]
  ring

private theorem twoScale_support_bound : ∀ᵐ x ∂positiveMeasure,
    ‖synthesis 2 twoScaleVector x‖ ^ 2 ≤ twoScaleSupport.indicator (fun _ => (1 : ℝ)) x := by
  filter_upwards [twoScale_representative, ae_restrict_mem (μ := volume) measurableSet_Ioi]
    with x hfx hx
  have hx0 : 0 < x := hx
  let y : ℝ := 1 / (2 * x)
  have hden : 0 < 2 * x := by positivity
  have hu := Int.fract_add_le y y
  have hl := Int.fract_add_fract_le y y
  rw [hfx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (Int.fract (y + y) - 2 * Int.fract y) ^ 2 ≤ _
  by_cases hmem : x ∈ twoScaleSupport
  · rw [indicator_of_mem hmem]
    have hnonpos : Int.fract (y + y) - 2 * Int.fract y ≤ 0 := by linarith [hu]
    have hge : -1 ≤ Int.fract (y + y) - 2 * Int.fract y := by linarith [hl]
    rw [show (1 : ℝ) = 1 ^ 2 by norm_num]
    exact sq_le_sq' (by simpa only [neg_one_mul] using hge) (hnonpos.trans zero_le_one)
  · rw [indicator_of_notMem hmem]
    have hcase : 1 < x ∨ (1 / 3 < x ∧ x ≤ 1 / 2) ∨ (1 / 5 < x ∧ x ≤ 1 / 4) := by
      rcases le_or_gt x 1 with h1 | h1
      · have h2 : x ≤ 1 / 2 := le_of_not_gt fun h => hmem (Or.inl ⟨h, h1⟩)
        rcases le_or_gt x (1 / 3) with h3 | h3
        · have h4 : x ≤ 1 / 4 := le_of_not_gt fun h => hmem (Or.inr (Or.inl ⟨h, h3⟩))
          exact Or.inr (Or.inr ⟨lt_of_not_ge fun h => hmem (Or.inr (Or.inr ⟨hx0, h⟩)), h4⟩)
        · exact Or.inr (Or.inl ⟨h3, h2⟩)
      · exact Or.inl h1
    have hz : Int.fract (y + y) = 2 * Int.fract y := by
      rcases hcase with h | h | h
      · apply twice_fract_eq (n := 0)
        · norm_num
          exact (one_div_pos.mpr hden).le
        · change 1 / (2 * x) < (0 : ℤ) + 1 / 2
          apply (div_lt_iff₀ hden).2
          push_cast
          linarith
      · apply twice_fract_eq (n := 1)
        · exact (le_div_iff₀ hden).2 (by norm_num; linarith [h.2])
        · exact (div_lt_iff₀ hden).2 (by norm_num; linarith [h.1])
      · apply twice_fract_eq (n := 2)
        · exact (le_div_iff₀ hden).2 (by norm_num; linarith [h.2])
        · exact (div_lt_iff₀ hden).2 (by norm_num; linarith [h.1])
    simp [hz]

private theorem twoScale_norm_bound : ‖synthesis 2 twoScaleVector‖ ^ 2 ≤ 47 / 60 := by
  have hset : MeasurableSet twoScaleSupport :=
    measurableSet_Ioc.union (measurableSet_Ioc.union measurableSet_Ioc)
  have hsub : twoScaleSupport ⊆ Ioc (0 : ℝ) 1 := by
    intro x hx
    simp only [twoScaleSupport, mem_union, Set.mem_Ioc] at hx ⊢
    rcases hx with h | h | h <;> constructor <;> linarith [h.1, h.2]
  have hfin : positiveMeasure twoScaleSupport ≠ ⊤ := ne_of_lt <|
    (measure_mono hsub).trans_lt <|
      (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Ioi 0) (Ioc 0 1)).trans_lt
        (measure_Ioc_lt_top (μ := volume))
  have hInt : Integrable (twoScaleSupport.indicator (fun _ => (1 : ℝ))) positiveMeasure :=
    (integrableOn_const hfin).integrable_indicator hset
  rw [squared_norm_integral]
  have hg := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (synthesis 2 twoScaleVector))).mp (Lp.memLp (synthesis 2 twoScaleVector))
  refine (integral_mono_ae hg hInt twoScale_support_bound).trans ?_
  rw [integral_indicator_const 1 hset, smul_eq_mul, mul_one]
  have hmass (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : positiveMeasure.real (Ioc a b) = b - a := by
    have hsubset : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_lt hx.1
    rw [measureReal_def, positiveMeasure, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hsubset, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  unfold twoScaleSupport
  calc
    _ ≤ positiveMeasure.real (Ioc (1 / 2) 1) +
        positiveMeasure.real (Ioc (1 / 4) (1 / 3) ∪ Ioc 0 (1 / 5)) := measureReal_union_le _ _
    _ ≤ positiveMeasure.real (Ioc (1 / 2) 1) +
        (positiveMeasure.real (Ioc (1 / 4) (1 / 3)) + positiveMeasure.real (Ioc 0 (1 / 5))) :=
      add_le_add_right (measureReal_union_le _ _) _
    _ = _ := by rw [hmass _ _ (by norm_num) (by norm_num), hmass _ _ (by norm_num) (by norm_num),
      hmass _ _ (by norm_num) (by norm_num)]; norm_num

private theorem twoScale_jump (j : ℕ) :
    divisorJumpEnergy 2 twoScaleVector j = 1 / ((j : ℝ) + 1) ^ 2 := by
  by_cases hj : 2 ∣ j + 1 <;>
    norm_num [divisorJumpEnergy, twoScaleVector, Fin.sum_univ_two, hj]

private theorem twoScale_margin :
    2 * ‖synthesis 2 twoScaleVector‖ ^ 2 < ∑' j, divisorJumpEnergy 2 twoScaleVector j := by
  have hprefix : (47 : ℝ) / 30 < ∑ j ∈ range 13, divisorJumpEnergy 2 twoScaleVector j := by
    simp only [twoScale_jump]
    norm_num [Finset.sum_range_succ]
  have hsum := (zero_tail_jump_energy 2 twoScaleVector twoScaleVector_balanced).1
  have hle := hsum.sum_le_tsum (range 13) (fun j _ => by rw [twoScale_jump]; positivity)
  exact (show 2 * ‖synthesis 2 twoScaleVector‖ ^ 2 ≤ 47 / 30 by
    linarith only [twoScale_norm_bound]).trans_lt (hprefix.trans_le hle)

/-- The two-scale balanced witness already exceeds twice the synthesis energy.
Under natural-span approximation, every constant below four is exceeded. -/
theorem zero_tail_jump_energy_optimal (C : ℝ) (hC : C < 4)
    (h : C ≤ 2 ∨ target ∈ NymanBeurlingConeResidual.M) :
    ∃ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)), tailMoment N c = 0 ∧
      C * ‖synthesis N c‖ ^ 2 < ∑' j, divisorJumpEnergy N c j := by
  rcases h with h | h
  · exact ⟨2, twoScaleVector, twoScaleVector_balanced,
      (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_lt twoScale_margin⟩
  · exact sharp_of_natural_closure h C hC

#print axioms zero_tail_jump_energy_optimal

end D5.S3.Observer.Hilbert.NymanZeroTailJumpSharpness
