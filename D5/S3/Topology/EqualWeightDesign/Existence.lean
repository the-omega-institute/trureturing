/- GID: D5/S3/Topology/EqualWeightDesign/Existence
   generality: G
   mirror-B: D5/B/S3/Topology/EqualWeightDesign/Existence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eventual equal-weight zero sums in bounded path-connected sets. -/

import D5.S3.Topology.EqualWeightDesign.NearIdentityZero
import D5.S3.Topology.EqualWeightDesign.ContinuousRounding
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Module

set_option autoImplicit false

open Set Metric
open scoped BigOperators

namespace D5.S3.Topology.EqualWeightDesign

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem local_weights {m : ℕ} (hm : 0 < m) (y : Fin m → E)
    (hy : ∑ i, y i = 0) (hspan : Submodule.span ℝ (range y) = ⊤) :
    ∃ r > (0 : ℝ), ∃ w : E → Fin m → ℝ,
      (∀ i, Continuous fun x => w x i) ∧
      (∀ x i, ‖x‖ ≤ r → 0 < w x i) ∧
      (∀ x, ∑ i, w x i = 1) ∧ (∀ x, ∑ i, w x i • y i = x) := by
  classical
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let A := Fintype.linearCombination ℝ y
  have hA : LinearMap.range A = ⊤ := (Fintype.range_linearCombination ..).trans hspan
  obtain ⟨L, hL⟩ := A.exists_rightInverse_of_surjective hA
  have hAx (x : E) : ∑ i, L x i • y i = x := by
    change A (L x) = x
    rw [← LinearMap.comp_apply, hL]
    rfl
  -- Center the linear right inverse and add the uniform weights.
  let c (x : E) := (1 - ∑ i, L x i) / (m : ℝ)
  let w (x : E) (i : Fin m) := c x + L x i
  have hc : Continuous c := by
    apply (continuous_const.sub ?_).div_const
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp L.continuous_of_finiteDimensional
  have hw (i : Fin m) : Continuous fun x => w x i :=
    hc.add ((continuous_apply i).comp L.continuous_of_finiteDimensional)
  let U : Set E := ⋂ i, {x | 0 < w x i}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (hw i)
  have h0 : (0 : E) ∈ U := by
    apply mem_iInter.mpr
    intro i
    change 0 < w 0 i
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    simpa [w, c] using (div_pos zero_lt_one hmpos)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨ε / 2, half_pos hε, w, hw, ?_, ?_, ?_⟩
  · intro x i hx
    have hxu : x ∈ U := hsub (mem_ball_zero_iff.mpr (hx.trans_lt (half_lt_self hε)))
    exact mem_iInter.mp hxu i
  · intro x
    simp only [w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c]
    field_simp
    ring
  · intro x
    simp only [w, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hy, smul_zero,
      zero_add, hAx]

/-- A bounded path-connected set with a finite zero-sum spanning family has
zero-sum tuples of every sufficiently large cardinality. Repetitions are allowed. -/
theorem eventual_zero_sum_of_span_eq_top {Y : Set E} (hY : IsPathConnected Y)
    (hbounded : Bornology.IsBounded Y) {m : ℕ} (y : Fin m → E)
    (hy : ∀ i, y i ∈ Y) (hsum : ∑ i, y i = 0)
    (hspan : Submodule.span ℝ (range y) = ⊤) :
    ∃ N : ℕ, ∀ R ≥ N, ∃ z : Fin R → Y, ∑ j, (z j : E) = 0 := by
  classical
  obtain ⟨b, hb, hpaths⟩ := hY
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, fun R _ => ⟨fun _ => ⟨b, hb⟩, Subsingleton.elim _ _⟩⟩
  have hm : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h
    subst m
    simp [Set.range_eq_empty] at hspan
  obtain ⟨r, hr, w, hw, hwpos, hwsum, hwx⟩ := local_weights hm y hsum hspan
  let p (i : Fin m) := (hpaths (hy i)).somePath
  have hp (i : Fin m) (s : unitInterval) : p i s ∈ Y :=
    (hpaths (hy i)).somePath_mem s
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbounded
  let C : ℝ := (m : ℝ) * (4 * B) + (m : ℝ) * (‖b‖ + r)
  obtain ⟨K, hK⟩ := exists_nat_gt (C / r)
  refine ⟨max m K, fun R hR => ?_⟩
  have hmR₀ := (le_max_left m K).trans hR
  have hmR : (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast hmR₀
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hm.trans_le hmR₀
  have hCR : C < (R : ℝ) * r := (div_lt_iff₀ hr).mp
    (hK.trans_le (by exact_mod_cast (le_max_right m K).trans hR))
  let D := closedBall (0 : E) r
  let t (x : D) (i : Fin m) := ((R : ℝ) - m) * w x.val i
  have hct (i : Fin m) : Continuous fun x => t x i :=
    continuous_const.mul ((hw i).comp continuous_subtype_val)
  have ht (x : D) (i : Fin m) : 0 ≤ t x i :=
    mul_nonneg (sub_nonneg.mpr hmR) (hwpos x.val i (mem_closedBall_zero_iff.mp x.property)).le
  have hs (x : D) : ∑ i, t x i = (R : ℝ) - m := by
    simp only [t, ← Finset.mul_sum, hwsum, mul_one]
  obtain ⟨F, hF⟩ := continuous_rounding hb y p hp hB t hct ht hs
  let f : C(D, E) :=
    ⟨fun x => (R : ℝ)⁻¹ • F x, continuous_const.smul F.continuous⟩
  have hclose (x : D) : ‖(x : E)‖ = r → ‖f x - (x : E)‖ < r := by
    intro hx
    let a := (R : ℝ) • b + ∑ i, t x i • (y i - b)
    have ha : a = ((R : ℝ) - m) • (x : E) + (m : ℝ) • b := by
      have htx : ∑ i, t x i • y i = ((R : ℝ) - m) • (x : E) := by
        simp only [t, mul_smul, ← Finset.smul_sum, hwx]
      simp only [a, smul_sub, Finset.sum_sub_distrib, htx, ← Finset.sum_smul, hs]
      module
    have hadiff : a - (R : ℝ) • (x : E) = (m : ℝ) • (b - (x : E)) := by
      rw [ha]
      module
    have hdiff : ‖F x - (R : ℝ) • (x : E)‖ ≤ C := by
      calc
        _ = ‖(F x - a) + (a - (R : ℝ) • (x : E))‖ := by
          congr 1
          abel
        _ ≤ ‖F x - a‖ + ‖a - (R : ℝ) • (x : E)‖ := norm_add_le _ _
        _ ≤ C := by
          have hbx : ‖b - (x : E)‖ ≤ ‖b‖ + r := by
            simpa only [hx] using norm_sub_le b (x : E)
          rw [hadiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact add_le_add (hF x).2 (mul_le_mul_of_nonneg_left hbx (Nat.cast_nonneg _))
    have hf_eq : f x - (x : E) = (R : ℝ)⁻¹ • (F x - (R : ℝ) • (x : E)) := by
      change (R : ℝ)⁻¹ • F x - (x : E) = _
      rw [smul_sub, inv_smul_smul₀ hRpos.ne']
    rw [hf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos),
      ← div_eq_inv_mul]
    exact (div_lt_iff₀ hRpos).mpr (by simpa only [mul_comm r] using hdiff.trans_lt hCR)
  obtain ⟨x, hx⟩ := exists_zero_of_boundary_close hr f hclose
  obtain ⟨z, hz⟩ := (hF x).1
  change (R : ℝ)⁻¹ • F x = 0 at hx
  exact ⟨z, hz.trans ((smul_eq_zero.mp hx).resolve_left (inv_ne_zero hRpos.ne'))⟩

/-- Eventual equal-weight zero sums in the span of the path-connected set, even when
that span is a proper subspace of the ambient space. -/
theorem eventual_zero_sum {Y : Set E} (hY : IsPathConnected Y)
    (hbounded : Bornology.IsBounded Y) {m : ℕ} (y : Fin m → E)
    (hy : ∀ i, y i ∈ Y) (hsum : ∑ i, y i = 0)
    (hspan : Submodule.span ℝ (range y) = Submodule.span ℝ Y) :
    ∃ N : ℕ, ∀ R ≥ N, ∃ z : Fin R → Y, ∑ j, (z j : E) = 0 := by
  classical
  let V := Submodule.span ℝ Y
  let YV : Set V := Subtype.val ⁻¹' Y
  have hpath : IsPathConnected YV := hY.preimage_coe Submodule.subset_span
  have hboundedV : Bornology.IsBounded YV := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbounded
    exact isBounded_iff_forall_norm_le.mpr ⟨B, fun v hv => hB (v : E) hv⟩
  let yV (i : Fin m) : V := ⟨y i, Submodule.subset_span (hy i)⟩
  have hsumV : ∑ i, yV i = 0 := by
    apply V.subtype_injective
    rw [map_sum, map_zero]
    exact hsum
  have hspanV : Submodule.span ℝ (range yV) = ⊤ := by
    apply Submodule.map_injective_of_injective V.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  obtain ⟨N, hN⟩ := eventual_zero_sum_of_span_eq_top hpath hboundedV yV hy hsumV hspanV
  refine ⟨N, fun R hR => ?_⟩
  obtain ⟨z, hz⟩ := hN R hR
  refine ⟨fun i => ⟨(z i).val.val, (z i).property⟩, ?_⟩
  change (∑ i, V.subtype (z i).val) = 0
  rw [← map_sum, hz, map_zero]

end D5.S3.Topology.EqualWeightDesign
