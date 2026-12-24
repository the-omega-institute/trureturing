/- GID: D5/S3/Geometry/FrankTiles/BoundaryDimension
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/BoundaryDimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact real tile boundary dimension, strictness, limit, and component attainment. -/

import D5.S3.Geometry.FrankTiles.PathMeasure
import D5.S3.Geometry.FrankTiles.SignedContactMatrix
import D5.S3.Geometry.FrankTiles.OverlapCovers
import D5.S3.Geometry.FrankTiles.PerronComponents

/-! Exact real tile boundary dimension, strictness, limit, and component attainment. -/

section

set_option autoImplicit false
open scoped ENNReal NNReal Topology
open Filter Set MeasureTheory FrankAbsorption

namespace FrankContact

private theorem contactRadius_ge_two (k : ℕ) (hk : 0 < k) : 2 ≤ contactRadius k := by
  have h := contactRadius_lower k 1 hk (by decide) (by
    unfold modulus
    norm_num
    omega)
  norm_num [Real.rpow_one] at h
  exact h

/-- One actual nonzero signed overlap attains the contact-radius lower bound. -/
theorem exists_overlap_dimH_ge_contactRadius (k : ℕ) (hk : 0 < k) :
    ∃ s ∈ contactCoreStates k,
      ENNReal.ofReal (Real.log (contactRadius k) / Real.log 3) ≤ dimH (overlap k s) := by
  classical
  obtain ⟨v, hv, ⟨i, hi⟩, hrow⟩ := exists_folded_radius_weight k hk
  let s := displacement i
  let W := signedWeight k v
  let B := ∑ j, v j
  have hs : 0 < W s := by simpa only [W, s, signedWeight_displacement] using hi
  have hB : ∀ t, W t ≤ B := by
    intro t
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact le_rfl
    · exact hv j
  have hr := contactRadius_ge_two k hk
  obtain ⟨μ, hμ, hbound⟩ := exists_signedPath_probability_of_weight
    k s (contactCoreStates k) W (contactRadius k) B (by linarith)
    (signedWeight_nonneg k hv) hs hB (fun _ => signedWeight_pos_mem_core k) hrow
  let C : ℝ≥0 := ⟨B / W s, div_nonneg ((signedWeight_nonneg k hv s).trans (hB s)) hs.le⟩
  have hb (n : ℕ) (p : Prefix n) :
      μ (pathCylinder k s (contactCoreStates k) p) ≤
        (C : ℝ≥0∞) * (ENNReal.ofReal (contactRadius k))⁻¹ ^ n := by
    have hC : (C : ℝ≥0∞) = ENNReal.ofReal (B / W s) := (ENNReal.ofReal_coe_nnreal (p := C)).symm
    rw [hC]
    exact hbound n p
  exact ⟨s, signedWeight_pos_mem_core k hs,
    le_dimH_overlap_of_exponential_cylinders (contactRadius k) (by linarith) hb⟩

private theorem contactRadius_le_dimH_frontier (k : ℕ) (hk : 0 < k) :
    ENNReal.ofReal (Real.log (contactRadius k) / Real.log 3) ≤ dimH (frontier (tile k)) := by
  obtain ⟨s, hs, hdim⟩ := exists_overlap_dimH_ge_contactRadius k hk
  have hp := (mem_signedStates _ _).mp hs
  have hind := (mem_nonzeroOverlapIndices k s).mpr
    ⟨hp.1, overlap_nonempty_of_bounded k s hp.2.1 hp.2.2⟩
  refine hdim.trans (dimH_mono ?_)
  rw [frontier_tile_eq_overlaps]
  exact subset_iUnion₂ (s := fun t _ => overlap k t) s hind

/-- The Euclidean Hausdorff dimensions of the tile boundaries tend to one along
all natural orders. -/
theorem dimH_frontier_tendsto_one :
    Tendsto (fun k : ℕ => dimH (frontier (tile k))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun k => Real.log (contactRadius k)) atTop (𝓝 (Real.log 3)) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp contactRadius_tendsto
  have hquot := hlog.div_const (Real.log 3)
  rw [div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))] at hquot
  have hlower := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hquot
  simp only [Function.comp_def, ENNReal.ofReal_one] at hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact contactRadius_le_dimH_frontier k hk
  · exact Eventually.of_forall fun k => by
      simpa only [Real.dimH_univ] using dimH_mono
        (subset_univ (frontier (tile k)))

end FrankContact

end

section

set_option autoImplicit false
open scoped ENNReal NNReal Topology Matrix.Norms.Operator
open Filter Set MeasureTheory FrankAbsorption
open D5.S1.Digit.Infinite.ResetCodebook.Spectral

namespace FrankContact

noncomputable section

private def endpointWords (k n : ℕ) (i j : State k) : Finset (Word n × Word n) :=
  Finset.univ.filter fun p =>
    (forwardWordDisplacement k n (displacement i) p.1 p.2).natAbs = height j

private def coreWords (k n : ℕ) (i : State k) : Finset (Word n × Word n) :=
  Finset.univ.biUnion (endpointWords k n i)

private def coreCover (k n : ℕ) (i : State k) (p : ↥(coreWords k n i)) : Set ℝ :=
  wordHomeomorph k p.val.2 '' tile k

private theorem coreWords_card_le_norm (k n : ℕ) (i : State k) :
    ((coreWords k n i).card : ℝ) ≤
      ‖Complex.ofRealHom.mapMatrix (foldedContactMatrix k) ^ n‖ := by
  have hcard : (coreWords k n i).card ≤ ∑ j : State k, (contact k ^ n) i j := by
    calc
      _ ≤ ∑ j : State k, (endpointWords k n i j).card := Finset.card_biUnion_le
      _ = _ := Finset.sum_congr rfl fun j _ => folded_forward_word_count k n i j
  have hcast : ((coreWords k n i).card : ℝ) ≤ ∑ j : State k, ((contact k ^ n) i j : ℝ) := by
    exact_mod_cast hcard
  refine hcast.trans ?_
  rw [← map_pow, Matrix.linfty_opNorm_def]
  let f (a : State k) := ∑ j, ‖Complex.ofRealHom.mapMatrix (foldedContactMatrix k ^ n) a j‖₊
  have h := NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) (Finset.mem_univ i))
  refine le_trans ?_ h
  apply le_of_eq
  simp only [f, NNReal.coe_sum, coe_nnnorm]
  apply Finset.sum_congr rfl
  intro j _
  rw [foldedContactMatrix, ← map_pow]
  change _ = ‖((((contact k ^ n) i j : ℕ) : ℝ) : ℂ)‖
  rw [Complex.norm_real]
  simp

private theorem coreWords_card_eventually_le (k : ℕ) (i : State k)
    (q : ℝ) (hq : contactRadius k < q) :
    ∀ᶠ n in atTop, ((coreWords k n i).card : ℝ) ≤ q ^ n := by
  let : Nonempty (State k) := ⟨i⟩
  have ht := gelfand (foldedContactMatrix k)
  filter_upwards [ht.eventually (gt_mem_nhds hq), eventually_gt_atTop (0 : ℕ)] with n hn hn0
  change ‖Complex.ofRealHom.mapMatrix (foldedContactMatrix k) ^ n‖ ^ (1 / (n : ℝ)) < q at hn
  have hb := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hn.le n
  rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hn0.ne'] at hb
  exact (coreWords_card_le_norm k n i).trans hb

private def coreLimit (k : ℕ) (i : State k) : Set ℝ :=
  ⋂ n : ℕ, ⋃ p, coreCover k n i p

private theorem coreCover_ediam (k n : ℕ) (i : State k) (p : ↥(coreWords k n i)) :
    Metric.ediam (coreCover k n i p) =
      ENNReal.ofReal (Metric.diam (tile k) * (1 / 3 : ℝ) ^ n) := by
  have hb : Bornology.IsBounded (coreCover k n i p) :=
    ((tile_isCompact k).image (wordHomeomorph k p.val.2).continuous).isBounded
  have h := ENNReal.ofReal_toReal hb.ediam_ne_top
  rw [← h]
  congr 1
  rw [← Metric.diam, coreCover, cylinder_diam, div_pow, one_pow, div_eq_mul_inv, one_div]

private theorem hausdorffMeasure_coreLimit_eq_zero (k : ℕ) (hk : 0 < k) (i : State k)
    (d : ℝ) (hd : Real.log (contactRadius k) / Real.log 3 < d) :
    μH[d] (coreLimit k i) = 0 := by
  have hr : 1 ≤ contactRadius k := by have := contactRadius_ge_two k hk; linarith
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hd0 : 0 < d := (div_nonneg (Real.log_nonneg hr) hlog.le).trans_lt hd
  have hr3 : contactRadius k < (3 : ℝ) ^ d := by
    apply (Real.log_lt_log_iff (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)).mp
    rw [Real.log_rpow (by norm_num)]
    exact (div_lt_iff₀ hlog).mp hd
  obtain ⟨q, hq, hq3⟩ := exists_between hr3
  have hq0 : 0 ≤ q := by linarith
  let D := Metric.diam (tile k)
  let δ (n : ℕ) := ENNReal.ofReal (D * (1 / 3 : ℝ) ^ n)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).const_mul D
    simpa only [δ, Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h)
  have hbase : (1 / 3 : ℝ) ^ d = ((3 : ℝ) ^ d)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num)]
  have hratio : q * (1 / 3 : ℝ) ^ d < 1 := by
    rw [hbase, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
    exact hq3
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (D ^ d * (q * (1 / 3 : ℝ) ^ d) ^ n))
      atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hq0 (by positivity)) hratio).const_mul (D ^ d)
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h)
  have hsum : ∀ᶠ n in atTop, (∑ p : ↥(coreWords k n i), Metric.ediam (coreCover k n i p) ^ d) ≤
      ENNReal.ofReal (D ^ d * (q * (1 / 3 : ℝ) ^ d) ^ n) := by
    filter_upwards [coreWords_card_eventually_le k i q hq] with n hn
    simp only [coreCover_ediam, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (by positivity) hd0.le,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 3),
      mul_comm (n : ℝ) d, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 3), mul_pow]
    apply ENNReal.ofReal_le_ofReal
    change (_ : ℝ) * (D ^ d * _) ≤ _
    rw [← mul_assoc, mul_comm _ (D ^ d), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
  apply le_antisymm _ bot_le
  calc
    _ ≤ liminf (fun n => ∑ p : ↥(coreWords k n i), Metric.ediam (coreCover k n i p) ^ d) atTop :=
      Measure.hausdorffMeasure_le_liminf_sum d _ δ hδ (coreCover k · i)
        (Eventually.of_forall fun n p => (coreCover_ediam k n i p).le)
        (Eventually.of_forall fun n => iInter_subset _ n)
    _ ≤ _ := (liminf_le_liminf hsum).trans_eq htend.liminf_eq

private theorem outside_core_subsingleton (k : ℕ) (t : ℤ)
    (ht : t ≠ 0) (ht' : t ∉ contactCoreStates k) : (overlap k t).Subsingleton := by
  by_cases he : (overlap k t).Nonempty
  · have hb := (overlap_nonempty_iff k t).mp he
    have hpos : 0 ≤ (modulus k + 1) / 2 := by unfold modulus; omega
    have heq : (((modulus k + 1) / 2).toNat : ℤ) = (modulus k + 1) / 2 :=
      Int.toNat_of_nonneg hpos
    have hex : 2 * t = modulus k + 1 ∨ 2 * (-t) = modulus k + 1 := by
      rw [contactCoreStates, mem_signedStates] at ht'
      omega
    rcases hex with h | h
    · rw [(odd_extreme_overlaps k t h).1]
      exact subsingleton_singleton
    · rw [show overlap k t = {-(1 / 2 : ℝ)} from by
        simpa only [neg_neg] using (odd_extreme_overlaps k (-t) h).2]
      exact subsingleton_singleton
  · rw [not_nonempty_iff_eq_empty.mp he]
    exact subsingleton_empty

private def exceptionalPoints (k : ℕ) : Set ℝ :=
  ⋃ (n : ℕ) (t : {t : ℤ // t ≠ 0 ∧ t ∉ contactCoreStates k}) (w : Word n),
    wordHomeomorph k w '' overlap k t.val

private theorem exceptionalPoints_countable (k : ℕ) : (exceptionalPoints k).Countable := by
  unfold exceptionalPoints
  exact countable_iUnion fun _ => countable_iUnion fun t => countable_iUnion fun _ =>
    ((outside_core_subsingleton k t.val t.property.1 t.property.2).image _).countable

private theorem overlap_subset_coreLimit_union (k : ℕ) (i : State k) :
    overlap k (displacement i) ⊆ coreLimit k i ∪ exceptionalPoints k := by
  intro x hx
  by_cases he : x ∈ exceptionalPoints k
  · exact Or.inr he
  · apply Or.inl
    apply mem_iInter.mpr
    intro n
    obtain ⟨t, w, y, hy, ht, hx'⟩ := overlap_cylinder_witness k n (displacement i) x hx
    have ht0 : t ≠ 0 := by
      rintro rfl
      have hi : 0 < displacement i := by unfold displacement height; omega
      rw [run_zero_state] at ht
      omega
    have htcore : t ∈ contactCoreStates k := by
      by_contra htc
      apply he
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨t, ht0, htc⟩,
        mem_iUnion.mpr ⟨w, ⟨y, hy, hx'.symm⟩⟩⟩⟩
    let j := foldCore k ⟨t, htcore⟩
    let v := (run k t w).2
    have hf : forwardWordDisplacement k n (displacement i) v w = t := by
      unfold forwardWordDisplacement
      rw [← ht]
      exact (run_wordValue_accounting k t w).symm
    have hp : (v, w) ∈ coreWords k n i := by
      apply Finset.mem_biUnion.mpr
      refine ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hf]
      exact (foldCore_height k ⟨t, htcore⟩).symm
    exact mem_iUnion.mpr ⟨⟨(v, w), hp⟩, ⟨y, hy.1, hx'.symm⟩⟩

theorem dimH_overlap_le_contactRadius (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s ≠ 0) :
    dimH (overlap k s) ≤ ENNReal.ofReal (Real.log (contactRadius k) / Real.log 3) := by
  by_cases hcore : s ∈ contactCoreStates k
  · let i := foldCore k ⟨s, hcore⟩
    have he : height i = s.natAbs := foldCore_height k ⟨s, hcore⟩
    have hd : s = displacement i ∨ s = -displacement i := by unfold displacement; omega
    have hpos : dimH (overlap k (displacement i)) ≤
        ENNReal.ofReal (Real.log (contactRadius k) / Real.log 3) := by
      apply (dimH_mono (overlap_subset_coreLimit_union k i)).trans
      rw [dimH_union, dimH_countable (exceptionalPoints_countable k),
        max_eq_left (show (0 : ℝ≥0∞) ≤ dimH (coreLimit k i) from bot_le)]
      apply dimH_le
      intro d hd
      by_contra! h
      have hlt : Real.log (contactRadius k) / Real.log 3 < (d : ℝ) := by
        apply lt_of_not_ge
        intro hh
        exact h.not_ge ((ENNReal.ofReal_coe_nnreal (p := d)).symm.le.trans
          (ENNReal.ofReal_le_ofReal hh))
      rw [hausdorffMeasure_coreLimit_eq_zero k hk i _ hlt] at hd
      exact bot_ne_top hd
    rcases hd with h | h
    · simpa only [h] using hpos
    · have hiso : Isometry (fun x : ℝ => x - (displacement i : ℝ)) := by
        apply Isometry.of_dist_eq
        intro x y
        simp [Real.dist_eq]
      rw [h, overlap_neg_eq_image, hiso.dimH_image]
      exact hpos
  · rw [dimH_subsingleton (outside_core_subsingleton k s hs hcore)]
    exact bot_le

/-- The exact Euclidean Hausdorff dimension of the boundary at every positive order. -/
private theorem dimH_frontier_eq_contactRadius (k : ℕ) (hk : 0 < k) :
    dimH (frontier (tile k)) = ENNReal.ofReal (Real.log (contactRadius k) / Real.log 3) := by
  refine le_antisymm ?_ (contactRadius_le_dimH_frontier k hk)
  rw [frontier_tile_eq_overlaps]
  simp only [dimH_iUnion]
  exact iSup₂_le fun s hs => dimH_overlap_le_contactRadius k hk s
    ((mem_nonzeroOverlapIndices k s).mp hs).1

theorem dimH_frontier_zero : dimH (frontier (tile 0)) = 0 := by
  apply le_antisymm _ bot_le
  rw [frontier_tile_eq_overlaps]
  simp only [dimH_iUnion]
  apply iSup₂_le
  intro s hs
  apply le_of_eq
  apply dimH_subsingleton
  refine outside_core_subsingleton 0 s ((mem_nonzeroOverlapIndices 0 s).mp hs).1 ?_
  change s ∉ signedStates 0
  rw [mem_signedStates]
  omega

theorem contactRadius_zero : contactRadius 0 = 0 := by
  let : IsEmpty (State 0) := by change IsEmpty (Fin 0); infer_instance
  have hn : ‖Complex.ofRealHom.mapMatrix (foldedContactMatrix 0)‖₊ = 0 := by
    rw [Matrix.linfty_opNNNorm_def]
    simp
  have h := spectralRadius_le_nnnorm (𝕜 := ℂ)
    (Complex.ofRealHom.mapMatrix (foldedContactMatrix 0))
  rw [hn, ENNReal.coe_zero] at h
  change (spectralRadius ℂ (Complex.ofRealHom.mapMatrix (foldedContactMatrix 0))).toReal = 0
  rw [le_antisymm h bot_le, ENNReal.toReal_zero]

theorem dimH_frontier_eq_contactRadius_all (k : ℕ) :
    dimH (frontier (tile k)) = ENNReal.ofReal (Real.log (contactRadius k) / Real.log 3) := by
  cases k with
  | zero => simp [dimH_frontier_zero, contactRadius_zero]
  | succ k => exact dimH_frontier_eq_contactRadius _ (Nat.succ_pos k)

theorem dimH_frontier_lt_one (k : ℕ) : dimH (frontier (tile k)) < 1 := by
  cases k with
  | zero => rw [dimH_frontier_zero]; exact zero_lt_one
  | succ k =>
    have hk := Nat.succ_pos k
    have hr : 0 < contactRadius (k + 1) :=
      (by norm_num : (0 : ℝ) < 2).trans_le (contactRadius_ge_two _ hk)
    rw [dimH_frontier_eq_contactRadius _ hk, ← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
    exact (div_lt_one (Real.log_pos (by norm_num))).mpr
      (Real.log_lt_log hr (contactRadius_lt_three_all _))

end

end FrankContact

end

section

set_option autoImplicit false
open scoped ENNReal NNReal
open FrankAbsorption MeasureTheory Relation

namespace FrankContact

noncomputable section

/-- Return the integer displacement labels of the signed component. -/
def signedComponentStates (k : ℕ) (i : SignedCore k) : Finset ℤ :=
  (contactComponent (signedContactMatrix k) i).image Subtype.val

/-- A maximal signed strongly connected component carries a path probability at
the folded spectral rate. Each transition chooses an actual pair of digit labels. -/
theorem exists_maximal_signedComponent_probability (k : ℕ) (hk : 0 < k) :
    ∃ (i : SignedCore k) (s : ℤ), s ∈ signedComponentStates k i ∧
      realRadius (componentMatrix (signedContactMatrix k)
        (contactComponent (signedContactMatrix k) i))
        = contactRadius k ∧
      ∃ (μ : Measure (SignedPath k s (signedComponentStates k i))) (C : ℝ≥0),
        IsProbabilityMeasure μ ∧ ∀ n (p : Prefix n),
          μ (pathCylinder k s (signedComponentStates k i) p) ≤
            (C : ℝ≥0∞) * (ENNReal.ofReal (contactRadius k))⁻¹ ^ n := by
  classical
  obtain ⟨i, hrad⟩ := exists_signedComponentRadius_eq_contactRadius k hk
  let S := contactComponent (signedContactMatrix k) i
  let D := componentMatrix (signedContactMatrix k) S
  let : Nonempty (↥S) := ⟨⟨i, (mem_contactComponent ..).mpr ⟨.refl, .refl⟩⟩⟩
  have hD (a b : ↥S) : 0 ≤ D a b := by
    change 0 ≤ ∑ p : Digit × Digit, if forwardDisplacement k a.val.val p.2 p.1 = b.val.val then
      (1 : ℝ) else 0
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hr : 0 < contactRadius k := (by norm_num : (0 : ℝ) < 2).trans_le (contactRadius_ge_two k hk)
  have hDr : 0 < realRadius D := hrad.symm ▸ hr
  obtain ⟨v, hvp, hvec⟩ := exists_positive_perron_of_reach D hD (component_reach _ i) hDr
  have hv (a : ↥S) : 0 ≤ v a := (hvp a).le
  have hrow (a : ↥S) : realRadius D * v a ≤ ∑ b, D a b * v b := (congrFun hvec a).ge
  let j : ↥S := ⟨i, (mem_contactComponent ..).mpr ⟨.refl, .refl⟩⟩
  have hj := hvp j
  let W (t : ℤ) := ∑ b : ↥S, if t = b.val.val then v b else 0
  let s := j.val.val
  let B := ∑ b : ↥S, v b
  have hW (t : ℤ) : 0 ≤ W t := Finset.sum_nonneg fun b _ => by split_ifs; exacts [hv b, le_rfl]
  have hB (t : ℤ) : W t ≤ B := Finset.sum_le_sum fun b _ => by split_ifs; exacts [le_rfl, hv b]
  have hWval (b : ↥S) : W b.val.val = v b := by
    have he (a : ↥S) : b.val.val = a.val.val ↔ a = b :=
      ⟨fun h => Subtype.ext (Subtype.ext h.symm), fun h => by rw [h]⟩
    simp [W, he]
  have hs : 0 < W s := by rw [hWval]; exact hj
  have hsupport (t : ℤ) (ht : 0 < W t) : t ∈ signedComponentStates k i := by
    have hb : ∃ b : ↥S, t = b.val.val := by
      by_contra! hn
      simp [W, hn] at ht
    obtain ⟨b, rfl⟩ := hb
    exact Finset.mem_image.mpr ⟨b.val, b.property, rfl⟩
  have hsum (t : ℤ) :
      contactRadius k * W t ≤ ∑ p : Digit × Digit, W (forwardDisplacement k t p.2 p.1) := by
    by_cases hz : W t = 0
    · rw [hz, mul_zero]
      exact Finset.sum_nonneg fun _ _ => hW _
    · obtain ⟨a, ha, rfl⟩ :=
        Finset.mem_image.mp (hsupport t (lt_of_le_of_ne (hW t) (fun h => hz h.symm)))
      let a' : ↥S := ⟨a, ha⟩
      change contactRadius k * W a'.val.val ≤ ∑ p : Digit × Digit,
        W (forwardDisplacement k a'.val.val p.2 p.1)
      rw [hWval, ← hrad]
      refine (hrow a').trans_eq ?_
      unfold W
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      change (∑ p : Digit × Digit,
        if forwardDisplacement k a'.val.val p.2 p.1 = b.val.val then (1 : ℝ) else 0) * v b = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp
  obtain ⟨μ, hμ, hμb⟩ := exists_signedPath_probability_of_weight k s
    (signedComponentStates k i) W (contactRadius k) B hr hW hs hB hsupport hsum
  let C : ℝ≥0 := ⟨B / W s, div_nonneg ((hW s).trans (hB s)) hs.le⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal (B / W s) :=
    (ENNReal.ofReal_coe_nnreal (p := C)).symm
  refine ⟨i, s, hsupport s hs, hrad, μ, C, hμ, fun n p => ?_⟩
  rw [hC]
  exact hμb n p

theorem exists_maximal_signedComponent_overlap_dimH_eq (k : ℕ) (hk : 0 < k) :
    ∃ (i : SignedCore k) (s : ℤ), s ∈ signedComponentStates k i ∧
      realRadius (componentMatrix (signedContactMatrix k)
        (contactComponent (signedContactMatrix k) i))
        = contactRadius k ∧
      dimH (overlap k s) = ENNReal.ofReal (Real.log (contactRadius k) / Real.log 3) := by
  obtain ⟨i, s, hs, hrad, μ, C, hprob, hμ⟩ := exists_maximal_signedComponent_probability k hk
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
  have ht0 : t.val ≠ 0 := ((mem_signedStates _ _).mp t.property).1
  have hr : 1 ≤ contactRadius k := (by norm_num : (1 : ℝ) ≤ 2).trans (contactRadius_ge_two k hk)
  exact ⟨i, s, hs, hrad, le_antisymm
    (dimH_overlap_le_contactRadius k hk s (he ▸ ht0))
    (le_dimH_overlap_of_exponential_cylinders (contactRadius k) hr hμ)⟩

end

end FrankContact

end
