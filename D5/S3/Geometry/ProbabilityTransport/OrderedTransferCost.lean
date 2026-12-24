/- GID: D5/S3/Geometry/ProbabilityTransport/OrderedTransferCost
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/OrderedTransferCost
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: The absolute-distance cost of a mass transfer across an ordered cut is an extended excess integral. -/

import D5.S3.Geometry.ProbabilityTransport.CostCoupling

/-!
# Absolute-distance cost of transfer across an ordered cut
-/

namespace CostTransport

open MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false

private theorem bounded_test_le_cost {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {π : Measure (ℝ × ℝ)} (hπ : CostTransport.IsCoupling π μ ν)
    (f : ℝ → ℝ) (hf : LipschitzWith 1 f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    ENNReal.ofReal ((∫ x, f x ∂ν) - ∫ x, f x ∂μ) ≤
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂π := by
  have hπfinite : IsFiniteMeasure π := ⟨by
    have hmass := congrArg (fun (m : Measure ℝ) => m univ) hπ.1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hmass
    rw [hmass]
    exact measure_lt_top μ univ⟩
  let a := fun p : ℝ × ℝ => f p.1
  let b := fun p : ℝ × ℝ => f p.2
  have hM₁ : Measurable a := hf.continuous.measurable.comp measurable_fst
  have hM₂ : Measurable b := hf.continuous.measurable.comp measurable_snd
  have ha : Integrable a π := Integrable.of_bound hM₁.aestronglyMeasurable B
    (ae_of_all _ fun p => by simpa [a, Real.norm_eq_abs] using hB p.1)
  have hb : Integrable b π := Integrable.of_bound hM₂.aestronglyMeasurable B
    (ae_of_all _ fun p => by simpa [b, Real.norm_eq_abs] using hB p.2)
  have h₁ : (∫ x, f x ∂μ) = ∫ p, a p ∂π := by
    rw [← hπ.1, integral_map measurable_fst.aemeasurable
      hf.continuous.measurable.aestronglyMeasurable]
  have h₂ : (∫ x, f x ∂ν) = ∫ p, b p ∂π := by
    rw [← hπ.2, integral_map measurable_snd.aemeasurable
      hf.continuous.measurable.aestronglyMeasurable]
  let g := fun p : ℝ × ℝ => max (b p - a p) 0
  have hg : Integrable g π := by
    exact (hb.sub ha).sup (integrable_const 0)
  have g_nonneg : 0 ≤ᵐ[π] g := ae_of_all _ fun _ => le_max_right _ _
  have hg_bound (p : ℝ × ℝ) : g p ≤ |p.1 - p.2| := by
    have hdist := hf.dist_le_mul p.1 p.2
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
    refine max_le ?_ (abs_nonneg _)
    have hv : b p - a p ≤ |f p.1 - f p.2| := by
      change f p.2 - f p.1 ≤ _
      rw [abs_sub_comm]
      exact le_abs_self _
    exact hv.trans hdist
  rw [h₁, h₂, ← integral_sub hb ha]
  calc
    _ ≤ ENNReal.ofReal (∫ p, g p ∂π) :=
      ENNReal.ofReal_le_ofReal (integral_mono (hb.sub ha) hg (fun _ => le_max_left _ _))
    _ = ∫⁻ p, ENNReal.ofReal (g p) ∂π := ofReal_integral_eq_lintegral_ofReal hg g_nonneg
    _ ≤ _ := lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (hg_bound p))

private theorem clipped_potential (c n : ℝ) (hn : 0 ≤ n) :
    let f := fun x : ℝ => max (min (x - c) n) (-n)
    LipschitzWith 1 f ∧ ∀ x, |f x| ≤ n := by
  dsimp only
  have hid : LipschitzWith 1 (fun x : ℝ => x - c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rw [show x - c - (y - c) = x - y by ring]
  refine ⟨(hid.min_const n).max_const (-n), fun x => abs_le.mpr ⟨le_max_right .., ?_⟩⟩
  exact max_le (min_le_right _ _) (by linarith)

private theorem ordered_clips_le_cost
    (C L H : Measure ℝ) [IsFiniteMeasure C] [IsProbabilityMeasure L] [IsProbabilityMeasure H]
    (m : ℝ≥0) (c n : ℝ) (hn : 0 ≤ n)
    (hL : ∀ᵐ x ∂L, x ≤ c) (hH : ∀ᵐ y ∂H, c ≤ y)
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π (C + m • L) (C + m • H)) :
    ENNReal.ofReal ((m : ℝ) *
      ((∫ x, min (c - x) n ∂L) + ∫ y, min (y - c) n ∂H)) ≤
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂π := by
  let f := fun x : ℝ => max (min (x - c) n) (-n)
  have hf : LipschitzWith 1 f ∧ ∀ x, |f x| ≤ n := clipped_potential c n hn
  have hi (P : Measure ℝ) [IsFiniteMeasure P] : Integrable f P :=
    Integrable.of_bound hf.1.continuous.measurable.aestronglyMeasurable n
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hf.2 x)
  have hread (P : Measure ℝ) [IsFiniteMeasure P] :
      (∫ x, f x ∂(C + m • P)) = (∫ x, f x ∂C) + (m : ℝ) * ∫ x, f x ∂P := by
    rw [integral_add_measure (hi C) ((hi P).smul_measure_nnreal (c := m))]
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have heqL : f =ᵐ[L] fun x => -(min (c - x) n) := hL.mono fun x hx => by
    dsimp [f]
    rw [min_eq_left (by linarith : x - c ≤ n)]
    by_cases h : c - x ≤ n
    · rw [min_eq_left h, max_eq_left (by linarith), neg_sub]
    · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
  have heqH : f =ᵐ[H] fun x => min (x - c) n := hH.mono fun x hx => by
    dsimp [f]
    rw [max_eq_left]
    exact le_trans (neg_nonpos.mpr hn) (le_min (sub_nonneg.mpr hx) hn)
  have hb := bounded_test_le_cost hπ f hf.1 n hf.2
  rw [hread L, hread H, integral_congr_ae heqL, integral_congr_ae heqH, integral_neg] at hb
  convert hb using 2
  ring

private theorem clip_lintegral_eq_iSup (P : Measure ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂P) =
      ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (f x) (n : ℝ)) ∂P := by
  rw [← lintegral_iSup (f := fun (n : ℕ) x => ENNReal.ofReal (min (f x) (n : ℝ)))
    (fun _ => ENNReal.measurable_ofReal.comp (hf.min measurable_const))]
  · apply lintegral_congr
    intro x
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge (f x)
      exact le_iSup_of_le n (by rw [min_eq_left hn])
    · exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · exact fun _ _ h _ => ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (Nat.cast_le.mpr h))

private theorem clip_ofReal_integral (P : Measure ℝ) [IsFiniteMeasure P]
    {f : ℝ → ℝ} (hf : Measurable f) (f_nonneg : 0 ≤ᵐ[P] f) (n : ℕ) :
    ENNReal.ofReal (∫ x, min (f x) (n : ℝ) ∂P) =
      ∫⁻ x, ENNReal.ofReal (min (f x) (n : ℝ)) ∂P := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hclip : 0 ≤ᵐ[P] fun x => min (f x) (n : ℝ) :=
    f_nonneg.mono fun _ hx => le_min hx hn
  apply ofReal_integral_eq_lintegral_ofReal _ hclip
  apply Integrable.of_bound (hf.min measurable_const).aestronglyMeasurable (n : ℝ)
  exact hclip.mono fun _ hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx]; exact min_le_right _ _

private theorem ordered_excess_le_cost
    (C L H : Measure ℝ) [IsFiniteMeasure C] [IsProbabilityMeasure L] [IsProbabilityMeasure H]
    (m : ℝ≥0) (c : ℝ)
    (hL : ∀ᵐ x ∂L, x ≤ c) (hH : ∀ᵐ y ∂H, c ≤ y)
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π (C + m • L) (C + m • H)) :
    (m : ℝ≥0∞) * ((∫⁻ x, ENNReal.ofReal (c - x) ∂L) +
      ∫⁻ y, ENNReal.ofReal (y - c) ∂H) ≤ ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂π := by
  let f := fun x : ℝ => c - x
  let g := fun y : ℝ => y - c
  have hf : Measurable f := measurable_const.sub measurable_id
  have hg : Measurable g := measurable_id.sub measurable_const
  have hfn : 0 ≤ᵐ[L] f := hL.mono fun _ => sub_nonneg.mpr
  have hgn : 0 ≤ᵐ[H] g := hH.mono fun _ => sub_nonneg.mpr
  change (m : ℝ≥0∞) * ((∫⁻ x, ENNReal.ofReal (f x) ∂L) + ∫⁻ y, ENNReal.ofReal (g y) ∂H) ≤ _
  rw [clip_lintegral_eq_iSup L hf, clip_lintegral_eq_iSup H hg,
    ENNReal.iSup_add_iSup_of_monotone, ENNReal.mul_iSup]
  · apply iSup_le
    intro n
    rw [← clip_ofReal_integral L hf hfn, ← clip_ofReal_integral H hg hgn]
    have hL₀ : 0 ≤ ∫ x, min (f x) (n : ℝ) ∂L :=
      integral_nonneg_of_ae (hfn.mono fun _ hx => le_min hx (Nat.cast_nonneg n))
    have hH₀ : 0 ≤ ∫ y, min (g y) (n : ℝ) ∂H :=
      integral_nonneg_of_ae (hgn.mono fun _ hx => le_min hx (Nat.cast_nonneg n))
    rw [← ENNReal.ofReal_add hL₀ hH₀, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul m.coe_nonneg]
    exact ordered_clips_le_cost C L H m c n (Nat.cast_nonneg n) hL hH π hπ
  · exact fun _ _ h => lintegral_mono fun _ => ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (Nat.cast_le.mpr h))
  · exact fun _ _ h => lintegral_mono fun _ => ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (Nat.cast_le.mpr h))

/-- The common part stays on the diagonal. The remaining cost is exactly the
sum of the one-sided excesses, including when either excess is infinite. -/
theorem ordered_transfer_cost
    (C L H : Measure ℝ) [IsFiniteMeasure C] [IsProbabilityMeasure L] [IsProbabilityMeasure H]
    (m : ℝ≥0) (c : ℝ)
    (hL : ∀ᵐ x ∂L, x ≤ c) (hH : ∀ᵐ y ∂H, c ≤ y) :
    CostTransport.wassersteinCostCoupling (fun x y : ℝ => |x - y|) (C + m • L) (C + m • H)
      = (m : ℝ≥0∞) * ((∫⁻ x, ENNReal.ofReal (c - x) ∂L) +
          ∫⁻ y, ENNReal.ofReal (y - c) ∂H) := by
  let d := fun x : ℝ => (x, x)
  have hd : Measurable d := measurable_id.prodMk measurable_id
  let π := C.map d + m • L.prod H
  have hπ : CostTransport.IsCoupling π (C + m • L) (C + m • H) := by
    constructor
    · change (C.map d + m • L.prod H).map Prod.fst = _
      rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hd,
        Measure.map_smul m measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ, one_smul]
      rw [show Prod.fst ∘ d = id from rfl, Measure.map_id]
    · change (C.map d + m • L.prod H).map Prod.snd = _
      rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hd,
        Measure.map_smul m measurable_snd.aemeasurable, Measure.map_snd_prod, measure_univ, one_smul]
      rw [show Prod.snd ∘ d = id from rfl, Measure.map_id]
  have hcost : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |p.1 - p.2|) :=
    by fun_prop
  have hL₁ : ∀ᵐ p ∂L.prod H, p.1 ≤ c := by
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_Iic : MeasurableSet (Iic c))).mp
    simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hL
  have hH₂ : ∀ᵐ p ∂L.prod H, c ≤ p.2 := by
    apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_Ici : MeasurableSet (Ici c))).mp
    simpa only [Measure.map_snd_prod, measure_univ, one_smul] using hH
  have heq : (fun p : ℝ × ℝ => ENNReal.ofReal |p.1 - p.2|) =ᵐ[L.prod H]
      fun p => ENNReal.ofReal (c - p.1) + ENNReal.ofReal (p.2 - c) := by
    filter_upwards [hL₁, hH₂] with p hx hy
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    congr 1
    ring
  have hfirst : Measurable (fun x : ℝ => ENNReal.ofReal (c - x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)
  have hsecond : Measurable (fun y : ℝ => ENNReal.ofReal (y - c)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.sub measurable_const)
  have hprod : (∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂(L.prod H)) =
      (∫⁻ x, ENNReal.ofReal (c - x) ∂L) + ∫⁻ y, ENNReal.ofReal (y - c) ∂H := by
    rw [lintegral_congr_ae heq]
    let u := fun x : ℝ => ENNReal.ofReal (c - x)
    let v := fun y : ℝ => ENNReal.ofReal (y - c)
    change (∫⁻ p, (u ∘ Prod.fst) p + (v ∘ Prod.snd) p ∂(L.prod H)) = _
    rw [lintegral_add_left (hfirst.comp measurable_fst) (v ∘ Prod.snd)]
    have hfst : (∫⁻ p, u p.1 ∂(L.prod H)) = ∫⁻ x, u x ∂L := by
      simpa only [Measure.map_fst_prod, measure_univ, one_smul] using
        (lintegral_map (μ := L.prod H) hfirst measurable_fst).symm
    have hsnd : (∫⁻ p, v p.2 ∂(L.prod H)) = ∫⁻ y, v y ∂H := by
      simpa only [Measure.map_snd_prod, measure_univ, one_smul] using
        (lintegral_map (μ := L.prod H) hsecond measurable_snd).symm
    exact congrArg₂ (· + ·) hfst hsnd
  unfold CostTransport.wassersteinCostCoupling
  apply le_antisymm
  · refine iInf_le_of_le π (iInf_le_of_le hπ ?_)
    change (∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂(C.map d + m • L.prod H)) ≤ _
    rw [lintegral_add_measure, lintegral_map hcost hd, ← Measure.coe_nnreal_smul,
      lintegral_smul_measure, hprod, smul_eq_mul]
    simpa only [d, sub_self, abs_zero, ENNReal.ofReal_zero, lintegral_zero, zero_add] using
      (le_refl ((m : ℝ≥0∞) * ((∫⁻ x, ENNReal.ofReal (c - x) ∂L) +
        ∫⁻ y, ENNReal.ofReal (y - c) ∂H)))
  · exact le_iInf fun γ => le_iInf fun hγ => ordered_excess_le_cost C L H m c hL hH γ hγ

end CostTransport
