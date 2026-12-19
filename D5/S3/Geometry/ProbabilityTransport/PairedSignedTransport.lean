/- GID: D5/S3/Geometry/ProbabilityTransport/PairedSignedTransport
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/PairedSignedTransport
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Paired tests on a common coupling transport signed profiles with arbitrary mean. -/

import D5.S3.Geometry.ProbabilityTransport.CompactSignedProfileTransfer

/-! # Paired test bounds for bounded signed transport -/

namespace CostTransport.PairedSignedTransport

open CostTransport.CompactSignedProfileTransfer (transfer_weight)
open MeasureTheory Set Filter
open scoped NNReal

private theorem integrable_bounded_mul {T : Type*} [MeasurableSpace T] {R : Measure T}
    {Δ : ℝ≥0} {u v : T → ℝ} (hu : Measurable u) (hv : Integrable v R)
    (hb : ∀ᵐ x ∂R, |u x| ≤ Δ) : Integrable (fun x => u x * v x) R :=
  hv.bdd_mul hu.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)

/-- A single signed target profile preserves mean and controls paired tests. -/
theorem exists_paired_signed_transport {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (π : Measure (X × Y))
    (P : Measure X) (Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hπ : CostTransport.IsCoupling π P Q) (h : X → ℝ) (hm : Measurable h)
    (Δ : ℝ≥0) (hcap : ∀ᵐ x ∂P, |h x| ≤ Δ) :
    ∃ k : Y → ℝ, Measurable k ∧ (∀ᵐ y ∂Q, |k y| ≤ Δ) ∧
      (∫ y, k y ∂Q) = (∫ x, h x ∂P) ∧
      (∫ y, max (k y) 0 ∂Q) ≤ (∫ x, max (h x) 0 ∂P) ∧
      (∫ y, max (-k y) 0 ∂Q) ≤ (∫ x, max (-h x) 0 ∂P) ∧
      ∀ (f : X → ℝ) (g : Y → ℝ), Measurable f → Measurable g →
        Integrable f P → Integrable g Q →
        |(∫ x, h x * f x ∂P) - ∫ y, k y * g y ∂Q| ≤
          ∫ z : X × Y, |h z.1| * |f z.1 - g z.2| ∂π := by
  let hp : X → ℝ := fun x => max (h x) 0
  let hn : X → ℝ := fun x => max (-h x) 0
  have hmp : Measurable hp := hm.max measurable_const
  have hmn : Measurable hn := hm.neg.max measurable_const
  have posBound : ∀ᵐ x ∂P, (↑(0 : ℝ≥0) : ℝ) ≤ hp x ∧ hp x ≤ Δ := by
    filter_upwards [hcap] with x hx
    exact ⟨le_max_right _ _, max_le ((le_abs_self _).trans hx) Δ.coe_nonneg⟩
  have negBound : ∀ᵐ x ∂P, (↑(0 : ℝ≥0) : ℝ) ≤ hn x ∧ hn x ≤ Δ := by
    filter_upwards [hcap] with x hx
    exact ⟨le_max_right _ _, max_le ((neg_le_abs _).trans hx) Δ.coe_nonneg⟩
  obtain ⟨p, hmp', hpBound, hpMean, hpPull⟩ := transfer_weight π P Q hπ hp hmp posBound
  obtain ⟨n, hmn', hnBound, hnMean, hnPull⟩ := transfer_weight π P Q hπ hn hmn negBound
  let k : Y → ℝ := fun y => p y - n y
  have hk : Measurable k := hmp'.sub hmn'
  have hpInt : Integrable p Q := Integrable.of_bound hmp'.aestronglyMeasurable Δ (by
    filter_upwards [hpBound] with y hy
    simpa [Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2)
  have hnInt : Integrable n Q := Integrable.of_bound hmn'.aestronglyMeasurable Δ (by
    filter_upwards [hnBound] with y hy
    simpa [Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2)
  have hpSrc : Integrable hp P := Integrable.of_bound hmp.aestronglyMeasurable Δ (by
    filter_upwards [posBound] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  have hnSrc : Integrable hn P := Integrable.of_bound hmn.aestronglyMeasurable Δ (by
    filter_upwards [negBound] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  have split (x : X) : hp x - hn x = h x := by
    simpa only [hp, hn, posPart_def, negPart_def] using posPart_sub_negPart (h x)
  refine ⟨k, hk, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hpBound, hnBound] with y hyP hyN
    change |p y - n y| ≤ (Δ : ℝ)
    have hp0 : 0 ≤ p y := hyP.1
    have hn0 : 0 ≤ n y := hyN.1
    exact abs_le.mpr ⟨by linarith [hyN.2], by linarith [hyP.2]⟩
  · change (∫ y, p y - n y ∂Q) = _
    rw [integral_sub hpInt hnInt, hpMean, hnMean, ← integral_sub hpSrc hnSrc]
    simp only [split]
  · rw [← hpMean]
    apply integral_mono_ae ((hpInt.sub hnInt).sup (integrable_const 0)) hpInt
    filter_upwards [hpBound, hnBound] with y hyP hyN
    exact max_le (sub_le_self _ hyN.1) hyP.1
  · rw [← hnMean]
    apply integral_mono_ae ((hpInt.sub hnInt).neg.sup (integrable_const 0)) hnInt
    filter_upwards [hpBound, hnBound] with y hyP hyN
    change max (-(p y - n y)) 0 ≤ n y
    have hp0 : 0 ≤ p y := hyP.1
    exact max_le (by linarith) hyN.1
  · intro f g hf hg hfi hgi
    have hgπ : Integrable (fun z : X × Y => g z.2) π := by
      apply (integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable).1
      rwa [hπ.2]
    have hfπ : Integrable (fun z : X × Y => f z.1) π := by
      apply (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).1
      rwa [hπ.1]
    have liftBound {u : X → ℝ} (hu : Measurable u)
        (hb : ∀ᵐ x ∂P, |u x| ≤ Δ) : ∀ᵐ z : X × Y ∂π, |u z.1| ≤ Δ := by
      apply (ae_map_iff measurable_fst.aemeasurable
        (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const)).mp
      rwa [hπ.1]
    have hpp := liftBound hmp (posBound.mono fun x hx => by
      rw [abs_of_nonneg hx.1]; exact hx.2)
    have hnp := liftBound hmn (negBound.mono fun x hx => by
      rw [abs_of_nonneg hx.1]; exact hx.2)
    have hpG := integrable_bounded_mul hmp' hgi (hpBound.mono fun y hy => by
      rw [abs_of_nonneg hy.1]; exact hy.2)
    have hnG := integrable_bounded_mul hmn' hgi (hnBound.mono fun y hy => by
      rw [abs_of_nonneg hy.1]; exact hy.2)
    have hpπ : Integrable (fun z : X × Y => hp z.1 * g z.2) π := integrable_bounded_mul (hmp.comp measurable_fst) hgπ hpp
    have hnπ : Integrable (fun z : X × Y => hn z.1 * g z.2) π := integrable_bounded_mul (hmn.comp measurable_fst) hgπ hnp
    have ht : (∫ y, k y * g y ∂Q) = ∫ z : X × Y, h z.1 * g z.2 ∂π := by
      simp only [k, sub_mul]
      rw [integral_sub hpG hnG, hpPull g hg, hnPull g hg, ← integral_sub hpπ hnπ]
      simp only [← sub_mul, split]
    have hs : (∫ x, h x * f x ∂P) = ∫ z : X × Y, h z.1 * f z.1 ∂π := by
      rw [← hπ.1]
      exact integral_map measurable_fst.aemeasurable (hm.mul hf).aestronglyMeasurable
    have hhπ := liftBound hm hcap
    have hhf : Integrable (fun z : X × Y => h z.1 * f z.1) π := integrable_bounded_mul (hm.comp measurable_fst) hfπ hhπ
    have hhg : Integrable (fun z : X × Y => h z.1 * g z.2) π := integrable_bounded_mul (hm.comp measurable_fst) hgπ hhπ
    rw [hs, ht, ← integral_sub hhf hhg]
    simp_rw [← mul_sub]
    simpa only [abs_mul] using
      (abs_integral_le_integral_abs (f := fun z : X × Y => h z.1 * (f z.1 - g z.2)) (μ := π))

end CostTransport.PairedSignedTransport
