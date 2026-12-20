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

private theorem transport_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (π : Measure (X × Y))
    (P : Measure X) (Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hπ : CostTransport.IsCoupling π P Q) (h : X → ℝ) (hm : Measurable h)
    (Δ : ℝ≥0) (hcap : ∀ᵐ x ∂P, |h x| ≤ Δ) :
    ∃ k : Y → ℝ, Measurable k ∧ (∀ᵐ y ∂Q, |k y| ≤ Δ) ∧
      (∫ y, k y ∂Q) = (∫ x, h x ∂P) ∧
      (∫ y, max (k y) 0 ∂Q) ≤ (∫ x, max (h x) 0 ∂P) ∧
      (∫ y, max (-k y) 0 ∂Q) ≤ (∫ x, max (-h x) 0 ∂P) ∧
      (∀ g : Y → ℝ, Measurable g → Integrable g Q →
        (∫ y, k y * g y ∂Q) = ∫ z : X × Y, h z.1 * g z.2 ∂π) ∧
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
  have liftBound {u : X → ℝ} (hu : Measurable u)
      (hb : ∀ᵐ x ∂P, |u x| ≤ Δ) : ∀ᵐ z : X × Y ∂π, |u z.1| ≤ Δ := by
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const)).mp
    rwa [hπ.1]
  have liftTarget {g : Y → ℝ} (hg : Measurable g) (hgi : Integrable g Q) :
      Integrable (fun z : X × Y => g z.2) π := by
    apply (integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable).1
    rwa [hπ.2]
  have targetIntegral (g : Y → ℝ) (hg : Measurable g) (hgi : Integrable g Q) :
      (∫ y, k y * g y ∂Q) = ∫ z : X × Y, h z.1 * g z.2 ∂π := by
    have hgπ := liftTarget hg hgi
    have hpp := liftBound hmp (posBound.mono fun x hx => by
      rw [abs_of_nonneg hx.1]
      exact hx.2)
    have hnp := liftBound hmn (negBound.mono fun x hx => by
      rw [abs_of_nonneg hx.1]
      exact hx.2)
    have hpG := integrable_bounded_mul hmp' hgi (hpBound.mono fun y hy => by
      rw [abs_of_nonneg hy.1]
      exact hy.2)
    have hnG := integrable_bounded_mul hmn' hgi (hnBound.mono fun y hy => by
      rw [abs_of_nonneg hy.1]
      exact hy.2)
    have hpπ : Integrable (fun z : X × Y => hp z.1 * g z.2) π := integrable_bounded_mul (hmp.comp measurable_fst) hgπ hpp
    have hnπ : Integrable (fun z : X × Y => hn z.1 * g z.2) π := integrable_bounded_mul (hmn.comp measurable_fst) hgπ hnp
    simp only [k, sub_mul]
    rw [integral_sub hpG hnG, hpPull g hg, hnPull g hg, ← integral_sub hpπ hnπ]
    simp only [← sub_mul, split]
  refine ⟨k, hk, ?_, ?_, ?_, ?_, targetIntegral, ?_⟩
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
    have hgπ := liftTarget hg hgi
    have hfπ : Integrable (fun z : X × Y => f z.1) π := by
      apply (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).1
      rwa [hπ.1]
    have hs : (∫ x, h x * f x ∂P) = ∫ z : X × Y, h z.1 * f z.1 ∂π := by
      rw [← hπ.1]
      exact integral_map measurable_fst.aemeasurable (hm.mul hf).aestronglyMeasurable
    have hhπ := liftBound hm hcap
    have hhf : Integrable (fun z : X × Y => h z.1 * f z.1) π := integrable_bounded_mul (hm.comp measurable_fst) hfπ hhπ
    have hhg : Integrable (fun z : X × Y => h z.1 * g z.2) π := integrable_bounded_mul (hm.comp measurable_fst) hgπ hhπ
    rw [hs, targetIntegral g hg hgi, ← integral_sub hhf hhg]
    simp_rw [← mul_sub]
    simpa only [abs_mul] using
      (abs_integral_le_integral_abs (f := fun z : X × Y => h z.1 * (f z.1 - g z.2)) (μ := π))

/-- A single signed target profile preserves mean and controls paired tests. -/
theorem exists_paired_signed_transport {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (π : Measure (X × Y)) (P : Measure X)
    (Q : Measure Y) [IsFiniteMeasure P] (hπ : CostTransport.IsCoupling π P Q)
    (h : X → ℝ) (hm : AEMeasurable h P) (Δ : ℝ≥0) (hcap : ∀ᵐ x ∂P, |h x| ≤ Δ) :
    ∃ k : Y → ℝ, Measurable k ∧ (∀ᵐ y ∂Q, |k y| ≤ Δ) ∧
      (∫ y, k y ∂Q) = (∫ x, h x ∂P) ∧
      (∫ y, max (k y) 0 ∂Q) ≤ (∫ x, max (h x) 0 ∂P) ∧
      (∫ y, max (-k y) 0 ∂Q) ≤ (∫ x, max (-h x) 0 ∂P) ∧
      (∀ g : Y → ℝ, Integrable g Q →
        (∫ y, k y * g y ∂Q) = ∫ z : X × Y, h z.1 * g z.2 ∂π) ∧
      ∀ (f : X → ℝ) (g : Y → ℝ), Integrable f P → Integrable g Q →
        |(∫ x, h x * f x ∂P) - ∫ y, k y * g y ∂Q| ≤
          ∫ z : X × Y, |h z.1| * |f z.1 - g z.2| ∂π := by
  have : IsFiniteMeasure (π.map Prod.fst) := hπ.1.symm ▸ inferInstanceAs (IsFiniteMeasure P)
  have : IsFiniteMeasure π := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  have : IsFiniteMeasure Q := hπ.2 ▸ inferInstanceAs (IsFiniteMeasure (π.map Prod.snd))
  let h₀ := hm.mk h
  have hh : h =ᵐ[P] h₀ := hm.ae_eq_mk
  have hhπ : (fun z : X × Y => h z.1) =ᵐ[π] fun z => h₀ z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (p := fun x => h x = h₀ x) (hπ.1.symm ▸ hh)
  have hcap₀ : ∀ᵐ x ∂P, |h₀ x| ≤ Δ := by
    filter_upwards [hh, hcap] with x hx hb
    rwa [← hx]
  obtain ⟨k, hk, hkcap, hmean, hpos, hneg, ht, htest⟩ :=
    transport_measurable π P Q hπ h₀ hm.measurable_mk Δ hcap₀
  refine ⟨k, hk, hkcap, hmean.trans (integral_congr_ae hh.symm), ?_, ?_, ?_, ?_⟩
  · have he : (∫ x, max (h x) 0 ∂P) = ∫ x, max (h₀ x) 0 ∂P :=
      integral_congr_ae (hh.mono fun x hx => by simp only [hx])
    rw [he]
    exact hpos
  · have he : (∫ x, max (-h x) 0 ∂P) = ∫ x, max (-h₀ x) 0 ∂P :=
      integral_congr_ae (hh.mono fun x hx => by simp only [hx])
    rw [he]
    exact hneg
  · intro g hgi
    let g₀ := hgi.aestronglyMeasurable.mk g
    have hg : g =ᵐ[Q] g₀ := hgi.aestronglyMeasurable.ae_eq_mk
    have hgπ : (fun z : X × Y => g z.2) =ᵐ[π] fun z => g₀ z.2 :=
      ae_of_ae_map measurable_snd.aemeasurable (p := fun y => g y = g₀ y) (hπ.2.symm ▸ hg)
    have he : (∫ y, k y * g y ∂Q) = ∫ y, k y * g₀ y ∂Q :=
      integral_congr_ae (hg.mono fun y hy => by simp only [hy])
    have heπ : (∫ z : X × Y, h z.1 * g z.2 ∂π) = ∫ z : X × Y, h₀ z.1 * g₀ z.2 ∂π :=
      integral_congr_ae (by filter_upwards [hhπ, hgπ] with z hz hw; rw [hz, hw])
    rw [he, heπ]
    exact ht g₀ hgi.aestronglyMeasurable.measurable_mk (hgi.congr hg)
  · intro f g hfi hgi
    let f₀ := hfi.aestronglyMeasurable.mk f
    let g₀ := hgi.aestronglyMeasurable.mk g
    have hf : f =ᵐ[P] f₀ := hfi.aestronglyMeasurable.ae_eq_mk
    have hg : g =ᵐ[Q] g₀ := hgi.aestronglyMeasurable.ae_eq_mk
    have hfπ : (fun z : X × Y => f z.1) =ᵐ[π] fun z => f₀ z.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (p := fun x => f x = f₀ x) (hπ.1.symm ▸ hf)
    have hgπ : (fun z : X × Y => g z.2) =ᵐ[π] fun z => g₀ z.2 :=
      ae_of_ae_map measurable_snd.aemeasurable (p := fun y => g y = g₀ y) (hπ.2.symm ▸ hg)
    have heP : (∫ x, h x * f x ∂P) = ∫ x, h₀ x * f₀ x ∂P :=
      integral_congr_ae (by filter_upwards [hh, hf] with x hx hf'; rw [hx, hf'])
    have heQ : (∫ y, k y * g y ∂Q) = ∫ y, k y * g₀ y ∂Q :=
      integral_congr_ae (hg.mono fun y hy => by simp only [hy])
    have heπ : (∫ z : X × Y, |h z.1| * |f z.1 - g z.2| ∂π) =
        ∫ z : X × Y, |h₀ z.1| * |f₀ z.1 - g₀ z.2| ∂π :=
      integral_congr_ae (by filter_upwards [hhπ, hfπ, hgπ] with z hz hf' hg'; rw [hz, hf', hg'])
    rw [heP, heQ, heπ]
    exact htest f₀ g₀ hfi.aestronglyMeasurable.measurable_mk
      hgi.aestronglyMeasurable.measurable_mk (hfi.congr hf) (hgi.congr hg)

end CostTransport.PairedSignedTransport
