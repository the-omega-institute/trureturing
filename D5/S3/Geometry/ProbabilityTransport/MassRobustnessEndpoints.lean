/- GID: D5/S3/Geometry/ProbabilityTransport/MassRobustnessEndpoints
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/MassRobustnessEndpoints
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Six support points suffice for the exact ordinary-mass slope fit for two thresholds. -/

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Finite certificate for fitting a hinge difference on a positive compact support -/

namespace CostTransport.MassRobustnessEndpoints

open MeasureTheory Set

noncomputable section

private theorem ae_bound_iff_support_bound (Q : Measure ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (d : ℝ) :
    (∀ᵐ w ∂Q, |f w| ≤ d) ↔ (∀ w ∈ Q.support, |f w| ≤ d) := by
  constructor
  · intro h
    exact Q.support_subset_of_isClosed (isClosed_le hf.abs continuous_const) h
  · intro h
    filter_upwards [Q.support_mem_ae] with w hw
    exact h w hw

private theorem affine_bound_of_endpoints {K : Set ℝ} (hK : IsCompact K)
    {a b d w : ℝ} (hw : w ∈ K)
    (hL : |a * sInf K + b| ≤ d) (hR : |a * sSup K + b| ≤ d) :
    |a * w + b| ≤ d := by
  have hLower := csInf_le hK.bddBelow hw
  have hUpper := le_csSup hK.bddAbove hw
  rw [abs_le] at hL hR ⊢
  rcases le_total 0 a with ha | ha
  · have h1 := mul_le_mul_of_nonneg_left hLower ha
    have h2 := mul_le_mul_of_nonneg_left hUpper ha
    exact ⟨by linarith [hL.1], by linarith [hR.2]⟩
  · have h1 := mul_le_mul_of_nonpos_left hLower ha
    have h2 := mul_le_mul_of_nonpos_left hUpper ha
    exact ⟨by linarith [hR.1], by linarith [hL.2]⟩

private def endpoints (K : Set ℝ) : Finset ℝ := by
  classical
  exact if K.Nonempty then {sInf K, sSup K} else ∅

private theorem endpoints_card (K : Set ℝ) : (endpoints K).card ≤ 2 := by
  classical
  unfold endpoints
  split
  · exact Finset.card_insert_le _ _
  · simp

private theorem endpoints_subset {K : Set ℝ} (hK : IsCompact K) :
    (↑(endpoints K) : Set ℝ) ⊆ K := by
  classical
  intro x hx
  change x ∈ endpoints K at hx
  by_cases hn : K.Nonempty
  · simp [endpoints, hn] at hx
    rcases hx with rfl | rfl
    · exact hK.sInf_mem hn
    · exact hK.sSup_mem hn
  · simp [endpoints, hn] at hx

private theorem piece_bound {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ}
    {a b d : ℝ} (haff : ∀ w ∈ K, f w = a * w + b)
    (he : ∀ w ∈ endpoints K, |f w| ≤ d) : ∀ w ∈ K, |f w| ≤ d := by
  classical
  intro w hw
  have hn : K.Nonempty := ⟨w, hw⟩
  have hl := he (sInf K) (by simp [endpoints, hn])
  have hr := he (sSup K) (by simp [endpoints, hn])
  rw [haff _ (hK.sInf_mem hn)] at hl
  rw [haff _ (hK.sSup_mem hn)] at hr
  rw [haff _ hw]
  exact affine_bound_of_endpoints hK hw hl hr

private theorem support_endpoints_fit (Q : Measure ℝ) {c s : ℝ} (hQ : ∀ᵐ w ∂Q, w ∈ Icc c s)
    (q t : ℝ) :
    ∃ E : Finset ℝ, E.card ≤ 6 ∧ (↑E : Set ℝ) ⊆ Q.support ∧
      ∀ d pivot : ℝ, (∀ᵐ w ∂Q, |max (w-q) 0 - max (w-t) 0 - pivot*w| ≤ d) ↔
        (∀ w ∈ E, |max (w-q) 0 - max (w-t) 0 - pivot*w| ≤ d) := by
  classical
  let K := Q.support
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Q.support_subset_of_isClosed isClosed_Icc hQ)
  let A := K ∩ Iic (min q t)
  let B := K ∩ Icc (min q t) (max q t)
  let C := K ∩ Ici (max q t)
  have hA : IsCompact A := hK.inter_right isClosed_Iic
  have hB : IsCompact B := hK.inter_right isClosed_Icc
  have hC : IsCompact C := hK.inter_right isClosed_Ici
  let E := endpoints A ∪ endpoints B ∪ endpoints C
  have hE : (↑E : Set ℝ) ⊆ K := by
    intro x hx
    change x ∈ endpoints A ∪ endpoints B ∪ endpoints C at hx
    simp only [Finset.mem_union] at hx
    rcases hx with (h | h) | h
    · exact (endpoints_subset hA h).1
    · exact (endpoints_subset hB h).1
    · exact (endpoints_subset hC h).1
  have hcard : E.card ≤ 6 := by
    have ha := endpoints_card A
    have hb := endpoints_card B
    have hc := endpoints_card C
    have hab := Finset.card_union_le (endpoints A) (endpoints B)
    have habc := Finset.card_union_le (endpoints A ∪ endpoints B) (endpoints C)
    dsimp [E]
    omega
  refine ⟨E, hcard, hE, ?_⟩
  intro d pivot
  let f (w : ℝ) := max (w-q) 0 - max (w-t) 0 - pivot*w
  have hf : Continuous f := by dsimp [f]; fun_prop
  change (∀ᵐ w ∂Q, |f w| ≤ d) ↔ (∀ w ∈ E, |f w| ≤ d)
  rw [ae_bound_iff_support_bound Q hf d]
  constructor
  · intro h w hw
    exact h w (hE hw)
  · intro h
    have ha : ∀ w ∈ A, |f w| ≤ d := by
      apply piece_bound hA (a := -pivot) (b := 0)
      · intro w hw
        have hq : w ≤ q := hw.2.trans (min_le_left q t)
        have ht : w ≤ t := hw.2.trans (min_le_right q t)
        simp [f, max_eq_right (sub_nonpos.mpr hq), max_eq_right (sub_nonpos.mpr ht)]
      · intro w hw
        exact h w (by simp only [E, Finset.mem_union]; exact Or.inl (Or.inl hw))
    have hb : ∀ w ∈ B, |f w| ≤ d := by
      have h' : ∀ w ∈ endpoints B, |f w| ≤ d := by
        intro w hw
        exact h w (by simp only [E, Finset.mem_union]; exact Or.inl (Or.inr hw))
      rcases le_total q t with hqt | htq
      · apply piece_bound hB (a := 1-pivot) (b := -q) _ h'
        intro w hw
        have hq : q ≤ w := by simpa [min_eq_left hqt] using hw.2.1
        have ht : w ≤ t := by simpa [max_eq_right hqt] using hw.2.2
        dsimp [f]
        rw [max_eq_left (sub_nonneg.mpr hq), max_eq_right (sub_nonpos.mpr ht)]
        linarith
      · apply piece_bound hB (a := -1-pivot) (b := t) _ h'
        intro w hw
        have ht : t ≤ w := by simpa [min_eq_right htq] using hw.2.1
        have hq : w ≤ q := by simpa [max_eq_left htq] using hw.2.2
        dsimp [f]
        rw [max_eq_right (sub_nonpos.mpr hq), max_eq_left (sub_nonneg.mpr ht)]
        linarith
    have hc : ∀ w ∈ C, |f w| ≤ d := by
      apply piece_bound hC (a := -pivot) (b := t-q)
      · intro w hw
        have hq : q ≤ w := (le_max_left q t).trans hw.2
        have ht : t ≤ w := (le_max_right q t).trans hw.2
        dsimp [f]
        rw [max_eq_left (sub_nonneg.mpr hq), max_eq_left (sub_nonneg.mpr ht)]
        linarith
      · intro w hw
        exact h w (by simp only [E, Finset.mem_union]; exact Or.inr hw)
    intro w hw
    by_cases h₁ : w ≤ min q t
    · exact ha w ⟨hw, h₁⟩
    by_cases h₂ : max q t ≤ w
    · exact hc w ⟨hw, h₂⟩
    exact hb w ⟨hw, le_of_not_ge h₁, le_of_not_ge h₂⟩

private theorem fit_iff_pairwise (E : Finset ℝ) {f : ℝ → ℝ} {d : ℝ}
    (hp : ∀ x ∈ E, 0 < x) :
    (∃ pivot : ℝ, ∀ w ∈ E, |f w - pivot*w| ≤ d) ↔
      ∀ x ∈ E, ∀ y ∈ E, |y * f x - x * f y| ≤ d * (x+y) := by
  classical
  have pointwise (w : ℝ) (hw : w ∈ E) (pivot : ℝ) :
      |f w-pivot*w| ≤ d ↔ (f w-d)/w ≤ pivot ∧ pivot ≤ (f w+d)/w := by
    rw [abs_le, div_le_iff₀ (hp w hw), le_div_iff₀ (hp w hw)]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have pair (x y : ℝ) (hx : x ∈ E) (hy : y ∈ E) :
      (f x-d)/x ≤ (f y+d)/y ↔ y * f x - x * f y ≤ d*(x+y) := by
    rw [div_le_div_iff₀ (hp x hx) (hp y hy)]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨pivot,h⟩ x hx y hy
    have hx' := (pointwise x hx pivot).mp (h x hx)
    have hy' := (pointwise y hy pivot).mp (h y hy)
    have hp₁ := (pair x y hx hy).mp (hx'.1.trans hy'.2)
    have hp₂ := (pair y x hy hx).mp (hy'.1.trans hx'.2)
    rw [abs_le]
    exact ⟨by linarith, hp₁⟩
  · intro h
    by_cases he : E.Nonempty
    · obtain ⟨m,hm,hmax⟩ := E.exists_max_image (fun x => (f x-d)/x) he
      refine ⟨(f m-d)/m, fun w hw => (pointwise w hw _).mpr ⟨hmax w hw, ?_⟩⟩
      exact (pair m w hm hw).mpr (le_of_abs_le (h m hm w hw))
    · refine ⟨0, fun w hw => ?_⟩
      exact (he ⟨w,hw⟩).elim

/-- At most six support points suffice for all tolerances in the slope fit for a fixed
pair of hinge thresholds. The condition on the points is independent of the slope. -/
theorem ae_hinge_fit_iff_endpoint_pairs (Q : Measure ℝ) {c s : ℝ} (hc : 0 < c)
    (hQ : ∀ᵐ w ∂Q, w ∈ Icc c s) (q t : ℝ) :
    let F (w : ℝ) := max (w-q) 0 - max (w-t) 0
    ∃ E : Finset ℝ, E.card ≤ 6 ∧ (↑E : Set ℝ) ⊆ Q.support ∧
      ∀ d : ℝ, (∃ pivot : ℝ, ∀ᵐ w ∂Q, |F w - pivot*w| ≤ d) ↔
        ∀ x ∈ E, ∀ y ∈ E, |y * F x - x * F y| ≤ d * (x+y) := by
  dsimp only
  obtain ⟨E, hcard, hE, h⟩ := support_endpoints_fit Q hQ q t
  refine ⟨E, hcard, hE, fun d => ?_⟩
  have hpos (w : ℝ) (hw : w ∈ E) : 0 < w :=
    hc.trans_le ((Q.support_subset_of_isClosed isClosed_Icc hQ (hE hw)).1)
  simp_rw [h d]
  exact fit_iff_pairwise E hpos

end

end CostTransport.MassRobustnessEndpoints
