/- GID: D5/S3/Quantum/Analysis/NullConeGravity/OscillatorFloorTail
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/OscillatorFloorTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite oscillator floor deficit and shifted tail bound for centered laws. -/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
Omega original.

A finite oscillator band supplies a square-root floor deficit. If a
centered real measurement law has this lower floor, its positive tail
and first absolute moment are controlled by the pairing-square budget.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped BigOperators

namespace D5.S3.Quantum.Analysis.NullConeGravity.OscillatorFloorTail

/-- Diagonal and real pairing magnitudes on a finite band. -/
structure Band where
  size : ℕ
  diagonal : Fin size → ℝ
  pairing : Fin size → ℝ

/-- Sum of the nonnegative differences between diagonal and oscillator energies. -/
noncomputable def floorDeficit (d : Band) : ℝ :=
  ∑ i, (d.diagonal i - Real.sqrt (d.diagonal i ^ 2 - d.pairing i ^ 2))

private theorem term_deficit {a b : ℝ} (ha : 0 < a) (hba : |b| ≤ a) :
    let r := Real.sqrt (a ^ 2 - b ^ 2)
    a - r = b ^ 2 / (a + r) ∧ 0 ≤ a - r ∧ a - r ≤ b ^ 2 / a := by
  dsimp only
  let r := Real.sqrt (a ^ 2 - b ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have harg : 0 ≤ a ^ 2 - b ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hba) (add_nonneg ha.le (abs_nonneg b))
    nlinarith only [h, sq_abs b]
  have hrsq : r ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt harg
  have hsum : 0 < a + r := add_pos_of_pos_of_nonneg ha hr0
  have hidentity : a - r = b ^ 2 / (a + r) := by
    apply (eq_div_iff hsum.ne').2
    nlinarith only [hrsq]
  have hbound : b ^ 2 / (a + r) ≤ b ^ 2 / a :=
    div_le_div_of_nonneg_left (sq_nonneg b) ha (le_add_of_nonneg_right hr0)
  exact ⟨hidentity, hidentity ▸ div_nonneg (sq_nonneg b) hsum.le,
    hidentity ▸ hbound⟩

private theorem centered_law_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (S : ℝ) (hS : 0 ≤ S) (hint : Integrable (fun x : ℝ => x) μ)
    (hcenter : ∫ x, x ∂μ = 0) (hfloor : ∀ᵐ x ∂μ, -S ≤ x) :
    (∫ x, |x| ∂μ) ≤ 2 * S ∧
      ∀ ε : ℝ, 0 < ε → (ε + S) * μ.real {x | ε ≤ x} ≤ S := by
  have hshift : Integrable (fun x : ℝ => x + S) μ :=
    hint.add (integrable_const S)
  have hmean : ∫ x, (x + S) ∂μ = S := by
    rw [integral_add hint (integrable_const S), hcenter]
    simp
  constructor
  · have hmajor : ∀ᵐ x ∂μ, |x| ≤ x + 2 * S := by
      filter_upwards [hfloor] with x hx
      exact abs_le'.2 ⟨by linarith, by linarith⟩
    calc
      (∫ x, |x| ∂μ) ≤ ∫ x, (x + 2 * S) ∂μ :=
        integral_mono_ae hint.abs (hint.add (integrable_const _)) hmajor
      _ = 2 * S := by
        rw [integral_add hint (integrable_const _), hcenter]
        simp
  · intro ε _
    have hpos : 0 ≤ᵐ[μ] (fun x : ℝ => x + S) := by
      filter_upwards [hfloor] with x hx
      show 0 ≤ x + S
      linarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hpos hshift (ε + S)
    have hset : {x : ℝ | ε + S ≤ x + S} = {x | ε ≤ x} := by
      ext x
      simp
    rw [hmean, hset] at hmarkov
    exact hmarkov

/-- Exact finite deficit, its pairing-square bound and the induced bounds on
any centered probability law with the supplied lower floor. -/
theorem oscillator_floor_tail :
    let observe := floorDeficit
    ∀ d : Band, ∀ lower : ℝ, 0 < lower →
      (∀ i, lower ≤ d.diagonal i) → (∀ i, |d.pairing i| ≤ d.diagonal i) →
      let S := observe d
      S = ∑ i, d.pairing i ^ 2 /
        (d.diagonal i + Real.sqrt (d.diagonal i ^ 2 - d.pairing i ^ 2)) ∧
      0 ≤ S ∧ S ≤ (∑ i, d.pairing i ^ 2) / lower ∧
      ∀ μ : Measure ℝ, ∀ [IsProbabilityMeasure μ],
        Integrable (fun x : ℝ => x) μ → (∫ x, x ∂μ) = 0 →
        (∀ᵐ x ∂μ, -S ≤ x) →
        (∫ x, |x| ∂μ) ≤ 2 * S ∧
          ∀ ε : ℝ, 0 < ε → (ε + S) * μ.real {x | ε ≤ x} ≤ S := by
  dsimp only
  intro d lower hlower hdiag hstable
  have hterm (i : Fin d.size) :=
    term_deficit (hlower.trans_le (hdiag i)) (hstable i)
  have hnonneg : 0 ≤ floorDeficit d :=
    Finset.sum_nonneg (fun i _ => (hterm i).2.1)
  refine ⟨?_, hnonneg, ?_, ?_⟩
  · unfold floorDeficit
    exact Finset.sum_congr rfl (fun i _ => (hterm i).1)
  · unfold floorDeficit
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ => (hterm i).2.2.trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hlower (hdiag i)))
  · intro μ hμ hint hcenter hfloor
    exact centered_law_bounds μ (floorDeficit d) hnonneg hint hcenter hfloor

end D5.S3.Quantum.Analysis.NullConeGravity.OscillatorFloorTail
