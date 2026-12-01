module

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quantitative three-node chord gap for a uniform negative second derivative. -/

set_option autoImplicit false

namespace D5.S3.Arith.Robin.PriceRecord.QuantitativeChordGap

open Set Filter
open scoped Topology

/-- Negative curvature forces a minimum gap above the chord through the outer
nodes, in a form that retains all three spacings. -/
public theorem chord_gap_of_deriv2_le {f : ℝ → ℝ} {a b c μ : ℝ} (hab : a < b) (hbc : b < c)
    (hf : ∀ x ∈ Icc a c, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Ioo a c, DifferentiableAt ℝ (deriv f) x)
    (hμ : ∀ x ∈ Ioo a c, deriv (deriv f) x ≤ -μ) :
    (c - b) * f a + (b - a) * f c + (μ / 2) * (c - a) * (b - a) * (c - b)
      ≤ (c - a) * f b := by
  let g (x : ℝ) := f x + (μ / 2) * x ^ 2
  have hgap : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  have hg (x : ℝ) (hx : x ∈ Icc a c) : HasDerivAt g (deriv f x + μ * x) x := by
    have h := (hf x hx).hasDerivAt.add ((hasDerivAt_pow 2 x).const_mul (μ / 2))
    convert h using 1
    ring
  have hg' (x : ℝ) (hx : x ∈ Ioo a c) :
      HasDerivAt (deriv g) (deriv (deriv f) x + μ) x := by
    have heq : deriv g =ᶠ[𝓝 x] (fun t => deriv f t + μ * t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact (hg t ⟨ht.1.le, ht.2.le⟩).deriv
    have h := (hf' x hx).hasDerivAt.add (hasDerivAt_const_mul (x := x) μ)
    exact h.congr_of_eventuallyEq heq
  have hconcave : ConcaveOn ℝ (Icc a c) g := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc a c)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hg x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hg' x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      change deriv (deriv g) x ≤ 0
      rw [(hg' x hx).deriv]
      linarith only [hμ x hx]
  have hleft : a ∈ Icc a c := ⟨le_rfl, (hab.trans hbc).le⟩
  have hright : c ∈ Icc a c := ⟨(hab.trans hbc).le, le_rfl⟩
  have hwa : 0 ≤ (c - b) / (c - a) := div_nonneg (sub_nonneg.mpr hbc.le) hgap.le
  have hwc : 0 ≤ (b - a) / (c - a) := div_nonneg (sub_nonneg.mpr hab.le) hgap.le
  have hweights : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by
    rw [← add_div, show c - b + (b - a) = c - a by ring, div_self hgap.ne']
  have hcomb : (c - b) / (c - a) * a + (b - a) / (c - a) * c = b := by
    field_simp [hgap.ne']
    ring
  have h := hconcave.2 hleft hright hwa hwc hweights
  simp only [smul_eq_mul] at h
  rw [hcomb] at h
  have hscaled : (c - b) * g a + (b - a) * g c ≤ (c - a) * g b := by
    have he : ((c - b) / (c - a) * g a + (b - a) / (c - a) * g c) * (c - a) =
        (c - b) * g a + (b - a) * g c := by
      field_simp [hgap.ne']
    simpa only [he, mul_comm (g b)] using mul_le_mul_of_nonneg_right h hgap.le
  have hidentity : (c - b) * a ^ 2 + (b - a) * c ^ 2 - (c - a) * b ^ 2 =
      (c - a) * (b - a) * (c - b) := by ring
  calc
    _ = (c - b) * g a + (b - a) * g c - (c - a) * ((μ / 2) * b ^ 2) := by
      rw [show (μ / 2) * (c - a) * (b - a) * (c - b) =
        (μ / 2) * ((c - a) * (b - a) * (c - b)) by ring, ← hidentity]
      dsimp only [g]
      ring
    _ ≤ (c - a) * g b - (c - a) * ((μ / 2) * b ^ 2) := sub_le_sub_right hscaled _
    _ = _ := by dsimp only [g]; ring

end D5.S3.Arith.Robin.PriceRecord.QuantitativeChordGap
