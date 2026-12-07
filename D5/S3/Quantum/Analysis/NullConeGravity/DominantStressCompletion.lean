/- GID: D5/S3/Quantum/Analysis/NullConeGravity/DominantStressCompletion
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/DominantStressCompletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp common density for a prescribed zero-flux stress difference. -/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pointwise causal energy flux of zero-current stresses. -/

@[expose] public section

open scoped BigOperators
open Matrix

set_option autoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.DominantStressCompletion

/-- In units with light speed one, the time component is `density * time`.
The sign of the spatial flux does not affect its squared length. -/
def mapsFuture {I : Type*} [Fintype I] (density : ℝ) (stress : Matrix I I ℝ) : Prop :=
  ∀ (time : ℝ) (velocity : I → ℝ), 0 ≤ time → (∑ i, velocity i ^ 2) ≤ time ^ 2 →
    0 ≤ density * time ∧ (∑ i, (stress *ᵥ velocity) i ^ 2) ≤ (density * time) ^ 2

private theorem directional_iff {I : Type*} [Fintype I] (density : ℝ)
    (stress : Matrix I I ℝ) :
    mapsFuture density stress ↔ 0 ≤ density ∧
      ∀ velocity : I → ℝ,
        (∑ i, (stress *ᵥ velocity) i ^ 2) ≤ density ^ 2 * ∑ i, velocity i ^ 2 := by
  constructor
  · intro causal
    have h₀ := (causal 1 0 zero_le_one (by simp)).1
    refine ⟨by simpa using h₀, ?_⟩
    intro velocity
    let q := ∑ i, velocity i ^ 2
    have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq
    have h := (causal (Real.sqrt q) velocity (Real.sqrt_nonneg q) ht.ge).2
    simpa only [mul_pow, ht] using h
  · rintro ⟨hden, h⟩ time velocity ht hv
    refine ⟨mul_nonneg hden ht, (h velocity).trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

/-- A prescribed difference of two symmetric zero-flux stresses can share a
density precisely when each direction is amplified by at most twice that
density. The centered pair consisting of half the difference and its
negative realizes the bound. -/
theorem common_density_iff {I : Type*} [Fintype I] (density : ℝ)
    (difference : Matrix I I ℝ) (hsymm : difference.IsSymm) :
    (∃ first second : Matrix I I ℝ,
      first.IsSymm ∧ second.IsSymm ∧ mapsFuture density first ∧
      mapsFuture density second ∧ first - second = difference) ↔
    0 ≤ density ∧ ∀ velocity : I → ℝ,
      (∑ i, (difference *ᵥ velocity) i ^ 2) ≤ (2 * density) ^ 2 * ∑ i, velocity i ^ 2 := by
  constructor
  · rintro ⟨first, second, _, _, hfirst, hsecond, rfl⟩
    obtain ⟨hd, hf⟩ := (directional_iff density first).mp hfirst
    have hs := (directional_iff density second).mp hsecond |>.2
    refine ⟨hd, ?_⟩
    intro velocity
    simp only [Matrix.sub_mulVec, Pi.sub_apply]
    calc
      _ ≤ ∑ i, (2 * ((first *ᵥ velocity) i ^ 2 + (second *ᵥ velocity) i ^ 2)) := by
        apply Finset.sum_le_sum
        intro i hi
        nlinarith only [sq_nonneg ((first *ᵥ velocity) i + (second *ᵥ velocity) i)]
      _ = 2 * ((∑ i, (first *ᵥ velocity) i ^ 2) + ∑ i, (second *ᵥ velocity) i ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (2 * density) ^ 2 * ∑ i, velocity i ^ 2 := by
        nlinarith only [hf velocity, hs velocity]
  · rintro ⟨hdensity, h⟩
    let half : Matrix I I ℝ := (2⁻¹ : ℝ) • difference
    have hhalf : half.IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_smul, hsymm.eq]
    have hneg : (-half).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_neg, hhalf.eq]
    have hhalves (velocity : I → ℝ) :
        (∑ i, (half *ᵥ velocity) i ^ 2) ≤ density ^ 2 * ∑ i, velocity i ^ 2 := by
      have hv (i : I) : (half *ᵥ velocity) i = (2⁻¹ : ℝ) * (difference *ᵥ velocity) i := by
        simp [half, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      simp_rw [hv, mul_pow, ← Finset.mul_sum]
      nlinarith only [h velocity]
    refine ⟨half, -half, hhalf, hneg, (directional_iff _ _).mpr ⟨hdensity, hhalves⟩,
      (directional_iff _ _).mpr ⟨hdensity, fun velocity => ?_⟩, ?_⟩
    · simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_sq] using hhalves velocity
    · ext i j
      simp [half]
      ring

end D5.S3.Quantum.Analysis.NullConeGravity.DominantStressCompletion
