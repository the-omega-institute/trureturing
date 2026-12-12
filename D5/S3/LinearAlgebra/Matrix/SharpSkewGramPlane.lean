/- GID: D5/S3/LinearAlgebra/Matrix/SharpSkewGramPlane
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/SharpSkewGramPlane
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orthogonal planar columns realize every skew entry up to the sum of their lengths. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane

/-- Orthogonal columns of prescribed lengths realizing the given skew entry. -/
@[expose] public def Feasible (s₁ s₂ k : ℝ) : Prop :=
  ∃ a b c d : ℝ, a^2+c^2=s₁^2 ∧ b^2+d^2=s₂^2 ∧ a*b+c*d=0 ∧ c-b=k

/-- The sharp feasible interval for a single skew entry on a Gram spectral plane. -/
public theorem feasible_iff :
    let feasible : ℝ × ℝ × ℝ → Prop := fun x => Feasible x.1 x.2.1 x.2.2
    ∀ (s₁ s₂ k : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → (feasible (s₁, s₂, k) ↔ |k| ≤ s₁ + s₂) := by
  intro _ s₁ s₂ k h₁ h₂
  change Feasible s₁ s₂ k ↔ |k| ≤ s₁ + s₂
  constructor
  · rintro ⟨a,b,c,d,hac,hbd,_,rfl⟩
    have hc : |c|≤s₁ := by
      have hc₂ : c^2 ≤ s₁^2 := by nlinarith [sq_nonneg a]
      rw [← sq_abs c] at hc₂
      by_contra! hn
      nlinarith [abs_nonneg c]
    have hb : |b|≤s₂ := by
      have hb₂ : b^2≤s₂^2 := by nlinarith [sq_nonneg d]
      rw [← sq_abs b] at hb₂
      by_contra! hn
      nlinarith [abs_nonneg b]
    exact (abs_sub _ _).trans (add_le_add hc hb)
  · intro hk
    by_cases hz : s₁+s₂=0
    · have h1 : s₁=0 := by linarith
      have h2 : s₂=0 := by linarith
      have h0 : k=0 := abs_eq_zero.mp (le_antisymm (hk.trans_eq hz) (abs_nonneg _))
      subst s₁ s₂ k
      exact ⟨0,0,0,0,by norm_num⟩
    · have hp : 0<s₁+s₂ := lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm hz)
      let u := k/(s₁+s₂)
      have hu : |u|≤1 := by
        rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
        exact hk
      have hu2 : u^2≤1 := by
        rw [← sq_abs u]
        nlinarith [abs_nonneg u]
      let v := Real.sqrt (1-u^2)
      have hv : v^2=1-u^2 := Real.sq_sqrt (sub_nonneg.mpr hu2)
      have huk : u*(s₁+s₂)=k := div_mul_cancel₀ _ hz
      refine ⟨s₁*v, -s₂*u, s₁*u, s₂*v, ?_, ?_, ?_, ?_⟩
      · calc
          _ = s₁^2*(v^2+u^2) := by ring
          _ = _ := by rw [hv]; ring
      · calc
          _ = s₂^2*(v^2+u^2) := by ring
          _ = _ := by rw [hv]; ring
      · ring
      · linarith [huk, show s₁*u+s₂*u=u*(s₁+s₂) by ring]

end D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane
