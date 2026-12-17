/- GID: D5/S3/FiniteGroups/CosetActions/AtesProblem73
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CosetActions/AtesProblem73
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distinct-right-coset conjugate tests force every output displacement into the normal core. -/

import Mathlib.GroupTheory.Coset.Basic

set_option autoImplicit false

namespace D5.S3.FiniteGroups.CosetActions.AtesProblem73

open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G] (H : Subgroup G)

/-- A displacement in the conjugates indexed by every right coset other than
`Ha₀` already belongs to the normal core. -/
private theorem mem_normalCore_of_other_right_cosets (a₀ d : G)
    (hOther : ∀ b : G, op b • (H : Set G) ≠ op a₀ • (H : Set G) →
      b * d * b⁻¹ ∈ H) :
    d ∈ H.normalCore := by
  classical
  change ∀ a : G, a * d * a⁻¹ ∈ H
  intro a
  by_cases hOmitted : op a • (H : Set G) = op a₀ • (H : Set G)
  · by_cases hFixed : op a • (H : Set G) = op (a * d) • (H : Set G)
    · exact (rightCoset_eq_iff H).mp hFixed
    · -- The witness b = a * d lies outside the omitted coset.
      have hOtherCoset : op (a * d) • (H : Set G) ≠ op a₀ • (H : Set G) :=
        fun hSame => hFixed (hOmitted.trans hSame.symm)
      have hConj := hOther (a * d) hOtherCoset
      simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using hConj
  · exact hOther a hOmitted

/-- Problem 7.3. The distinct-coset hypothesis alone gives (H1) for every
state and `κ(u) ∈ Hu`, where `κ` is the output at the state of the identity.
The implication holds for arbitrary groups, subgroups and output functions. -/
theorem problem7_3 (θ : Quotient (QuotientGroup.rightRel H) → G → G)
    (hOther : ∀ a u b : G, op b • (H : Set G) ≠ op a • (H : Set G) →
      b * (θ (Quotient.mk (QuotientGroup.rightRel H) a) u * u⁻¹) * b⁻¹ ∈ H) :
    (∀ (x : Quotient (QuotientGroup.rightRel H)) (u : G), θ x u * u⁻¹ ∈ H.normalCore) ∧
      (∀ u : G, θ (Quotient.mk (QuotientGroup.rightRel H) 1) u ∈ op u • (H : Set G)) := by
  have hH1 : ∀ (x : Quotient (QuotientGroup.rightRel H)) (u : G),
      θ x u * u⁻¹ ∈ H.normalCore := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a u
    exact mem_normalCore_of_other_right_cosets H a _ (hOther a u)
  refine ⟨hH1, ?_⟩
  intro u
  exact (mem_rightCoset_iff u).mpr
    (H.normalCore_le (hH1 (Quotient.mk (QuotientGroup.rightRel H) 1) u))

end D5.S3.FiniteGroups.CosetActions.AtesProblem73
