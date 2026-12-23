/- GID: D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment
   generality: I
   mirror-B: D5/B/S3/Geometry/Convex/KhandhawitThresholdNonattainment
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.secondPairAttainmentClaim; result=D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.result; claim=D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.secondPairAttainmentClaim
   digest: The second reduced angle pair at Khandhawit's threshold cannot attain the prescribed hull area. -/

import D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment.SecondPair
import D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment.Angles
import D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment.Placement

/-!
admission_basis: open-problem-resolution (#46345; Refuted)

Tirasan Khandhawit, *Minimum-Area Convex Hulls of Three Objects and Moser's Worm
Problem*, arXiv:2612.00211v1, Theorem 2.7.
Source: https://arxiv.org/abs/2612.00211v1

At the threshold, the second pair minimizes the angular bound. Hull-area
equality would force both the determinant-height and the weighted-width
bounds to be equalities. The height equality determines the hull, and its
required rectangle contacts contradict its supporting-line geometry.
-/

namespace D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment

noncomputable section

open MeasureTheory Set
open Placement

private theorem representative_nonattainment
    (a θ φ : ℝ) (p q : ℂ)
    (ha₀ : 15 / 32 < a) (ha₁ : a < 1 / 2)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 12)
    (hθφ : θ < φ) (hφ₁ : φ < Real.pi / 6) (htan : 1 / 2 < Real.tan φ)
    (hbalance : 2 * Real.cos (Real.pi / 6 - θ) - 2 * (1 - a) * Real.cos θ =
      Real.sqrt 3 * a)
    (hcross : 2 * Real.sin φ = Real.cos (Real.pi / 6 - (φ - θ)))
    (hArea : volume.real (hull a ((1-a)/2) φ θ p q) =
      (a * Real.sin φ + ((1-a)/2) * Real.cos φ) / 2)
    (hScalar : a * Real.sin φ + ((1-a)/2) * Real.cos φ =
      Real.cos (Real.pi / 6 - θ) / 2) : False := by
  have ha : 0 ≤ a := by linarith only [ha₀]
  have hb : 0 ≤ (1-a)/2 := by linarith only [ha₁]
  obtain ⟨hK, hConvex, h₀, h₁, hT, hR, hV⟩ :=
    representative_supplier a ((1-a)/2) φ θ p q ha hb
  exact ConditionalAreaSecondPair.integrated_height_hull_contradiction
    a θ φ (coordinates φ p) (coordinates φ q).1 (coordinates φ q).2
    (coordinates φ '' hull a ((1-a)/2) φ θ p q)
    ha₀ ha₁ hθ₀ hθ₁ hθφ hφ₁ htan hbalance hcross hK hConvex h₀ h₁ hT hR
    (hV.trans hArea) hScalar


private theorem physical_lifts_nonattainment
    (a θ φ φ' θ' : ℝ) (p q : ℂ)
    (hangle : (φ', θ') = (φ, θ) ∨ (φ', θ') = (φ, θ + Real.pi / 3) ∨
      (φ', θ') = (Real.pi - φ, Real.pi / 3 - θ) ∨
      (φ', θ') = (Real.pi - φ, 2 * Real.pi / 3 - θ))
    (ha₀ : 15 / 32 < a) (ha₁ : a < 1 / 2)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 12)
    (hθφ : θ < φ) (hφ₁ : φ < Real.pi / 6) (htan : 1 / 2 < Real.tan φ)
    (hbalance : 2 * Real.cos (Real.pi / 6 - θ) - 2 * (1 - a) * Real.cos θ =
      Real.sqrt 3 * a)
    (hcross : 2 * Real.sin φ = Real.cos (Real.pi / 6 - (φ - θ)))
    (hArea : volume.real (hull a ((1-a)/2) φ' θ' p q) =
      (a * Real.sin φ + ((1-a)/2) * Real.cos φ) / 2)
    (hScalar : a * Real.sin φ + ((1-a)/2) * Real.cos φ =
      Real.cos (Real.pi / 6 - θ) / 2) : False := by
  obtain ⟨p₀, q₀, _, _, _, _, _, hv⟩ :=
    physical_lifts a ((1-a)/2) φ θ φ' θ' p q hangle
  exact representative_nonattainment a θ φ p₀ q₀ ha₀ ha₁ hθ₀ hθ₁ hθφ hφ₁ htan
    hbalance hcross (hv.symm.trans hArea) hScalar

/-- The periods of the angular bound, with simultaneous reversal of the two angles. -/
private def reducedAngleClass (φ θ φ' θ' : ℝ) : Prop :=
  ∃ m n : ℤ,
    (φ' = φ + (m : ℝ) * Real.pi ∧ θ' = θ + (n : ℝ) * (Real.pi / 3)) ∨
    (φ' = -φ + (m : ℝ) * Real.pi ∧ θ' = -θ + (n : ℝ) * (Real.pi / 3))

private theorem int_lt_of_mul_lt {m n : ℤ} {d : ℝ} (hd : 0 < d)
    (h : (m : ℝ) * d < (n : ℝ) * d) : m < n :=
  Int.cast_lt.mp ((mul_lt_mul_iff_right₀ hd).mp (by simpa [mul_comm] using h))

/-- Restricting the reduced class to the physical angle domains yields the four lifts. -/
private theorem reducedAngleClass_iff_physical_lifts {φ θ φ' θ' : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 6) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 12)
    (hφ' : φ' ∈ Ico 0 Real.pi) (hθ' : θ' ∈ Ico 0 (2 * Real.pi / 3)) :
    reducedAngleClass φ θ φ' θ' ↔
      (φ', θ') = (φ, θ) ∨ (φ', θ') = (φ, θ + Real.pi / 3) ∨
      (φ', θ') = (Real.pi - φ, Real.pi / 3 - θ) ∨
      (φ', θ') = (Real.pi - φ, 2 * Real.pi / 3 - θ) := by
  have hπ := Real.pi_pos
  have hd : 0 < Real.pi / 3 := by positivity
  have hφp : φ < Real.pi := by linarith only [hφ₁, hπ]
  have hθp : θ < Real.pi / 3 := by linarith only [hθ₁, hπ]
  constructor
  · rintro ⟨m, n, h | h⟩ <;> obtain ⟨hr, ht⟩ := h
    · have hm₀ : -1 < m := int_lt_of_mul_lt hπ (by
        norm_num <;> linarith only [hφ'.1, hr, hφp])
      have hm₁ : m < 1 := int_lt_of_mul_lt hπ (by
        norm_num <;> linarith only [hφ'.2, hr, hφ₀])
      have hn₀ : -1 < n := int_lt_of_mul_lt hd (by
        norm_num <;> linarith only [hθ'.1, ht, hθp])
      have hn₂ : n < 2 := int_lt_of_mul_lt hd (by
        norm_num <;> linarith only [hθ'.2, ht, hθ₀])
      have hm : m = 0 := by omega
      have hn : n = 0 ∨ n = 1 := by omega
      subst m
      have hr' : φ' = φ := by simpa using hr
      rcases hn with rfl | rfl
      · exact Or.inl (Prod.ext hr' (by simpa using ht))
      · exact Or.inr (Or.inl (Prod.ext hr' (by simpa using ht)))
    · have hm₀ : 0 < m := int_lt_of_mul_lt hπ (by
        norm_num <;> linarith only [hφ'.1, hr, hφ₀])
      have hm₂ : m < 2 := int_lt_of_mul_lt hπ (by
        norm_num <;> linarith only [hφ'.2, hr, hφp])
      have hn₀ : 0 < n := int_lt_of_mul_lt hd (by
        norm_num <;> linarith only [hθ'.1, ht, hθ₀])
      have hn₃ : n < 3 := int_lt_of_mul_lt hd (by
        norm_num <;> linarith only [hθ'.2, ht, hθp])
      have hm : m = 1 := by omega
      have hn : n = 1 ∨ n = 2 := by omega
      subst m
      have hr' : φ' = Real.pi - φ := by
        norm_num at hr
        linarith only [hr]
      rcases hn with rfl | rfl
      · refine Or.inr (Or.inr (Or.inl (Prod.ext hr' ?_)))
        norm_num at ht
        linarith only [ht]
      · refine Or.inr (Or.inr (Or.inr (Prod.ext hr' ?_)))
        norm_num at ht
        linarith only [ht]
  · rintro (h | h | h | h) <;> obtain ⟨hr, ht⟩ := Prod.mk.inj h <;>
      subst φ' <;> subst θ'
    · exact ⟨0, 0, Or.inl ⟨by simp, by simp⟩⟩
    · exact ⟨0, 1, Or.inl ⟨by simp, by simp⟩⟩
    · refine ⟨1, 1, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num <;> ring
    · refine ⟨1, 2, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num <;> ring

/-- At the threshold of arXiv:2612.00211v1, the second reduced angular pair in
Theorem 2.7 cannot attain the area in (38). The hypotheses are (37), the crossing
in Lemma 2.3, and (44), with the parameter range in (45). -/
private theorem threshold_second_pair_nonattainment
    (a θ φ φ' θ' : ℝ) (p q : ℂ)
    (ha₀ : 15 / 32 < a) (ha₁ : a < 1 / 2)
    (hθ : θ ∈ Ioo 0 (Real.pi / 6)) (hφ : φ ∈ Ioo 0 (Real.pi / 2))
    (h37 : 2 * Real.cos (Real.pi / 6 - θ) - 2 * (1 - a) * Real.cos θ =
      Real.sqrt 3 * a)
    (hcross : 2 * Real.sin φ = Real.cos (Real.pi / 6 - (φ - θ)))
    (h44 : a / 2 * Real.sin φ + ((1 - a) / 2) / 2 * Real.cos φ =
      Real.cos (Real.pi / 6 - θ) / 4)
    (hφ' : φ' ∈ Ico 0 Real.pi) (hθ' : θ' ∈ Ico 0 (2 * Real.pi / 3))
    (hclass : reducedAngleClass φ θ φ' θ') :
    volume.real (Placement.hull a ((1 - a) / 2) φ' θ' p q) ≠
      Real.cos (Real.pi / 6 - θ) / 4 := by
  obtain ⟨hθ₀, hθ₁, hθφ, hφ₁, htan⟩ :=
    ThresholdBounds.angle_facts_of_balance_crossing
      (by linarith only [ha₀]) (by linarith only [ha₁]) hθ.1 hθ.2 hφ.1 hφ.2 h37 hcross
  have hlifts := (reducedAngleClass_iff_physical_lifts hφ.1 hφ₁ hθ₀ hθ₁ hφ' hθ').mp hclass
  have hscalar : a * Real.sin φ + ((1 - a) / 2) * Real.cos φ =
      Real.cos (Real.pi / 6 - θ) / 2 := by linarith only [h44]
  intro harea
  have harea' : volume.real (Placement.hull a ((1 - a) / 2) φ' θ' p q) =
      (a * Real.sin φ + ((1 - a) / 2) * Real.cos φ) / 2 := by
    linarith only [harea, h44]
  exact physical_lifts_nonattainment a θ φ φ' θ' p q hlifts ha₀ ha₁
    hθ₀ hθ₁ hθφ hφ₁ htan h37 hcross harea' hscalar

open ThresholdExistence

/-- Attainment at the second reduced angular pair in Theorem 2.7. The threshold
conditions are the balancing equation (37), the crossing of (41) and (42),
and the independent equation (44). -/
def secondPairAttainmentClaim : Prop :=
  ∃ (a θ φ φ' θ' : ℝ) (p q : ℂ),
    IsThresholdTriple a θ φ ∧
    φ' ∈ Ico 0 Real.pi ∧ θ' ∈ Ico 0 (2 * Real.pi / 3) ∧
    reducedAngleClass φ θ φ' θ' ∧
    volume.real (Placement.hull a ((1 - a) / 2) φ' θ' p q) = areaStar θ

/-- No translations at any physical lift of the second reduced pair attain the threshold area. -/
theorem result : ¬ secondPairAttainmentClaim := by
  rintro ⟨a, θ, φ, φ', θ', p, q, hthreshold, hφ', hθ', hclass, harea⟩
  obtain ⟨ha₀, ha₁⟩ := threshold_parameter_bounds hthreshold
  obtain ⟨_, hθ, hφ, h37, hcross, h44⟩ := hthreshold
  have hφwide : φ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨hθ.1.trans hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  change a / 2 * Real.sin φ + (1 - a) / 4 * Real.cos φ =
    Real.cos (Real.pi / 6 - θ) / 4 at h44
  exact threshold_second_pair_nonattainment a θ φ φ' θ' p q ha₀ ha₁ hθ hφwide h37 hcross
    (by linear_combination h44) hφ' hθ' hclass harea

#print axioms ThresholdExistence.threshold_exists
#print axioms result

end

end D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment
