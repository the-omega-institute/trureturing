/- GID: D5/S3/Quantum/AURICOmega/QuantumDepth/EndpointBound
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full endpoint upper bound. -/

import D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities

/-! Upper bound for any depth-independent decision conditioned on the actual projective endpoint. -/

open Matrix Finset
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber (residue_population)
open D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing
open D5.S3.Quantum.AURICOmega.QuantumDepth.ResidueLaw
open D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall (Residues sideClass)
open scoped ComplexOrder
open D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.QuantumDepth.EndpointBound

/-- The density of the actual pair of independent projective endpoints. -/
def endpointMass (n : ℕ) (ab : Side × Side) : ℝ :=
  sideLawAfterMore n ab.1 * sideLawAfterMore n ab.2

private def conditionalDecision (f : Side × Side → ℝ) (r : Residues) : ℝ :=
  (∑ a ∈ sideClass r.1, ∑ b ∈ sideClass r.2, f (a,b))/16

private theorem decision_bounds (f : Side × Side → ℝ) (hf : ∀ ab, 0 ≤ f ab ∧ f ab ≤ 1)
    (r : Residues) : 0 ≤ conditionalDecision f r ∧ conditionalDecision f r ≤ 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun a _ =>
      Finset.sum_nonneg (fun b _ => (hf (a,b)).1))) (by norm_num)
  · unfold conditionalDecision
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    calc
      _ ≤ ∑ a ∈ sideClass r.1, ∑ b ∈ sideClass r.2, (1 : ℝ) :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => (hf (a,b)).2))
      _ = _ := by
        simp only [Finset.sum_const, show ∀ q, (sideClass q).card = 4 from residue_population]
        norm_num

private theorem endpoint_expectation (n : ℕ) (f : Side × Side → ℝ) :
    (∑ ab, f ab * endpointMass n ab) =
      ∑ r : Residues, conditionalDecision f r * pairLaw (zeroResidueMass (n+1)) r := by
  rw [Fintype.sum_prod_type, sum_side_classes]
  apply Finset.sum_congr rfl
  intro r _
  unfold conditionalDecision
  rw [div_mul_eq_mul_div, div_eq_mul_inv]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  simp only [endpointMass]
  rw [side_law_mass, side_law_mass, ha', hb']
  unfold pairLaw
  ring

private theorem endpointMass_normalized (n : ℕ) : ∑ ab, endpointMass n ab = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [endpointMass, ← Finset.mul_sum, sideLawAfterMore_mass, mul_one]

/-- Given any number of queries, arbitrary reference or postprocessing, its
conditional probability of deciding the longer depth is a function of the
realized projective gate. No such strategy exceeds the full-endpoint optimum. -/
theorem arbitrary_endpoint_strategy_upper (n : ℕ) (f : Side × Side → ℝ)
    (hf : ∀ ab, 0 ≤ f ab ∧ f ab ≤ 1) :
    mixedSuccess (endpointMass 0) (endpointMass (n+1)) id f ≤
      1-(1-zeroResidueMass (n+2))^2/2 := by
  have h0 : zeroResidueMass (0+1) = 0 := by norm_num [zeroResidueMass]
  have h := endpoint_strategy_upper n (conditionalDecision f) (decision_bounds f hf)
  unfold mixedSuccess at h ⊢
  simpa only [id_eq, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    endpointMass_normalized, endpoint_expectation, h0, pair_normalized] using h

end D5.S3.Quantum.AURICOmega.QuantumDepth.EndpointBound
