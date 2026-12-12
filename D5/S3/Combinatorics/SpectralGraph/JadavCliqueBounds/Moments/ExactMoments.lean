/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/ExactMoments
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/ExactMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact cubic and quartic trace expectations. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.IncidentCount

/-! Exact cubic and quartic trace expectations. -/

open MeasureTheory Matrix
open scoped unitInterval BigOperators
set_option autoImplicit false

namespace Jadav42427
noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pairedTrace_sum (M : Edge V → Matrix V V ℝ) (e f : Edge V) :
    (∑ j : Fin 3, trace (wordMatrix M (pairedWord e f j))) =
    2 * trace ((M e)^2 * (M f)^2) + trace (M e * M f * M e * M f) := by
  have h : trace (M e * ((M f * M f) * M e)) = trace ((M e)^2 * (M f)^2) := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [pow_two, Matrix.mul_assoc]
  simp [Fin.sum_univ_succ, pairedWord, wordMatrix, pow_two, Matrix.mul_assoc] at h ⊢
  rw [h]
  ring

theorem incidentTrace_sum (ef : DistinctPair (Edge V)) (h : Incident ef.val.1 ef.val.2) :
    (∑ j : Fin 3, trace (wordMatrix adjEdge (pairedWord ef.val.1 ef.val.2 j))) = 2 ∧
    (∑ j : Fin 3, trace (wordMatrix lapEdge (pairedWord ef.val.1 ef.val.2 j))) = 9 := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb⟩ := exists_neighborEdge ha
  obtain ⟨c, hc⟩ := exists_neighborEdge ha'
  have hab : a ≠ b.val := b.property.symm
  have hac : a ≠ c.val := c.property.symm
  have hbc : b.val ≠ c.val := fun h ↦ ef.property (hb.symm.trans ((Subtype.ext h : b = c) ▸ hc))
  have ht := incidentEdge_traces a b.val c.val hab hac hbc
  change mkEdge a b.val hab = ef.val.1 at hb
  change mkEdge a c.val hac = ef.val.2 at hc
  rw [← hb, ← hc, pairedTrace_sum, pairedTrace_sum, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  norm_num

theorem nonincidentTrace_sum (e f : Edge V) (h : ¬ Incident e f) :
    (∑ j : Fin 3, trace (wordMatrix adjEdge (pairedWord e f j))) = 0 ∧
    (∑ j : Fin 3, trace (wordMatrix lapEdge (pairedWord e f j))) = 0 := by
  obtain ⟨a,b,hab,rfl⟩ := exists_mkEdge e
  obtain ⟨c,d,hcd,rfl⟩ := exists_mkEdge f
  have hadj : ¬ ((a = c ∨ a = d) ∨ (b = c ∨ b = d)) := by
    intro hh
    apply h
    rcases hh with (rfl | rfl) | (rfl | rfl)
    · exact ⟨a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    · exact ⟨a, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
    · exact ⟨b, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    · exact ⟨b, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
  have hm := disjointEdge_mul a b c d hab hcd (by grind) (by grind) (by grind) (by grind)
  rw [pairedTrace_sum, pairedTrace_sum]
  constructor
  · simp [pow_two, ← Matrix.mul_assoc, hm.1]
    have hzero : adjEdge (mkEdge a b hab) * adjEdge (mkEdge a b hab) *
        adjEdge (mkEdge c d hcd) = 0 := by rw [Matrix.mul_assoc, hm.1, mul_zero]
    simp [hzero]
  · simp [pow_two, ← Matrix.mul_assoc, hm.2]
    have hzero : lapEdge (mkEdge a b hab) * lapEdge (mkEdge a b hab) *
        lapEdge (mkEdge c d hcd) = 0 := by rw [Matrix.mul_assoc, hm.2, mul_zero]
    simp [hzero]

theorem sum_incident (F : DistinctPair (Edge V) → ℝ) (c : ℝ)
    (h : ∀ ef, F ef = if Incident ef.val.1 ef.val.2 then c else 0) :
    ∑ ef, F ef = (Fintype.card (UnorderedIncident V) : ℝ) * (2 * c) := by
  simp_rw [h]
  rw [← Finset.sum_filter]
  have hs :
      (Finset.univ.filter (fun ef : DistinctPair (Edge V) ↦ Incident ef.val.1 ef.val.2)).card =
      Fintype.card (OrderedIncident V) := (Fintype.card_of_subtype _ (by simp)).symm
  rw [Finset.sum_const, hs, card_orderedIncident, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
  ring

theorem integral_centerAdj_cube (p : I) :
    (∫ G : SimpleGraph V, normTrace 3 (centerAdj p G) ∂graphLaw V p) = 0 := by
  rw [integral_centerAdj_normTrace]
  change _ * (∑ w : Fin 3 → Edge V, wordWeight p w * trace (wordMatrix adjEdge w)) = _
  rw [sum_wordWeight_trace_three]
  simp [fun e : Edge V ↦ (singleEdge_traces e).2.2.1]

theorem integral_centerLap_cube (p : I) :
    (∫ G : SimpleGraph V, normTrace 3 (centerLap p G) ∂graphLaw V p) =
      ((Fintype.card V : ℝ)⁻¹ * ((Real.sqrt (Fintype.card V : ℝ))⁻¹)^3) *
        ((Fintype.card V).choose 2 : ℝ) * (8 * bernMoment p 3) := by
  rw [integral_centerLap_normTrace]
  change _ * (∑ w : Fin 3 → Edge V, wordWeight p w * trace (wordMatrix lapEdge w)) = _
  rw [sum_wordWeight_trace_three]
  simp only [fun e : Edge V ↦ (singleEdge_traces e).2.2.2.2.2.2.1,
    Finset.sum_const, Finset.card_univ, Sym2.card_diagSet_compl, nsmul_eq_mul]
  ring

theorem fourth_norm_factor (x : ℝ) (hx : 0 ≤ x) :
    x⁻¹ * (Real.sqrt x)⁻¹ ^ 4 = (x^3)⁻¹ := by
  rw [inv_pow, show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2)^2 by ring,
    Real.sq_sqrt hx, ← mul_inv, ← pow_succ']

theorem integral_centerAdj_four (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    (∫ G : SimpleGraph V, normTrace 4 (centerAdj p G) ∂graphLaw V p) =
      ((Fintype.card V : ℝ)^3)⁻¹ *
        (2 * bernMoment p 4 * ((Fintype.card V).choose 2 : ℝ) +
          4 * (Fintype.card V : ℝ) * ((Fintype.card V - 1).choose 2 : ℝ)) := by
  rw [integral_centerAdj_normTrace, fourth_norm_factor _ (Nat.cast_nonneg _)]
  change _ * (∑ w : Fin 4 → Edge V, wordWeight p w * trace (wordMatrix adjEdge w)) = _
  rw [sum_wordWeight_trace_four p hp hq, sum_incident _ 2, card_unorderedIncident]
  · simp only [fun e : Edge V ↦ (singleEdge_traces e).2.2.2.1, Finset.sum_const,
      Finset.card_univ, Sym2.card_diagSet_compl, nsmul_eq_mul, Nat.cast_mul]
    ring
  · intro ef
    split_ifs with h
    · exact (incidentTrace_sum ef h).1
    · exact (nonincidentTrace_sum _ _ h).1

theorem integral_centerLap_four (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    (∫ G : SimpleGraph V, normTrace 4 (centerLap p G) ∂graphLaw V p) =
      ((Fintype.card V : ℝ)^3)⁻¹ *
        (16 * bernMoment p 4 * ((Fintype.card V).choose 2 : ℝ) +
          18 * (Fintype.card V : ℝ) * ((Fintype.card V - 1).choose 2 : ℝ)) := by
  rw [integral_centerLap_normTrace, fourth_norm_factor _ (Nat.cast_nonneg _)]
  change _ * (∑ w : Fin 4 → Edge V, wordWeight p w * trace (wordMatrix lapEdge w)) = _
  rw [sum_wordWeight_trace_four p hp hq, sum_incident _ 9, card_unorderedIncident]
  · simp only [fun e : Edge V ↦ (singleEdge_traces e).2.2.2.2.2.2.2, Finset.sum_const,
      Finset.card_univ, Sym2.card_diagSet_compl, nsmul_eq_mul, Nat.cast_mul]
    ring
  · intro ef
    split_ifs with h
    · exact (incidentTrace_sum ef h).2
    · exact (nonincidentTrace_sum _ _ h).2

end
end Jadav42427
