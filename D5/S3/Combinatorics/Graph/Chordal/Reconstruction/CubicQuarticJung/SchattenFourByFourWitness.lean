/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicQuarticJung/SchattenFourByFourWitness
   generality: G
   mirror-B: none(waiver:covered-by-cubic-and-quartic-schatten-exact-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The common integer matrix family minimizes both maximum powered costs at zero. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourData
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace

/-! # A common four-by-four Schatten witness -/

namespace SimpleGraph.CubicQuarticJung

open Matrix

noncomputable section

private theorem stationary_cost_lower (cost : Matrix4 → ℝ) (p q : ℕ) (R : ℝ)
    (hcost : ∀ {A : Matrix4}, A.IsHermitian → cost A = (A ^ p).trace.re)
    (hcontract : ∀ A, cost (hermitianPart4 A) ≤ cost A)
    (htangent : ∀ {A B : Matrix4}, A.IsHermitian → B.IsHermitian →
      (A ^ p).trace.re - (p : ℝ) * (A ^ q * B).trace.re ≤ ((A - B) ^ p).trace.re)
    (htrace : ∀ i, ((schattenFourByFourSite i) ^ p).trace.re = R)
    (hstationary : ∑ i : Fin 4, (schattenFourByFourSite i) ^ q = 0)
    (Z : Matrix4) :
    R ≤ finiteRadius (fun a b => cost (a - b)) schattenFourByFourSite Z := by
  let H := hermitianPart4 Z
  have hH : H.IsHermitian := (hermitianPart4_properties Z 0).1
  have lower (i : Fin 4) :
      R - (p : ℝ) * (((schattenFourByFourSite i) ^ q * H).trace).re ≤
        cost (schattenFourByFourSite i - Z) := by
    have hi := schatten_four_by_four_trace_data.1 i
    have h := hcontract (schattenFourByFourSite i - Z)
    have hp := hermitianPart4_properties (schattenFourByFourSite i) Z
    rw [hp.2.1, hp.2.2.1 hi, hcost (hi.sub hH)] at h
    rw [← htrace i]
    exact (htangent hi hH).trans h
  by_contra! h
  have hsum := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 4)))
    Finset.univ_nonempty (fun i _ => (lower i).trans_lt
      ((site_le_finiteRadius (fun a b => cost (a - b)) schattenFourByFourSite Z i).trans_lt h))
  have hc : ∑ i : Fin 4, (((schattenFourByFourSite i) ^ q * H).trace).re = 0 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hstationary,
      zero_mul, Matrix.trace_zero, Complex.zero_re]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hc, mul_zero, sub_zero] at hsum
  exact (lt_irrefl _) hsum

/-- Exact powered costs and optimal ambient radius for the common witness at exponent four. -/
theorem schatten_four_by_four_cost4 :
    (∀ i, schatten4Pow (schattenFourByFourSite i) = 288) ∧
    (∀ i j, i ≠ j → schatten4Pow (schattenFourByFourSite i - schattenFourByFourSite j) = 1792) ∧
    (∀ Z, (288 : ℝ) ≤
      finiteRadius (fun a b => schatten4Pow (a - b)) schattenFourByFourSite Z) := by
  have h := schatten_four_by_four_trace_data
  refine ⟨fun i => (schatten4Pow_of_hermitian (h.1 i)).trans (h.2.1 i).1,
    fun i j hij => (schatten4Pow_of_hermitian ((h.1 i).sub (h.1 j))).trans
      (h.2.2.1 i j hij).1, ?_⟩
  apply stationary_cost_lower schatten4Pow 4 3 288
  · exact fun hA => schatten4Pow_of_hermitian hA
  · exact fun A => (hermitianPart4_properties A 0).2.2.2.1
  · exact fun hA hB => hermitian_quartic_tangent hA hB
  · exact fun i => (h.2.1 i).1
  · exact h.2.2.2.1

/-- Exact powered costs and optimal ambient radius for the common witness at exponent six. -/
theorem schatten_four_by_four_cost6 :
    (∀ i, schatten6Pow (schattenFourByFourSite i) = 3456) ∧
    (∀ i j, i ≠ j → schatten6Pow (schattenFourByFourSite i - schattenFourByFourSite j) = 53248) ∧
    (∀ Z, (3456 : ℝ) ≤
      finiteRadius (fun a b => schatten6Pow (a - b)) schattenFourByFourSite Z) := by
  have h := schatten_four_by_four_trace_data
  refine ⟨fun i => (schatten6Pow_of_hermitian (h.1 i)).trans (h.2.1 i).2,
    fun i j hij => (schatten6Pow_of_hermitian ((h.1 i).sub (h.1 j))).trans
      (h.2.2.1 i j hij).2, ?_⟩
  apply stationary_cost_lower schatten6Pow 6 5 3456
  · exact fun hA => schatten6Pow_of_hermitian hA
  · exact fun A => (hermitianPart4_properties A 0).2.2.2.2
  · exact fun hA hB => hermitian_sextic_tangent hA hB
  · exact fun i => (h.2.1 i).2
  · exact h.2.2.2.2

end

end SimpleGraph.CubicQuarticJung
