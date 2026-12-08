/- GID: D5/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tadpole/LowerDetourNumber
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact lower detour different-distance number of a tadpole. -/

/- lowerNumber_eq_indicatorSum
   proof_shape: native simple paths, midpoint closure, and exact finite candidate maximality
   escape_witness: the arithmetic candidate minimum and indicator sum compute the native lower number
   admission_basis: open-problem-resolution, Alsinai and Ahmed, arXiv:2611.26653v1, Problem 4.3 -/

module

public import D5.S3.Combinatorics.Graph.Tadpole.CandidateCoverage
public import Mathlib.Order.Lattice.Nat

/-! The native lower detour different-distance number in the tadpole clause of
Alsinai and Ahmed's Problem 4.3, for cycle length `m ≥ 3` and tail length `n ≥ 1`. -/

@[expose] public section

namespace AlsinaiAhmed.Tadpole

open scoped BigOperators
open FiniteCandidates

/-- The number of vertices in the arithmetic candidate at index `i`. -/
def candidateWeight {m : ℕ} (n : ℕ) (i : CandidateIndex m) : ℕ :=
  i.cycle.card + candidateLength n i

/-- The arithmetic count `E` of indices whose realizations strictly contain this candidate. -/
def candidateExtensionCount {m : ℕ} (n : ℕ) (i : CandidateIndex m) : ℕ :=
  ∑ j ∈ candidateIndices m n,
    (if candidateWeight n i < candidateWeight n j then 1 else 0) *
    (if i.cycle ⊆ j.cycle then 1 else 0) *
    (if TailIncluded i.start i.step (candidateLength n i)
      j.start j.step (candidateLength n j) then 1 else 0)

private theorem extensionCount_eq_candidateExtensionCount {m n : ℕ} {i : CandidateIndex m}
    (hi : i ∈ candidateIndices m n) :
    extensionCount (candidateIndices m n) (candidate n) i = candidateExtensionCount n i :=
  extensionCount_eq_arithmetic_sum (candidateIndices m n) CandidateIndex.cycle
    CandidateIndex.start CandidateIndex.step (candidateLength n)
    (fun _ hj => candidate_prefix_valid hj) hi

/-- The weights of indices with zero strict extensions. -/
def retainedCandidateOrders (m n : ℕ) : Finset ℕ :=
  ((candidateIndices m n).filter fun i => candidateExtensionCount n i = 0).image
    (candidateWeight n)

private theorem candidateOrders_eq_retainedCandidateOrders (m n : ℕ) :
    candidateOrders (candidateIndices m n) (candidate n) = retainedCandidateOrders m n := by
  ext k
  rw [mem_candidateOrders_iff, retainedCandidateOrders, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, he, hw⟩
    rw [extensionCount_eq_candidateExtensionCount hi] at he
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩, (candidate_card hi).symm.trans hw⟩
  · rintro ⟨i, hi, hw⟩
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    exact ⟨i, hi, (extensionCount_eq_candidateExtensionCount hi).trans he,
      (candidate_card hi).trans hw⟩

/-- The minimum order of a native detour different-distance set maximal under inclusion. -/
noncomputable def lowerNumber (m n : ℕ) : ℕ :=
  sInf (maximalOrders m n)

private theorem isLeast_maximalOrders_arithmeticNumber {m n : ℕ}
    (hm : 3 ≤ m) (hn : 1 ≤ n) :
    IsLeast (maximalOrders m n) (arithmeticNumber (candidateIndices m n) (candidate n)) :=
  isLeast_maximalOrders (candidateIndices m n) (candidate n)
    (fun _ => candidate_isDDD hm) (exists_candidate_superset hm hn)
    (candidateIndices_nonempty hm hn)

private theorem lowerNumber_eq_arithmeticNumber {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    lowerNumber m n = arithmeticNumber (candidateIndices m n) (candidate n) :=
  (isLeast_maximalOrders_arithmeticNumber hm hn).csInf_eq

/-- The native lower number is attained and bounds every inclusion-maximal native DDD set. -/
theorem isLeast_maximalOrders_lowerNumber {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    IsLeast (maximalOrders m n) (lowerNumber m n) := by
  rw [lowerNumber_eq_arithmeticNumber hm hn]
  exact isLeast_maximalOrders_arithmeticNumber hm hn

private theorem isLeast_retainedCandidateOrders {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    IsLeast (↑(retainedCandidateOrders m n) : Set ℕ) (lowerNumber m n) := by
  rw [← candidateOrders_eq_retainedCandidateOrders,
    ← maximalOrders_eq_candidateOrders (candidateIndices m n) (candidate n)
      (fun _ => candidate_isDDD hm) (exists_candidate_superset hm hn)]
  exact isLeast_maximalOrders_lowerNumber hm hn

theorem retainedCandidateOrders_nonempty {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (retainedCandidateOrders m n).Nonempty :=
  ⟨lowerNumber m n, (isLeast_retainedCandidateOrders hm hn).1⟩

/-- The native lower number equals the minimum weight among indices with `E = 0`. -/
theorem lowerNumber_eq_min {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    lowerNumber m n = (retainedCandidateOrders m n).min' (retainedCandidateOrders_nonempty hm hn) :=
  (isLeast_retainedCandidateOrders hm hn).unique (Finset.isLeast_min' _ _)

/-- The native lower number equals the finite sum with zero indicators
`zeroIndicator b = 1 / (1 + b)`. -/
theorem lowerNumber_eq_indicatorSum {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    lowerNumber m n =
      1 + ∑ k ∈ Finset.Icc 1 n, zeroIndicator
        (∑ i ∈ candidateIndices m n,
          (if candidateWeight n i ≤ k then 1 else 0) * zeroIndicator (candidateExtensionCount n i)) := by
  have hbound : arithmeticNumber (candidateIndices m n) (candidate n) ≤ n + 1 := by
    obtain ⟨i, _, hmax, hcard⟩ := exists_maximal_candidate_card_tail_add_one hm hn
    exact (isLeast_maximalOrders_arithmeticNumber hm hn).2 ⟨candidate n i, hmax, hcard⟩
  rw [lowerNumber_eq_arithmeticNumber hm hn,
    arithmeticNumber_eq_outerFormula (candidateIndices m n) (candidate n)
      (fun _ => candidate_isDDD hm) (exists_candidate_superset hm hn)
      (candidateIndices_nonempty hm hn) hbound]
  unfold outerFormula
  apply congrArg (fun total : ℕ => 1 + total)
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg zeroIndicator
  unfold levelCount
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (candidate n i).card = candidateWeight n i from candidate_card hi,
    extensionCount_eq_candidateExtensionCount hi]

end AlsinaiAhmed.Tadpole
