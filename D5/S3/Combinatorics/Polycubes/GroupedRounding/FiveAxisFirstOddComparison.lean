/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/FiveAxisFirstOddComparison
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/FiveAxisFirstOddComparison
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/FiveAxisFirstOddComparison.claim; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/FiveAxisFirstOddComparison.refutes_first_odd_comparison_gap; claim=D5/S3/Combinatorics/Polycubes/GroupedRounding/FiveAxisFirstOddComparison.claim
   digest: For five bilateral axes and one exceptional membership pattern, the grouped floor gaps at radii one and five both vanish. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
import D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.FiveAxisFirstOddComparison

open Finset Matrix D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber IntervalThresholdObstruction
open MembershipParityFill ParityScoreRounding
open FourAxisOddRadiusOnset FiniteOddRadiusOnset OddRadiusOneExceptionEventual SmallOddRadiusOnset

/-- Prefix dominance increases weight for every nonnegative descending weight vector. -/
private theorem weighted_sum_le_of_prefix_dominance (n : ℕ) (w a b : ℕ → ℤ)
    (nonneg : ∀ i < n, 0 ≤ w i)
    (descending : ∀ i < n - 1, w (i + 1) ≤ w i)
    (prefixCounts : ∀ k ≤ n, ∑ i ∈ range k, a i ≤ ∑ i ∈ range k, b i) :
    ∑ i ∈ range n, w i * a i ≤ ∑ i ∈ range n, w i * b i := by
  by_cases empty : n = 0
  · simp [empty]
  have lastIn : n - 1 < n := by omega
  have last := mul_le_mul_of_nonneg_left (prefixCounts n le_rfl) (nonneg _ lastIn)
  have sum :
      ∑ i ∈ range (n - 1), (w (i + 1) - w i) * (∑ j ∈ range (i + 1), b j) ≤
      ∑ i ∈ range (n - 1), (w (i + 1) - w i) * (∑ j ∈ range (i + 1), a j) := by
    apply sum_le_sum
    intro i hi
    have lt := mem_range.mp hi
    exact mul_le_mul_of_nonpos_left (prefixCounts _ (by omega)) (sub_nonpos.mpr (descending _ lt))
  have expandA := sum_range_by_parts w a n
  have expandB := sum_range_by_parts w b n
  simp only [smul_eq_mul] at expandA expandB
  rw [expandA, expandB]
  exact sub_le_sub last sum

namespace MaskEncoding

private def encode (S : Finset (Fin 5)) : ℕ := ∑ i ∈ S, 2 ^ i.val

private def decode (mask : ℕ) : Finset (Fin 5) :=
  univ.filter fun i => mask.testBit i.val

private theorem encode_lt : ∀ S : Finset (Fin 5), encode S < 32 := by
  decide

private theorem decode_encode : ∀ S : Finset (Fin 5), decode (encode S) = S := by
  decide

private theorem encode_decode : ∀ mask : Fin 32, encode (decode mask.val) = mask.val := by
  decide

private def prefixCount (mask k : ℕ) : ℕ :=
  ((List.range k).filter fun i => mask.testBit i).length

private def indicator (mask i : ℕ) : ℤ := if mask.testBit i then 1 else 0

private theorem prefix_count_exact : ∀ (mask : Fin 32) (k : Fin 6),
    (∑ i ∈ range k.val, indicator mask.val i) = (prefixCount mask.val k.val : ℤ) := by
  decide

private def score (weights : ℕ → ℤ) (mask : ℕ) : ℤ :=
  ∑ i ∈ range 5, weights i * indicator mask i

private theorem score_decode (weights : ℕ → ℤ) (mask : ℕ) :
    score weights mask = ∑ i ∈ decode mask, weights i.val := by
  unfold score decode
  rw [sum_filter]
  have same (i : Fin 5) : (if mask.testBit i.val then weights i.val else 0) =
      weights i.val * indicator mask i.val := by
    cases bit : mask.testBit i.val <;> simp [indicator, bit]
  simp_rw [same]
  exact (Fin.sum_univ_eq_sum_range (fun i => weights i * indicator mask i) 5).symm

private theorem score_of_prefix_dominance (weights : ℕ → ℤ) (small large : Fin 32)
    (nonnegative : ∀ i < 5, 0 ≤ weights i)
    (descending : ∀ i < 4, weights (i+1) ≤ weights i)
    (counts : ∀ k : Fin 6, prefixCount small.val k.val ≤ prefixCount large.val k.val) :
    score weights small.val ≤ score weights large.val := by
  apply weighted_sum_le_of_prefix_dominance 5 weights (indicator small.val) (indicator large.val)
  · exact nonnegative
  · exact descending
  · intro k hk
    let j : Fin 6 := ⟨k, by omega⟩
    change ∑ i ∈ range j.val, indicator small.val i ≤ ∑ i ∈ range j.val, indicator large.val i
    rw [prefix_count_exact small j, prefix_count_exact large j]
    exact_mod_cast counts j


end MaskEncoding
namespace CertificateMatrix

private abbrev Constraints (m : ℕ) := (Fin 5 × Bool) ⊕ Fin m

private def coefficients {m : ℕ} (rows : Fin m → Finset (Fin 5)) :
    Matrix (Constraints m) (Fin 5) ℤ :=
  fun r j => r.elim
    (fun side => if j = side.1 then if side.2 then -1 else 1 else 0)
    (fun i => if j ∈ rows i then -1 else 1)

private def offset (m : ℕ) : Constraints m → ℤ
  | Sum.inl (_, false) => 5
  | Sum.inl (_, true) => -1
  | Sum.inr _ => 0

private def slope (m : ℕ) : Constraints m → ℤ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

private theorem certificate_inequalities {m : ℕ} (rows : Fin m → Finset (Fin 5))
    (x : Fin 5 → ℝ) (s : ℝ)
    (box : ∀ i, 1 ≤ x i ∧ x i ≤ 5) (scores : ∀ i, s ≤ signedAxisScore (rows i) x) :
    ((coefficients rows).map fun z => (z : ℝ)) *ᵥ x ≤
      (fun r => (offset m r : ℝ)) - s • (fun r => (slope m r : ℝ)) := by
  intro r
  cases r with
  | inl side =>
    rcases side with ⟨i, reverse⟩
    cases reverse
    · simpa [coefficients, mulVec, dotProduct, offset, slope, Matrix.map_apply, ite_mul]
        using (box i).2
    · simpa [coefficients, mulVec, dotProduct, offset, slope, Matrix.map_apply, ite_mul]
        using neg_le_neg (box i).1
  | inr i =>
    have sum_eq (j : Fin 5) :
        ((if j ∈ rows i then -1 else 1 : ℤ) : ℝ) * x j =
          -((if j ∈ rows i then 1 else -1 : ℝ) * x j) := by
      split_ifs <;> simp
    have shape : (((coefficients rows).map fun z => (z : ℝ)) *ᵥ x) (Sum.inr i) =
        -(signedAxisScore (rows i) x) := by
      simp only [coefficients, Matrix.map_apply, Sum.elim_inr, mulVec, dotProduct]
      simp_rw [sum_eq, sum_neg_distrib]
      rfl
    rw [shape]
    simpa [offset, slope] using neg_le_neg (scores i)


end CertificateMatrix

open CertificateMatrix

namespace ScoreCertificates

private theorem score_certificate_margin {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix (I) (J) ℝ) (b scoreWeight y : I → ℝ)
    (nonnegative : 0 ≤ y) (annihilate : Aᵀ *ᵥ y = 0)
    (dependsOnScore : 0 < y ⬝ᵥ scoreWeight)
    (threshold : ℝ) (separates : y ⬝ᵥ b < threshold * (y ⬝ᵥ scoreWeight)) :
    ∃ upper < threshold, ∀ (x : J → ℝ) (s : ℝ),
      A *ᵥ x ≤ b - s • scoreWeight → s ≤ upper := by
  let upper := (y ⬝ᵥ b) / (y ⬝ᵥ scoreWeight)
  refine ⟨upper, (div_lt_iff₀ dependsOnScore).mpr separates, ?_⟩
  intro x s feasible
  have weighted : y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ (b - s • scoreWeight) := by
    unfold dotProduct
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (feasible i) (nonnegative i)
  rw [dotProduct_mulVec, ← mulVec_transpose, annihilate, zero_dotProduct,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at weighted
  exact (le_div_iff₀ dependsOnScore).mpr (by linarith)

private def orderedRows (masks : List ℕ) (i : Fin masks.length) : Finset (Fin 5) :=
  MaskEncoding.decode masks[i]

private def fromFlat {m : ℕ} (entries : List ℤ) : Constraints m → ℤ
  | Sum.inl (i, false) => entries[2 * i.val]!
  | Sum.inl (i, true) => entries[2 * i.val + 1]!
  | Sum.inr i => entries[10 + i.val]!

private def Certificate (masks : List ℕ) : Prop :=
  ∃ (threshold : ℤ) (x : Fin 5 → ℤ) (y : Constraints masks.length → ℤ),
    (∀ j, 1 ≤ x j ∧ x j ≤ 5 ∧ x j % 2 = 1) ∧
    (∀ i, threshold ≤ signedAxisScore (orderedRows masks i) x) ∧
    (∀ i, 0 ≤ y i) ∧
    (∀ j, ((coefficients (orderedRows masks))ᵀ *ᵥ y) j = 0) ∧
    0 < y ⬝ᵥ slope masks.length ∧
    y ⬝ᵥ offset masks.length < (threshold + 2) * (y ⬝ᵥ slope masks.length)

private theorem certificate_score_bounds (masks : List ℕ) (cert : Certificate masks) :
    ∃ (threshold : ℤ) (upper : ℝ), upper < (threshold : ℝ) + 2 ∧
      (∃ x : Fin 5 → ℤ, (∀ j, 1 ≤ x j ∧ x j ≤ 5 ∧ x j % 2 = 1) ∧
        ∀ i, threshold ≤ signedAxisScore (orderedRows masks i) x) ∧
      ∀ (x : Fin 5 → ℝ) (s : ℝ), (∀ j, 1 ≤ x j ∧ x j ≤ 5) →
        (∀ i, s ≤ signedAxisScore (orderedRows masks i) x) → s ≤ upper := by
  obtain ⟨threshold, grid, integerY, gridBox, gridScore, yNonnegative, cancel, positive, separate⟩ := cert
  let integerA := coefficients (orderedRows masks)
  let A := integerA.map fun z => (z : ℝ)
  let b : Constraints masks.length → ℝ := fun i => offset masks.length i
  let u : Constraints masks.length → ℝ := fun i => slope masks.length i
  let y : Constraints masks.length → ℝ := fun i => integerY i
  have nonnegative : 0 ≤ y := by
    intro i
    change (0 : ℝ) ≤ (integerY i : ℝ)
    exact_mod_cast yNonnegative i
  have annihilate : Aᵀ *ᵥ y = 0 := by
    funext j
    have identity : (Aᵀ *ᵥ y) j = ((integerAᵀ *ᵥ integerY) j : ℝ) := by
      simp only [A, y, Matrix.mulVec, dotProduct, transpose_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    rw [identity, show (integerAᵀ *ᵥ integerY) j = 0 from cancel j, Int.cast_zero, Pi.zero_apply]
  have counts : y ⬝ᵥ u = ((integerY ⬝ᵥ CertificateMatrix.slope masks.length : ℤ) : ℝ) := by
    simp only [y, u, dotProduct, Int.cast_sum, Int.cast_mul]
  have constant : y ⬝ᵥ b = ((integerY ⬝ᵥ CertificateMatrix.offset masks.length : ℤ) : ℝ) := by
    simp only [y, b, dotProduct, Int.cast_sum, Int.cast_mul]
  have positive' : 0 < y ⬝ᵥ u := by
    rw [counts]
    exact_mod_cast positive
  have separates : y ⬝ᵥ b < ((threshold : ℝ) + 2) * (y ⬝ᵥ u) := by
    rw [counts, constant]
    exact_mod_cast separate
  obtain ⟨upper, limit, bound⟩ :=
    score_certificate_margin A b u y nonnegative annihilate positive' _ separates
  exact ⟨threshold, upper, limit, ⟨grid, gridBox, gridScore⟩, fun x s box scores =>
    bound x s (certificate_inequalities (orderedRows masks) x s box scores)⟩


end ScoreCertificates

open ScoreCertificates

namespace CertificateInventory

private def certified : List (List ℕ) → Prop
  | [] => True
  | masks :: rest => Certificate masks ∧ certified rest

private theorem certificate_of_mem {masks : List ℕ} {inventory : List (List ℕ)}
    (member : masks ∈ inventory) (verified : certified inventory) : Certificate masks := by
  induction inventory with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with same | inTail
    · exact same ▸ verified.1
    · exact ih inTail verified.2

private theorem case1 : Certificate [0] := by
  refine ⟨(-5), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case2 : Certificate [1, 2, 4, 8, 16] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case3 : Certificate [1, 2, 4, 8] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 12, 0, 10, 0, 6, 0, 0, 0, 14, 1, 2, 4, 7], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case4 : Certificate [1, 2, 4, 24] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case5 : Certificate [1, 2, 4] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 4, 0, 2, 0, 0, 0, 6, 0, 6, 1, 2, 3], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case6 : Certificate [1, 2, 12, 20, 24] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case7 : Certificate [1, 2, 12, 20] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 4, 0, 2, 0, 0, 0, 6, 0, 0, 1, 2, 0, 3], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case8 : Certificate [1, 2, 12] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 4, 0, 2, 0, 0, 0, 0, 0, 6, 1, 2, 3], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case9 : Certificate [1, 2, 28] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case10 : Certificate [1, 2] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case11 : Certificate [1, 6, 10, 12, 18, 20, 24] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case12 : Certificate [1, 6, 10, 12, 18, 20] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case13 : Certificate [1, 6, 10, 12, 18] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case14 : Certificate [1, 6, 10, 12] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 8, 0, 2, 0, 0, 0, 0, 0, 18, 5, 4, 4, 5], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case15 : Certificate [1, 6, 10, 18, 28] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case16 : Certificate [1, 6, 10, 18] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case17 : Certificate [1, 6, 10, 28] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 4, 0, 0, 0, 2, 0, 0, 0, 6, 3, 2, 3, 2], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case18 : Certificate [1, 6, 10] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 1, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case19 : Certificate [1, 6, 26, 28] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case20 : Certificate [1, 6, 26] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case21 : Certificate [1, 6] := by
  refine ⟨(-3), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case22 : Certificate [1, 14, 22, 26, 28] := by
  refine ⟨(-1), fun i => ([3, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case23 : Certificate [1, 14, 22, 26] := by
  refine ⟨(-1), fun i => ([3, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case24 : Certificate [1, 14, 22] := by
  refine ⟨(-1), fun i => ([3, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case25 : Certificate [1, 14] := by
  refine ⟨(-1), fun i => ([3, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case26 : Certificate [1, 30] := by
  refine ⟨(-1), fun i => ([3, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case27 : Certificate [1] := by
  refine ⟨(1), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case28 : Certificate [3, 5, 6, 9, 10, 12, 17, 18, 20, 24] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case29 : Certificate [3, 5, 6, 9, 10, 12, 17, 18, 20] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case30 : Certificate [3, 5, 6, 9, 10, 12, 17, 18] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case31 : Certificate [3, 5, 6, 9, 10, 12, 17] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case32 : Certificate [3, 5, 6, 9, 10, 12] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [6, 6, 0, 0, 0, 0, 0, 0, 0, 48, 9, 7, 8, 8, 7, 9], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case33 : Certificate [3, 5, 6, 9, 10, 17, 18, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case34 : Certificate [3, 5, 6, 9, 10, 17, 18] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case35 : Certificate [3, 5, 6, 9, 10, 17, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case36 : Certificate [3, 5, 6, 9, 10, 17] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case37 : Certificate [3, 5, 6, 9, 10, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case38 : Certificate [3, 5, 6, 9, 10] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 2, 0, 0, 0, 10, 1, 2, 2, 3, 2], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case39 : Certificate [3, 5, 6, 9, 17, 26, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case40 : Certificate [3, 5, 6, 9, 17, 26] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case41 : Certificate [3, 5, 6, 9, 17] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case42 : Certificate [3, 5, 6, 9, 26, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case43 : Certificate [3, 5, 6, 9, 26] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case44 : Certificate [3, 5, 6, 9] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 2, 0, 6, 1, 1, 2, 2], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case45 : Certificate [3, 5, 6, 25, 26, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case46 : Certificate [3, 5, 6, 25, 26] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case47 : Certificate [3, 5, 6, 25] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case48 : Certificate [3, 5, 6] := by
  refine ⟨(3), fun i => ([5, 5, 5, 1, 1] : List ℤ)[i.val]!,
    fromFlat [4, 0, 2, 0, 0, 0, 0, 6, 0, 6, 3, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case49 : Certificate [3, 5, 9, 14, 17, 22, 26, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case50 : Certificate [3, 5, 9, 14, 17, 22, 26] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case51 : Certificate [3, 5, 9, 14, 17, 22] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case52 : Certificate [3, 5, 9, 14, 17] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case53 : Certificate [3, 5, 9, 14, 22, 26, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case54 : Certificate [3, 5, 9, 14, 22, 26] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case55 : Certificate [3, 5, 9, 14, 22] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case56 : Certificate [3, 5, 9, 14] := by
  refine ⟨(1), fun i => ([5, 3, 3, 3, 1] : List ℤ)[i.val]!,
    fromFlat [8, 0, 2, 0, 0, 0, 0, 0, 0, 18, 5, 4, 4, 5], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case57 : Certificate [3, 5, 9, 17, 30] := by
  refine ⟨(1), fun i => ([3, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [4, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case58 : Certificate [3, 5, 9, 17] := by
  refine ⟨(3), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case59 : Certificate [3, 5, 9, 30] := by
  refine ⟨(1), fun i => ([3, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [8, 0, 2, 0, 0, 0, 0, 0, 0, 8, 5, 4, 4, 5], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case60 : Certificate [3, 5, 9] := by
  refine ⟨(3), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [6, 0, 0, 4, 0, 2, 0, 0, 0, 6, 1, 2, 3], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case61 : Certificate [3, 5, 14, 22, 25, 26, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case62 : Certificate [3, 5, 14, 22, 25, 26] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case63 : Certificate [3, 5, 14, 22, 25] := by
  refine ⟨(1), fun i => ([5, 3, 3, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case64 : Certificate [3, 5, 14, 22] := by
  refine ⟨(3), fun i => ([5, 5, 5, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case65 : Certificate [3, 5, 14, 25] := by
  refine ⟨(1), fun i => ([5, 3, 3, 1, 1] : List ℤ)[i.val]!,
    fromFlat [8, 0, 2, 0, 0, 0, 0, 0, 0, 10, 5, 4, 5, 4], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case66 : Certificate [3, 5, 14] := by
  refine ⟨(3), fun i => ([5, 5, 5, 1, 1] : List ℤ)[i.val]!,
    fromFlat [4, 0, 2, 0, 0, 0, 0, 4, 0, 6, 3, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case67 : Certificate [3, 5, 25, 30] := by
  refine ⟨(1), fun i => ([3, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case68 : Certificate [3, 5, 25] := by
  refine ⟨(3), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case69 : Certificate [3, 5, 30] := by
  refine ⟨(3), fun i => ([5, 3, 3, 1, 1] : List ℤ)[i.val]!,
    fromFlat [4, 0, 2, 0, 0, 0, 0, 4, 0, 4, 3, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case70 : Certificate [3, 5] := by
  refine ⟨(3), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case71 : Certificate [3, 13, 14, 21, 22, 25, 26, 28] := by
  refine ⟨(-1), fun i => ([1, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case72 : Certificate [3, 13, 14, 21, 22, 25, 26] := by
  refine ⟨(1), fun i => ([3, 3, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case73 : Certificate [3, 13, 14, 21, 22, 25] := by
  refine ⟨(1), fun i => ([3, 3, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case74 : Certificate [3, 13, 14, 21, 22] := by
  refine ⟨(3), fun i => ([5, 5, 3, 1, 1] : List ℤ)[i.val]!,
    fromFlat [4, 0, 2, 0, 0, 0, 0, 6, 0, 0, 3, 0, 0, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case75 : Certificate [3, 13, 14, 21, 25] := by
  refine ⟨(1), fun i => ([3, 3, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case76 : Certificate [3, 13, 14, 21] := by
  refine ⟨(3), fun i => ([5, 5, 3, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case77 : Certificate [3, 13, 14] := by
  refine ⟨(3), fun i => ([5, 5, 1, 3, 1] : List ℤ)[i.val]!,
    fromFlat [4, 0, 2, 0, 0, 0, 0, 0, 0, 6, 3, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case78 : Certificate [3, 13, 21, 25] := by
  refine ⟨(3), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case79 : Certificate [3, 13, 21, 30] := by
  refine ⟨(3), fun i => ([5, 3, 3, 1, 1] : List ℤ)[i.val]!,
    fromFlat [4, 0, 2, 0, 0, 0, 0, 4, 0, 0, 3, 0, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case80 : Certificate [3, 13, 21] := by
  refine ⟨(3), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case81 : Certificate [3, 13, 30] := by
  refine ⟨(3), fun i => ([5, 3, 1, 3, 1] : List ℤ)[i.val]!,
    fromFlat [4, 0, 2, 0, 0, 0, 0, 0, 0, 4, 3, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case82 : Certificate [3, 13] := by
  refine ⟨(3), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case83 : Certificate [3, 29, 30] := by
  refine ⟨(5), fun i => ([5, 5, 1, 1, 3] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case84 : Certificate [3, 29] := by
  refine ⟨(5), fun i => ([5, 3, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case85 : Certificate [3] := by
  refine ⟨(7), fun i => ([5, 5, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case86 : Certificate [7, 11, 13, 14, 19, 21, 22, 25, 26, 28] := by
  refine ⟨(5), fun i => ([5, 5, 5, 5, 5] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case87 : Certificate [7, 11, 13, 14, 19, 21, 22, 25, 26] := by
  refine ⟨(5), fun i => ([5, 5, 5, 5, 5] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case88 : Certificate [7, 11, 13, 14, 19, 21, 22, 25] := by
  refine ⟨(5), fun i => ([5, 5, 5, 5, 5] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case89 : Certificate [7, 11, 13, 14, 19, 21, 22] := by
  refine ⟨(5), fun i => ([5, 5, 5, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case90 : Certificate [7, 11, 13, 14, 19, 21, 25] := by
  refine ⟨(5), fun i => ([5, 5, 5, 5, 5] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case91 : Certificate [7, 11, 13, 14, 19, 21] := by
  refine ⟨(5), fun i => ([5, 5, 5, 1, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case92 : Certificate [7, 11, 13, 14, 19] := by
  refine ⟨(5), fun i => ([5, 5, 1, 5, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case93 : Certificate [7, 11, 13, 14] := by
  refine ⟨(9), fun i => ([5, 5, 5, 5, 1] : List ℤ)[i.val]!,
    fromFlat [12, 0, 10, 0, 6, 0, 0, 0, 0, 14, 7, 4, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case94 : Certificate [7, 11, 13, 19, 21, 25, 30] := by
  refine ⟨(5), fun i => ([5, 3, 3, 3, 3] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case95 : Certificate [7, 11, 13, 19, 21, 25] := by
  refine ⟨(5), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case96 : Certificate [7, 11, 13, 19, 21, 30] := by
  refine ⟨(5), fun i => ([5, 3, 3, 3, 3] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case97 : Certificate [7, 11, 13, 19, 21] := by
  refine ⟨(5), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case98 : Certificate [7, 11, 13, 19, 30] := by
  refine ⟨(5), fun i => ([5, 3, 3, 3, 3] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case99 : Certificate [7, 11, 13, 19] := by
  refine ⟨(5), fun i => ([5, 1, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case100 : Certificate [7, 11, 13, 30] := by
  refine ⟨(9), fun i => ([5, 5, 5, 5, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case101 : Certificate [7, 11, 13] := by
  refine ⟨(9), fun i => ([5, 5, 5, 5, 1] : List ℤ)[i.val]!,
    fromFlat [6, 0, 4, 0, 2, 0, 0, 0, 0, 6, 3, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case102 : Certificate [7, 11, 19, 29, 30] := by
  refine ⟨(7), fun i => ([5, 5, 3, 3, 3] : List ℤ)[i.val]!,
    fromFlat [10, 0, 8, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case103 : Certificate [7, 11, 19, 29] := by
  refine ⟨(7), fun i => ([5, 5, 3, 3, 3] : List ℤ)[i.val]!,
    fromFlat [6, 0, 4, 0, 0, 2, 0, 0, 0, 0, 1, 2, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case104 : Certificate [7, 11, 19] := by
  refine ⟨(9), fun i => ([5, 5, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case105 : Certificate [7, 11, 29, 30] := by
  refine ⟨(9), fun i => ([5, 5, 5, 5, 1] : List ℤ)[i.val]!,
    fromFlat [0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case106 : Certificate [7, 11, 29] := by
  refine ⟨(9), fun i => ([5, 5, 5, 5, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case107 : Certificate [7, 11] := by
  refine ⟨(9), fun i => ([5, 5, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case108 : Certificate [7, 27, 29, 30] := by
  refine ⟨(9), fun i => ([5, 5, 5, 1, 3] : List ℤ)[i.val]!,
    fromFlat [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case109 : Certificate [7, 27, 29] := by
  refine ⟨(9), fun i => ([5, 5, 5, 1, 3] : List ℤ)[i.val]!,
    fromFlat [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case110 : Certificate [7, 27] := by
  refine ⟨(9), fun i => ([5, 5, 1, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case111 : Certificate [7] := by
  refine ⟨(13), fun i => ([5, 5, 5, 1, 1] : List ℤ)[i.val]!,
    fromFlat [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case112 : Certificate [15, 23, 27, 29, 30] := by
  refine ⟨(15), fun i => ([5, 5, 5, 5, 5] : List ℤ)[i.val]!,
    fromFlat [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case113 : Certificate [15, 23, 27, 29] := by
  refine ⟨(15), fun i => ([5, 5, 5, 5, 5] : List ℤ)[i.val]!,
    fromFlat [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case114 : Certificate [15, 23, 27] := by
  refine ⟨(15), fun i => ([5, 5, 5, 5, 5] : List ℤ)[i.val]!,
    fromFlat [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case115 : Certificate [15, 23] := by
  refine ⟨(15), fun i => ([5, 5, 5, 1, 1] : List ℤ)[i.val]!,
    fromFlat [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case116 : Certificate [15] := by
  refine ⟨(19), fun i => ([5, 5, 5, 5, 1] : List ℤ)[i.val]!,
    fromFlat [1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem case117 : Certificate [31] := by
  refine ⟨(25), fun i => ([5, 5, 5, 5, 5] : List ℤ)[i.val]!,
    fromFlat [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def inventory : List (List ℕ) := [
  [0],
  [1, 2, 4, 8, 16],
  [1, 2, 4, 8],
  [1, 2, 4, 24],
  [1, 2, 4],
  [1, 2, 12, 20, 24],
  [1, 2, 12, 20],
  [1, 2, 12],
  [1, 2, 28],
  [1, 2],
  [1, 6, 10, 12, 18, 20, 24],
  [1, 6, 10, 12, 18, 20],
  [1, 6, 10, 12, 18],
  [1, 6, 10, 12],
  [1, 6, 10, 18, 28],
  [1, 6, 10, 18],
  [1, 6, 10, 28],
  [1, 6, 10],
  [1, 6, 26, 28],
  [1, 6, 26],
  [1, 6],
  [1, 14, 22, 26, 28],
  [1, 14, 22, 26],
  [1, 14, 22],
  [1, 14],
  [1, 30],
  [1],
  [3, 5, 6, 9, 10, 12, 17, 18, 20, 24],
  [3, 5, 6, 9, 10, 12, 17, 18, 20],
  [3, 5, 6, 9, 10, 12, 17, 18],
  [3, 5, 6, 9, 10, 12, 17],
  [3, 5, 6, 9, 10, 12],
  [3, 5, 6, 9, 10, 17, 18, 28],
  [3, 5, 6, 9, 10, 17, 18],
  [3, 5, 6, 9, 10, 17, 28],
  [3, 5, 6, 9, 10, 17],
  [3, 5, 6, 9, 10, 28],
  [3, 5, 6, 9, 10],
  [3, 5, 6, 9, 17, 26, 28],
  [3, 5, 6, 9, 17, 26],
  [3, 5, 6, 9, 17],
  [3, 5, 6, 9, 26, 28],
  [3, 5, 6, 9, 26],
  [3, 5, 6, 9],
  [3, 5, 6, 25, 26, 28],
  [3, 5, 6, 25, 26],
  [3, 5, 6, 25],
  [3, 5, 6],
  [3, 5, 9, 14, 17, 22, 26, 28],
  [3, 5, 9, 14, 17, 22, 26],
  [3, 5, 9, 14, 17, 22],
  [3, 5, 9, 14, 17],
  [3, 5, 9, 14, 22, 26, 28],
  [3, 5, 9, 14, 22, 26],
  [3, 5, 9, 14, 22],
  [3, 5, 9, 14],
  [3, 5, 9, 17, 30],
  [3, 5, 9, 17],
  [3, 5, 9, 30],
  [3, 5, 9],
  [3, 5, 14, 22, 25, 26, 28],
  [3, 5, 14, 22, 25, 26],
  [3, 5, 14, 22, 25],
  [3, 5, 14, 22],
  [3, 5, 14, 25],
  [3, 5, 14],
  [3, 5, 25, 30],
  [3, 5, 25],
  [3, 5, 30],
  [3, 5],
  [3, 13, 14, 21, 22, 25, 26, 28],
  [3, 13, 14, 21, 22, 25, 26],
  [3, 13, 14, 21, 22, 25],
  [3, 13, 14, 21, 22],
  [3, 13, 14, 21, 25],
  [3, 13, 14, 21],
  [3, 13, 14],
  [3, 13, 21, 25],
  [3, 13, 21, 30],
  [3, 13, 21],
  [3, 13, 30],
  [3, 13],
  [3, 29, 30],
  [3, 29],
  [3],
  [7, 11, 13, 14, 19, 21, 22, 25, 26, 28],
  [7, 11, 13, 14, 19, 21, 22, 25, 26],
  [7, 11, 13, 14, 19, 21, 22, 25],
  [7, 11, 13, 14, 19, 21, 22],
  [7, 11, 13, 14, 19, 21, 25],
  [7, 11, 13, 14, 19, 21],
  [7, 11, 13, 14, 19],
  [7, 11, 13, 14],
  [7, 11, 13, 19, 21, 25, 30],
  [7, 11, 13, 19, 21, 25],
  [7, 11, 13, 19, 21, 30],
  [7, 11, 13, 19, 21],
  [7, 11, 13, 19, 30],
  [7, 11, 13, 19],
  [7, 11, 13, 30],
  [7, 11, 13],
  [7, 11, 19, 29, 30],
  [7, 11, 19, 29],
  [7, 11, 19],
  [7, 11, 29, 30],
  [7, 11, 29],
  [7, 11],
  [7, 27, 29, 30],
  [7, 27, 29],
  [7, 27],
  [7],
  [15, 23, 27, 29, 30],
  [15, 23, 27, 29],
  [15, 23, 27],
  [15, 23],
  [15],
  [31]]

set_option maxRecDepth 4096 in
private theorem verified : certified inventory := by
  exact ⟨case1, ⟨case2, ⟨case3, ⟨case4, ⟨case5, ⟨case6, ⟨case7, ⟨case8, ⟨case9, ⟨case10, ⟨case11, ⟨case12, ⟨case13, ⟨case14, ⟨case15, ⟨case16, ⟨case17, ⟨case18, ⟨case19, ⟨case20, ⟨case21, ⟨case22, ⟨case23, ⟨case24, ⟨case25, ⟨case26, ⟨case27, ⟨case28, ⟨case29, ⟨case30, ⟨case31, ⟨case32, ⟨case33, ⟨case34, ⟨case35, ⟨case36, ⟨case37, ⟨case38, ⟨case39, ⟨case40, ⟨case41, ⟨case42, ⟨case43, ⟨case44, ⟨case45, ⟨case46, ⟨case47, ⟨case48, ⟨case49, ⟨case50, ⟨case51, ⟨case52, ⟨case53, ⟨case54, ⟨case55, ⟨case56, ⟨case57, ⟨case58, ⟨case59, ⟨case60, ⟨case61, ⟨case62, ⟨case63, ⟨case64, ⟨case65, ⟨case66, ⟨case67, ⟨case68, ⟨case69, ⟨case70, ⟨case71, ⟨case72, ⟨case73, ⟨case74, ⟨case75, ⟨case76, ⟨case77, ⟨case78, ⟨case79, ⟨case80, ⟨case81, ⟨case82, ⟨case83, ⟨case84, ⟨case85, ⟨case86, ⟨case87, ⟨case88, ⟨case89, ⟨case90, ⟨case91, ⟨case92, ⟨case93, ⟨case94, ⟨case95, ⟨case96, ⟨case97, ⟨case98, ⟨case99, ⟨case100, ⟨case101, ⟨case102, ⟨case103, ⟨case104, ⟨case105, ⟨case106, ⟨case107, ⟨case108, ⟨case109, ⟨case110, ⟨case111, ⟨case112, ⟨case113, ⟨case114, ⟨case115, ⟨case116, ⟨case117, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem inventory_certificate {masks : List ℕ} (member : masks ∈ inventory) :
    Certificate masks :=
  certificate_of_mem member verified


end CertificateInventory
private def upsets (relation : Nat → Nat → Bool)
    (remaining : Nat) (unknown included : List Nat) : List (List Nat) :=
  match remaining, unknown with
  | 0, _ => [included]
  | _, [] => [included]
  | n + 1, pivot :: rest =>
    let forcedWin := rest.filter (relation pivot)
    let ifWin := upsets relation n (rest.filter fun m => !relation pivot m)
      (pivot :: forcedWin ++ included)
    let ifLose := upsets relation n (rest.filter fun m => !relation m pivot) included
    ifWin ++ ifLose

private theorem list_coverage (relation : Nat → Nat → Bool) (chosen : Nat → Bool)
    (closed : ∀ a b, relation a b = true → chosen a = true → chosen b = true)
    (remaining : Nat) (unknown included : List Nat)
    (length : unknown.length ≤ remaining)
    (known : ∀ a ∈ included, chosen a = true)
    (covers : ∀ a, chosen a = true → a ∈ unknown ∨ a ∈ included) :
    ∃ out ∈ upsets relation remaining unknown included, ∀ a, a ∈ out ↔ chosen a = true := by
  induction remaining generalizing unknown included with
  | zero =>
    have empty : unknown = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero length)
    subst unknown
    exact ⟨included, by simp [upsets], fun a => ⟨known a, fun h => by simpa using covers a h⟩⟩
  | succ n ih =>
    cases unknown with
    | nil =>
      exact ⟨included, by simp [upsets], fun a => ⟨known a, fun h => by simpa using covers a h⟩⟩
    | cons pivot rest =>
      have shorter : rest.length ≤ n := by simpa using length
      by_cases select : chosen pivot = true
      · let keep := rest.filter fun m => !relation pivot m
        let selected := pivot :: rest.filter (relation pivot) ++ included
        have size : keep.length ≤ n := (List.length_filter_le _ _).trans shorter
        have allChosen (a : Nat) (ha : a ∈ selected) : chosen a = true := by
          rcases (by simpa [selected] using ha :
            a = pivot ∨ a ∈ rest.filter (relation pivot) ∨ a ∈ included) with same | force | old
          · simpa [same] using select
          · exact closed pivot a (List.mem_filter.mp force).2 select
          · exact known a old
        have allCovered (a : Nat) (ha : chosen a = true) : a ∈ keep ∨ a ∈ selected := by
          rcases covers a ha with first | old
          · rcases List.mem_cons.mp first with same | restMember
            · exact Or.inr (by simp [selected, same])
            · by_cases force : relation pivot a = true
              · exact Or.inr (by simp [selected, List.mem_filter, restMember, force])
              · exact Or.inl (by simp [keep, List.mem_filter, restMember, force])
          · exact Or.inr (by simp [selected, old])
        obtain ⟨out, hit, exactSet⟩ := ih keep selected size allChosen allCovered
        exact ⟨out, by simpa [upsets, keep, selected] using Or.inl hit, exactSet⟩
      · let keep := rest.filter fun m => !relation m pivot
        have size : keep.length ≤ n := (List.length_filter_le _ _).trans shorter
        have allCovered (a : Nat) (ha : chosen a = true) : a ∈ keep ∨ a ∈ included := by
          rcases covers a ha with first | old
          · rcases List.mem_cons.mp first with same | restMember
            · exact (select (same ▸ ha)).elim
            · have keepA : relation a pivot ≠ true := fun force => select (closed a pivot force ha)
              exact Or.inl (by simp [keep, List.mem_filter, restMember, keepA])
          · exact Or.inr old
        obtain ⟨out, hit, exactSet⟩ := ih keep included size known allCovered
        exact ⟨out, by simpa [upsets, keep] using Or.inr hit, exactSet⟩

/-- Every closed truth family on the 32 masks appears in the propagation search. -/
private theorem closed_mask_family_in_search (relation : Nat → Nat → Bool) (chosen : Nat → Bool)
    (closed : ∀ a b, relation a b = true → chosen a = true → chosen b = true)
    (range : ∀ a, chosen a = true → a < 32) :
    ∃ out ∈ upsets relation 32 (List.range 32) [], ∀ a, a ∈ out ↔ chosen a = true :=
  list_coverage relation chosen closed 32 (List.range 32) [] (by simp) (by simp)
    (fun a ha => Or.inl (List.mem_range.mpr (range a ha)))

namespace DominanceCoverage

private def dominates (lower upper : ℕ) : Bool :=
  decide (upper < 32) && (List.range 6).all fun i => MaskEncoding.prefixCount lower i ≤
    MaskEncoding.prefixCount upper i

private def minimalMasks (winning : List ℕ) : List ℕ :=
  (List.range 32).filter fun mask => winning.contains mask &&
    !(winning.any fun sub => sub != mask && sub &&& mask == sub)

private def exceptional : List ℕ := [3, 13, 21, 25, 30]

private def covered (winning : List ℕ) : Bool :=
  winning.isEmpty || minimalMasks winning == exceptional ||
    CertificateInventory.inventory.contains (minimalMasks winning)

private theorem finite_coverage : (upsets dominates 32 (List.range 32) []).all covered = true := by
  decide +kernel

private theorem closed_family_has_certificate_or_exception (chosen : ℕ → Bool)
    (closed : ∀ a b, dominates a b = true → chosen a = true → chosen b = true)
    (within : ∀ a, chosen a = true → a < 32) (nonempty : ∃ a, chosen a = true) :
    ∃ winning : List ℕ, (∀ a, a ∈ winning ↔ chosen a = true) ∧
      (minimalMasks winning = [3, 13, 21, 25, 30] ∨ Certificate (minimalMasks winning)) := by
  obtain ⟨winning, enumerated, exactFamily⟩ :=
    closed_mask_family_in_search dominates chosen closed within
  obtain ⟨a, ha⟩ := nonempty
  have notEmpty : winning.isEmpty = false := by
    cases winning with
    | nil => exact False.elim (by simpa using (exactFamily a).mpr ha)
    | cons _ _ => rfl
  have hit := List.all_eq_true.mp finite_coverage winning enumerated
  simp only [covered, notEmpty, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
    List.contains_eq_mem] at hit
  exact ⟨winning, exactFamily, hit.imp (by simp [exceptional]) (fun h => CertificateInventory.inventory_certificate (of_decide_eq_true h))⟩


end DominanceCoverage

open DominanceCoverage MaskEncoding

namespace WeightedMasks

private def extended (w : Fin 5 → ℕ) (i : ℕ) : ℤ :=
  if hi : i < 5 then w ⟨i, hi⟩ else 0

private def selected (w : Fin 5 → ℕ) (q a : ℕ) : Bool :=
  decide (a < 32 ∧ (q : ℤ) ≤ score (extended w) a)

private theorem selected_iff (w : Fin 5 → ℕ) (q a : ℕ) :
    selected w q a = true ↔ a < 32 ∧ winning w q (decode a) := by
  rw [selected, decide_eq_true_eq, score_decode, winning]
  have total : ∑ i ∈ decode a, extended w i.val = ((∑ i ∈ decode a, w i) : ℤ) := by
    simp [extended]
  rw [total]
  exact and_congr_right fun _ => by exact_mod_cast Iff.rfl


private theorem closure (w : Fin 5 → ℕ) (q : ℕ) (ordered : Antitone w) :
    ∀ a b, dominates a b = true → selected w q a = true → selected w q b = true := by
  intro a b dominant picked
  obtain ⟨rightBound, prefixes⟩ := (by simpa [dominates] using dominant : b < 32 ∧ ∀ i < 6, prefixCount a i ≤ prefixCount b i)
  have bWithin : b < 32 := rightBound
  obtain ⟨aWithin, aScore⟩ := of_decide_eq_true picked
  have counts (i : Fin 6) : prefixCount a i.val ≤ prefixCount b i.val :=
    prefixes i i.isLt
  have nonnegative (i : ℕ) : 0 ≤ extended w i := by
    unfold extended
    split <;> positivity
  have descending (i : ℕ) (small : i < 4) :
      extended w (i + 1) ≤ extended w i := by
    let left : Fin 5 := ⟨i, by omega⟩
    let right : Fin 5 := ⟨i + 1, by omega⟩
    have lower : left ≤ right := by change i ≤ i + 1; omega
    rw [extended, dite_eq_left (by omega), extended, dite_eq_left (by omega)]
    exact_mod_cast ordered lower
  have larger := score_of_prefix_dominance (extended w) ⟨a, aWithin⟩ ⟨b, bWithin⟩
    (fun i _ => nonnegative i) descending counts
  exact decide_eq_true ⟨bWithin, aScore.trans larger⟩

private theorem subset_decode : ∀ a b : Fin 32,
    a.val &&& b.val = a.val ↔ decode a.val ⊆ decode b.val := by
  decide +kernel

private theorem decode_injective_on_range {a b : ℕ} (ha : a < 32) (hb : b < 32)
    (same : decode a = decode b) : a = b := by
  have aRound : encode (decode a) = a := encode_decode ⟨a, ha⟩
  have bRound : encode (decode b) = b := encode_decode ⟨b, hb⟩
  exact aRound.symm.trans ((congrArg encode same).trans bRound)

private theorem mem_minimalMasks_iff (w : Fin 5 → ℕ) (q : ℕ) (winningMasks : List ℕ)
    (exactMask : ∀ a, a ∈ winningMasks ↔ selected w q a = true) (a : ℕ) :
    a ∈ minimalMasks winningMasks ↔ a < 32 ∧ minimalWinner w q (decode a) := by
  have chosen (b : ℕ) : b ∈ winningMasks ↔ b < 32 ∧ winning w q (decode b) :=
    (exactMask b).trans (selected_iff w q b)
  let properSub (b : ℕ) : Bool := b != a && b &&& a == b
  have prohibited (b : ℕ) : properSub b = true ↔ b ≠ a ∧ b &&& a = b := by
    simp [properSub]
  constructor
  · intro member
    obtain ⟨inRange, good⟩ := List.mem_filter.mp member
    have ha := List.mem_range.mp inRange
    obtain ⟨found, minimal⟩ := (by simpa only [Bool.and_eq_true] using good :
      winningMasks.contains a = true ∧ (!winningMasks.any properSub) = true)
    have wins := ((chosen a).mp (of_decide_eq_true (by simpa only [List.contains_eq_mem] using found))).2
    refine ⟨ha, wins, fun T proper hT => ?_⟩
    let b := encode T
    have hb : b < 32 := encode_lt T
    have decodeB : decode b = T := decode_encode T
    have hmem : b ∈ winningMasks := (chosen b).mpr ⟨hb, decodeB.symm ▸ hT⟩
    have sub : decode b ⊆ decode a := decodeB.symm ▸ proper.subset
    have distinct : b ≠ a := fun same => proper.ne (decodeB.symm.trans (congrArg decode same))
    have foundSub : winningMasks.any properSub = true := List.any_eq_true.mpr ⟨b, hmem,
      (prohibited b).mpr ⟨distinct, (subset_decode ⟨b, hb⟩ ⟨a, ha⟩).mpr sub⟩⟩
    simp [foundSub] at minimal
  · rintro ⟨ha, hwin, hminimal⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr ha, ?_⟩
    simp only [Bool.and_eq_true]
    constructor
    · simpa only [List.contains_eq_mem, decide_eq_true_eq] using (chosen a).mpr ⟨ha, hwin⟩
    · change (!winningMasks.any properSub) = true
      suffices winningMasks.any properSub = false by simp [this]
      apply Bool.eq_false_iff.mpr
      intro existsSub
      obtain ⟨b, bMember, hbTest⟩ := List.any_eq_true.mp existsSub
      obtain ⟨hb, bWin⟩ := (chosen b).mp bMember
      obtain ⟨different, maskSub⟩ := (prohibited b).mp hbTest
      have sub := (subset_decode ⟨b, hb⟩ ⟨a, ha⟩).mp maskSub
      have distinct : decode b ≠ decode a :=
        fun same => different (decode_injective_on_range hb ha same)
      exact hminimal _ (lt_of_le_of_ne sub distinct) bWin

private theorem essential_iff_minimal {M : Finset (Finset (Fin 5))}
    {w : Fin 5 → ℕ} {q : ℕ}
    (represents : ∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S)
    (S : Finset (Fin 5)) : S ∈ essentialRows M ↔ minimalWinner w q S := by
  rw [mem_essentialRows]
  constructor
  · intro minimal
    refine ⟨(represents S).mp ⟨S, minimal.prop, Subset.rfl⟩, fun T proper wins => ?_⟩
    obtain ⟨U, hU, sub⟩ := (represents T).mpr wins
    have same := minimal.eq_of_le hU (sub.trans proper.subset)
    exact proper.not_ge (same ▸ sub)
  · intro minimal
    obtain ⟨U, hU, sub⟩ := (represents S).mpr minimal.1
    have same : U = S := by
      by_contra distinct
      exact minimal.2 U (lt_of_le_of_ne sub distinct) ((represents U).mp ⟨U, hU, Subset.rfl⟩)
    refine ⟨same ▸ hU, ?_⟩
    intro T hT subT
    by_contra outside
    have distinct : T ≠ S := fun equal => outside (equal ▸ le_rfl)
    exact minimal.2 T (lt_of_le_of_ne subT distinct) ((represents T).mp ⟨T, hT, Subset.rfl⟩)

private theorem sorted_cover_has_certificate_or_exception
    (M : Finset (Finset (Fin 5))) (nonempty : M.Nonempty)
    (w : Fin 5 → ℕ) (q : ℕ) (ordered : Antitone w)
    (represents : ∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S) :
    ∃ masks : List ℕ, (∀ S, S ∈ essentialRows M ↔ ∃ i, orderedRows masks i = S) ∧
      (masks = [3, 13, 21, 25, 30] ∨ Certificate masks) := by
  obtain ⟨S, hS⟩ := nonempty
  have someMask : ∃ a, selected w q a = true := by
    refine ⟨encode S, (selected_iff w q _).mpr ⟨encode_lt S, ?_⟩⟩
    rw [decode_encode]
    exact (represents S).mp ⟨S, hS, Subset.rfl⟩
  obtain ⟨winningMasks, exactMask, cases⟩ :=
    closed_family_has_certificate_or_exception (selected w q) (closure w q ordered)
      (fun a ha => ((selected_iff w q a).mp ha).1) someMask
  let masks := minimalMasks winningMasks
  refine ⟨masks, fun row => ?_, cases⟩
  rw [essential_iff_minimal represents]
  constructor
  · intro minimal
    have member : encode row ∈ masks :=
      (mem_minimalMasks_iff w q winningMasks exactMask _).mpr
        ⟨encode_lt row, by simpa only [decode_encode] using minimal⟩
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
    exact ⟨⟨i, hi⟩, by simp [orderedRows, eq, decode_encode]⟩
  · rintro ⟨i, rfl⟩
    exact (mem_minimalMasks_iff w q winningMasks exactMask _).mp
      (List.getElem_mem i.isLt) |>.2


end WeightedMasks

open WeightedMasks

namespace RelabeledMasks

private abbrev Row := Finset (Fin 5)

private theorem subset_relabel (e : Equiv.Perm (Fin 5)) (A B : Row) :
    e.finsetCongr A ⊆ e.finsetCongr B ↔ A ⊆ B :=
  Finset.map_subset_map

private theorem strictSubset_relabel (e : Equiv.Perm (Fin 5)) (A B : Row) :
    e.finsetCongr A ⊂ e.finsetCongr B ↔ A ⊂ B := by
  simp only [lt_iff_le_not_ge]
  exact and_congr (subset_relabel e A B) (not_congr (subset_relabel e B A))

private theorem winning_relabel (w : Fin 5 → ℕ) (q : ℕ)
    (e : Equiv.Perm (Fin 5)) (S : Row) :
    winning (w ∘ e) q S ↔ winning w q (e.finsetCongr S) := by
  simp [winning, Finset.sum_map]

private theorem minimalWinner_relabel (w : Fin 5 → ℕ) (q : ℕ)
    (e : Equiv.Perm (Fin 5)) (S : Row) :
    minimalWinner (w ∘ e) q S ↔ minimalWinner w q (e.finsetCongr S) := by
  refine and_congr (winning_relabel w q e S) ?_
  constructor
  · intro minimal T strict wins
    obtain ⟨T', rfl⟩ := e.finsetCongr.surjective T
    exact minimal T' ((strictSubset_relabel e T' S).mp strict)
      ((winning_relabel w q e T').mpr wins)
  · intro minimal T strict wins
    exact minimal (e.finsetCongr T) ((strictSubset_relabel e T S).mpr strict)
      ((winning_relabel w q e T).mp wins)

private theorem weighted_cover_has_certificate_or_exception
    (M : Finset Row) (nonempty : M.Nonempty) (threshold : NaturalThreshold M) :
    ∃ (e : Equiv.Perm (Fin 5)) (masks : List ℕ),
      (∀ S, S ∈ essentialRows M ↔ ∃ i, e.finsetCongr (orderedRows masks i) = S) ∧
      (masks = [3, 13, 21, 25, 30] ∨ Certificate masks) := by
  obtain ⟨w, q, represents⟩ := threshold
  let e := (Fin.revPerm : Equiv.Perm (Fin 5)).trans (Tuple.sort w)
  let relabeled : Finset Row := univ.filter fun S => e.finsetCongr S ∈ M
  have member (S : Row) : S ∈ relabeled ↔ e.finsetCongr S ∈ M :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ S, h⟩⟩
  have sorted : Antitone (w ∘ e) :=
    (Tuple.monotone_sort w).comp_antitone Fin.rev_anti
  have relabeledRepresents (S : Row) :
      (∃ U ∈ relabeled, U ⊆ S) ↔ winning (w ∘ e) q S := by
    rw [winning_relabel, ← represents]
    constructor
    · rintro ⟨U, inCover, contained⟩
      exact ⟨e.finsetCongr U, (member U).mp inCover, (subset_relabel e U S).mpr contained⟩
    · rintro ⟨U, inCover, contained⟩
      obtain ⟨V, rfl⟩ := e.finsetCongr.surjective U
      exact ⟨V, (member V).mpr inCover, (subset_relabel e V S).mp contained⟩
  have relabeledNonempty : relabeled.Nonempty := by
    obtain ⟨U, inCover⟩ := nonempty
    obtain ⟨V, rfl⟩ := e.finsetCongr.surjective U
    exact ⟨V, (member V).mpr inCover⟩
  obtain ⟨masks, encoding, cases⟩ :=
    sorted_cover_has_certificate_or_exception relabeled relabeledNonempty (w ∘ e) q sorted
      relabeledRepresents
  refine ⟨e, masks, fun S => ?_, cases⟩
  obtain ⟨T, rfl⟩ := e.finsetCongr.surjective S
  have matchEssential : e.finsetCongr T ∈ essentialRows M ↔ T ∈ essentialRows relabeled :=
    (essential_iff_minimal represents _).trans ((minimalWinner_relabel w q e T).symm.trans
      (essential_iff_minimal relabeledRepresents T).symm)
  rw [matchEssential, encoding]
  exact exists_congr fun i => e.finsetCongr.injective.eq_iff.symm


end RelabeledMasks

open RelabeledMasks

private def specialRow (i : Fin 5) : Finset (Fin 5) :=
  ![{0, 1}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3, 4}] i

private def specialBit (i j : Fin 5) : Bool := decide (j ∈ specialRow i)

private theorem row_inj : Function.Injective specialRow := by
  show ∀ i j, specialRow i = specialRow j → i = j
  decide

private theorem columns_separate :
    ∀ a b : Fin 5, (∀ i : Fin 5, specialBit i a = specialBit i b) → a = b := by
  decide

private def codes : Fin 5 → Nat := ![3, 13, 21, 25, 30]

private theorem code_bit : ∀ i j, (codes i).testBit j.val = specialBit i j := by decide

private def switches (bits : List Bool) : Nat :=
  ((bits.zip bits.tail).filter fun (a, b) => a != b).length

private def blocked (order : List Nat) : Finset (Fin 5) :=
  univ.filter fun i => 2 < switches (order.map fun row => row.testBit i.val)

private theorem switch_count : ∀ pattern : Fin 5 → Bool,
    (changes (fun j (_ : Unit) => pattern j) ()).card = switches (List.ofFn pattern) := by
  decide

private theorem no_permutation :
    ¬ ∃ (order : Equiv.Perm (Fin 5)) (e : Fin 5),
      ∀ i, i ≠ e → (changes (fun j => specialBit (order j)) i).card ≤ 2 := by
  rintro ⟨order, except, regular⟩
  let masks := List.ofFn (codes ∘ order)
  have perm : masks ∈ (List.ofFn codes).permutations' :=
    List.mem_permutations'.mpr (order.ofFn_comp_perm codes)
  have certificate : (List.ofFn codes).permutations'.all
      (fun order => decide (2 ≤ (blocked order).card)) = true := by decide
  have lower := of_decide_eq_true ((List.all_eq_true.mp certificate) masks perm)
  have only : blocked masks ⊆ {except} := by
    intro i member
    by_contra outside
    have dist : i ≠ except := by simpa using outside
    have switches_eq : switches (masks.map fun row => row.testBit i.val) =
        (changes (fun j => specialBit (order j)) i).card := by
      simp only [masks, List.map_ofFn, Function.comp_def, code_bit]
      exact (switch_count (fun j => specialBit (order j) i)).symm
    exact (not_lt_of_ge (regular i dist)) (switches_eq ▸ (mem_filter.mp member).2)
  exact (by decide : ¬ 2 ≤ 1) (lower.trans (by simpa using card_le_card only))

private theorem no_containing_order {m : ℕ} {G : Type*}
    (member : Fin (m + 1) → G → Bool) (except : G)
    (p : Fin 5 ↪ Fin (m + 1)) (col : Fin 5 ↪ G)
    (regular : ∀ g, g ≠ except → (changes member g).card ≤ 2)
    (reads : ∀ i j, member (p i) (col j) = specialBit i j) : False := by
  classical
  let selected := Finset.univ.map p
  have count : selected.card = 5 := by simp [selected]
  let order := selected.orderEmbOfFin count
  let select := Finset.equivMap p (Finset.univ : Finset (Fin 5))
  let fromAll : Fin 5 ≃ ↥(Finset.univ : Finset (Fin 5)) :=
    ⟨fun i => ⟨i, mem_univ i⟩, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  let perm : Equiv.Perm (Fin 5) := (selected.orderIsoOfFin count).toEquiv.trans
    ((fromAll.trans select).symm)
  have same (i : Fin 5) : p (perm i) = order i := by
    have e : (fromAll.trans select) (perm i) = selected.orderIsoOfFin count i := by simp [perm]
    exact congrArg Subtype.val e
  have atMostOne : ∃ e : Fin 5, ∀ j, j ≠ e → col j ≠ except := by
    by_cases present : ∃ j, col j = except
    · obtain ⟨j, h⟩ := present
      exact ⟨j, fun i distinct equal => distinct (col.injective (equal.trans h.symm))⟩
    · exact ⟨0, fun i _ equal => present ⟨i, equal⟩⟩
  obtain ⟨e, outside⟩ := atMostOne
  apply no_permutation
  refine ⟨perm, e, fun j ordinary => ?_⟩
  have sameRead (i : Fin 5) : specialBit (perm i) j = member (order i) (col j) := by
    rw [← same i, reads]
  have restricted := restrict_changes (fun i => member i (col j)) order
  simpa only [changes, sameRead] using restricted.trans (regular _ (outside _ ordinary))

private theorem score_le_of_subset {S T : Finset (Fin 5)} (sub : S ⊆ T)
    (x : Fin 5 → ℤ) (nonnegative : ∀ i, 0 ≤ x i) :
    signedAxisScore S x ≤ signedAxisScore T x := by
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · simp [hi, sub hi]
  · by_cases ht : i ∈ T <;> simp [hi, ht, nonnegative i]

private theorem floorGap_at_radius_one {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) : floorGap M rows 1 = 0 := by
  let labels : Fin k → ℤ := fun _ => 1
  let scores : Finset ℤ := M.image fun S => signedAxisScore S labels
  have nonempty : scores.Nonempty := ⟨_, mem_image_of_mem _ (rows 0).property⟩
  let least := scores.min' nonempty
  have threshold : achieves (groupedBest M 1 rows) least := by
    apply grouped_grid_score_of_axis_labels M 1 rows complete least labels
    · intro i
      norm_num [labels, parityOK]
    · intro S hS
      exact min'_le _ _ (mem_image_of_mem _ hS)
  obtain ⟨p, exactGrid, lower⟩ := threshold
  have upper (s : ℝ) (feasible : s ∈ realScores M 1 rows) : s ≤ (p : ℝ) := by
    obtain ⟨x, box, score⟩ := axis_labels_of_real_score M 1 rows complete s feasible
    have one (i : Fin k) : x i = 1 := by
      have h := box i
      norm_num at h
      exact le_antisymm h.2 h.1
    obtain ⟨S, hS, eq⟩ := mem_image.mp (min'_mem scores nonempty)
    have bound := score S hS
    have scoreEq : signedAxisScore S x = (least : ℝ) := by
      rw [show least = signedAxisScore S labels from eq.symm]
      unfold signedAxisScore
      push_cast
      simp only [one, labels, Int.cast_one]
    linarith [show (least : ℝ) ≤ p by exact_mod_cast lower]
  have feasible := grid_threshold_real M rows 1 complete p ⟨p, exactGrid, le_rfl⟩
  have best : IsGreatest (realScores M 1 rows) (p : ℝ) := ⟨feasible, upper⟩
  unfold floorGap
  rw [exactGrid, best.csSup_eq]
  simp

private theorem axis_score_relabel {R : Type*} [Ring R]
    (e : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (x : Fin 5 → R) :
    signedAxisScore (e.finsetCongr S) x = signedAxisScore S (x ∘ e) := by
  unfold signedAxisScore
  rw [← Equiv.sum_comp e]
  simp

private theorem floorGap_five_of_relabeled_certificate {m : ℕ}
    (M : Finset (Finset (Fin 5))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (masks : List ℕ) (e : Equiv.Perm (Fin 5))
    (encoding : ∀ S, S ∈ essentialRows M ↔ ∃ i, e.finsetCongr (orderedRows masks i) = S)
    (cert : Certificate masks) : floorGap M rows 5 = 0 := by
  obtain ⟨threshold, upper, margin, ⟨grid, gridBox, gridScores⟩, upperBound⟩ :=
    certificate_score_bounds masks cert
  let xGrid : Fin 5 → ℤ := grid ∘ e.symm
  have gridFeasible : achieves (groupedBest M 5 rows) threshold := by
    apply grouped_grid_score_of_axis_labels M 5 rows complete threshold xGrid
    · intro i
      obtain ⟨lower, higher, parity⟩ := gridBox (e.symm i)
      change parityOK 1 5 (grid (e.symm i))
      dsimp [parityOK]
      omega
    · intro S hS
      obtain ⟨T, hT, sub⟩ := essentialRows_cover M hS
      obtain ⟨i, rowEq⟩ := (encoding T).mp hT
      have retained : threshold ≤ signedAxisScore T xGrid := by
        rw [← rowEq, axis_score_relabel]
        have gridScore := gridScores i
        change threshold ≤ signedAxisScore (orderedRows masks i) grid at gridScore
        simpa [xGrid, Function.comp_def] using gridScore
      exact retained.trans (score_le_of_subset sub xGrid fun j => by
        change 0 ≤ grid (e.symm j)
        linarith [(gridBox (e.symm j)).1])
  obtain ⟨gridBest, present, threshold_le⟩ := gridFeasible
  have realUpper (s : ℝ) (hs : s ∈ realScores M 5 rows) : s ≤ upper := by
    obtain ⟨x, box, scores⟩ := axis_labels_of_real_score M 5 rows complete s hs
    apply upperBound (x ∘ e) s
    · intro i
      simpa using box (e i)
    · intro i
      change s ≤ signedAxisScore (orderedRows masks i) (x ∘ e)
      rw [← axis_score_relabel]
      exact scores _ ((mem_essentialRows M _).mp ((encoding _).mpr ⟨i, rfl⟩)).prop
  have realFeasible : (gridBest : ℝ) ∈ realScores M 5 rows :=
    grid_threshold_real M rows 5 complete gridBest ⟨gridBest, present, le_rfl⟩
  have lower := le_csSup (show BddAbove (realScores M 5 rows) from ⟨upper, realUpper⟩) realFeasible
  have higher := csSup_le ⟨(gridBest : ℝ), realFeasible⟩ realUpper
  have comparison : (threshold : ℝ) ≤ (gridBest : ℝ) := by exact_mod_cast threshold_le
  unfold floorGap
  rw [present]
  change ⌊(_ - (gridBest : ℝ)) / 2⌋ = 0
  rw [Int.floor_eq_iff]
  constructor <;> norm_num <;> linarith

private theorem relabeled_exception_obstruction {m : ℕ} (M : Finset (Finset (Fin 5)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (e : Equiv.Perm (Fin 5)) (contains : ∀ i, e.finsetCongr (specialRow i) ∈ M)
    (except : ↥(groups M)) (regular : ∀ g, g ≠ except → (changes (groupMember rows) g).card ≤ 2) :
    False := by
  classical
  have listed (i : Fin 5) : ∃ j, rows j = ⟨e.finsetCongr (specialRow i), contains i⟩ :=
    complete ⟨e.finsetCongr (specialRow i), contains i⟩
  choose index chosenAt using listed
  let p : Fin 5 ↪ Fin (m + 1) := ⟨index, fun a b h => row_inj (e.finsetCongr.injective (by
    have same := congrArg (fun k => (rows k).val) h
    simpa only [chosenAt] using same))⟩
  let group (a : Fin 5) : ↥(groups M) :=
    ⟨mask M (e a), mem_image_of_mem _ (mem_univ (e a))⟩
  let col : Fin 5 ↪ ↥(groups M) := ⟨group, fun a b equal => columns_separate a b (fun i => by
    have same : mask M (e a) = mask M (e b) := congrArg Subtype.val equal
    have membership : e.finsetCongr (specialRow i) ∈ mask M (e a) ↔
        e.finsetCongr (specialRow i) ∈ mask M (e b) := by rw [same]
    have inserted : (specialRow i).map e.toEmbedding ∈ M := contains i
    simpa [specialBit, mask, inserted] using membership)⟩
  apply no_containing_order (groupMember rows) except p col regular
  intro i j
  change groupMember rows (index i) (group j) = specialBit i j
  have inserted : (specialRow i).map e.toEmbedding ∈ M := contains i
  simp [groupMember, group, mask, chosenAt, inserted, specialBit]

private theorem ordered_special : ∀ i : Fin 5,
    orderedRows [3, 13, 21, 25, 30] i = specialRow i := by decide

private theorem floorGap_at_radius_five {m : ℕ} (M : Finset (Finset (Fin 5)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (threshold : NaturalThreshold M) (except : ↥(groups M))
    (regular : ∀ g, g ≠ except → (changes (groupMember rows) g).card ≤ 2) :
    floorGap M rows 5 = 0 := by
  obtain ⟨e, masks, encoding, cases⟩ :=
    weighted_cover_has_certificate_or_exception M ⟨(rows 0).val, (rows 0).property⟩ threshold
  rcases cases with special | cert
  · subst masks
    exfalso
    apply relabeled_exception_obstruction M rows complete e _ except regular
    intro i
    have needed := (encoding _).mpr ⟨i, congrArg e.finsetCongr (ordered_special i)⟩
    exact ((mem_essentialRows M _).mp needed).prop
  · exact floorGap_five_of_relabeled_certificate M rows complete masks e encoding cert

private theorem first_odd_period_comparison {m : ℕ} (M : Finset (Finset (Fin 5)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (threshold : NaturalThreshold M) (except : ↥(groups M))
    (regular : ∀ g, g ≠ except → (changes (groupMember rows) g).card ≤ 2) :
    floorGap M rows 5 = floorGap M rows 1 := by
  rw [floorGap_at_radius_five M rows complete threshold except regular, floorGap_at_radius_one M rows complete]



/-- A five-axis natural-threshold cover with an eligible listing and unequal
grouped floor gaps at the first odd-radius period comparison. -/
def claim : Prop :=
  ∃ (M : Finset (Finset (Fin 5))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
    (except : ↥(groups M)),
    NaturalThreshold M ∧ Function.Surjective rows ∧
    (∀ g, g ≠ except → (changes (groupMember rows) g).card ≤ 2) ∧
    (∃ i, groupMember rows i except ≠ groupMember rows 0 except) ∧
    floorGap M rows 5 ≠ floorGap M rows 1

/-- The first odd-radius comparison has no discrepancy for any eligible
five-axis cover. -/
theorem refutes_first_odd_comparison_gap : ¬ claim := by
  rintro ⟨M, m, rows, except, threshold, complete, regular, _, different⟩
  exact different (first_odd_period_comparison M rows complete threshold except regular)

end D5.S3.Combinatorics.Polycubes.GroupedRounding.FiveAxisFirstOddComparison
