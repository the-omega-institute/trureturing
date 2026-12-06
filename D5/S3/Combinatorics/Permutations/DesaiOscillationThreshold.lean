/- GID: D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/DesaiOscillationThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=none
   digest: The scaled two-cycle oscillation has the near-full critical profile and vanishes above that window. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin

/-!
The statistic is the signed, truncated hypergeometric expectation from Proposition 17.2 of
Aryan Desai, arXiv:2612.04448v1. The limits concern sequences with eventually
`2 ≤ k ≤ n ≤ 2 * k`, the near-full range of Remark 1.11.
-/

/-! ## Uniform samples, overlap counting and first-split involution -/

section

open scoped BigOperators

namespace DesaiSplitPairProbe

variable {α : Type*} [DecidableEq α]

/-- The injective ordered endpoints are on opposite sides of the fixed complement. -/
private structure Pairing (A : Finset α) (c : ℕ) where
  left : Fin c ↪ α
  right : Fin c ↪ α
  left_mem : ∀ i, left i ∈ A
  right_notMem : ∀ i, right i ∉ A

namespace Pairing

variable {A : Finset α} {c : ℕ} (P : Pairing A c)

private abbrev IsSplit (s : Finset α) (i : Fin c) : Prop :=
  (P.left i ∈ s ∧ P.right i ∉ s) ∨ (P.right i ∈ s ∧ P.left i ∉ s)

private def splits (s : Finset α) : Finset (Fin c) :=
  Finset.univ.filter (P.IsSplit s)

@[simp] private theorem mem_splits {s : Finset α} {i : Fin c} :
    i ∈ P.splits s ↔ P.IsSplit s i := by simp [splits]

private def swapPair (s : Finset α) (i : Fin c) : Finset α :=
  s.map (Equiv.swap (P.left i) (P.right i)).toEmbedding

private theorem mem_swapPair {s : Finset α} {i : Fin c} {x : α} :
    x ∈ P.swapPair s i ↔ Equiv.swap (P.left i) (P.right i) x ∈ s := by
  simp [swapPair, Finset.mem_map_equiv]

@[simp] private theorem card_swapPair (s : Finset α) (i : Fin c) :
    (P.swapPair s i).card = s.card := Finset.card_map _

private theorem swapPair_swapPair (s : Finset α) (i : Fin c) :
    P.swapPair (P.swapPair s i) i = s := by
  ext x
  simp only [mem_swapPair, Equiv.swap_apply_self]

omit [DecidableEq α] in
private theorem left_ne_right (i j : Fin c) : P.left i ≠ P.right j :=
  fun h => P.right_notMem j (h ▸ P.left_mem i)

private theorem splits_swapPair (s : Finset α) (i : Fin c) :
    P.splits (P.swapPair s i) = P.splits s := by
  ext j
  simp only [mem_splits, IsSplit, mem_swapPair]
  by_cases hij : j = i
  · subst j
    simp [or_comm]
  · rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => hij (P.left.injective h)) (P.left_ne_right j i),
        Equiv.swap_apply_of_ne_of_ne
          (P.left_ne_right i j).symm (fun h => hij (P.right.injective h))]

/-- The least index of a pair with exactly one endpoint in the sample. -/
private def firstSplit (s : Finset α) (h : (P.splits s).Nonempty) : Fin c :=
  (P.splits s).min' h

private theorem firstSplit_spec (s : Finset α) (h : (P.splits s).Nonempty) :
    P.IsSplit s (P.firstSplit s h) ∧
      ∀ i, P.IsSplit s i → P.firstSplit s h ≤ i := by
  exact ⟨P.mem_splits.mp (Finset.min'_mem _ h),
    fun i hi => Finset.min'_le _ i (P.mem_splits.mpr hi)⟩

private def swapFirst (s : Finset α) (h : (P.splits s).Nonempty) : Finset α :=
  P.swapPair s (P.firstSplit s h)

@[simp] private theorem splits_swapFirst (s : Finset α) (h : (P.splits s).Nonempty) :
    P.splits (P.swapFirst s h) = P.splits s :=
  P.splits_swapPair s (P.firstSplit s h)

private theorem firstSplit_swapFirst (s : Finset α) (h : (P.splits s).Nonempty)
    (h' : (P.splits (P.swapFirst s h)).Nonempty) :
    P.firstSplit (P.swapFirst s h) h' = P.firstSplit s h := by
  have hs := P.splits_swapFirst s h
  unfold firstSplit
  apply le_antisymm
  · apply Finset.min'_le
    rw [hs]
    exact Finset.min'_mem _ h
  · apply Finset.min'_le
    rw [← hs]
    exact Finset.min'_mem _ h'

private theorem swapFirst_swapFirst (s : Finset α) (h : (P.splits s).Nonempty)
    (h' : (P.splits (P.swapFirst s h)).Nonempty) :
    P.swapFirst (P.swapFirst s h) h' = s := by
  change P.swapPair (P.swapFirst s h) (P.firstSplit (P.swapFirst s h) h') = s
  rw [P.firstSplit_swapFirst s h h']
  exact P.swapPair_swapPair s (P.firstSplit s h)

/-- The parity sign of the overlap with the fixed complement. -/
private def overlapSign (A s : Finset α) : ℝ :=
  (-1 : ℝ) ^ (s ∩ A).card

private theorem abs_overlapSign (A s : Finset α) : |overlapSign A s| = 1 := by
  simp [overlapSign, abs_pow]

private theorem swapPair_negates_overlapSign {s : Finset α} {i : Fin c} (hi : P.IsSplit s i) :
    overlapSign A (P.swapPair s i) = -overlapSign A s := by
  let left := P.left i
  have hErase : ((P.swapPair s i ∩ A).erase left) = (s ∩ A).erase left := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_inter, mem_swapPair]
    by_cases hx : x = left
    · simp [hx]
    · by_cases hy : x = P.right i
      · simp [hy, P.right_notMem i]
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  have hBefore : left ∈ s ∩ A ↔ left ∈ s := by simp [left, P.left_mem i]
  have hAfter : left ∈ P.swapPair s i ∩ A ↔ P.right i ∈ s := by
    simp [left, P.left_mem i, mem_swapPair]
  unfold overlapSign
  rcases hi with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · have hc := Finset.card_erase_add_one (hBefore.mpr hl)
    rw [← hErase, Finset.erase_eq_of_notMem (mt hAfter.mp hr)] at hc
    rw [← hc, pow_succ, mul_neg_one, neg_neg]
  · have hc := Finset.card_erase_add_one (hAfter.mpr hr)
    rw [hErase, Finset.erase_eq_of_notMem (mt hBefore.mp hl)] at hc
    rw [← hc, pow_succ, mul_neg_one]

private theorem swapFirst_negates_overlapSign (s : Finset α) (h : (P.splits s).Nonempty) :
    overlapSign A (P.swapFirst s h) = -overlapSign A s :=
  P.swapPair_negates_overlapSign (P.firstSplit_spec s h).1

variable [Fintype α]

/-- All size-r samples from the finite ground set. -/
private def samples (r : ℕ) : Finset (Finset α) :=
  (Finset.univ : Finset α).powersetCard r

omit [DecidableEq α] in
@[simp] private theorem mem_samples {s : Finset α} {r : ℕ} :
    s ∈ samples r ↔ s.card = r := by simp [samples, Finset.mem_powersetCard]

omit [DecidableEq α] in
private theorem card_samples (r : ℕ) : (samples (α := α) r).card = (Fintype.card α).choose r := by
  simp [samples, Finset.card_powersetCard]

private def splitSamples : Finset (Finset α) :=
  (samples c).filter (fun s => (P.splits s).Nonempty)

private def residualSamples : Finset (Finset α) :=
  (samples c).filter (fun s => ¬ (P.splits s).Nonempty)

/-- Swapping the first split pair preserves the sample size and the split indices. -/
private theorem swapFirst_mem_splitSamples {s : Finset α} (hs : s ∈ P.splitSamples) :
    P.swapFirst s (Finset.mem_filter.mp hs).2 ∈ P.splitSamples := by
  have ⟨hCard, hSplit⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · simpa only [mem_samples, swapFirst, card_swapPair] using hCard
  · simpa only [splits_swapFirst] using hSplit

private theorem sum_splitSamples :
    ∑ s ∈ P.splitSamples, overlapSign A s = 0 := by
  refine Finset.sum_involution (fun s hs => P.swapFirst s (Finset.mem_filter.mp hs).2)
    ?_ ?_ ?_ ?_
  · intro s hs
    rw [P.swapFirst_negates_overlapSign, add_neg_cancel]
  · intro s hs hSign hFixed
    have hNeg := P.swapFirst_negates_overlapSign s (Finset.mem_filter.mp hs).2
    rw [hFixed] at hNeg
    have hDouble := add_eq_zero_iff_eq_neg.mpr hNeg
    rw [← two_mul] at hDouble
    exact hSign ((mul_eq_zero.mp hDouble).resolve_left two_ne_zero)
  · exact fun _ hs => P.swapFirst_mem_splitSamples hs
  · exact fun s hs => P.swapFirst_swapFirst s (Finset.mem_filter.mp hs).2 _

private theorem sum_samples_eq_residual :
    ∑ s ∈ samples c, overlapSign A s = ∑ s ∈ P.residualSamples, overlapSign A s := by
  rw [← Finset.sum_filter_add_sum_filter_not (samples c) (fun s => (P.splits s).Nonempty)]
  change (∑ s ∈ P.splitSamples, overlapSign A s) +
    (∑ s ∈ P.residualSamples, overlapSign A s) = _
  rw [P.sum_splitSamples, zero_add]

/-- Uniform averages are exact finite sums divided by the number of samples. -/
private noncomputable def sampleMean (r : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ s ∈ samples r, f s) / (samples (α := α) r).card

/-- The absolute parity mean is at most the uniform probability of no split. -/
private theorem abs_sampleMean_le_residualMass :
    |sampleMean c (overlapSign A)| ≤
      (P.residualSamples.card : ℝ) / (samples (α := α) c).card := by
  rw [sampleMean, P.sum_samples_eq_residual, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (samples (α := α) c).card)]
  exact div_le_div_of_nonneg_right
    (by simpa only [abs_overlapSign, Finset.sum_const, nsmul_eq_mul, mul_one] using
        Finset.abs_sum_le_sum_abs (overlapSign A) P.residualSamples)
    (Nat.cast_nonneg _)

/-- Split a sample into its part in the fixed set and its part outside the set. -/
private theorem card_overlap_fiber (B : Finset α) (r j : ℕ) (hj : j ≤ r) :
    ((samples r).filter (fun s => (s ∩ B).card = j)).card =
      B.card.choose j * (Fintype.card α - B.card).choose (r - j) := by
  let fiber := (samples r).filter (fun s => (s ∩ B).card = j)
  let parts := B.powersetCard j ×ˢ Bᶜ.powersetCard (r - j)
  have parts_spec {t : Finset α × Finset α} (ht : t ∈ parts) :
      (t.1 ⊆ B ∧ t.1.card = j) ∧ (t.2 ⊆ Bᶜ ∧ t.2.card = r - j) := by
    simpa [parts] using ht
  have union_inter {t : Finset α × Finset α} (ht : t ∈ parts) :
      (t.1 ∪ t.2) ∩ B = t.1 := by
    have h₁ := (parts_spec ht).1.1
    have h₂ := Finset.subset_compl_iff_disjoint_right.mp (parts_spec ht).2.1
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₁,
      Finset.disjoint_iff_inter_eq_empty.mp h₂, Finset.union_empty]
  have hCount : fiber.card = parts.card := by
    refine Finset.card_nbij' (fun s => (s ∩ B, s \ B)) (fun t => t.1 ∪ t.2) ?_ ?_ ?_ ?_
    · intro s hs
      have ⟨hSize, hIn⟩ : s.card = r ∧ (s ∩ B).card = j := by simpa [fiber] using hs
      have hOut : s \ B ⊆ Bᶜ := fun x hx =>
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      have hOutSize : (s \ B).card = r - j := by
        rw [Finset.card_sdiff, Finset.inter_comm B s, hSize, hIn]
      change (s ∩ B, s \ B) ∈ parts
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hIn⟩,
          Finset.mem_powersetCard.mpr ⟨hOut, hOutSize⟩⟩
    · intro t ht
      have ht' : t ∈ parts := ht
      obtain ⟨⟨h₁, hSize₁⟩, ⟨h₂, hSize₂⟩⟩ := parts_spec ht'
      have hd : Disjoint t.1 t.2 := Finset.disjoint_of_subset_left h₁
        (Finset.subset_compl_iff_disjoint_left.mp h₂)
      have hCard : (t.1 ∪ t.2).card = r := by
        rw [Finset.card_union_of_disjoint hd, hSize₁, hSize₂]
        exact Nat.add_sub_of_le hj
      change t.1 ∪ t.2 ∈ fiber
      simp [fiber, hCard, union_inter ht', hSize₁]
    · intro s _
      exact (Finset.union_comm _ _).trans (Finset.sdiff_union_inter s B)
    · intro t ht
      have ht' : t ∈ parts := ht
      obtain ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ := parts_spec ht'
      refine Prod.ext (union_inter ht') ?_
      exact Finset.ext fun x => by
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hnx⟩
          · exact (hnx (h₁ hx)).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, Finset.mem_compl.mp (h₂ hx)⟩
  rw [hCount, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_compl]

/-- The hypergeometric expectation for the overlap of a size-r sample with a fixed set. -/
private theorem sampleMean_overlap (B : Finset α) (r : ℕ) (f : ℕ → ℝ) :
    sampleMean r (fun s => f (s ∩ B).card) =
      ∑ j ∈ Finset.range (r + 1),
        f j * ((B.card.choose j : ℝ) *
          ((Fintype.card α - B.card).choose (r - j) : ℝ) /
          ((Fintype.card α).choose r : ℝ)) := by
  have hSizes (s : Finset α) (hs : s ∈ samples r) :
      (s ∩ B).card ∈ Finset.range (r + 1) := by
    apply Finset.mem_range_succ_iff.mpr
    have hSubset : s ∩ B ⊆ s := Finset.inter_subset_left
    exact (Finset.card_le_card hSubset).trans_eq (mem_samples.mp hs)
  have hFiber (j : ℕ) (hj : j ∈ Finset.range (r + 1)) :
      (∑ s ∈ (samples r).filter (fun s => (s ∩ B).card = j), f (s ∩ B).card) =
        f j * ((B.card.choose j : ℝ) * ((Fintype.card α - B.card).choose (r - j) : ℝ)) := by
    calc
      _ = ∑ s ∈ (samples r).filter (fun s => (s ∩ B).card = j), f j := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(Finset.mem_filter.mp hs).2]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul,
          card_overlap_fiber B r j (Finset.mem_range_succ_iff.mp hj), Nat.cast_mul, mul_comm]
  rw [sampleMean, ← Finset.sum_fiberwise_of_maps_to hSizes (fun s => f (s ∩ B).card),
    card_samples, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [hFiber j hj, div_eq_mul_inv, mul_assoc]

/-- Averaging over the first uniform support gives the same law as fixing it. -/
private theorem sampleMean_pairOverlap (B : Finset α) (f : ℕ → ℝ) :
    sampleMean B.card (fun (t : Finset α) => sampleMean B.card (fun s => f (s ∩ t).card)) =
      sampleMean B.card (fun s => f (s ∩ B).card) := by
  let r := B.card
  have hCount : (0 : ℝ) < (samples (α := α) r).card := by
    rw [card_samples]
    exact Nat.cast_pos.mpr (Nat.choose_pos B.card_le_univ)
  calc
    _ = sampleMean r (fun (_ : Finset α) => sampleMean r (fun s => f (s ∩ B).card)) := by
      conv_lhs => rw [sampleMean]
      conv_rhs => rw [sampleMean]
      congr 1
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [sampleMean_overlap, sampleMean_overlap, mem_samples.mp ht]
    _ = _ := by
      change (∑ _ ∈ samples r, sampleMean r (fun s => f (s ∩ B).card)) /
          (samples (α := α) r).card = _
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hCount.ne']

/-- Desai's kernel at 1 for two independent samples of size B.card. -/
private noncomputable def parityKernel (B : Finset α) : ℝ :=
  sampleMean B.card (fun (t : Finset α) => sampleMean B.card (overlapSign t))

private theorem overlapSign_compl (A s : Finset α) (hs : s.card = A.card) :
    overlapSign Aᶜ sᶜ = (-1 : ℝ) ^ Fintype.card α * overlapSign A s := by
  have hUnion := Finset.card_union_add_card_inter s A
  have hCompl : (sᶜ ∩ Aᶜ).card = Fintype.card α - (s ∪ A).card := by
    rw [← Finset.compl_union, Finset.card_compl]
  have hLe := (s ∪ A).card_le_univ
  have hCount : (sᶜ ∩ Aᶜ).card + (A.card + A.card) = Fintype.card α + (s ∩ A).card := by
    omega
  have hEven : (-1 : ℝ) ^ (A.card + A.card) = 1 := by
    rw [pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  simpa only [pow_add (-1 : ℝ) (sᶜ ∩ Aᶜ).card, hEven, mul_one,
    pow_add (-1 : ℝ) (Fintype.card α), overlapSign] using
    congrArg (fun j : ℕ => (-1 : ℝ) ^ j) hCount

/-- Complementing both supports identifies the two parity expectations up to (-1)^n. -/
private theorem parityKernel_compl (A : Finset α) :
    parityKernel Aᶜ = (-1 : ℝ) ^ Fintype.card α * sampleMean A.card (overlapSign A) := by
  have hLe := A.card_le_univ
  have hCount : (samples (α := α) Aᶜ.card).card = (samples (α := α) A.card).card := by
    rw [card_samples, card_samples, Finset.card_compl, Nat.choose_symm hLe]
  have hSum :
      (∑ s ∈ samples Aᶜ.card, overlapSign Aᶜ s) =
        ∑ s ∈ samples A.card, (-1 : ℝ) ^ Fintype.card α * overlapSign A s := by
    refine Finset.sum_nbij' (fun s => sᶜ) (fun s => sᶜ) ?_ ?_
      (fun s _ => compl_compl s) (fun s _ => compl_compl s) ?_
    · intro s hs
      apply mem_samples.mpr
      rw [Finset.card_compl, mem_samples.mp hs, Finset.card_compl]
      omega
    · intro s hs
      exact mem_samples.mpr (by rw [Finset.card_compl, mem_samples.mp hs, Finset.card_compl])
    · intro s hs
      have h : sᶜ.card = A.card := by
        rw [Finset.card_compl, mem_samples.mp hs, Finset.card_compl]
        omega
      simpa only [compl_compl] using overlapSign_compl A sᶜ h
  have hMean : parityKernel Aᶜ = sampleMean Aᶜ.card (overlapSign Aᶜ) :=
    sampleMean_pairOverlap Aᶜ (fun j => (-1 : ℝ) ^ j)
  rw [hMean, sampleMean, sampleMean, hSum, ← Finset.mul_sum, hCount, mul_div_assoc]

/-- The published parity kernel is bounded by the uniform mass of samples with no split. -/
private theorem abs_parityKernel_le_residualMass (hA : A.card = c) :
    |parityKernel Aᶜ| ≤ (P.residualSamples.card : ℝ) / ((Fintype.card α).choose c : ℝ) := by
  rw [parityKernel_compl, hA, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa only [card_samples] using P.abs_sampleMean_le_residualMass

end Pairing
end DesaiSplitPairProbe

end

/-! ## Weight variation and split-pair probability algebra -/

section

namespace DesaiQ174Probe

noncomputable section

private def weightReal (k x : ℝ) : ℝ :=
  (x + 2 * (k - x) * (k - x - 1) / (x + 1) + 2 * (k - x) * (x + k) / x) /
    (x + 2)

private theorem affine_ratio_change {n x y d b u B : ℝ}
    (hn : 0 < n) (hx : n / 8 ≤ x) (hy : n / 8 ≤ y) (hd : 0 ≤ d)
    (hb : |b - u * d| ≤ B * n) :
    |(b + u * x) / (x + d) - (b + u * y) / (y + d)| ≤
      64 * B * (|x - y| / n) := by
  have hxd : 0 < x + d := by linarith
  have hyd : 0 < y + d := by linarith
  have hden : (n / 8) * (n / 8) ≤ (x + d) * (y + d) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) hxd.le
  have heq : (b + u * x) / (x + d) - (b + u * y) / (y + d) =
      (b - u * d) * (y - x) / ((x + d) * (y + d)) := by
    field_simp
    ring
  rw [heq, abs_div, abs_mul, abs_sub_comm y x, abs_of_pos (mul_pos hxd hyd)]
  calc
    |b - u * d| * |x - y| / ((x + d) * (y + d)) ≤
        B * n * |x - y| / ((n / 8) * (n / 8)) :=
      div_le_div_of_nonneg_left
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity) hden |>.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
          (by positivity))
    _ = 64 * B * (|x - y| / n) := by
      field_simp
      ring

private theorem ratio_size {n x d a B : ℝ}
    (hn : 0 < n) (hx : n / 8 ≤ x) (hd : 0 ≤ d) (ha : |a| ≤ B * n) :
    |a / (x + d)| ≤ 8 * B := by
  have hxd : 0 < x + d := by linarith
  rw [abs_div, abs_of_pos hxd]
  calc
    |a| / (x + d) ≤ |a| / (n / 8) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    _ ≤ B * n / (n / 8) := div_le_div_of_nonneg_right ha (by positivity)
    _ = 8 * B := by field_simp

private theorem product_change {a b a' b' A B U V q : ℝ}
    (ha : |a| ≤ A) (hb : |b'| ≤ B)
    (hu : |b - b'| ≤ U * q) (hv : |a - a'| ≤ V * q) :
    |a * b - a' * b'| ≤ (A * U + B * V) * q := by
  calc
    |a * b - a' * b'| = |a * (b - b') + (a - a') * b'| := by
      congr 1
      ring
    _ ≤ |a * (b - b')| + |(a - a') * b'| := abs_add_le _ _
    _ = |a| * |b - b'| + |a - a'| * |b'| := by rw [abs_mul, abs_mul]
    _ ≤ A * (U * q) + (V * q) * B := by
      exact add_le_add (mul_le_mul ha hu (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hv hb (abs_nonneg _) ((abs_nonneg _).trans hv))
    _ = (A * U + B * V) * q := by ring

private theorem weight_change {n k x y : ℝ} (hn : 16 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hx : n / 8 ≤ x) (hy : n / 8 ≤ y) (hxk : x ≤ k) (hyk : y ≤ k) :
    |weightReal k x - weightReal k y| ≤ 7232 * (|x - y| / n) := by
  have hn0 : 0 < n := by linarith
  let q := |x - y| / n
  have h1 : |x / (x + 2) - y / (y + 2)| ≤ 64 * q := by
    have h := affine_ratio_change (d := 2) (b := 0) (u := 1) (B := 1)
      hn0 hx hy (by norm_num) (by norm_num; linarith)
    simpa [q] using h
  have h2 : |(k - x) / (x + 1) - (k - y) / (y + 1)| ≤ 128 * q := by
    have h := affine_ratio_change (d := 1) (b := k) (u := -1) (B := 2)
      hn0 hx hy (by norm_num) (by rw [abs_le]; constructor <;> linarith)
    norm_num [q, sub_eq_add_neg] at h ⊢
    exact h
  have h3 : |(k - x - 1) / (x + 2) - (k - y - 1) / (y + 2)| ≤ 128 * q := by
    have h := affine_ratio_change (d := 2) (b := k - 1) (u := -1) (B := 2)
      hn0 hx hy (by norm_num) (by rw [abs_le]; constructor <;> linarith)
    have hnum (z : ℝ) : k - z - 1 = k - 1 + -1 * z := by ring
    simpa only [hnum, show 64 * (2 : ℝ) = 128 by norm_num, q] using h
  have h4 : |(k - x) / x - (k - y) / y| ≤ 64 * q := by
    have h := affine_ratio_change (d := 0) (b := k) (u := -1) (B := 1)
      hn0 hx hy (by norm_num) (by rw [abs_le]; constructor <;> linarith)
    simpa [q, sub_eq_add_neg] using h
  have h5 : |(x + k) / (x + 2) - (y + k) / (y + 2)| ≤ 64 * q := by
    have h := affine_ratio_change (d := 2) (b := k) (u := 1) (B := 1)
      hn0 hx hy (by norm_num) (by rw [abs_le]; constructor <;> linarith)
    simpa [q, add_comm k] using h
  have s2 : |(k - x) / (x + 1)| ≤ 8 := by
    simpa using ratio_size (d := 1) (B := 1) hn0 hx (by norm_num)
      (a := k - x) (by rw [abs_le]; constructor <;> linarith)
  have s3 : |(k - y - 1) / (y + 2)| ≤ 8 := by
    simpa using ratio_size (d := 2) (B := 1) hn0 hy (by norm_num)
      (a := k - y - 1) (by rw [abs_le]; constructor <;> linarith)
  have s4 : |(k - x) / x| ≤ 8 := by
    simpa using ratio_size (d := 0) (B := 1) hn0 hx (by norm_num)
      (a := k - x) (by rw [abs_le]; constructor <;> linarith)
  have s5 : |(y + k) / (y + 2)| ≤ 16 := by
    convert ratio_size (d := 2) (B := 2) hn0 hy (by norm_num)
      (a := y + k) (by rw [abs_le]; constructor <;> linarith) using 1
    norm_num
  let a (z : ℝ) := (k - z) / (z + 1) * ((k - z - 1) / (z + 2))
  let b (z : ℝ) := (k - z) / z * ((z + k) / (z + 2))
  have ha : |a x - a y| ≤ 2048 * q := by
    convert product_change s2 s3 h3 h2 using 1
    norm_num [a]
  have hb : |b x - b y| ≤ 1536 * q := by
    convert product_change s4 s5 h5 h4 using 1
    norm_num [b]
  have hweight (z : ℝ) (hz : n / 8 ≤ z) :
      weightReal k z = z / (z + 2) + 2 * a z + 2 * b z := by
    have hz0 : 0 < z := by linarith
    have hz1 : 0 < z + 1 := by positivity
    have hz2 : 0 < z + 2 := by positivity
    unfold weightReal a b
    field_simp
  rw [hweight x hx, hweight y hy]
  have hdiff :
      x / (x + 2) + 2 * a x + 2 * b x - (y / (y + 2) + 2 * a y + 2 * b y) =
        (x / (x + 2) - y / (y + 2)) + 2 * (a x - a y) + 2 * (b x - b y) := by ring
  rw [hdiff]
  calc
    _ ≤ |x / (x + 2) - y / (y + 2)| + |2 * (a x - a y)| + |2 * (b x - b y)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 7232 * q := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith

private def splitProbability (n c : ℝ) : ℝ := 2 * c * (n - c) / (n * (n - 1))

private def twoSplitProbability (n c : ℝ) : ℝ :=
  4 * c * (c - 1) * (n - c) * (n - c - 1) / (n * (n - 1) * (n - 2) * (n - 3))

private theorem split_covariance_bound {n c : ℝ} (hn : 4 ≤ n) (hc : 2 ≤ c) (hcn : 2 * c ≤ n) :
    twoSplitProbability n c - splitProbability n c ^ 2 ≤
      (32 / n) * splitProbability n c ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have hn3 : 0 < n - 3 := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < n - c := by linarith
  have h2 : 0 ≤ (n - c - 1) / (n - c) := by
    exact div_nonneg (by linarith) hd0.le
  have h3 : (c - 1) / c ≤ 1 := (div_le_one hc0).mpr (by linarith)
  have h4 : (n - c - 1) / (n - c) ≤ 1 := (div_le_one hd0).mpr (by linarith)
  have hprod : (c - 1) / c * ((n - c - 1) / (n - c)) ≤ 1 := by
    simpa using mul_le_mul h3 h4 h2 (by norm_num : (0 : ℝ) ≤ 1)
  have hnum : (0 : ℝ) ≤ 4 * n - 6 := by linarith
  have hden : (n / 2) * (n / 4) ≤ (n - 2) * (n - 3) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) hn2.le
  have hratio : n * (n - 1) / ((n - 2) * (n - 3)) ≤ 1 + 32 / n := by
    calc
      n * (n - 1) / ((n - 2) * (n - 3)) = 1 + (4 * n - 6) / ((n - 2) * (n - 3)) := by
        field_simp
        ring
      _ ≤ 1 + (4 * n) / ((n / 2) * (n / 4)) := by
        apply add_le_add_right
        exact (div_le_div_of_nonneg_left hnum (by positivity) hden).trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
      _ = 1 + 32 / n := by
        field_simp
        ring
  have heq : twoSplitProbability n c = splitProbability n c ^ 2 *
      (((c - 1) / c * ((n - c - 1) / (n - c))) *
        (n * (n - 1) / ((n - 2) * (n - 3)))) := by
    unfold twoSplitProbability splitProbability
    field_simp
    ring
  rw [heq]
  have hfactor : (c - 1) / c * ((n - c - 1) / (n - c)) *
      (n * (n - 1) / ((n - 2) * (n - 3))) ≤ 1 + 32 / n := by
    refine (mul_le_mul_of_nonneg_right hprod (by positivity)).trans ?_
    simpa only [one_mul] using hratio
  have h := mul_le_mul_of_nonneg_left hfactor (sq_nonneg (splitProbability n c))
  linarith only [h]

end


end DesaiQ174Probe

end

/-! ## Prescribed membership and finite sample moments -/

section

open Finset
open scoped BigOperators

namespace DesaiOverlapMoments

open DesaiSplitPairProbe.Pairing (samples mem_samples card_samples sampleMean)

variable {n k : ℕ}

/-- Uniform event probability on the size-`k` subsets of `Fin n` for `k ≤ n`. -/
private noncomputable def eventMass (n k : ℕ) (event : Finset (Fin n) → Prop) [DecidablePred event] : ℝ :=
  (Finset.card ((samples k).filter event) : ℝ) / (samples (α := Fin n) k).card

/-- Prescribe included vertices `R` and excluded vertices `F`. The remaining
vertices can be chosen freely from the complement of `R ∪ F`. -/
private theorem card_prescribed (R F : Finset (Fin n)) (hRF : Disjoint R F) :
    ((samples k).filter (fun s => R ⊆ s ∧ Disjoint s F)).card =
      if R.card ≤ k then (n - F.card - R.card).choose (k - R.card) else 0 := by
  classical
  by_cases hR : R.card ≤ k
  · have hFilter : (samples k).filter (fun s => R ⊆ s ∧ Disjoint s F) =
        (Fᶜ.powersetCard k).filter (R ⊆ ·) := by
      ext s
      simp only [mem_filter, mem_samples, mem_powersetCard,
        subset_compl_iff_disjoint_right]
      tauto
    rw [hFilter, card_filter_powersetCard_subset R Fᶜ k
      (subset_compl_iff_disjoint_right.mpr hRF) hR, card_compl, Fintype.card_fin]
    simp only [hR, ite_true]
  · have hEmpty : (samples k).filter (fun s => R ⊆ s ∧ Disjoint s F) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hSample, hSub, _⟩ := mem_filter.mp hs
      exact hR ((card_le_card hSub).trans_eq (mem_samples.mp hSample))
    simp [hEmpty, hR]

private theorem choose_as_ratio {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) =
      (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast (mul_assoc _ _ _).symm.trans (Nat.choose_mul_factorial_mul_factorial h)

private theorem desc_as_ratio {a b : ℕ} (h : b ≤ a) :
    (a.descFactorial b : ℝ) = (a.factorial : ℝ) / ((a - b).factorial : ℝ) := by
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast (mul_comm _ _).trans (Nat.factorial_mul_descFactorial h)

private theorem choose_prescribed_ratio (hk : k ≤ n) {r f : ℕ}
    (hr : r ≤ k) (hf : f ≤ n - k) :
    ((n - f - r).choose (k - r) : ℝ) / (n.choose k : ℝ) =
      (k.descFactorial r : ℝ) * ((n - k).descFactorial f : ℝ) /
        (n.descFactorial (r + f) : ℝ) := by
  have hRest : (n - f - r) - (k - r) = n - k - f := by omega
  have hUnion : n - (r + f) = n - f - r := by omega
  rw [choose_as_ratio (show k - r ≤ n - f - r by omega), choose_as_ratio hk,
    desc_as_ratio hr, desc_as_ratio hf, desc_as_ratio (show r + f ≤ n by omega),
    hRest, hUnion]
  field_simp

/-- The exact falling-factorial probability of a prescribed inclusion and exclusion
pattern, including infeasible patterns, which have mass zero. -/
private theorem mass_prescribed (hk : k ≤ n) (R F : Finset (Fin n)) (hRF : Disjoint R F) :
    eventMass n k (fun s => R ⊆ s ∧ Disjoint s F) =
      (k.descFactorial R.card : ℝ) * ((n - k).descFactorial F.card : ℝ) /
        (n.descFactorial (R.card + F.card) : ℝ) := by
  rw [eventMass, card_prescribed R F hRF, card_samples, Fintype.card_fin]
  by_cases hR : R.card ≤ k
  · simp only [hR, ite_true]
    by_cases hF : F.card ≤ n - k
    · exact choose_prescribed_ratio hk hR hF
    · have hZero : n - F.card - R.card < k - R.card := by
        have hSize := (R ∪ F).card_le_univ
        rw [card_union_of_disjoint hRF, Fintype.card_fin] at hSize
        omega
      rw [Nat.choose_eq_zero_of_lt hZero,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hF)]
      simp
  · simp only [hR, ite_false, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hR)]
    simp

section SplitPairs

open DesaiSplitPairProbe (Pairing)

private abbrev selects (a b : Fin n) (s : Finset (Fin n)) : Prop :=
  a ∈ s ∧ b ∉ s

private theorem card_filter_or_of_disjoint (T : Finset (Finset (Fin n)))
    (p q : Finset (Fin n) → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ s, p s → q s → False) :
    (T.filter (fun s => p s ∨ q s)).card = (T.filter p).card + (T.filter q).card := by
  have hUnion : T.filter (fun s => p s ∨ q s) = T.filter p ∪ T.filter q := by
    ext s
    simp only [mem_filter, mem_union]
    tauto
  rw [hUnion, card_union_of_disjoint]
  exact disjoint_left.mpr fun s hp hq => h s (mem_filter.mp hp).2 (mem_filter.mp hq).2

private theorem card_selects {a b : Fin n} (hab : a ≠ b) (hk : 1 ≤ k) :
    ((samples k).filter (selects a b)).card = (n - 2).choose (k - 1) := by
  have hCount := card_prescribed (k := k) {a} {b} (by simpa using hab)
  simpa [selects, singleton_subset_iff, disjoint_singleton_right, hk,
    show n - 1 - 1 = n - 2 by omega] using hCount

private theorem card_selects_two {a b x y : Fin n}
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y) (hk : 2 ≤ k) :
    ((samples k).filter (fun s => selects a b s ∧ selects x y s)).card =
      (n - 4).choose (k - 2) := by
  have hDisjoint : Disjoint ({a, x} : Finset (Fin n)) {b, y} := by
    simp [hab.symm, hay.symm, hbx, hxy.symm]
  have hCount := card_prescribed (k := k) {a, x} {b, y} hDisjoint
  have hFilter : (samples k).filter (fun s => ({a, x} : Finset (Fin n)) ⊆ s ∧
      Disjoint s {b, y}) = (samples k).filter (fun s => selects a b s ∧ selects x y s) := by
    ext s
    simp only [mem_filter, insert_subset_iff, singleton_subset_iff,
      disjoint_insert_right, disjoint_singleton_right, selects]
    tauto
  rw [hFilter] at hCount
  simpa [hax, hby, hk, show n - 2 - 2 = n - 4 by omega] using hCount

variable {A : Finset (Fin n)} {c : ℕ} (P : Pairing A c)

private theorem endpoints_ne (i j : Fin c) : P.left i ≠ P.right j :=
  fun h => P.right_notMem j (h ▸ P.left_mem i)

/-- A split has two disjoint orientations, each requiring and forbidding one vertex. -/
private theorem card_isSplit (i : Fin c) (hk : 1 ≤ k) :
    ((samples k).filter (fun s => P.IsSplit s i)).card = 2 * (n - 2).choose (k - 1) := by
  have h := endpoints_ne P i i
  change ((samples k).filter (fun s => selects (P.left i) (P.right i) s ∨
    selects (P.right i) (P.left i) s)).card = _
  rw [card_filter_or_of_disjoint _ _ _ (fun _ hp hq => hp.2 hq.1),
    card_selects h hk, card_selects h.symm hk, two_mul]

/-- Two distinct splits have four disjoint orientations, each prescribing four vertices. -/
private theorem card_two_isSplit {i j : Fin c} (hij : i ≠ j) (hk : 2 ≤ k) :
    ((samples k).filter (fun s => P.IsSplit s i ∧ P.IsSplit s j)).card =
      4 * (n - 4).choose (k - 2) := by
  let a := P.left i
  let b := P.right i
  let x := P.left j
  let y := P.right j
  have hab : a ≠ b := endpoints_ne P i i
  have hax : a ≠ x := fun h => hij (P.left.injective h)
  have hay : a ≠ y := endpoints_ne P i j
  have hbx : b ≠ x := (endpoints_ne P j i).symm
  have hby : b ≠ y := fun h => hij (P.right.injective h)
  have hxy : x ≠ y := endpoints_ne P j j
  have countWith (u v : Fin n) (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
      (hvx : v ≠ x) (hvy : v ≠ y) :
      ((samples k).filter (fun s => selects u v s ∧ (selects x y s ∨ selects y x s))).card =
        2 * (n - 4).choose (k - 2) := by
    simp only [and_or_left]
    rw [card_filter_or_of_disjoint _ _ _ (fun _ hp hq => hp.2.2 hq.2.1),
      card_selects_two huv hux huy hvx hvy hxy hk,
      card_selects_two huv huy hux hvy hvx hxy.symm hk, two_mul]
  change ((samples k).filter (fun s => (selects a b s ∨ selects b a s) ∧
    (selects x y s ∨ selects y x s))).card = _
  simp only [or_and_right]
  rw [card_filter_or_of_disjoint _ _ _ (fun _ hp hq => hp.1.2 hq.1.1),
    countWith a b hab hax hay hbx hby, countWith b a hab.symm hbx hby hax hay]
  omega

private theorem mass_isSplit (i : Fin c) (hk : k ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    eventMass n k (fun s => P.IsSplit s i) = DesaiQ174Probe.splitProbability n k := by
  have hRatio := choose_prescribed_ratio hk hk₁ (show 1 ≤ n - k by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at hRatio
  rw [eventMass, card_isSplit P i hk₁, card_samples, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat, mul_div_assoc, hRatio]
  unfold DesaiQ174Probe.splitProbability
  simp only [Nat.descFactorial_one, show 1 + 1 = 2 by rfl,
    show n.descFactorial 2 = (n - 1) * n by simp [Nat.descFactorial_succ],
    Nat.cast_mul, Nat.cast_sub hk, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  ring

private theorem mass_two_isSplit {i j : Fin c} (hij : i ≠ j) (hk : k ≤ n) (hk₁ : 2 ≤ k)
    (hk₂ : 2 ≤ n - k) :
    eventMass n k (fun s => P.IsSplit s i ∧ P.IsSplit s j) =
      DesaiQ174Probe.twoSplitProbability n k := by
  have hRatio := choose_prescribed_ratio hk hk₁ hk₂
  rw [show n - 2 - 2 = n - 4 by omega] at hRatio
  rw [eventMass, card_two_isSplit P hij hk₁, card_samples, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat, mul_div_assoc, hRatio]
  have descTwo (a : ℕ) : a.descFactorial 2 = (a - 1) * a := by
    simp [Nat.descFactorial_succ]
  have descFour (a : ℕ) : a.descFactorial 4 = (a - 3) * ((a - 2) * ((a - 1) * a)) := by
    simp [Nat.descFactorial_succ]
  unfold DesaiQ174Probe.twoSplitProbability
  simp only [show 2 + 2 = 4 by rfl, descFour, descTwo, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 1 ≤ n - k by omega),
    Nat.cast_sub hk, Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 3 ≤ n by omega),
    Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem sampleMean_indicator (p : Finset (Fin n) → Prop) [DecidablePred p] :
    sampleMean k (fun s => if p s then (1 : ℝ) else 0) = eventMass n k p := by
  rw [sampleMean, eventMass, natCast_card_filter]

private theorem sampleMean_sum {ι : Type*} (I : Finset ι) (f : ι → Finset (Fin n) → ℝ) :
    sampleMean k (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, sampleMean k (f i) := by
  simp only [sampleMean, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

/-- The expected number of split pairs in a uniform sample. -/
private theorem split_count_mean (hk : k ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    sampleMean k (fun s => ((P.splits s).card : ℝ)) =
      (c : ℝ) * DesaiQ174Probe.splitProbability n k := by
  unfold Pairing.splits
  simp_rw [natCast_card_filter, sampleMean_sum, sampleMean_indicator,
    mass_isSplit P _ hk hk₁ hk₂]
  simp [nsmul_eq_mul]

/-- The second moment counts the diagonal once and both orders of distinct pairs. -/
private theorem split_count_second_moment (hk : k ≤ n) (hk₁ : 2 ≤ k) (hk₂ : 2 ≤ n - k) :
    sampleMean k (fun s => ((P.splits s).card : ℝ) ^ 2) =
      (c : ℝ) * DesaiQ174Probe.splitProbability n k +
      (c : ℝ) * ((c - 1 : ℕ) : ℝ) * DesaiQ174Probe.twoSplitProbability n k := by
  have hSquare (s : Finset (Fin n)) :
      ((P.splits s).card : ℝ) ^ 2 =
        ∑ i : Fin c, ∑ j : Fin c, if P.IsSplit s i ∧ P.IsSplit s j then (1 : ℝ) else 0 := by
    rw [← Finset.sum_product', ← natCast_card_filter,
      Finset.filter_product (P.IsSplit s) (P.IsSplit s), Finset.card_product, Nat.cast_mul, pow_two]
    rfl
  have hRow (i : Fin c) :
      (∑ j : Fin c, eventMass n k (fun s => P.IsSplit s i ∧ P.IsSplit s j)) =
        DesaiQ174Probe.splitProbability n k +
        ((c - 1 : ℕ) : ℝ) * DesaiQ174Probe.twoSplitProbability n k := by
    rw [← Finset.add_sum_erase univ (fun j => eventMass n k
      (fun s => P.IsSplit s i ∧ P.IsSplit s j)) (mem_univ i)]
    simp only [and_self]
    rw [mass_isSplit P i hk (by omega) (by omega)]
    have hOff : (∑ j ∈ univ.erase i, eventMass n k
        (fun s => P.IsSplit s i ∧ P.IsSplit s j)) =
        ∑ _j ∈ univ.erase i, DesaiQ174Probe.twoSplitProbability n k := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      exact mass_two_isSplit P (ne_of_mem_erase hj).symm hk hk₁ hk₂
    rw [hOff, Finset.sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin]
  simp_rw [hSquare, sampleMean_sum, sampleMean_indicator, hRow]
  simp [nsmul_eq_mul]
  ring

end SplitPairs

section Hypergeometric

private theorem overlap_choose_eq_card (B s : Finset (Fin n)) (r : ℕ) :
    (s ∩ B).card.choose r = ((B.powersetCard r).filter (· ⊆ s)).card := by
  rw [← card_powersetCard]
  congr 1
  ext t
  simp only [mem_powersetCard, mem_filter, subset_inter_iff]
  tauto

/-- Binomial moments count the `r`-subsets of `B` included in the uniform sample. -/
private theorem overlap_binomial_moment (B : Finset (Fin n)) (hk : k ≤ n) (r : ℕ) :
    sampleMean k (fun s => ((s ∩ B).card.choose r : ℝ)) =
      (B.card.choose r : ℝ) * ((k.descFactorial r : ℝ) / (n.descFactorial r : ℝ)) := by
  have hCount (T : Finset (Fin n)) (hT : T ∈ B.powersetCard r) :
      eventMass n k (fun s => T ⊆ s) = (k.descFactorial r : ℝ) / (n.descFactorial r : ℝ) := by
    have h := mass_prescribed hk T ∅ (by simp)
    simpa only [disjoint_empty_right, and_true, card_empty, add_zero, Nat.descFactorial_zero,
      Nat.cast_one, mul_one, (mem_powersetCard.mp hT).2] using h
  simp only [sampleMean, overlap_choose_eq_card B _ r, natCast_card_filter]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  simp only [← natCast_card_filter, ← div_eq_mul_inv]
  change ∑ T ∈ B.powersetCard r, eventMass n k (fun s => T ⊆ s) = _
  rw [Finset.sum_congr rfl hCount, Finset.sum_const, nsmul_eq_mul, card_powersetCard]

private theorem overlap_mean (B : Finset (Fin n)) (hk : k ≤ n) :
    sampleMean k (fun s => ((s ∩ B).card : ℝ)) = (B.card : ℝ) * k / n := by
  simpa [Nat.choose_one_right, Nat.descFactorial_one, mul_div_assoc] using
    overlap_binomial_moment B hk 1

private theorem sq_eq_card_add_two_choose (x : ℕ) :
    (x : ℝ) ^ 2 = x + 2 * (x.choose 2 : ℝ) := by
  have hTwo (a : ℕ) : a.descFactorial 2 = (a - 1) * a := by
    simp [Nat.descFactorial_succ]
  have h := Nat.descFactorial_eq_factorial_mul_choose x 2
  norm_num [hTwo, Nat.factorial] at h
  cases x with
  | zero => norm_num
  | succ x =>
    have hc : (((x + 1 : ℕ) - 1 : ℕ) : ℝ) = (x : ℝ) + 1 - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hr : ((((x + 1 : ℕ) - 1 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ)) =
        2 * ((x + 1).choose 2 : ℝ) := by exact_mod_cast h
    rw [hc, Nat.cast_add, Nat.cast_one] at hr
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hr]

private theorem overlap_second_moment (B : Finset (Fin n)) (hk : k ≤ n) :
    sampleMean k (fun s => ((s ∩ B).card : ℝ) ^ 2) =
      (B.card : ℝ) * k / n +
        2 * (B.card.choose 2 : ℝ) * ((k.descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ)) := by
  simp only [sq_eq_card_add_two_choose]
  simp only [sampleMean, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  change sampleMean k (fun s => ((s ∩ B).card : ℝ)) +
    2 * sampleMean k (fun s => ((s ∩ B).card.choose 2 : ℝ)) = _
  rw [overlap_mean B hk, overlap_binomial_moment B hk]
  ring

end Hypergeometric

end DesaiOverlapMoments

end

/-! ## The low-overlap tail and the truncated weight -/

section

open Finset Filter
open scoped BigOperators Topology

namespace DesaiSmallOverlapTail

open DesaiSplitPairProbe.Pairing (samples mem_samples card_samples sampleMean)
open DesaiOverlapMoments (eventMass mass_prescribed)

noncomputable section

variable {n k : ℕ}

/-- Falling-factorial exclusion bound for a marked population of size at most half. -/
private theorem desc_half (a n r : ℕ) (ha : 2 * a ≤ n) :
    (a.descFactorial r : ℝ) ≤ (n.descFactorial r : ℝ) * (1 / 2 : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : ((a - r : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) / 2 := by
      have h : 2 * (a - r) ≤ n - r := by omega
      have hc : 2 * ((a - r : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
    calc
      _ ≤ (((n - r : ℕ) : ℝ) / 2) *
          ((n.descFactorial r : ℝ) * (1 / 2 : ℝ) ^ r) :=
        mul_le_mul hstep ih (by positivity) (by positivity)
      _ = _ := by ring

/-- An excluded subset of the fixed set has probability at most `(1/2)^r`. -/
private theorem mass_disjoint_le_half (hk : k ≤ n) (hh : n ≤ 2 * k)
    (R : Finset (Fin n)) :
    eventMass n k (fun s => Disjoint s R) ≤ (1 / 2 : ℝ) ^ R.card := by
  have h := mass_prescribed hk (∅ : Finset (Fin n)) R (by simp)
  simp only [empty_subset, true_and, card_empty, Nat.descFactorial_zero, Nat.cast_one,
    one_mul, zero_add] at h
  rw [h]
  have hr := R.card_le_univ
  rw [Fintype.card_fin] at hr
  have hd : 0 < (n.descFactorial R.card : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hr
  apply (div_le_iff₀ hd).2
  rw [mul_comm]
  exact desc_half (n - k) n R.card (by omega)

private theorem sampleMean_indicator (p : Finset (Fin n) → Prop) [DecidablePred p] :
    sampleMean k (fun s => if p s then (1 : ℝ) else 0) = eventMass n k p := by
  rw [sampleMean, eventMass, natCast_card_filter]

private theorem sampleMean_sum {ι : Type*} (I : Finset ι) (f : ι → Finset (Fin n) → ℝ) :
    sampleMean k (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, sampleMean k (f i) := by
  simp only [sampleMean, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

/-- The miss count can be expanded as the number of excluded subsets. -/
private theorem pow_misses_eq_sum (B s : Finset (Fin n)) :
    (2 : ℝ) ^ (B \ s).card =
      ∑ R ∈ B.powerset, if Disjoint s R then (1 : ℝ) else 0 := by
  rw [← natCast_card_filter]
  have hf : (B.powerset.filter (fun R => Disjoint s R)) = (B \ s).powerset := by
    ext R
    simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_comm]
  rw [hf, card_powerset, Nat.cast_pow, Nat.cast_ofNat]

/-- The exponential moment of misses against a fixed size-`k` set. -/
private theorem miss_exponential_moment (B : Finset (Fin n)) (hB : B.card = k)
    (hk : k ≤ n) (hh : n ≤ 2 * k) :
    sampleMean k (fun s => (2 : ℝ) ^ (B \ s).card) ≤ (3 / 2 : ℝ) ^ k := by
  simp_rw [pow_misses_eq_sum, sampleMean_sum, sampleMean_indicator]
  calc
    _ ≤ ∑ R ∈ B.powerset, (1 / 2 : ℝ) ^ R.card := by
      exact sum_le_sum fun R _ => mass_disjoint_le_half hk hh R
    _ = (3 / 2 : ℝ) ^ k := by
      have h := Finset.prod_one_add (f := fun _ : Fin n => (1 / 2 : ℝ)) B
      simp only [prod_const, hB] at h
      rw [← h]
      norm_num

/-- Uniform lower-tail probability, including the strict real threshold. -/
private theorem low_overlap_tail (B : Finset (Fin n)) (hB : B.card = k)
    (hk : k ≤ n) (hh : n ≤ 2 * k) :
    eventMass n k (fun s => ((s ∩ B).card : ℝ) < (n : ℝ) / 8) ≤
      (81 / 128 : ℝ) ^ (k / 4) := by
  have hMarkov :
      (2 : ℝ) ^ (k - k / 4) *
          eventMass n k (fun s => ((s ∩ B).card : ℝ) < (n : ℝ) / 8) ≤
        sampleMean k (fun s => (2 : ℝ) ^ (B \ s).card) := by
    rw [← sampleMean_indicator, sampleMean, sampleMean, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro s hs
    split
    · rename_i hm
      rw [mul_one]
      apply pow_le_pow_right₀ (by norm_num)
      have hmNat : 8 * (s ∩ B).card < n := by
        exact_mod_cast (show 8 * ((s ∩ B).card : ℝ) < (n : ℝ) by linarith)
      rw [card_sdiff, hB]
      omega
    · simp
  have hPower : (3 / 2 : ℝ) ^ k ≤ (81 / 128 : ℝ) ^ (k / 4) *
      (2 : ℝ) ^ (k - k / 4) := by
    have hExp : k - k / 4 = 3 * (k / 4) + k % 4 := by omega
    rw [hExp, pow_add (2 : ℝ), pow_mul (2 : ℝ)]
    calc
      _ = (3 / 2 : ℝ) ^ (4 * (k / 4) + k % 4) := by congr 1; omega
      _ = ((81 / 128 : ℝ) * (2 : ℝ) ^ 3) ^ (k / 4) * (3 / 2 : ℝ) ^ (k % 4) := by
        rw [pow_add, pow_mul]
        norm_num
      _ = (81 / 128 : ℝ) ^ (k / 4) * ((2 : ℝ) ^ 3) ^ (k / 4) *
          (3 / 2 : ℝ) ^ (k % 4) := by
        rw [mul_pow]
      _ ≤ (81 / 128 : ℝ) ^ (k / 4) * ((2 : ℝ) ^ 3) ^ (k / 4) *
          (2 : ℝ) ^ (k % 4) := by
        gcongr
        norm_num
      _ = _ := by ring
  have h := hMarkov.trans ((miss_exponential_moment B hB hk hh).trans hPower)
  exact le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) (by positivity)

/-- A bound uniform over the full near-half-to-full range. -/
private theorem low_overlap_tail_uniform (B : Finset (Fin n)) (hB : B.card = k)
    (hk : k ≤ n) (hh : n ≤ 2 * k) :
    eventMass n k (fun s => ((s ∩ B).card : ℝ) < (n : ℝ) / 8) ≤
      (81 / 128 : ℝ) ^ (n / 8) :=
  (low_overlap_tail B hB hk hh).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- Even after multiplication by the global quadratic bound on the weight,
the uniform tail envelope vanishes. -/
private theorem quadratic_envelope_tendsto_zero :
    Tendsto (fun n : ℕ => (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8))
      atTop (𝓝 0) := by
  let r : ℝ := 81 / 128
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr₀ hr₁
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr₀ hr₁
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  have hlim : Tendsto (fun q : ℕ => 65 * ((q : ℝ) + 1)^2 * r^q) atTop (𝓝 0) := by
    have h := ((h₂.add (h₁.const_mul 2)).add h₀).const_mul (65 : ℝ)
    convert h using 1
    · ext q
      simp only [pow_one]
      ring
    · norm_num
  have hd : Tendsto (fun n : ℕ => n / 8) atTop atTop :=
    Nat.tendsto_div_const_atTop (by decide)
  apply squeeze_zero (fun n => by positivity) _ (hlim.comp hd)
  intro n
  have hn : (n : ℝ) ≤ 8 * ((n / 8 : ℕ) : ℝ) + 7 := by
    exact_mod_cast (show n ≤ 8 * (n / 8) + 7 by omega)
  have hsq : 1 + (n : ℝ)^2 ≤ 65 * (((n / 8 : ℕ) : ℝ) + 1)^2 := by
    have hh : (n : ℝ)^2 ≤ (8 * (((n / 8 : ℕ) : ℝ) + 1))^2 := by
      gcongr
      linarith
    nlinarith only [hh, show 0 ≤ ((n / 8 : ℕ) : ℝ) by positivity,
      sq_nonneg ((n / 8 : ℕ) : ℝ)]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)


/-- The integer overlap weight in the prospective threshold proof, with zero
weight on the two exceptional overlap sizes. -/
private def weight (k m : ℕ) : ℝ :=
  if 2 ≤ m then DesaiQ174Probe.weightReal k m else 0

/-- Global bound for the actual truncated weight, including m = 0 and m = 1. -/
private theorem weight_bounds {k m : ℕ} (hmk : m ≤ k) :
    0 ≤ weight k m ∧ weight k m ≤ 1 + (k : ℝ)^2 := by
  unfold weight
  split
  · rename_i hm
    have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have ha : 0 ≤ (k : ℝ) - m := by linarith
    have hprod : 0 ≤ ((k : ℝ) - m) * ((k : ℝ) - m - 1) := by
      by_cases heq : m = k
      · simp [heq]
      · have hc : (m : ℝ) + 1 ≤ k := by
          exact_mod_cast (show m + 1 ≤ k by omega)
        exact mul_nonneg ha (by linarith)
    have hprod_le : ((k : ℝ) - m) * ((k : ℝ) - m - 1) ≤ (k : ℝ)^2 := by
      calc
        _ ≤ ((k : ℝ) - m) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) ha
        _ ≤ _ := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hprod₂ : ((k : ℝ) - m) * ((m : ℝ) + k) ≤ (k : ℝ)^2 := by
      nlinarith only [sq_nonneg (m : ℝ)]
    have hd₁ : (4 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
    have hd₂ : (4 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 2) := by
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
    have hterm₁ : 2 * ((k : ℝ) - m) * ((k : ℝ) - m - 1) /
        (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ (k : ℝ)^2 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_left hd₁ (show 0 ≤ (k : ℝ)^2 / 2 by positivity)
      linarith only [h, hprod_le]
    have hterm₂ : 2 * ((k : ℝ) - m) * ((m : ℝ) + k) /
        ((m : ℝ) * ((m : ℝ) + 2)) ≤ (k : ℝ)^2 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_left hd₂ (show 0 ≤ (k : ℝ)^2 / 2 by positivity)
      linarith only [h, hprod₂]
    have hterm₀ : (m : ℝ) / ((m : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    unfold DesaiQ174Probe.weightReal
    rw [add_div, add_div, div_div, div_div]
    constructor
    · have h₁ : 0 ≤ 2 * ((k : ℝ) - m) * ((k : ℝ) - m - 1) := by
        linarith only [hprod]
      positivity
    · linarith only [hterm₀, hterm₁, hterm₂]
  · constructor <;> positivity

/-- The low-overlap contribution to the actual L1 weight error is bounded by
the quadratic-weighted event mass, for any reference overlap at most k. -/
private theorem low_overlap_weight_error_le (B : Finset (Fin n)) (hk : k ≤ n)
    (m₀ : ℕ) (hm₀ : m₀ ≤ k) :
    sampleMean k (fun s => if ((s ∩ B).card : ℝ) < (n : ℝ) / 8 then
      |weight k (s ∩ B).card - weight k m₀| else 0) ≤
      (1 + (n : ℝ)^2) * eventMass n k
        (fun s => ((s ∩ B).card : ℝ) < (n : ℝ) / 8) := by
  rw [← sampleMean_indicator, sampleMean, sampleMean, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro s hs
  split
  · simp only [mul_one]
    have hm : (s ∩ B).card ≤ k :=
      (card_le_card inter_subset_left).trans_eq (mem_samples.mp hs)
    have hsample := weight_bounds hm
    have href := weight_bounds hm₀
    have hsq : (k : ℝ)^2 ≤ (n : ℝ)^2 := by
      gcongr
    rw [abs_le]
    constructor <;> linarith only [hsample.1, hsample.2, href.1, href.2, hsq]
  · simp

end

end DesaiSmallOverlapTail

end

/-! ## The complementary overlap series in the critical window -/

section

open Filter Finset
open scoped BigOperators Topology

namespace DesaiCriticalPoissonKernel

open DesaiSplitPairProbe.Pairing (overlapSign parityKernel parityKernel_compl sampleMean)
open DesaiOverlapMoments (overlap_binomial_moment)

variable {n c : ℕ}

/-- The binomial moment for the intersection of two uniform size-c subsets. -/
private noncomputable def overlapBinomialMoment (n c r : ℕ) : ℝ :=
  (c.choose r : ℝ) * ((c.descFactorial r : ℝ) / (n.descFactorial r : ℝ))

private theorem overlapBinomialMoment_eq_prod (n c r : ℕ) :
    overlapBinomialMoment n c r =
      (∏ i ∈ range r, ((c - i : ℕ) : ℝ) ^ 2 / ((n - i : ℕ) : ℝ)) /
        (r.factorial : ℝ) := by
  have hChoose : (c.descFactorial r : ℝ) = (r.factorial : ℝ) * (c.choose r : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose c r
  have hFact : (r.factorial : ℝ) ≠ 0 := by positivity
  have hChoose' : (c.choose r : ℝ) = (c.descFactorial r : ℝ) / (r.factorial : ℝ) := by
    apply (eq_div_iff hFact).2
    rw [hChoose, mul_comm]
  rw [overlapBinomialMoment, hChoose', Finset.prod_div_distrib, Finset.prod_pow]
  simp only [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range]
  ring

/-- Each falling-factorial ratio is bounded by its value at index zero. -/
private theorem overlap_ratio_le {i : ℕ} (hi : i < c) (hc : c ≤ n) :
    ((c - i : ℕ) : ℝ) ^ 2 / ((n - i : ℕ) : ℝ) ≤ (c : ℝ) ^ 2 / n := by
  have hn : i < n := hi.trans_le hc
  have hcn : (c : ℝ) ≤ n := by exact_mod_cast hc
  have hin : (i : ℝ) < n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := (Nat.cast_nonneg i).trans_lt hin
  have hic : (i : ℝ) ≤ c := by exact_mod_cast hi.le
  have hSlope : ((c : ℝ) - i) / ((n : ℝ) - i) ≤ (c : ℝ) / n := by
    apply (div_le_div_iff₀ (sub_pos.mpr hin) hnPos).2
    nlinarith only [mul_le_mul_of_nonneg_left hcn (Nat.cast_nonneg (α := ℝ) i)]
  rw [Nat.cast_sub hi.le, Nat.cast_sub hn.le, pow_two, mul_div_assoc, pow_two, mul_div_assoc]
  exact mul_le_mul (by linarith) hSlope (by positivity) (by positivity)

private theorem overlapBinomialMoment_nonneg (n c r : ℕ) :
    0 ≤ overlapBinomialMoment n c r := by
  unfold overlapBinomialMoment
  positivity

/-- The exact bound on each moment includes the zero terms beyond c. -/
private theorem overlapBinomialMoment_le (hc : c ≤ n) (r : ℕ) :
    overlapBinomialMoment n c r ≤ ((c : ℝ) ^ 2 / n) ^ r / (r.factorial : ℝ) := by
  by_cases hr : r ≤ c
  · rw [overlapBinomialMoment_eq_prod]
    gcongr
    calc
      _ ≤ ∏ _i ∈ range r, (c : ℝ) ^ 2 / n :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i hi => overlap_ratio_le ((mem_range.mp hi).trans_le hr) hc)
      _ = _ := by rw [Finset.prod_const, card_range]
  · have hZero := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)
    rw [overlapBinomialMoment, hZero, Nat.cast_zero, zero_mul]
    positivity

private theorem sampleMean_sum {ι : Type*} (I : Finset ι) (f : ι → Finset (Fin n) → ℝ) :
    sampleMean c (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, sampleMean c (f i) := by
  simp only [sampleMean, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

private theorem sampleMean_congr {f g : Finset (Fin n) → ℝ}
    (h : ∀ s, s ∈ DesaiSplitPairProbe.Pairing.samples c → f s = g s) :
    sampleMean c f = sampleMean c g := by
  rw [sampleMean, sampleMean, Finset.sum_congr rfl h]

private theorem neg_one_pow_eq_sum (j c : ℕ) (hj : j ≤ c) :
    (-1 : ℝ) ^ j = ∑ r ∈ range (c + 1), (-2 : ℝ) ^ r * (j.choose r : ℝ) := by
  calc
    (-1 : ℝ) ^ j = ∑ r ∈ range (j + 1), (-2 : ℝ) ^ r * (j.choose r : ℝ) := by
      simpa only [one_pow, mul_one, show (-2 : ℝ) + 1 = -1 by norm_num] using
        add_pow (-2 : ℝ) 1 j
    _ = ∑ r ∈ range (c + 1), (-2 : ℝ) ^ r * (j.choose r : ℝ) := by
      refine Finset.sum_subset (range_mono (by omega)) (fun r _ hr => ?_)
      have hjr : j < r := by simpa using hr
      simp [Nat.choose_eq_zero_of_lt hjr]

/-- The exact binomial expansion of the complementary overlap parity mean. -/
private theorem sampleMean_overlapSign_eq_sum (B : Finset (Fin n)) (hB : B.card = c) (hc : c ≤ n) :
    sampleMean c (overlapSign B) =
      ∑ r ∈ range (c + 1), (-2 : ℝ) ^ r * overlapBinomialMoment n c r := by
  calc
    sampleMean c (overlapSign B) =
        sampleMean c (fun s => ∑ r ∈ range (c + 1),
          (-2 : ℝ) ^ r * ((s ∩ B).card.choose r : ℝ)) := by
      apply sampleMean_congr
      intro s _
      have hj : (s ∩ B).card ≤ c := (card_le_card inter_subset_right).trans_eq hB
      exact neg_one_pow_eq_sum _ _ hj
    _ = ∑ r ∈ range (c + 1), (-2 : ℝ) ^ r * overlapBinomialMoment n c r := by
      rw [sampleMean_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [show sampleMean c (fun s => (-2 : ℝ) ^ r * ((s ∩ B).card.choose r : ℝ)) =
          (-2 : ℝ) ^ r * sampleMean c (fun s => ((s ∩ B).card.choose r : ℝ)) by
        simp only [sampleMean, ← Finset.mul_sum, mul_div_assoc]]
      rw [overlap_binomial_moment B hc, hB, overlapBinomialMoment]

/-- The signed expansion has finite support and extends to a topological sum. -/
private theorem sampleMean_overlapSign_eq_tsum (B : Finset (Fin n)) (hB : B.card = c) (hc : c ≤ n) :
    sampleMean c (overlapSign B) = ∑' r, (-2 : ℝ) ^ r * overlapBinomialMoment n c r := by
  rw [sampleMean_overlapSign_eq_sum B hB hc]
  symm
  apply tsum_eq_sum
  intro r hr
  have hcr : c < r := by simpa using hr
  simp [overlapBinomialMoment, Nat.choose_eq_zero_of_lt hcr]

private theorem tendsto_c_atTop_of_pos {c : ℕ → ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hScale : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n) atTop (𝓝 lam)) :
    Tendsto c atTop atTop := by
  refine tendsto_atTop.2 (fun k => ?_)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hScale.eventually_const_lt (show lam / 2 < lam by linarith),
    hN.eventually_ge_atTop ((k : ℝ) ^ 2 / (lam / 2)), eventually_gt_atTop (0 : ℕ)]
    with n hnScale hnLarge hnPos
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hnPos
  have hLower := (lt_div_iff₀ hnReal).mp hnScale
  have hUpper := (div_le_iff₀ (show 0 < lam / 2 by positivity)).mp hnLarge
  by_contra! hk
  have hkReal : (c n : ℝ) ≤ k := by exact_mod_cast hk.le
  have hSquare := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (c n)) hkReal 2
  linarith only [hLower, hUpper, hSquare]

private theorem tendsto_overlap_ratio {c : ℕ → ℕ} {lam : ℝ}
    (hcTop : Tendsto c atTop atTop)
    (hScale : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n) atTop (𝓝 lam)) (i : ℕ) :
    Tendsto (fun n : ℕ => ((c n - i : ℕ) : ℝ) ^ 2 / ((n - i : ℕ) : ℝ)) atTop (𝓝 lam) := by
  have hnReal : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcReal : Tendsto (fun n : ℕ => (c n : ℝ)) atTop atTop := hnReal.comp hcTop
  have hNum : Tendsto (fun n : ℕ => 1 - (i : ℝ) / c n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (i : ℝ))).div_atTop hcReal)
  have hDen : Tendsto (fun n : ℕ => 1 - (i : ℝ) / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (i : ℝ))).div_atTop hnReal)
  have hFactored : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n *
      (1 - (i : ℝ) / c n) ^ 2 / (1 - (i : ℝ) / n)) atTop (𝓝 lam) := by
    simpa only [Pi.div_def, one_pow, mul_one, div_one] using (hScale.mul (hNum.pow 2)).div hDen one_ne_zero
  apply hFactored.congr'
  filter_upwards [hcTop.eventually_gt_atTop i, eventually_gt_atTop i] with n hiC hiN
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : (c n : ℝ) ≠ 0 := by exact_mod_cast (show c n ≠ 0 by omega)
  have hi : (n : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hiN.ne')
  rw [Nat.cast_sub hiC.le, Nat.cast_sub hiN.le]
  field_simp

/-- Each fixed binomial moment converges, including when the scale tends to zero. -/
private theorem tendsto_overlapBinomialMoment {c : ℕ → ℕ} {lam : ℝ} (hc : ∀ n, c n ≤ n)
    (hlam : 0 ≤ lam) (hScale : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n) atTop (𝓝 lam))
    (r : ℕ) :
    Tendsto (fun n : ℕ => overlapBinomialMoment n (c n) r) atTop
      (𝓝 (lam ^ r / (r.factorial : ℝ))) := by
  rcases eq_or_lt_of_le hlam with hZero | hPos
  · subst lam
    cases r with
    | zero => simp [overlapBinomialMoment]
    | succ r =>
      have hBound := (hScale.pow (r + 1)).div_const (r.succ.factorial : ℝ)
      simp only [zero_pow (Nat.succ_ne_zero r), zero_div] at hBound ⊢
      exact squeeze_zero (fun n => overlapBinomialMoment_nonneg n (c n) r.succ)
        (fun n => overlapBinomialMoment_le (hc n) r.succ) hBound
  · have hcTop := tendsto_c_atTop_of_pos hPos hScale
    have hProd := tendsto_finsetProd (range r) (fun i _ => tendsto_overlap_ratio hcTop hScale i)
    simpa only [overlapBinomialMoment_eq_prod, Finset.prod_const, card_range] using
      hProd.div_const (r.factorial : ℝ)

/-- A bound on c²/n gives a factorial majorant uniform in the summation index. -/
private theorem norm_signedOverlapTerm_le (hc : c ≤ n) {bound : ℝ} (hBound : (c : ℝ) ^ 2 / n ≤ bound)
    (r : ℕ) :
    ‖(-2 : ℝ) ^ r * overlapBinomialMoment n c r‖ ≤ (2 * bound) ^ r / (r.factorial : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (overlapBinomialMoment_nonneg _ _ _), mul_pow]
  calc
    _ ≤ 2 ^ r * (((c : ℝ) ^ 2 / n) ^ r / (r.factorial : ℝ)) := by
      gcongr
      exact overlapBinomialMoment_le hc r
    _ ≤ _ := by
      rw [mul_div_assoc]
      gcongr

/-- Tannery's theorem applied to the signed binomial-moment series. -/
private theorem tendsto_overlapParitySeries {c : ℕ → ℕ} {lam : ℝ} (hc : ∀ n, c n ≤ n)
    (hlam : 0 ≤ lam) (hScale : Tendsto (fun n : ℕ => (c n : ℝ) ^ 2 / n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => ∑' r, (-2 : ℝ) ^ r * overlapBinomialMoment n (c n) r)
      atTop (𝓝 (Real.exp (-2 * lam))) := by
  have hTerm (r : ℕ) : Tendsto (fun n : ℕ => (-2 : ℝ) ^ r * overlapBinomialMoment n (c n) r)
      atTop (𝓝 ((-2 * lam) ^ r / (r.factorial : ℝ))) := by
    simpa only [mul_pow, mul_div_assoc] using
      (tendsto_overlapBinomialMoment hc hlam hScale r).const_mul ((-2 : ℝ) ^ r)
  have hMajorant : ∀ᶠ n : ℕ in atTop, ∀ r,
      ‖(-2 : ℝ) ^ r * overlapBinomialMoment n (c n) r‖ ≤
        (2 * (lam + 1)) ^ r / (r.factorial : ℝ) := by
    filter_upwards [hScale.eventually_lt_const (show lam < lam + 1 by linarith)] with n hn r
    exact norm_signedOverlapTerm_le (hc n) hn.le r
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tendsto_tsum_of_dominated_convergence
    (Real.summable_pow_div_factorial (2 * (lam + 1))) hTerm hMajorant

end DesaiCriticalPoissonKernel

end

/-! ## The oscillation term of Proposition 17.2 and its two limits -/

section

open Filter Finset
open scoped BigOperators Topology

namespace DesaiOscillationThreshold

open DesaiSplitPairProbe (Pairing)
open DesaiSplitPairProbe.Pairing
  (samples mem_samples card_samples sampleMean sampleMean_overlap sampleMean_pairOverlap
    overlapSign parityKernel parityKernel_compl)
open DesaiSmallOverlapTail (weight)
open DesaiOverlapMoments (overlap_mean overlap_second_moment)
open DesaiQ174Probe (weightReal splitProbability twoSplitProbability)

noncomputable section

variable {n k c : ℕ}

/-- The coefficient of `P` in Proposition 17.2, with `a = k - m`. -/
private def coefficient (k m : ℕ) : ℝ :=
  let a := (k : ℝ) - m
  (m : ℝ) * (m - 1 : ℝ) +
    2 * a * (a - 1) * (m - 1 : ℝ) / (m + 1 : ℝ) +
    2 * a * (m + k : ℝ) * (m - 1 : ℝ) / m

private theorem coefficient_weight (k m : ℕ) (hm : 2 ≤ m) :
    coefficient k m / (((m : ℝ) - 1) * (m + 2)) = weight k m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [DesaiSmallOverlapTail.weight, ite_eq_left hm]
  unfold coefficient weightReal
  have h₁ : (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The hypergeometric probability of overlap `m` for the two size-`k` samples. -/
private def overlapProbability (n k m : ℕ) : ℝ :=
  (k.choose m : ℝ) * ((n - k).choose (k - m) : ℝ) / (n.choose k : ℝ)

/-- The literal weighted expectation inside Proposition 17.2. -/
private def weightedOverlap (n k : ℕ) : ℝ :=
  ∑ m ∈ range (k + 1), (if 2 ≤ m then
    (-1 : ℝ) ^ m * (coefficient k m / (((m : ℝ) - 1) * (m + 2))) else 0) *
    overlapProbability n k m

/-- The quantity subtracted from `g_k^sm(n)` in Proposition 17.2. -/
def oscillation (n k : ℕ) : ℝ :=
  weightedOverlap n k / ((n : ℝ) * ((n : ℝ) - 1))

private theorem scaled_oscillation_eq_weightedOverlap (hn : 2 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * oscillation n k = weightedOverlap n k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  exact mul_div_cancel₀ _ h

private theorem weightedOverlap_eq_weight_sum (n k : ℕ) :
    weightedOverlap n k = ∑ m ∈ range (k + 1),
      (-1 : ℝ) ^ m * weight k m * overlapProbability n k m := by
  unfold weightedOverlap
  apply sum_congr rfl
  intro m _
  by_cases hm : 2 ≤ m
  · rw [ite_eq_left hm, coefficient_weight k m hm]
  · simp [hm, DesaiSmallOverlapTail.weight]

private theorem weightedOverlap_eq_sampleMean (B : Finset (Fin n)) (hB : B.card = k) :
    weightedOverlap n k =
      sampleMean k (fun s => overlapSign B s * weight k (s ∩ B).card) := by
  rw [weightedOverlap_eq_weight_sum]
  unfold overlapSign
  rw [sampleMean_overlap B k (fun m => (-1 : ℝ) ^ m * weight k m)]
  simp [hB, overlapProbability]

private theorem sampleMean_mono {f g : Finset (Fin n) → ℝ}
    (h : ∀ s ∈ samples k, f s ≤ g s) : sampleMean k f ≤ sampleMean k g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem sampleMean_add (f g : Finset (Fin n) → ℝ) :
    sampleMean k (fun s => f s + g s) = sampleMean k f + sampleMean k g := by
  simp [sampleMean, sum_add_distrib, add_div]

private theorem sampleMean_sub (f g : Finset (Fin n) → ℝ) :
    sampleMean k (fun s => f s - g s) = sampleMean k f - sampleMean k g := by
  simp [sampleMean, sum_sub_distrib, sub_div]

private theorem sampleMean_mul (a : ℝ) (f : Finset (Fin n) → ℝ) :
    sampleMean k (fun s => a * f s) = a * sampleMean k f := by
  simp [sampleMean, ← Finset.mul_sum, mul_div_assoc]

private theorem sampleMean_const (hk : k ≤ n) (a : ℝ) :
    sampleMean k (fun _ : Finset (Fin n) => a) = a := by
  have h : (0 : ℝ) < (samples (α := Fin n) k).card := by
    rw [card_samples, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hk
  rw [sampleMean, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h.ne']

private theorem abs_sampleMean_le (f : Finset (Fin n) → ℝ) :
    |sampleMean k f| ≤ sampleMean k (fun s => |f s|) := by
  rw [sampleMean, sampleMean, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem sampleMean_abs_sq_le (hk : k ≤ n) (f : Finset (Fin n) → ℝ) :
    (sampleMean k (fun s => |f s|)) ^ 2 ≤ sampleMean k (fun s => (f s)^2) := by
  let S := samples (α := Fin n) k
  have hS : (0 : ℝ) < S.card := by
    dsimp [S]
    rw [card_samples, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hk
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun s => |f s|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  change ((∑ s ∈ S, |f s|) / (S.card : ℝ)) ^ 2 ≤
    (∑ s ∈ S, f s ^ 2) / (S.card : ℝ)
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hS)).2
  convert h using 1
  field_simp

private theorem sampleMean_centered_square (hk : k ≤ n) (f : Finset (Fin n) → ℝ)
    (μ : ℝ) (hμ : sampleMean k f = μ) :
    sampleMean k (fun s => (f s - μ)^2) = sampleMean k (fun s => (f s)^2) - μ^2 := by
  simp_rw [show ∀ x : ℝ, (x - μ)^2 = x^2 - (2 * μ) * x + μ^2 from fun x => by ring]
  rw [sampleMean_add, sampleMean_sub, sampleMean_mul, hμ, sampleMean_const hk]
  ring

/-- The overlap variance is at most `n` for two uniform size-`k` samples. -/
private theorem overlap_variance_le (B : Finset (Fin n)) (hB : B.card = k) (hk : k ≤ n) :
    sampleMean k (fun s => (((s ∩ B).card : ℝ) - (k : ℝ)^2 / n)^2) ≤ n := by
  have hMean : sampleMean k (fun s => ((s ∩ B).card : ℝ)) = (k : ℝ)^2 / n := by
    rw [overlap_mean B hk, hB, pow_two]
  rw [sampleMean_centered_square hk _ _ hMean, overlap_second_moment B hk, hB]
  have hMoment := DesaiCriticalPoissonKernel.overlapBinomialMoment_le hk 2
  simp only [DesaiCriticalPoissonKernel.overlapBinomialMoment] at hMoment
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.mul_one, Nat.cast_ofNat] at hMoment
  have hμ : (k : ℝ) ^ 2 / n ≤ n := by
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      apply (div_le_iff₀ hn').2
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
      simpa only [pow_two] using mul_le_mul hk' hk' (by positivity) (by positivity)
  linarith only [hMoment, hμ, show (k : ℝ) * k / n = (k : ℝ)^2 / n by ring]

private theorem reference_le (hk : k ≤ n) : k * k / n ≤ k :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right k hk)

private theorem mean_sub_reference (hn : 0 < n) :
    0 ≤ (k : ℝ)^2 / n - (↑(k * k / n) : ℝ) ∧
      (k : ℝ)^2 / n - (↑(k * k / n) : ℝ) ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : ((k * k % n : ℕ) : ℝ) + (n : ℝ) * (↑(k * k / n) : ℝ) = (k : ℝ)^2 := by
    have h := Nat.mod_add_div (k * k) n
    simpa only [Nat.cast_add, Nat.cast_mul, pow_two] using
      (congrArg (Nat.cast : ℕ → ℝ) h)
  have hrem : (↑(k * k % n) : ℝ) < n := by exact_mod_cast Nat.mod_lt (k * k) hn
  have hdiv : (k : ℝ)^2 / n - (↑(k * k / n) : ℝ) = (↑(k * k % n) : ℝ) / n := by
    apply (eq_div_iff hn'.ne').2
    field_simp
    linarith only [heq]
  rw [hdiv]
  exact ⟨by positivity, (div_le_one hn').2 hrem.le⟩

private theorem reference_ge (hn : 16 ≤ n) (hh : n ≤ 2 * k) :
    (n : ℝ) / 8 ≤ (↑(k * k / n) : ℝ) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hh' : (n : ℝ) ≤ 2 * k := by exact_mod_cast hh
  have hμ : (n : ℝ) / 4 ≤ (k : ℝ)^2 / n := by
    apply (le_div_iff₀ (by linarith : (0 : ℝ) < n)).2
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hh' 2
    nlinarith only [h]
  linarith only [hn', hμ, (mean_sub_reference (k := k) (by omega : 0 < n)).2]

private theorem reference_distance_le (hn : 0 < n) (hk : k ≤ n) :
    ((k : ℝ) - (↑(k * k / n) : ℝ)) ≤ (↑(n - k) : ℝ) + 1 := by
  have hsub : (k : ℝ) - (k : ℝ)^2 / n ≤ (↑(n - k) : ℝ) := by
    rw [Nat.cast_sub hk]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : 2 * (k : ℝ) - n ≤ (k : ℝ)^2 / n := by
      apply (le_div_iff₀ hn').2
      nlinarith only [sq_nonneg ((n : ℝ) - k)]
    linarith only [h]
  linarith only [hsub, (mean_sub_reference (k := k) hn).2]

private theorem sampleMean_reference_distance_le (B : Finset (Fin n)) (hB : B.card = k)
    (hn : 0 < n) (hk : k ≤ n) :
    sampleMean k (fun s => |((s ∩ B).card : ℝ) - (↑(k * k / n) : ℝ)|) ≤
      Real.sqrt n + 1 := by
  let μ := (k : ℝ)^2 / n
  have hCauchy := sampleMean_abs_sq_le hk (fun s => ((s ∩ B).card : ℝ) - μ)
  have hAbs : sampleMean k (fun s => |((s ∩ B).card : ℝ) - μ|) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (hCauchy.trans (overlap_variance_le B hB hk))
  have hFloor := mean_sub_reference (k := k) hn
  calc
    _ ≤ sampleMean k (fun s => |((s ∩ B).card : ℝ) - μ| + 1) := by
      apply sampleMean_mono
      intro s _
      exact (abs_sub_le _ μ _).trans
        (add_le_add_right ((abs_of_nonneg hFloor.1).trans_le hFloor.2) _)
    _ ≤ _ := by rw [sampleMean_add, sampleMean_const hk]; linarith only [hAbs]

/-- The reference overlap is `floor(k²/n)`. The expectation uses the truncated weight. -/
private theorem weight_freezing_bound (B : Finset (Fin n)) (hB : B.card = k)
    (hn : 16 ≤ n) (hk : k ≤ n) (hh : n ≤ 2 * k) :
    sampleMean k (fun s => |weight k (s ∩ B).card - weight k (k * k / n)|) ≤
      (7232 : ℝ) * ((Real.sqrt n + 1) / n) + (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8) := by
  let m₀ := k * k / n
  let err (s : Finset (Fin n)) := |weight k (s ∩ B).card - weight k m₀|
  let low (s : Finset (Fin n)) := if ((s ∩ B).card : ℝ) < (n : ℝ) / 8 then err s else 0
  let dist (s : Finset (Fin n)) := |((s ∩ B).card : ℝ) - (m₀ : ℝ)|
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ := reference_ge hn hh
  have hk₂ : 2 ≤ k := by omega
  have hUpper : sampleMean k err ≤ sampleMean k (fun s => (7232 / (n : ℝ)) * dist s + low s) := by
    apply sampleMean_mono
    intro s hs
    by_cases hlow : ((s ∩ B).card : ℝ) < (n : ℝ) / 8
    · have hp : 0 ≤ (7232 / (n : ℝ)) * dist s := by dsimp [dist]; positivity
      simpa only [low, ite_eq_left hlow] using le_add_of_nonneg_left hp
    · have hm : 2 ≤ (s ∩ B).card := by
        exact_mod_cast (show (2 : ℝ) ≤ ((s ∩ B).card : ℝ) by linarith [le_of_not_gt hlow])
      have hm₀₂ : 2 ≤ m₀ := by
        exact_mod_cast (show (2 : ℝ) ≤ (m₀ : ℝ) by linarith)
      have hmk : (s ∩ B).card ≤ k :=
        (card_le_card inter_subset_left).trans_eq (mem_samples.mp hs)
      have h := DesaiQ174Probe.weight_change (k := (k : ℝ)) hn' (by exact_mod_cast hk₂)
        (by exact_mod_cast hk) (le_of_not_gt hlow) hm₀
        (by exact_mod_cast hmk) (by exact_mod_cast reference_le hk)
      simp only [err, dist, low, ite_eq_right hlow, add_zero,
        DesaiSmallOverlapTail.weight, ite_eq_left hm, ite_eq_left hm₀₂]
      convert h using 1
      ring
  have hLow : sampleMean k low ≤ (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8) :=
    (DesaiSmallOverlapTail.low_overlap_weight_error_le B hk m₀ (reference_le hk)).trans
      (mul_le_mul_of_nonneg_left (DesaiSmallOverlapTail.low_overlap_tail_uniform B hB hk hh)
        (by positivity))
  calc
    _ ≤ sampleMean k (fun s => (7232 / (n : ℝ)) * dist s + low s) := hUpper
    _ ≤ _ := by
      rw [sampleMean_add, sampleMean_mul]
      calc
        _ ≤ (7232 / (n : ℝ)) * (Real.sqrt n + 1) + _ :=
          add_le_add (mul_le_mul_of_nonneg_left
            (sampleMean_reference_distance_le B hB (by omega) hk) (by positivity)) hLow
        _ = _ := by ring

private theorem abs_parity (m : ℕ) : |(-1 : ℝ)^m| = 1 := by simp [abs_pow]

private theorem parityKernel_eq_sampleMean (B : Finset (Fin n)) :
    parityKernel B = sampleMean B.card (overlapSign B) :=
  sampleMean_pairOverlap B (fun m => (-1 : ℝ)^m)

private theorem weightedOverlap_approx (B : Finset (Fin n)) (hB : B.card = k)
    (hn : 16 ≤ n) (hk : k ≤ n) (hh : n ≤ 2 * k) :
    |weightedOverlap n k - weight k (k * k / n) * parityKernel B| ≤
      (7232 : ℝ) * ((Real.sqrt n + 1) / n) + (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8) := by
  rw [weightedOverlap_eq_sampleMean B hB, parityKernel_eq_sampleMean, hB,
    ← sampleMean_mul, ← sampleMean_sub]
  apply (abs_sampleMean_le _).trans
  convert weight_freezing_bound B hB hn hk hh using 1
  congr 1
  funext s
  rw [show overlapSign B s * weight k #(s ∩ B) - weight k (k * k / n) * overlapSign B s =
      overlapSign B s * (weight k #(s ∩ B) - weight k (k * k / n)) by ring,
    abs_mul, overlapSign, abs_parity, one_mul]

private theorem inv_nat_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat

private theorem weight_error_bound_tendsto_zero :
    Tendsto (fun n : ℕ => (7232 : ℝ) * ((Real.sqrt n + 1) / n) +
      (1 + (n : ℝ)^2) * (81 / 128 : ℝ) ^ (n / 8)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSqrt := Real.tendsto_sqrt_atTop.comp hN
  have h := (tendsto_inv_atTop_zero.comp hSqrt).add inv_nat_tendsto_zero
  have hLeading : Tendsto (fun n : ℕ => (Real.sqrt n + 1) / n) atTop (𝓝 0) := by
    simp only [zero_add] at h
    apply h.congr
    intro n
    have hSq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    change (Real.sqrt n)⁻¹ + (n : ℝ)⁻¹ = (Real.sqrt n + 1) / n
    rw [add_div]
    congr 1
    · calc
        _ = Real.sqrt n / (Real.sqrt n)^2 := by
          by_cases hz : Real.sqrt (n : ℝ) = 0
          · simp [hz]
          · field_simp
        _ = _ := by rw [hSq]
    · rw [one_div]
  simpa using (hLeading.const_mul 7232).add DesaiSmallOverlapTail.quadratic_envelope_tendsto_zero

private theorem weight_diagonal (hk : 2 ≤ k) :
    weight k k = (k : ℝ) / (k + 2 : ℝ) := by
  simp [DesaiSmallOverlapTail.weight, hk, weightReal]

private theorem reference_weight_difference (hn : 16 ≤ n) (hk : k ≤ n) (hh : n ≤ 2 * k) :
    |weight k (k * k / n) - weight k k| ≤
      (7232 : ℝ) * (((k : ℝ) - (↑(k * k / n) : ℝ)) / n) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hk₂ : 2 ≤ k := by omega
  have hmk : (↑(k * k / n) : ℝ) ≤ (k : ℝ) := by exact_mod_cast reference_le hk
  have hLow := reference_ge hn hh
  have hm₂ : 2 ≤ k * k / n := by
    exact_mod_cast (show (2 : ℝ) ≤ (↑(k * k / n) : ℝ) by linarith)
  have h := DesaiQ174Probe.weight_change (k := (k : ℝ)) hn' (by exact_mod_cast hk₂)
    (by exact_mod_cast hk) hLow (hLow.trans hmk) hmk le_rfl
  simpa only [DesaiSmallOverlapTail.weight, ite_eq_left hk₂, ite_eq_left hm₂,
    abs_of_nonpos (sub_nonpos.mpr hmk), neg_sub] using h

private theorem reference_weight_bounded (hn : 16 ≤ n) (hk : k ≤ n) (hh : n ≤ 2 * k) :
    |weight k (k * k / n)| ≤ 7233 := by
  have hDiff := reference_weight_difference hn hk hh
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hRatio : ((k : ℝ) - (↑(k * k / n) : ℝ)) / n ≤ 1 :=
    (div_le_one hn').2 ((sub_le_self _ (by positivity)).trans hk')
  have hDiag : |weight k k| ≤ 1 := by
    rw [weight_diagonal (by omega), abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith)
  have h := (abs_sub_le (weight k (k * k / n)) (weight k k) 0)
  simp only [sub_zero] at h
  linarith only [h, hDiff, hRatio, hDiag]

private theorem reference_weight_tendsto_one {K : ℕ → ℕ}
    (hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n)
    (hRatio : Tendsto (fun n => ((n - K n : ℕ) : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => weight (K n) (K n * K n / n)) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := inv_nat_tendsto_zero
  have hBound : Tendsto (fun n => (7232 : ℝ) * (((n - K n : ℕ) : ℝ) / n + (n : ℝ)⁻¹) +
      (4 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((hRatio.add hInv).const_mul 7232).add (hInv.const_mul 4)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hBound
  filter_upwards [hRange, eventually_ge_atTop (16 : ℕ)] with n hn h16
  obtain ⟨hk₂, hk, hh⟩ := hn
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hHalf : (n : ℝ) ≤ 2 * K n := by exact_mod_cast hh
  have hDiff := reference_weight_difference h16 hk hh
  have hDist := div_le_div_of_nonneg_right
    (reference_distance_le (k := K n) (by omega) hk) hN.le
  rw [add_div, one_div] at hDist
  have hDiag : |weight (K n) (K n) - 1| ≤ (4 : ℝ) * (n : ℝ)⁻¹ := by
    rw [weight_diagonal hk₂,
      show (K n : ℝ) / (K n + 2 : ℝ) - 1 = -2 / (K n + 2 : ℝ) by
        have h : (0 : ℝ) < (K n : ℝ) + 2 := by positivity
        field_simp; ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K n + 2 : ℝ)),
      abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) hN]
    linarith only [hHalf]
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (weight (K n) (K n)) 1).trans
    (add_le_add (hDiff.trans (mul_le_mul_of_nonneg_left hDist (by norm_num))) hDiag)

private def initialSegment (h : c ≤ n) : Finset (Fin n) :=
  univ.map (Fin.castLEEmb h)

@[simp] private theorem initialSegment_card (h : c ≤ n) : (initialSegment h).card = c := by
  simp [initialSegment]

private def complementSupport (K : ℕ → ℕ) (n : ℕ) : Finset (Fin n) :=
  initialSegment (Nat.sub_le n (K n))

private theorem complementSupport_card (K : ℕ → ℕ) (n : ℕ) :
    (complementSupport K n).card = n - K n := initialSegment_card _

private theorem support_card (K : ℕ → ℕ) (hk : K n ≤ n) :
    ((complementSupport K n)ᶜ).card = K n := by
  rw [card_compl, complementSupport_card, Fintype.card_fin]
  omega

private theorem complement_fraction_tendsto_zero {K : ℕ → ℕ} {lam : ℝ}
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop (𝓝 lam)) :
    Tendsto (fun n => ((n - K n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have h := (hScale.mul inv_nat_tendsto_zero)
  simp only [mul_zero] at h
  have hs := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp h
  simp only [Real.sqrt_zero] at hs
  apply hs.congr
  intro n
  change √((((n - K n : ℕ) : ℝ)^2 / n) * (n : ℝ)⁻¹) = _
  rw [show ((↑(n - K n) : ℝ)^2 / n) * (n : ℝ)⁻¹ =
      ((↑(n - K n) : ℝ) / n)^2 by rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

private theorem signed_kernel_tendsto {K : ℕ → ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop (𝓝 lam)) :
    Tendsto (fun n => (-1 : ℝ)^n * parityKernel (complementSupport K n)ᶜ) atTop
      (𝓝 (Real.exp (-2 * lam))) := by
  have h := DesaiCriticalPoissonKernel.tendsto_overlapParitySeries
    (fun n => Nat.sub_le n (K n)) hlam hScale
  apply h.congr
  intro n
  let B := complementSupport K n
  have hB := complementSupport_card K n
  change (∑' r, (-2 : ℝ)^r * DesaiCriticalPoissonKernel.overlapBinomialMoment n (n - K n) r) =
    (-1 : ℝ)^n * parityKernel Bᶜ
  rw [← DesaiCriticalPoissonKernel.sampleMean_overlapSign_eq_tsum B hB (Nat.sub_le _ _),
    parityKernel_compl, Fintype.card_fin, ← mul_assoc, ← mul_pow]
  norm_num
  rw [show B.card = n - K n from hB]

private theorem weight_approximation_tendsto {K : ℕ → ℕ}
    (hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n) (signed : ℕ → ℝ)
    (hSign : ∀ n, |signed n| = 1) :
    Tendsto (fun n => signed n * (weightedOverlap n (K n) -
      weight (K n) (K n * K n / n) * parityKernel (complementSupport K n)ᶜ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ weight_error_bound_tendsto_zero
  filter_upwards [hRange, eventually_ge_atTop (16 : ℕ)] with n hn h16
  rw [Real.norm_eq_abs, abs_mul, hSign, one_mul]
  exact weightedOverlap_approx _ (support_card K hn.2.1) h16 hn.2.1 hn.2.2

/-- The signed, scaled critical limit in the exact range of #40604. -/
theorem critical_limit (K : ℕ → ℕ)
    (hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => (-1 : ℝ)^n * ((n : ℝ) * ((n : ℝ) - 1) * oscillation n (K n)))
      atTop (𝓝 (Real.exp (-2 * lam))) := by
  have hError := weight_approximation_tendsto hRange (fun n => (-1 : ℝ)^n) abs_parity
  have hWeight := reference_weight_tendsto_one hRange (complement_fraction_tendsto_zero hScale)
  have hMain := (signed_kernel_tendsto hlam hScale).mul hWeight
  have h := hMain.add hError
  simp only [mul_one, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [scaled_oscillation_eq_weightedOverlap hn]
  ring

/-- Order the elements of a size-`c` support and assign distinct partners in its complement. -/
private def supportPairing (B : Finset (Fin n)) (hB : B.card = c)
    (hc : 2 * c ≤ n) : Pairing B c := by
  let left := (B.equivFinOfCardEq hB).symm
  let right := Bᶜ.equivFinOfCardEq (show Bᶜ.card = n - c by rw [card_compl, Fintype.card_fin, hB])
  have hFit : c ≤ n - c := by omega
  exact {
    left := left.toEmbedding.trans (Function.Embedding.subtype _)
    right := (Fin.castLEEmb hFit).trans (right.symm.toEmbedding.trans (Function.Embedding.subtype _))
    left_mem := fun i => (left i).property
    right_notMem := fun i => Finset.mem_compl.mp (right.symm (Fin.castLEEmb hFit i)).property
  }

/-- For the actual split count, the mass of zero splits is bounded by its normalized variance. -/
private theorem residual_mass_le_variance {B : Finset (Fin n)} (P : Pairing B c)
    (μ : ℝ) (hμ : 0 < μ) :
    (P.residualSamples.card : ℝ) / (n.choose c : ℝ) ≤
      sampleMean c (fun s => (((P.splits s).card : ℝ) - μ)^2) / μ^2 := by
  have hMono : sampleMean c (fun s => if ¬ (P.splits s).Nonempty then μ^2 else 0) ≤
      sampleMean c (fun s => (((P.splits s).card : ℝ) - μ)^2) := by
    apply sampleMean_mono
    intro s _
    split
    · rename_i hs
      have hEmpty : P.splits s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [hEmpty]
    · positivity
  apply (le_div_iff₀ (sq_pos_of_pos hμ)).2
  have hEq : sampleMean c (fun s => if ¬ (P.splits s).Nonempty then μ^2 else 0) =
      ((P.residualSamples.card : ℝ) / (n.choose c : ℝ)) * μ^2 := by
    rw [sampleMean, ← Finset.sum_filter, sum_const, nsmul_eq_mul, card_samples, Fintype.card_fin]
    change (P.residualSamples.card : ℝ) * μ^2 / (n.choose c : ℝ) = _
    ring
  rwa [← hEq]

/-- The parity involution and the split-count second moment control Desai's kernel. -/
private theorem abs_parityKernel_le (B : Finset (Fin n)) (hB : B.card = c)
    (hc : 2 ≤ c) (hh : 2 * c ≤ n) :
    |parityKernel Bᶜ| ≤ (n : ℝ) / (c : ℝ)^2 + 32 / n := by
  let P := supportPairing B hB hh
  let p := splitProbability n c
  let q := twoSplitProbability n c
  let μ := (c : ℝ) * p
  have hcn : c ≤ n := by omega
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hh' : 2 * (c : ℝ) ≤ n := by exact_mod_cast hh
  have hCov : q - p^2 ≤ 32 / (n : ℝ) * p^2 :=
    DesaiQ174Probe.split_covariance_bound hn' hc' hh'
  have hN : (0 : ℝ) < n := by linarith
  have hN₁ : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hC : (0 : ℝ) < c := by linarith
  have hProd : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hN hN₁
  have hP : (c : ℝ) / n ≤ p := by
    dsimp [p, splitProbability]
    rw [div_le_div_iff₀ hN hProd]
    have he : 0 ≤ (c : ℝ) * n * ((n : ℝ) + 1 - 2 * c) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith only [he]
  have hLower : (c : ℝ)^2 / n ≤ μ := by
    rw [pow_two, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hP hC.le
  have hμ : 0 < μ := (div_pos (sq_pos_of_pos hC) hN).trans_le hLower
  have hMean : sampleMean c (fun s => ((P.splits s).card : ℝ)) = μ :=
    DesaiOverlapMoments.split_count_mean P hcn (by omega) (by omega)
  have hVar : sampleMean c (fun s => (((P.splits s).card : ℝ) - μ)^2) ≤
      μ + 32 / (n : ℝ) * μ^2 := by
    rw [sampleMean_centered_square hcn _ _ hMean,
      DesaiOverlapMoments.split_count_second_moment P hcn hc (by omega),
      Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
    change μ + (c : ℝ) * ((c : ℝ) - 1) * q - μ^2 ≤ μ + 32 / (n : ℝ) * μ^2
    have h := mul_le_mul_of_nonneg_left hCov
      (show 0 ≤ (c : ℝ) * ((c : ℝ) - 1) from mul_nonneg hC.le (by linarith))
    have hDiscard : 0 ≤ (c : ℝ) * (1 + 32 / (n : ℝ)) * p^2 := by positivity
    dsimp [μ]
    nlinarith only [h, hDiscard]
  calc
    |parityKernel Bᶜ| ≤ (P.residualSamples.card : ℝ) / (n.choose c : ℝ) := by
      simpa only [Fintype.card_fin] using P.abs_parityKernel_le_residualMass hB
    _ ≤ _ := (residual_mass_le_variance P μ hμ).trans
      ((div_le_div_of_nonneg_right hVar (sq_nonneg μ)).trans (by
        rw [add_div, mul_div_cancel_right₀ _ (sq_pos_of_pos hμ).ne']
        apply add_le_add_left
        have hRecip := one_div_le_one_div_of_le (div_pos (sq_pos_of_pos hC) hN) hLower
        rw [one_div_div] at hRecip
        convert hRecip using 1
        rw [pow_two]
        field_simp))

private theorem supercritical_weighted_kernel_tendsto {K : ℕ → ℕ}
    (hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n)
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop atTop) :
    Tendsto (fun n => weight (K n) (K n * K n / n) *
        parityKernel (complementSupport K n)ᶜ) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ) / ((n - K n : ℕ) : ℝ)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hScale
  have hBound : Tendsto (fun n : ℕ => (7233 : ℝ) *
      ((n : ℝ) / ((n - K n : ℕ) : ℝ)^2 + 32 / (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hInv.add (inv_nat_tendsto_zero.const_mul 32)).const_mul 7233
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hBound
  filter_upwards [hRange, hScale.eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (16 : ℕ)]
    with n hn h2 h16
  have hc : 2 ≤ n - K n := by
    by_contra! h
    have hc' : ((n - K n : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (show n - K n ≤ 1 by omega)
    have hn' : (16 : ℝ) ≤ n := by exact_mod_cast h16
    have hSq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (n - K n)) hc' 2
    have hScale' := (le_div_iff₀ (show (0 : ℝ) < n by linarith)).1 h2
    have hSq' : ((n - K n : ℕ) : ℝ)^2 ≤ 1 := by simpa only [one_pow] using hSq
    linarith only [hn', hSq', hScale']
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (reference_weight_bounded h16 hn.2.1 hn.2.2)
    (abs_parityKernel_le _ (complementSupport_card K n) hc (by omega))
    (abs_nonneg _) (by norm_num)

/-- The scaled supercritical limit, including the midpoint `n = 2k`. -/
theorem supercritical_limit (K : ℕ → ℕ)
    (hRange : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n ∧ n ≤ 2 * K n)
    (hScale : Tendsto (fun n => ((n - K n : ℕ) : ℝ)^2 / n) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * oscillation n (K n)) atTop (𝓝 0) := by
  have hError := weight_approximation_tendsto hRange (fun _ => 1) (fun _ => abs_one)
  have h := (supercritical_weighted_kernel_tendsto hRange hScale).add hError
  simp only [one_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [scaled_oscillation_eq_weightedOverlap hn]
  ring

end

end DesaiOscillationThreshold

end
