/- GID: D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/DesaiFiniteOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite overlap and split-pair estimates for two uniform subset samples. -/

import D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation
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

/-! Uniform subset overlaps, split-pair moments, and the first-split parity involution. -/

/-! ## Uniform samples, overlap counting and first-split involution -/

section

open scoped BigOperators

namespace DesaiSplitPairProbe

variable {α : Type*} [DecidableEq α]

/-- The injective ordered endpoints are on opposite sides of the fixed complement. -/
structure Pairing (A : Finset α) (c : ℕ) where
  left : Fin c ↪ α
  right : Fin c ↪ α
  left_mem : ∀ i, left i ∈ A
  right_notMem : ∀ i, right i ∉ A

namespace Pairing

variable {A : Finset α} {c : ℕ} (P : Pairing A c)

private abbrev IsSplit (s : Finset α) (i : Fin c) : Prop :=
  (P.left i ∈ s ∧ P.right i ∉ s) ∨ (P.right i ∈ s ∧ P.left i ∉ s)

def splits (s : Finset α) : Finset (Fin c) :=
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
def overlapSign (A s : Finset α) : ℝ :=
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
def samples (r : ℕ) : Finset (Finset α) :=
  (Finset.univ : Finset α).powersetCard r

omit [DecidableEq α] in
@[simp] theorem mem_samples {s : Finset α} {r : ℕ} :
    s ∈ samples r ↔ s.card = r := by simp [samples, Finset.mem_powersetCard]

omit [DecidableEq α] in
theorem card_samples (r : ℕ) : (samples (α := α) r).card = (Fintype.card α).choose r := by
  simp [samples, Finset.card_powersetCard]

private def splitSamples : Finset (Finset α) :=
  (samples c).filter (fun s => (P.splits s).Nonempty)

def residualSamples : Finset (Finset α) :=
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
noncomputable def sampleMean (r : ℕ) (f : Finset α → ℝ) : ℝ :=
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
theorem sampleMean_overlap (B : Finset α) (r : ℕ) (f : ℕ → ℝ) :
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
theorem sampleMean_pairOverlap (B : Finset α) (f : ℕ → ℝ) :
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
noncomputable def parityKernel (B : Finset α) : ℝ :=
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
theorem parityKernel_compl (A : Finset α) :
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
theorem abs_parityKernel_le_residualMass (hA : A.card = c) :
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

def weightReal (k x : ℝ) : ℝ :=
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

theorem weight_change {n k x y : ℝ} (hn : 16 ≤ n) (hkn : k ≤ n)
    (hx : n / 8 ≤ x) (hy : n / 8 ≤ y) (hxk : x ≤ k) (hyk : y ≤ k) :
    |weightReal k x - weightReal k y| ≤ 7232 * (|x - y| / n) := by
  have hk : 2 ≤ k := by linarith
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

def splitProbability (n c : ℝ) : ℝ := 2 * c * (n - c) / (n * (n - 1))

def twoSplitProbability (n c : ℝ) : ℝ :=
  4 * c * (c - 1) * (n - c) * (n - c - 1) / (n * (n - 1) * (n - 2) * (n - 3))

theorem split_covariance_bound {n c : ℝ} (hc : 2 ≤ c) (hcn : 2 * c ≤ n) :
    twoSplitProbability n c - splitProbability n c ^ 2 ≤
      (32 / n) * splitProbability n c ^ 2 := by
  have hn : 4 ≤ n := by linarith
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
noncomputable def eventMass (n k : ℕ) (event : Finset (Fin n) → Prop) [DecidablePred event] : ℝ :=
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

theorem sampleMean_indicator (p : Finset (Fin n) → Prop) [DecidablePred p] :
    sampleMean k (fun s => if p s then (1 : ℝ) else 0) = eventMass n k p := by
  rw [sampleMean, eventMass, natCast_card_filter]

private theorem sampleMean_sum {ι : Type*} (I : Finset ι) (f : ι → Finset (Fin n) → ℝ) :
    sampleMean k (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, sampleMean k (f i) := by
  simp only [sampleMean, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

/-- The expected number of split pairs in a uniform sample. -/
theorem split_count_mean (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    sampleMean k (fun s => ((P.splits s).card : ℝ)) =
      (c : ℝ) * DesaiQ174Probe.splitProbability n k := by
  unfold Pairing.splits
  simp_rw [natCast_card_filter, sampleMean_sum, sampleMean_indicator,
    mass_isSplit P _ hk₂.le hk₁ hk₂]
  simp [nsmul_eq_mul]

/-- The second moment counts the diagonal once and both orders of distinct pairs. -/
theorem split_count_second_moment (hk₁ : 2 ≤ k) (hk₂ : 2 ≤ n - k) :
    sampleMean k (fun s => ((P.splits s).card : ℝ) ^ 2) =
      (c : ℝ) * DesaiQ174Probe.splitProbability n k +
      (c : ℝ) * ((c - 1 : ℕ) : ℝ) * DesaiQ174Probe.twoSplitProbability n k := by
  have hk : k ≤ n := by omega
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

open D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation (choose_moment elevate)

/-- The binomial moments of the fixed-support overlap law at every order. -/
theorem overlap_binomial_moment (B : Finset (Fin n)) (hk : k ≤ n) (r : ℕ) :
    sampleMean k (fun s => ((s ∩ B).card.choose r : ℝ)) =
      (B.card.choose r : ℝ) * ((k.descFactorial r : ℝ) / (n.descFactorial r : ℝ)) := by
  have hB : B.card ≤ n := by simpa using B.card_le_univ
  by_cases hr : r ≤ n
  · have hSize := Nat.add_sub_of_le hB
    have hFiber : sampleMean k (fun s => ((s ∩ B).card.choose r : ℝ)) =
        elevate B.card (n - B.card) (fun j => j.choose r) k := by
      rw [DesaiSplitPairProbe.Pairing.sampleMean_overlap B k (fun j => (j.choose r : ℝ)), elevate,
        Fintype.card_fin, hSize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hFiber]
    have hMoment := choose_moment B.card (n - B.card) k r (hSize.symm ▸ hk)
    rw [hSize] at hMoment
    have hChoose : (n.choose r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hr).ne'
    have hFactorial : (r.factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos r).ne'
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hFactorial, ← mul_div_assoc]
    exact (eq_div_iff hChoose).2 (by simpa only [mul_comm] using hMoment)
  · have hnr : n < r := Nat.lt_of_not_ge hr
    rw [Nat.choose_eq_zero_of_lt (hB.trans_lt hnr), Nat.cast_zero, zero_mul, sampleMean]
    refine (congrArg (fun x : ℝ => x / ((samples (α := Fin n) k).card : ℝ))
      (Finset.sum_eq_zero fun s _ => ?_)).trans (zero_div _)
    have hInter : (s ∩ B).card ≤ B.card := card_le_card inter_subset_right
    simp [Nat.choose_eq_zero_of_lt (hInter.trans_lt (hB.trans_lt hnr))]

theorem overlap_mean (B : Finset (Fin n)) (hk : k ≤ n) :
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

theorem overlap_second_moment (B : Finset (Fin n)) (hk : k ≤ n) :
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

theorem sampleMean_indicator (p : Finset (Fin n) → Prop) [DecidablePred p] :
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
theorem miss_exponential_moment (B : Finset (Fin n)) (hB : B.card = k)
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

end

end DesaiSmallOverlapTail

end
