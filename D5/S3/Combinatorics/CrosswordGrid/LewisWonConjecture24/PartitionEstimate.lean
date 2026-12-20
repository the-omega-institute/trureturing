/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/PartitionEstimate
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Control the centered matching partition using independent choices. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MatchingPartition

open D5.S3.Combinatorics.CrosswordRookCounts
open scoped BigOperators

set_option autoImplicit false

open private mem_diagonal ordinaryRow_diagonal ordinaryCol_diagonal mem_band card_band sameAcross_diagonal_iff from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalChoices

open private sameDown_diagonal_iff centralRight_room from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalLower

open private centered_matching_partition_le from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MatchingPartition

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

section Partition

variable {α : Type*}
variable (C : α → α → Prop) (z : ℚ)

private def Compatible (T : Finset α) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ C a b

private noncomputable def partition (A : Finset α) : ℚ := by
  classical
  exact ∑ T ∈ A.powerset, if Compatible C T then z ^ T.card else 0

private theorem partition_nonneg (hz : 0 ≤ z) (A : Finset α) :
    0 ≤ partition C z A := by
  classical
  exact Finset.sum_nonneg fun T _ => by split <;> positivity

private theorem partition_mono (hz : 0 ≤ z) {A B : Finset α} (h : A ⊆ B) :
    partition C z A ≤ partition C z B := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr h)
    fun T _ _ => by split <;> positivity

variable [DecidableEq α] [DecidableRel C]

private theorem partition_insert (hC : ∀ ⦃a b⦄, C a b → C b a) {A : Finset α} {a : α}
    (ha : a ∉ A) :
    partition C z (insert a A) =
      partition C z A + z * partition C z (A.filter fun b => ¬ C a b) := by
  classical
  unfold partition
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  let B := A.filter fun b => ¬ C a b
  change _ = ∑ T ∈ B.powerset, z * (if Compatible C T then z ^ T.card else 0)
  have hsub : B.powerset ⊆ A.powerset := Finset.powerset_mono.mpr (Finset.filter_subset _ _)
  have compat (T : Finset α) (ht : T ∈ A.powerset) :
      Compatible C (insert a T) ↔ Compatible C T ∧ T ∈ B.powerset := by
    have hn : a ∉ T := fun h => ha (Finset.mem_powerset.mp ht h)
    constructor
    · intro h
      refine ⟨fun u hu v hv => h u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv),
        Finset.mem_powerset.mpr ?_⟩
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp ht hb,
        h a (Finset.mem_insert_self a T) b (Finset.mem_insert_of_mem hb) (fun he => hn (he ▸ hb))⟩
    · rintro ⟨hT, hB⟩ u hu v hv ne
      rcases Finset.mem_insert.mp hu with hu | hu <;> rcases Finset.mem_insert.mp hv with hv | hv
      · exact (ne (hu.trans hv.symm)).elim
      · subst u
        exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hB hv)).2
      · subst v
        exact fun h => (Finset.mem_filter.mp (Finset.mem_powerset.mp hB hu)).2 (hC h)
      · exact hT u hu v hv ne
  symm
  rw [← Finset.sum_subset hsub (f := fun T => if Compatible C (insert a T) then z ^ (insert a T).card else 0)]
  · apply Finset.sum_congr rfl
    intro T ht
    have htA := hsub ht
    have hn : a ∉ T := fun h => ha (Finset.mem_powerset.mp htA h)
    rw [compat T htA, and_iff_left ht, Finset.card_insert_of_notMem hn]
    by_cases h : Compatible C T <;> simp [h, pow_succ, mul_comm]
  · intro T ht hn
    simp [compat T ht, hn]

private theorem partition_insert_le (hC : ∀ ⦃a b⦄, C a b → C b a) (hz : 0 ≤ z)
    {A : Finset α} {a : α} (ha : a ∉ A) :
    partition C z (insert a A) ≤ (1 + z) * partition C z A := by
  rw [partition_insert C z hC ha, add_mul, one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (partition_mono C z hz (Finset.filter_subset (fun b => ¬ C a b) A)) hz) _

private theorem partition_union_le (hC : ∀ ⦃a b⦄, C a b → C b a) (hz : 0 ≤ z) (A B : Finset α) :
    partition C z (A ∪ B) ≤ (1 + z) ^ B.card * partition C z A := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    have h₁ : 1 ≤ 1 + z := by linarith
    rw [Finset.union_insert, Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    by_cases hm : a ∈ A ∪ B
    · rw [Finset.insert_eq_of_mem hm]
      exact ih.trans (le_mul_of_one_le_left
        (mul_nonneg (pow_nonneg (by linarith) _) (partition_nonneg C z hz A)) h₁)
    · exact (partition_insert_le C z hC hz hm).trans
        (mul_le_mul_of_nonneg_left ih (by linarith))

private theorem partition_insert_ge (hC : ∀ ⦃a b⦄, C a b → C b a) (hz : 0 ≤ z)
    {A : Finset α} {a : α} (ha : a ∉ A) {d : ℕ}
    (hd : (A.filter (C a)).card ≤ d) :
    (1 + z / (1 + z)^d) * partition C z A ≤ partition C z (insert a A) := by
  classical
  let B := A.filter fun b => ¬ C a b
  have eq : B ∪ A.filter (C a) = A := by
    ext b
    simp only [B, Finset.mem_union, Finset.mem_filter]
    tauto
  have h₁ : 1 ≤ 1 + z := by linarith
  have hpow : 0 < (1 + z)^d := pow_pos (by linarith) _
  have hZ : partition C z A ≤ (1 + z)^d * partition C z B := by
    have h := partition_union_le C z hC hz B (A.filter (C a))
    rw [eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h₁ hd) (partition_nonneg C z hz B))
  rw [partition_insert C z hC ha, add_mul, one_mul]
  apply add_le_add_right
  rw [div_mul_eq_mul_div, div_le_iff₀ hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm, B] using hZ) hz

private theorem partition_pow_le (hC : ∀ ⦃a b⦄, C a b → C b a) (hz : 0 ≤ z)
    (A : Finset α) (d : ℕ) (hd : ∀ a ∈ A, (A.filter (C a)).card ≤ d) :
    (1 + z / (1 + z)^d)^A.card ≤ partition C z A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [partition, Compatible]
  | @insert a A ha ih =>
    have hs : ∀ b : α, (A.filter (C b)).card ≤ ((insert a A).filter (C b)).card :=
      fun _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have hsmall (b : α) (hb : b ∈ A) := (hs b).trans (hd b (Finset.mem_insert_of_mem hb))
    rw [Finset.card_insert_of_notMem ha, pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih hsmall)
      (add_nonneg zero_le_one (div_nonneg hz (pow_nonneg (add_nonneg zero_le_one hz) _)))).trans
      (partition_insert_ge C z hC hz ha ((hs a).trans (hd a (Finset.mem_insert_self _ _))))

end Partition


section Diagonal

variable {n l k : ℕ}

/-- Every white intersection of two special lines is available as a matching vertex. -/
noncomputable def intersectionCells (n l k : ℕ) : Finset (Cell n) :=
  (band n l k).offDiag

private theorem mem_intersectionCells {c : Cell n} :
    c ∈ intersectionCells n l k ↔ InBand l k c.1 ∧ InBand l k c.2 ∧ c.1 ≠ c.2 := by
  simp only [intersectionCells, Finset.mem_offDiag, mem_band]

private theorem card_intersectionCells (h : l + k ≤ n) :
    (intersectionCells n l k).card = k * (k - 1) := by
  rw [intersectionCells, Finset.offDiag_card, card_band h, Nat.mul_sub_left_distrib, Nat.mul_one]

private def conflict (c d : Cell n) : Prop :=
  acrossLabel c = acrossLabel d ∨ acrossLabel c.swap = acrossLabel d.swap

private theorem conflict_symm {c d : Cell n} (h : conflict c d) : conflict d c :=
  h.imp Eq.symm Eq.symm

private theorem conflict_degree (h : l + k ≤ n) (c : Cell n) :
    letI := Classical.decRel (@conflict n)
    ((intersectionCells n l k).filter (conflict c)).card ≤ 2 * k := by
  classical
  let B := band n l k
  have hs : (intersectionCells n l k).filter (conflict c) ⊆
      {c.1} ×ˢ B ∪ B ×ˢ {c.2} := by
    intro d hd
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hd
    have hband := mem_intersectionCells.mp hm
    apply Finset.mem_union.mpr
    rcases hc with eq | eq
    · exact Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr (congrArg (fun w : Fin n × Bool => w.1) eq).symm,
          mem_band.mpr hband.2.1⟩)
    · exact Or.inr (Finset.mem_product.mpr
        ⟨mem_band.mpr hband.1,
          Finset.mem_singleton.mpr (congrArg (fun w : Fin n × Bool => w.1) eq).symm⟩)
  refine (Finset.card_le_card hs).trans (Finset.card_union_le _ _ |>.trans ?_)
  simp [B, card_band h, two_mul]

private theorem matching_iff_compatible (T : Finset (Cell n)) :
    IsSpecialMatching (diagonal n l k) T ↔
      T ⊆ intersectionCells n l k ∧ Compatible conflict T := by
  have hwhite {c : Cell n} (hc : c ∈ intersectionCells n l k) :
      c ∈ diagonal n l k := mem_diagonal.mpr fun h => (mem_intersectionCells.mp hc).2.2 h.1
  have hrel {c d : Cell n} (hc : c ∈ intersectionCells n l k)
      (hd : d ∈ intersectionCells n l k) :
      conflict c d ↔ SameAcross (diagonal n l k) c d ∨ SameDown (diagonal n l k) c d :=
    or_congr (sameAcross_diagonal_iff (mem_intersectionCells.mp hc).1 (hwhite hc) (hwhite hd)).symm
      (sameDown_diagonal_iff (mem_intersectionCells.mp hc).2.1 (hwhite hc) (hwhite hd)).symm
  constructor
  · intro h
    have hs : T ⊆ intersectionCells n l k := by
      intro c hc
      have h₁ : InBand l k c.1 := Classical.not_not.mp
        (fun hi => (h.special c hc).1 ((ordinaryRow_diagonal _).mpr hi))
      have h₂ : InBand l k c.2 := Classical.not_not.mp
        (fun hi => (h.special c hc).2 ((ordinaryCol_diagonal _).mpr hi))
      exact mem_intersectionCells.mpr ⟨h₁, h₂, fun eq => mem_diagonal.mp (h.white hc) ⟨eq,h₁⟩⟩
    refine ⟨hs, fun c hc d hd hne hw => ?_⟩
    have hna := h.nonattacking c hc d hd hne
    exact ((hrel (hs hc) (hs hd)).mp hw).elim hna.1 hna.2
  · rintro ⟨hs, h⟩
    refine ⟨fun _ hc => hwhite (hs hc), ?_, ?_⟩
    · intro c hc d hd ne
      have hn := h c hc d hd ne
      refine ⟨fun hw => hn ((hrel (hs hc) (hs hd)).mpr (Or.inl hw)),
        fun hw => hn ((hrel (hs hc) (hs hd)).mpr (Or.inr hw))⟩
    · intro c hc
      have hm := mem_intersectionCells.mp (hs hc)
      exact ⟨fun ho => (ordinaryRow_diagonal _).mp ho hm.1,
        fun ho => (ordinaryCol_diagonal _).mp ho hm.2.1⟩

private theorem sum_matching_eq_partition (z : ℚ) :
    (∑ E : SpecialMatchings (diagonal n l k), z ^ E.val.card) =
      partition conflict z (intersectionCells n l k) := by
  classical
  let S := (intersectionCells n l k).powerset.filter (Compatible conflict)
  let e : SpecialMatchings (diagonal n l k) ≃ ↥S :=
    Equiv.subtypeEquivRight fun T => by
      exact (matching_iff_compatible T).trans
        (by simp only [S, Finset.mem_filter, Finset.mem_powerset])
  rw [← Equiv.sum_comp e.symm]
  change ∑ T : ↥S, z ^ T.val.card = _
  calc
    _ = ∑ T ∈ S, z ^ T.card := Finset.sum_coe_sort S (fun T => z ^ T.card)
    _ = _ := by rw [partition, ← Finset.sum_filter]

private theorem centered_matching_partition_pow_le (h : 3 * k ≤ n) :
    (1 + diagonalActivity n k / (1 + diagonalActivity n k)^(2 * k))^(k * (k - 1)) ≤
      ∑ E : SpecialMatchings (centeredDiagonal n k), diagonalActivity n k ^ E.val.card := by
  classical
  have hb := centralRight_room h
  have hband : centralLeft n k + k ≤ n := by omega
  unfold centeredDiagonal
  rw [sum_matching_eq_partition, ← card_intersectionCells hband]
  exact partition_pow_le conflict (diagonalActivity n k) (fun {_ _} => conflict_symm)
    (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (intersectionCells _ _ _) (2 * k)
    (fun c _ => conflict_degree hband c)

/-- Explicit finite lower bound on the centered count divided by its empty-matching contribution. -/
private theorem centered_rookCount_ratio_lower (h : 3 * k ≤ n) :
    (1 + diagonalActivity n k / (1 + diagonalActivity n k)^(2 * k))^(k * (k - 1)) ≤
      (rookCount (centeredDiagonal n k) : ℚ) / diagonalBase n k :=
  (centered_matching_partition_pow_le h).trans (centered_matching_partition_le h)


end Diagonal

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
