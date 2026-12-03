/- GID: D5/S3/Arith/AgamaCompleteSubsetCount/Families
   generality: G
   mirror-B: D5/B/S3/Arith/AgamaCompleteSubsetCount/Families
   mirror-E: none(waiver:theoretical)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Data.Finset.Powerset, mathlib/module/Mathlib.Data.Int.Interval]
   utility: none
   digest: A middle-binomial lower bound on complete subsets of [1,4k-1] for positive k. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-! Select complementary pairs of sum `4k` by their lower endpoints. The forced pairs
supply the factors of the total sum, and the free lower endpoints can be recovered from
the resulting subset. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.AgamaCompleteSubsetCount

open Finset
open scoped BigOperators

/-- Completeness in ℤ in Agama's Definition 3.1 (journal and arXiv v2). -/
def Complete (A : Finset ℤ) : Prop :=
  (∑ a ∈ A, a) ∣ (∏ a ∈ A, a)

instance instDecidableComplete (A : Finset ℤ) : Decidable (Complete A) :=
  inferInstanceAs (Decidable ((∑ a ∈ A, a) ∣ (∏ a ∈ A, a)))

/-- The number of complete subsets of the integer interval [1,N]. -/
def completeCount (N : ℕ) : ℕ :=
  ((Icc (1 : ℤ) (N : ℤ)).powerset.filter Complete).card

private def lowerEndpoints (k : ℕ) : Finset ℤ :=
  Icc 1 (2 * (k : ℤ) - 1)

private def freeEndpoints (k : ℕ) : Finset ℤ :=
  ((lowerEndpoints k).erase 2).erase (k : ℤ)

private def addForcedEndpoints (k : ℕ) (J : Finset ℤ) : Finset ℤ :=
  insert 2 (insert (k : ℤ) J)

private def complementaryPair (k : ℕ) (a : ℤ) : Finset ℤ :=
  {a, 4 * (k : ℤ) - a}

private def unionOfPairs (k : ℕ) (I : Finset ℤ) : Finset ℤ :=
  I.biUnion (complementaryPair k)

private theorem forced_mem_lowerEndpoints (k : ℕ) (hk : 3 ≤ k) :
    (2 : ℤ) ∈ lowerEndpoints k ∧ (k : ℤ) ∈ lowerEndpoints k := by
  simp only [lowerEndpoints, mem_Icc]
  omega

private theorem card_freeEndpoints (k : ℕ) (hk : 3 ≤ k) :
    (freeEndpoints k).card = 2 * k - 3 := by
  obtain ⟨h₂, hₖ⟩ := forced_mem_lowerEndpoints k hk
  have hₖ' : (k : ℤ) ∈ (lowerEndpoints k).erase 2 := mem_erase.mpr ⟨by omega, hₖ⟩
  unfold freeEndpoints
  rw [card_erase_of_mem hₖ', card_erase_of_mem h₂]
  have hcard : (lowerEndpoints k).card = 2 * k - 1 := by
    rw [lowerEndpoints, Int.card_Icc]
    omega
  omega

private theorem addForcedEndpoints_spec {k : ℕ} (hk : 3 ≤ k) {J : Finset ℤ}
    (hJ : J ∈ (freeEndpoints k).powersetCard (k - 2)) :
    addForcedEndpoints k J ⊆ lowerEndpoints k ∧ (addForcedEndpoints k J).card = k := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hJ
  obtain ⟨h₂, hₖ⟩ := forced_mem_lowerEndpoints k hk
  have hfree : ∀ ⦃a : ℤ⦄, a ∈ J → a ≠ (k : ℤ) ∧ a ≠ 2 ∧ a ∈ lowerEndpoints k := by
    intro a ha
    simpa only [freeEndpoints, mem_erase] using hsub ha
  have hkJ : (k : ℤ) ∉ J := fun h ↦ (hfree h).1 rfl
  have h2J : (2 : ℤ) ∉ insert (k : ℤ) J := by
    rw [mem_insert]
    exact fun h ↦ h.elim (by omega) (fun h ↦ (hfree h).2.1 rfl)
  constructor
  · intro a ha
    simp only [addForcedEndpoints, mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact h₂
    · exact hₖ
    · exact (hfree ha).2.2
  · rw [addForcedEndpoints, card_insert_of_notMem h2J, card_insert_of_notMem hkJ, hcard]
    omega

private theorem unionOfPairs_subset {k : ℕ} (hk : 1 ≤ k) {I : Finset ℤ}
    (hI : I ⊆ lowerEndpoints k) :
    unionOfPairs k I ⊆ Icc (1 : ℤ) ((4 * k - 1 : ℕ) : ℤ) := by
  intro z hz
  obtain ⟨a, ha, hz⟩ := mem_biUnion.mp hz
  have ha' := mem_Icc.mp (hI ha)
  simp only [complementaryPair, mem_insert, mem_singleton] at hz
  simp only [mem_Icc, Nat.cast_sub (show 1 ≤ 4 * k by omega), Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  rcases hz with rfl | rfl <;> omega

private theorem complementaryPairs_disjoint {k : ℕ} {I : Finset ℤ} (hI : I ⊆ lowerEndpoints k) :
    Set.PairwiseDisjoint (I : Set ℤ) (complementaryPair k) := by
  intro a ha b hb hab
  have ha' := mem_Icc.mp (hI ha)
  have hb' := mem_Icc.mp (hI hb)
  change Disjoint (complementaryPair k a) (complementaryPair k b)
  rw [Finset.disjoint_left]
  intro z hza hzb
  simp only [complementaryPair, mem_insert, mem_singleton] at hza hzb
  rcases hza with hza | hza <;> rcases hzb with hzb | hzb <;> omega

private theorem unionOfPairs_sum {k : ℕ} {I : Finset ℤ} (hI : I ⊆ lowerEndpoints k) :
    (∑ z ∈ unionOfPairs k I, z) = (I.card : ℤ) * (4 * (k : ℤ)) := by
  rw [unionOfPairs, sum_biUnion (complementaryPairs_disjoint hI)]
  calc
    (∑ a ∈ I, ∑ z ∈ complementaryPair k a, z) = ∑ _a ∈ I, (4 * (k : ℤ)) := by
      apply sum_congr rfl
      intro a ha
      have ha' := mem_Icc.mp (hI ha)
      rw [complementaryPair, sum_pair (by omega : a ≠ 4 * (k : ℤ) - a)]
      omega
    _ = _ := by simp

private theorem unionOfPairs_complete {k : ℕ} (hk : 3 ≤ k) {I : Finset ℤ}
    (hI : I ⊆ lowerEndpoints k) (hcard : I.card = k) (h₂ : (2 : ℤ) ∈ I) (hₖ : (k : ℤ) ∈ I) :
    Complete (unionOfPairs k I) := by
  unfold Complete
  rw [unionOfPairs_sum hI, hcard, unionOfPairs, prod_biUnion (complementaryPairs_disjoint hI)]
  have hforce : ({2, (k : ℤ)} : Finset ℤ) ⊆ I := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact h₂
    · exact hₖ
  -- The products from the forced pairs are 4(2k - 1) and 3k².
  -- Their product is a multiple of the total sum 4k².
  have hdiv :
      (k : ℤ) * (4 * (k : ℤ)) ∣ ∏ a ∈ ({2, (k : ℤ)} : Finset ℤ), ∏ z ∈ complementaryPair k a, z := by
    rw [prod_pair (by omega : (2 : ℤ) ≠ (k : ℤ))]
    simp only [complementaryPair]
    rw [prod_pair (by omega : (2 : ℤ) ≠ 4 * (k : ℤ) - 2),
      prod_pair (by omega : (k : ℤ) ≠ 4 * (k : ℤ) - (k : ℤ))]
    exact ⟨3 * (2 * (k : ℤ) - 1), by ring⟩
  exact hdiv.trans (prod_dvd_prod_of_subset _ _ _ hforce)

private theorem recover_lowerEndpoints {k : ℕ} {I : Finset ℤ} (hI : I ⊆ lowerEndpoints k) :
    unionOfPairs k I ∩ lowerEndpoints k = I := by
  ext a
  constructor
  · intro ha
    obtain ⟨hap, hai⟩ := mem_inter.mp ha
    obtain ⟨b, hb, hab⟩ := mem_biUnion.mp hap
    have ha' := mem_Icc.mp hai
    have hb' := mem_Icc.mp (hI hb)
    simp only [complementaryPair, mem_insert, mem_singleton] at hab
    rcases hab with rfl | hab
    · exact hb
    · omega
  · intro ha
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨a, ha, mem_insert_self _ _⟩, hI ha⟩

private theorem recover_freeEndpoints {k : ℕ} {J : Finset ℤ}
    (hJ : J ⊆ freeEndpoints k) : addForcedEndpoints k J ∩ freeEndpoints k = J := by
  ext a
  simp only [mem_inter, addForcedEndpoints, mem_insert]
  constructor
  · rintro ⟨ha | ha | ha, hf⟩
    · exact ((mem_erase.mp (mem_erase.mp hf).2).1 ha).elim
    · exact ((mem_erase.mp hf).1 ha).elim
    · exact ha
  · intro ha
    exact ⟨Or.inr (Or.inr ha), hJ ha⟩

/-- A middle-binomial lower bound for the number of complete subsets of [1,4k-1]. -/
theorem choose_le_completeCount (k : ℕ) (hk : 1 ≤ k) :
    Nat.choose (2 * k - 3) (k - 2) ≤ completeCount (4 * k - 1) := by
  by_cases hk3 : 3 ≤ k
  swap
  · have hindex : k - 2 = 0 := by omega
    rw [hindex, Nat.choose_zero_right, completeCount]
    apply Finset.card_pos.mpr
    refine ⟨{1}, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩⟩
    · have hendpoint : (1 : ℤ) ≤ ((4 * k - 1 : ℕ) : ℤ) := by omega
      simpa only [singleton_subset_iff, mem_Icc, le_refl, true_and] using hendpoint
    · simp [Complete]
  rw [← card_freeEndpoints k hk3, ← card_powersetCard, completeCount]
  apply card_le_card_of_injOn (fun J ↦ unionOfPairs k (addForcedEndpoints k J))
  · intro J hJ
    obtain ⟨hsub, hcard⟩ := addForcedEndpoints_spec hk3 hJ
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (unionOfPairs_subset hk hsub),
      unionOfPairs_complete hk3 hsub hcard ?_ ?_⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
  · -- Intersect first with the lower half, then with the free endpoints.
    intro J hJ L hL heq
    have hForced := congrArg (fun A : Finset ℤ ↦ A ∩ lowerEndpoints k) heq
    rw [recover_lowerEndpoints (addForcedEndpoints_spec hk3 hJ).1,
      recover_lowerEndpoints (addForcedEndpoints_spec hk3 hL).1] at hForced
    have hFree := congrArg (fun I : Finset ℤ ↦ I ∩ freeEndpoints k) hForced
    simpa only [recover_freeEndpoints (mem_powersetCard.mp hJ).1,
      recover_freeEndpoints (mem_powersetCard.mp hL).1] using hFree

end D5.S3.Arith.AgamaCompleteSubsetCount
