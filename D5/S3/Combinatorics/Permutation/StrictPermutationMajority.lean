/- GID: D5/S3/Combinatorics/Permutation/StrictPermutationMajority
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/StrictPermutationMajority
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Strict pointwise majorities of distinct permutations form one permutation and satisfy a derangement-shell agreement bound. -/

import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.StrictPermutationMajority

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The number of permutations in the family that send an input to a given image. -/
def votes (P : Finset (Equiv.Perm I)) (i j : I) : ℕ :=
  (P.filter fun p => p i = j).card

private theorem incompatible_votes (P : Finset (Equiv.Perm I)) {i j k l : I}
    (h : (∀ p : Equiv.Perm I, p i = j → p k ≠ l)) :
    votes P i j + votes P k l ≤ P.card := by
  classical
  let L := P.filter fun p => p i = j
  let R := P.filter fun p => p k = l
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact h p (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp').2
  change L.card + R.card ≤ P.card
  rw [← Finset.card_union_of_disjoint hdis]
  exact Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))

private theorem majority_perm (P : Finset (Equiv.Perm I))
    (h : ∀ i, ∃ j, P.card / 2 + 1 ≤ votes P i j) :
    ∃! q : Equiv.Perm I, ∀ i, P.card / 2 + 1 ≤ votes P i (q i) := by
  classical
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i k hik
    by_contra hne
    have hb := incompatible_votes P (i := i) (j := f i) (k := k) (l := f k)
      (fun p hi hk => hne (p.injective (hi.trans (hik.trans hk.symm))))
    have hi := hf i
    have hk := hf k
    omega
  let q := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨q, hf, ?_⟩
  intro q' hq'
  apply Equiv.ext
  intro i
  by_contra hne
  change q' i ≠ f i at hne
  have hb := incompatible_votes P (i := i) (j := q' i) (k := i) (l := f i)
    (fun _ hi hk => hne (hi.symm.trans hk))
  have hi := hf i
  have hi' := hq' i
  omega

private theorem exact_support_card (S : Finset I) :
    (Finset.univ.filter fun p : Equiv.Perm I => p.support = S).card =
      numDerangements S.card := by
  classical
  have e : {p : Equiv.Perm I // ∀ i, ¬ i ∈ S ↔ i ∈ Function.fixedPoints p} ≃
      {p : Equiv.Perm I // p.support = S} :=
    Equiv.subtypeEquivRight fun p => by
      simp only [Finset.ext_iff, Equiv.Perm.mem_support, Function.mem_fixedPoints,
        Function.IsFixedPt]
      exact ⟨fun h i => by
        simpa only [not_not] using (not_congr (h i)).symm, fun h i => by
        simpa only [not_not] using not_congr (h i).symm⟩
  have hc := Fintype.card_congr ((derangements.subtypeEquiv (· ∈ S)).trans e)
  rw [card_derangements_eq_numDerangements, Fintype.card_coe] at hc
  simpa only [Fintype.card_subtype] using hc.symm

private theorem support_size_card (d : ℕ) :
    (Finset.univ.filter fun p : Equiv.Perm I => p.support.card = d).card =
      (Fintype.card I).choose d * numDerangements d := by
  classical
  let D := (Finset.univ : Finset I).powersetCard d
  let Q := Finset.univ.filter fun p : Equiv.Perm I => p.support.card = d
  have hm : Set.MapsTo Equiv.Perm.support (↑Q : Set (Equiv.Perm I)) ↑D := by
    intro p hp
    simpa only [Q, D, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ] using hp
  change Q.card = _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _S ∈ D, numDerangements d := by
      apply Finset.sum_congr rfl
      intro S hS
      have hc := (Finset.mem_powersetCard.mp hS).2
      have hf : Q.filter (fun p => p.support = S) =
          Finset.univ.filter (fun p : Equiv.Perm I => p.support = S) := by
        ext p
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun hp => ⟨hp ▸ hc, hp⟩⟩
      rw [hf, exact_support_card, hc]
    _ = _ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ]

private def agreement (p q : Equiv.Perm I) : ℕ :=
  (Finset.univ.filter fun i => p i = q i).card

private theorem agreement_eq_card_sub_support (p q : Equiv.Perm I) :
    agreement p q = Fintype.card I - (q⁻¹ * p).support.card := by
  classical
  have hs : (q⁻¹ * p).support = Finset.univ.filter (fun i => p i ≠ q i) := by
    ext i
    simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply,
      Finset.mem_filter, Finset.mem_univ, true_and]
    change q.symm (p i) ≠ i ↔ p i ≠ q i
    exact not_congr (Equiv.symm_apply_eq q)
  rw [hs]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (fun i => p i = q i)
  rw [Finset.card_univ] at hc
  exact Nat.eq_sub_of_add_eq hc

private theorem agreement_tail (q : Equiv.Perm I) (t : ℕ) :
    (∑ p : Equiv.Perm I, (agreement p q - t)) =
      ∑ d ∈ Finset.range (Fintype.card I + 1),
        (Fintype.card I).choose d * numDerangements d * (Fintype.card I - d - t) := by
  classical
  let n := Fintype.card I
  let f : Equiv.Perm I → ℕ := fun p => n - p.support.card - t
  let E := Equiv.mulLeft (q⁻¹)
  have hm (p : Equiv.Perm I) (_ : p ∈ (Finset.univ : Finset (Equiv.Perm I))) :
      p.support.card ∈ Finset.range (n + 1) := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using p.support.card_le_univ
  calc
    _ = ∑ p : Equiv.Perm I, f (E p) := by
      simp_rw [agreement_eq_card_sub_support]
      rfl
    _ = ∑ p : Equiv.Perm I, f p := Equiv.sum_comp E f
    _ = ∑ d ∈ Finset.range (n + 1), ∑ p with p.support.card = d, f p :=
      (Finset.sum_fiberwise_of_maps_to hm f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← support_size_card (I := I) d, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [f, n, (Finset.mem_filter.mp hp).2]

private theorem total_agreement_eq (P : Finset (Equiv.Perm I)) (q : Equiv.Perm I) :
    ∑ i : I, votes P i (q i) = ∑ p ∈ P, agreement p q := by
  classical
  simp only [votes, agreement, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- Strict majorities define a unique permutation and force a bound from every agreement cutoff. -/
theorem strict_majority_bound (P : Finset (Equiv.Perm I)) (t : ℕ)
    (h : ∀ i, ∃ j, P.card / 2 + 1 ≤ votes P i j) :
    (∃! q : Equiv.Perm I, ∀ i, P.card / 2 + 1 ≤ votes P i (q i)) ∧
      Fintype.card I * (P.card / 2 + 1) ≤
        P.card * t + ∑ d ∈ Finset.range (Fintype.card I + 1),
          (Fintype.card I).choose d * numDerangements d * (Fintype.card I - d - t) := by
  have hq := majority_perm P h
  refine ⟨hq, ?_⟩
  obtain ⟨q, hq, _⟩ := hq
  calc
    _ = ∑ _i : I, (P.card / 2 + 1) := by simp [smul_eq_mul]
    _ ≤ ∑ i : I, votes P i (q i) := Finset.sum_le_sum fun i _ => hq i
    _ = ∑ p ∈ P, agreement p q := total_agreement_eq P q
    _ ≤ ∑ p ∈ P, (t + (agreement p q - t)) := Finset.sum_le_sum fun p _ => by omega
    _ = P.card * t + ∑ p ∈ P, (agreement p q - t) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ P.card * t + ∑ p : Equiv.Perm I, (agreement p q - t) :=
      Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _
    _ = _ := by rw [agreement_tail]

end D5.S3.Combinatorics.Permutation.StrictPermutationMajority
