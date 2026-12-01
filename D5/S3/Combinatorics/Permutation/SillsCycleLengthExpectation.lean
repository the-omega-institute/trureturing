/- GID: D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/SillsCycleLengthExpectation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prove the binomial expansion for the expected ranked cycle length. -/

import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sills's binomial expansion for expected ranked cycle lengths

For a uniform permutation of `n` labels, the cycle lengths include fixed points and are
listed in decreasing order, with zeros appended to length `n`. When `2 * j + 1 ≤ n`,
the `(n - j)`th entry is the indicator of having at least `n - j` cycles. Counting
qualifying permutations by moved support gives arXiv:1912.05306v2, equation (4.4).
-/

set_option autoImplicit false

open Equiv Equiv.Perm
open scoped BigOperators Nat

namespace D5.S3.Combinatorics.Permutation.SillsCycleLengthExpectation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of all cycles, including the singleton cycles. -/
private def cycleCount (σ : Perm α) : ℕ :=
  σ.partition.parts.card

/-- All cycle lengths in descending order. -/
private def cycleLengths (σ : Perm α) : List ℕ :=
  σ.partition.parts.sort (· ≥ ·)

/-- Pad the descending cycle lengths with zeros to the ambient size. -/
private def paddedCycleLengths (σ : Perm α) : List ℕ :=
  cycleLengths σ ++ List.replicate (Fintype.card α - cycleCount σ) 0

/-- The paper's one-based order statistic. -/
def cycleLength (σ : Perm α) (r : ℕ) : ℕ :=
  (paddedCycleLengths σ).getD (r - 1) 0

private theorem cycleLength_eq_getD (σ : Perm α) (r : ℕ) :
    cycleLength σ r = (cycleLengths σ).getD (r - 1) 0 := by
  unfold cycleLength paddedCycleLengths
  by_cases h : r - 1 < (cycleLengths σ).length
  · rw [List.getD_append _ _ _ _ h]
  · have hle := Nat.le_of_not_gt h
    rw [List.getD_append_right _ _ _ _ hle, List.getD_eq_default _ _ hle]
    simp [List.getD_eq_getElem?_getD]

/-- The loss in cycle count relative to the identity permutation. -/
private def cycleDeficit (σ : Perm α) : ℕ :=
  Fintype.card α - cycleCount σ

private theorem index_mul_get_le_sum (l : List ℕ) (hs : l.Pairwise (· ≥ ·))
    (k : ℕ) (hk : k < l.length) :
    (k + 1) * l[k] ≤ l.sum := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < l.length := by simpa using hk
      have head_ge : l[k] ≤ a :=
        (List.pairwise_cons.mp hs).1 _ (List.getElem_mem hk')
      have tail_bound := ih (List.pairwise_cons.mp hs).2 k hk'
      simpa only [List.getElem_cons_succ, List.sum_cons, Nat.succ_mul,
        Nat.add_comm (l[k])] using Nat.add_le_add head_ge tail_bound

/-- A rank past half the ambient size is either a singleton cycle or a padded zero. -/
private theorem cycleLength_eq_indicator (σ : Perm α) {r : ℕ}
    (hr : Fintype.card α < 2 * r) :
    cycleLength σ r = if r ≤ cycleCount σ then 1 else 0 := by
  have hrpos : 0 < r := by omega
  have hlen : (cycleLengths σ).length = cycleCount σ := Multiset.length_sort ..
  have hsum : (cycleLengths σ).sum = Fintype.card α := by
    change (↑(cycleLengths σ) : Multiset ℕ).sum = _
    rw [cycleLengths, Multiset.sort_eq]
    exact σ.partition.parts_sum
  by_cases hc : r ≤ cycleCount σ
  · have hk : r - 1 < (cycleLengths σ).length := by omega
    have hmem : (cycleLengths σ)[r - 1] ∈ σ.partition.parts := by
      rw [← Multiset.mem_sort (r := (· ≥ ·))]
      exact List.getElem_mem hk
    have hpos := σ.partition.parts_pos hmem
    have hsorted : (cycleLengths σ).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    have hle := index_mul_get_le_sum (cycleLengths σ) hsorted _ hk
    rw [show r - 1 + 1 = r by omega, hsum] at hle
    have hval : (cycleLengths σ)[r - 1] = 1 := by
      by_contra hn
      have htwo : 2 ≤ (cycleLengths σ)[r - 1] := by omega
      have := (Nat.mul_le_mul_left r htwo).trans hle
      omega
    simp [cycleLength_eq_getD, hk, hc, hval]
  · have hk : (cycleLengths σ).length ≤ r - 1 := by omega
    simp [cycleLength_eq_getD, hk, hc]

private theorem two_mul_cycleType_card_le_support (σ : Perm α) :
    2 * σ.cycleType.card ≤ σ.support.card := by
  rw [← σ.sum_cycleType, Nat.mul_comm]
  exact Multiset.card_nsmul_le_sum (fun _ h => Perm.two_le_of_mem_cycleType h)

private theorem cycleCount_eq (σ : Perm α) :
    cycleCount σ = σ.cycleType.card + (Fintype.card α - σ.support.card) := by
  simp [cycleCount, Perm.parts_partition]

private theorem cycleDeficit_eq (σ : Perm α) :
    cycleDeficit σ = σ.support.card - σ.cycleType.card := by
  have hs := σ.support.card_le_univ
  have hc := two_mul_cycleType_card_le_support σ
  unfold cycleDeficit
  rw [cycleCount_eq]
  omega

private theorem support_card_le_twice_deficit (σ : Perm α) :
    σ.support.card ≤ 2 * cycleDeficit σ := by
  have hc := two_mul_cycleType_card_le_support σ
  rw [cycleDeficit_eq]
  omega

/-- Permutations without fixed points and with cycle deficit at most `j`. -/
private abbrev BoundedDerangements (β : Type*) [Fintype β] [DecidableEq β] (j : ℕ) :=
  {τ : Perm β // (∀ x, τ x ≠ x) ∧ cycleDeficit τ ≤ j}

/-- The coefficient depends only on the deficit bound and the support size. -/
private noncomputable def coefficient (j i : ℕ) : ℕ :=
  Nat.card (BoundedDerangements (Fin i) j)

private theorem extendDomain_restrict {β : Type*} {s : Finset α} (e : β ≃ s)
    {σ : Perm α} (hs : σ.support = s) :
    ((e.symm.permCongr
      (σ.subtypePerm (Perm.isInvariant_of_support_le hs.le) : Perm s)).extendDomain e) = σ := by
  change Perm.ofSubtype
    (e.permCongr (e.symm.permCongr
      (σ.subtypePerm (Perm.isInvariant_of_support_le hs.le) : Perm s))) = σ
  have cancel (ρ : Perm s) : e.permCongr (e.symm.permCongr ρ) = ρ := by
    ext x
    simp [Equiv.permCongr_apply]
  rw [cancel]
  exact Perm.ofSubtype_subtypePerm _ (by
    intro x hx
    rw [← hs]
    exact Perm.mem_support.mpr hx)

/-- Extending a derangement by fixed points gives the permutations in one support fiber. -/
private noncomputable def supportFiberEquiv {β : Type*} [Fintype β] [DecidableEq β]
    {s : Finset α} (e : β ≃ s) (j : ℕ) :
    BoundedDerangements β j ≃ {σ : Perm α // σ.support = s ∧ cycleDeficit σ ≤ j} := by
  classical
  let extend (τ : Perm β) := τ.extendDomain e
  have deficit (τ : Perm β) : cycleDeficit (extend τ) = cycleDeficit τ := by
    simp only [extend, cycleDeficit_eq, Perm.card_support_extend_domain,
      Perm.cycleType_extendDomain]
  let forward (τ : BoundedDerangements β j) :
      {σ : Perm α // σ.support = s ∧ cycleDeficit σ ≤ j} :=
    ⟨extend τ, by
      constructor
      · ext x
        change x ∈ ((τ.val).extendDomain e).support ↔ x ∈ s
        rw [Perm.support_extend_domain, Finset.mem_map]
        constructor
        · rintro ⟨y, _, rfl⟩
          exact (e y).property
        · intro hx
          exact ⟨e.symm ⟨x, hx⟩, Perm.mem_support.mpr (τ.property.1 _),
            congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
      · rw [deficit]
        exact τ.property.2⟩
  refine Equiv.ofBijective forward ⟨?_, ?_⟩
  · intro a b hab
    have hperms : extend a = extend b := congrArg Subtype.val hab
    apply Subtype.ext
    ext x
    exact e.injective (Subtype.ext (by
      simpa [extend] using congrArg (fun σ : Perm α => σ (e x)) hperms))
  · intro σ
    let τ := e.symm.permCongr
      (σ.val.subtypePerm (Perm.isInvariant_of_support_le σ.property.1.le) : Perm s)
    have hσ : extend τ = σ.val := extendDomain_restrict e σ.property.1
    refine ⟨⟨τ, ?_, ?_⟩, Subtype.ext hσ⟩
    · intro x hx
      have hmov : σ.val (e x) ≠ e x := Perm.mem_support.mp (by
        rw [σ.property.1]
        exact (e x).property)
      apply hmov
      rw [← hσ]
      simp [extend, hx]
    · rw [← deficit, hσ]
      exact σ.property.2

private theorem supportFiber_card (n j i : ℕ) (s : Finset (Fin n)) (hs : s.card = i) :
    Nat.card {σ : Perm (Fin n) // σ.support = s ∧ cycleDeficit σ ≤ j} = coefficient j i := by
  let e : Fin i ≃ s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  exact Nat.card_congr (supportFiberEquiv e j).symm

/-- Count the permutations with bounded cycle deficit by their support sizes. -/
private theorem card_boundedDeficit (n j : ℕ) :
    Nat.card {σ : Perm (Fin n) // cycleDeficit σ ≤ j} =
      ∑ i ∈ Finset.range (2 * j + 1), n.choose i * coefficient j i := by
  classical
  let eligible := (Finset.univ : Finset (Perm (Fin n))).filter (fun σ => cycleDeficit σ ≤ j)
  have hmaps : (eligible : Set (Perm (Fin n))).MapsTo (fun σ => σ.support.card)
      (Finset.range (2 * j + 1) : Finset ℕ) := by
    intro σ hσ
    have hdeficit : cycleDeficit σ ≤ j := (Finset.mem_filter.mp hσ).2
    have hsize := support_card_le_twice_deficit σ
    change σ.support.card ∈ Finset.range (2 * j + 1)
    rw [Finset.mem_range]
    omega
  have hcard : Nat.card {σ : Perm (Fin n) // cycleDeficit σ ≤ j} = eligible.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [hcard, Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro i _
  let subsets := (Finset.univ : Finset (Fin n)).powersetCard i
  have hsubsets : (↑(eligible.filter (fun σ => σ.support.card = i)) :
      Set (Perm (Fin n))).MapsTo (fun σ => σ.support) subsets := by
    intro σ hσ
    simpa [subsets] using (Finset.mem_filter.mp hσ).2
  rw [Finset.card_eq_sum_card_fiberwise hsubsets]
  calc
    _ = ∑ s ∈ subsets, coefficient j i := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsize : s.card = i := (Finset.mem_powersetCard.mp hs).2
      rw [← supportFiber_card n j i s hsize, Nat.card_eq_fintype_card]
      symm
      rw [Fintype.card_subtype]
      congr 1
      ext σ
      simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hsupp, hdeficit⟩
        exact ⟨⟨hdeficit, (congrArg Finset.card hsupp).trans hsize⟩, hsupp⟩
      · rintro ⟨⟨hdeficit, _⟩, hsupp⟩
        exact ⟨hsupp, hdeficit⟩
    _ = _ := by simp [subsets, Finset.card_powersetCard]

/-- At the paper's rank, the statistic indicates a deficit of at most `j`. -/
private theorem cycleLength_eq_deficit_indicator {n j : ℕ} (hn : 2 * j + 1 ≤ n)
    (σ : Perm (Fin n)) :
    cycleLength σ (n - j) = if cycleDeficit σ ≤ j then 1 else 0 := by
  have hr : Fintype.card (Fin n) < 2 * (n - j) := by
    rw [Fintype.card_fin]
    omega
  rw [cycleLength_eq_indicator σ hr]
  have hequiv : n - j ≤ cycleCount σ ↔ cycleDeficit σ ≤ j := by
    simp only [cycleDeficit, Fintype.card_fin]
    omega
  simp only [hequiv]

/-- The natural-number sum of the paper's order statistic over the symmetric group. -/
private theorem sum_cycleLength (n j : ℕ) (hn : 2 * j + 1 ≤ n) :
    (∑ σ : Perm (Fin n), cycleLength σ (n - j)) =
      ∑ i ∈ Finset.range (2 * j + 1), n.choose i * coefficient j i := by
  classical
  simp_rw [cycleLength_eq_deficit_indicator hn]
  rw [← Finset.card_filter, ← card_boundedDeficit]
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype _).symm

private theorem coefficient_zero (j : ℕ) : coefficient j 0 = 1 := by
  classical
  let : Unique (BoundedDerangements (Fin 0) j) :=
    ⟨⟨⟨1, fun x => Fin.elim0 x, by simp [cycleDeficit]⟩⟩,
      fun τ => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [coefficient, Nat.card_eq_fintype_card, Fintype.card_unique]

private theorem coefficient_one (j : ℕ) : coefficient j 1 = 0 := by
  have : IsEmpty (BoundedDerangements (Fin 1) j) :=
    ⟨fun τ => τ.property.1 0 (Subsingleton.elim _ _)⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- The expectation under the uniform distribution on permutations of `Fin n`. -/
def uniformExpectation (n : ℕ) (f : Perm (Fin n) → ℕ) : ℚ :=
  (∑ σ : Perm (Fin n), (f σ : ℚ)) / Fintype.card (Perm (Fin n))

/-- Sills (4.4) with coefficients counting bounded-deficit derangements. -/
private theorem binomial_expansion (n j : ℕ) (hj : 1 ≤ j) (hn : 2 * j + 1 ≤ n) :
    (n.factorial : ℚ) * uniformExpectation n (fun σ => cycleLength σ (n - j)) =
      (1 : ℚ) + ∑ i ∈ Finset.Icc 2 (2 * j), (n.choose i : ℚ) * coefficient j i := by
  have hr : Finset.range (2 * j + 1) = insert 0 (insert 1 (Finset.Icc 2 (2 * j))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum : (∑ σ : Perm (Fin n), cycleLength σ (n - j)) =
      1 + ∑ i ∈ Finset.Icc 2 (2 * j), n.choose i * coefficient j i := by
    rw [sum_cycleLength n j hn, hr,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [coefficient_zero, coefficient_one]
  have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [uniformExpectation, Fintype.card_perm, Fintype.card_fin, mul_div_cancel₀ _ hfac]
  exact_mod_cast hsum

/-- The permutations counted by the coefficient at support size i. -/
private def coefficientPerms (j i : ℕ) : Finset (Perm (Fin i)) :=
  Finset.univ.filter fun σ => σ ∈ derangements (Fin i) ∧ i - cycleCount σ ≤ j

/-- The coefficient at support size i and deficit budget j. -/
def supportCoefficient (j i : ℕ) : ℕ := (coefficientPerms j i).card

private theorem derangement_iff_cycleType_sum {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} : σ ∈ derangements α ↔ σ.cycleType.sum = Fintype.card α := by
  rw [sum_cycleType, Finset.card_eq_iff_eq_univ]
  constructor
  · intro h
    exact Finset.eq_univ_of_forall fun x => mem_support.mpr (h x)
  · intro h x
    exact mem_support.mp (h ▸ Finset.mem_univ x)

private theorem cycleCount_eq_of_derangement {i : ℕ} {σ : Perm (Fin i)}
    (h : σ ∈ derangements (Fin i)) : cycleCount σ = σ.cycleType.card := by
  have hs := derangement_iff_cycleType_sum.mp h
  rw [sum_cycleType] at hs
  simp [cycleCount, parts_partition, hs]

private theorem mem_coefficientPerms_iff {j i : ℕ} {σ : Perm (Fin i)} :
    σ ∈ coefficientPerms j i ↔ σ.cycleType.sum = i ∧ i - σ.cycleType.card ≤ j := by
  simp only [coefficientPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  have hs : σ ∈ derangements (Fin i) ↔ σ.cycleType.sum = i := by
    simpa only [Fintype.card_fin] using (derangement_iff_cycleType_sum (σ := σ))
  exact (and_congr_right_iff.mpr fun h => by rw [cycleCount_eq_of_derangement h]).trans
    (and_congr hs Iff.rfl)

private theorem two_mul_card_le_sum {m : Multiset ℕ} (h : ∀ a ∈ m, 2 ≤ a) :
    2 * m.card ≤ m.sum := by
  simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using
    (Multiset.card_nsmul_le_sum (a := (2 : ℕ)) h)

private theorem eq_replicate_two_of_sum_eq {m : Multiset ℕ}
    (h : ∀ a ∈ m, 2 ≤ a) (hs : m.sum = 2 * m.card) :
    m = Multiset.replicate m.card 2 := by
  apply Multiset.eq_replicate_card.mpr
  intro a ha
  have hrest := two_mul_card_le_sum (m := m.erase a) fun b hb =>
    h b (Multiset.mem_of_mem_erase hb)
  have hcard := Multiset.card_erase_add_one ha
  have hsum : a + (m.erase a).sum = m.sum := by
    simpa only [Multiset.sum_cons] using congrArg Multiset.sum (Multiset.cons_erase ha)
  have := h a ha
  omega

private theorem eq_three_cons_of_sum_eq {m : Multiset ℕ}
    (h : ∀ a ∈ m, 2 ≤ a) (hs : m.sum = 2 * m.card + 1) :
    m = 3 ::ₘ Multiset.replicate (m.card - 1) 2 := by
  have hex : ∃ a ∈ m, a ≠ 2 := by
    by_contra! hall
    have hm := Multiset.eq_replicate_card.mpr hall
    have hsum := congrArg Multiset.sum hm
    simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsum
    omega
  obtain ⟨a, ha, ha_ne⟩ := hex
  have hrest : ∀ b ∈ m.erase a, 2 ≤ b := fun b hb => h b (Multiset.mem_of_mem_erase hb)
  have hbound := two_mul_card_le_sum hrest
  have hcard := Multiset.card_erase_add_one ha
  have hsum : a + (m.erase a).sum = m.sum := by
    simpa only [Multiset.sum_cons] using congrArg Multiset.sum (Multiset.cons_erase ha)
  have ha_ge := h a ha
  have ha_eq : a = 3 := by omega
  have hcard' : (m.erase a).card = m.card - 1 := by omega
  calc
    m = a ::ₘ m.erase a := (Multiset.cons_erase ha).symm
    _ = 3 ::ₘ Multiset.replicate (m.card - 1) 2 := by
      rw [eq_replicate_two_of_sum_eq hrest (by omega), hcard', ha_eq]

private theorem two_le_of_mem_pairs {k a : ℕ} (h : a ∈ Multiset.replicate k 2) :
    2 ≤ a := (Multiset.eq_of_mem_replicate h).symm.le

private theorem two_le_of_mem_three_pairs {k a : ℕ}
    (h : a ∈ 3 ::ₘ Multiset.replicate k 2) : 2 ≤ a := by
  rcases Multiset.mem_cons.mp h with rfl | h
  · decide
  · exact two_le_of_mem_pairs h

private theorem A_pos_of_cycleType {j i : ℕ} (m : Multiset ℕ)
    (hs : m.sum = i) (h : ∀ a ∈ m, 2 ≤ a) (hd : i - m.card ≤ j) : 0 < supportCoefficient j i := by
  obtain ⟨σ, hσ⟩ := (exists_with_cycleType_iff (Fin i)).mpr
    ⟨by simp [hs], h⟩
  refine Finset.card_pos.mpr ⟨σ, mem_coefficientPerms_iff.mpr ?_⟩
  rw [hσ]
  exact ⟨hs, hd⟩

/-- Every support size in the expansion has a positive coefficient. -/
private theorem A_pos {j i : ℕ} (h₂ : 2 ≤ i) (hij : i ≤ 2 * j) : 0 < supportCoefficient j i := by
  by_cases heven : i % 2 = 0
  · apply A_pos_of_cycleType (Multiset.replicate (i / 2) 2)
    · simp only [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
      omega
    · exact fun _ => two_le_of_mem_pairs
    · simp only [Multiset.card_replicate]
      apply Nat.sub_le_iff_le_add.mpr
      omega
  · apply A_pos_of_cycleType (3 ::ₘ Multiset.replicate ((i - 3) / 2) 2)
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
      omega
    · exact fun _ => two_le_of_mem_three_pairs
    · simp only [Multiset.card_cons, Multiset.card_replicate]
      apply Nat.sub_le_iff_le_add.mpr
      omega

/-- At this budget every derangement of a nonempty support is counted. -/
private theorem A_eq_numDerangements {j i : ℕ} (hi : 0 < i) (h : i - 1 ≤ j) :
    supportCoefficient j i = numDerangements i := by
  rw [← card_derangements_fin_eq_numDerangements]
  have hfilter : coefficientPerms j i =
      Finset.univ.filter (fun σ : Perm (Fin i) => σ ∈ derangements (Fin i)) := by
    ext σ
    simp only [coefficientPerms, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hd
    have hs := derangement_iff_cycleType_sum.mp hd
    rw [Fintype.card_fin] at hs
    have hc : 0 < σ.cycleType.card := by
      apply Multiset.card_pos.mpr
      intro hz
      simp [hz] at hs
      omega
    rw [cycleCount_eq_of_derangement hd]
    omega
  rw [supportCoefficient, hfilter]
  exact (Fintype.card_of_finset' _ (fun σ => by simp)).symm

private theorem A_two {j : ℕ} (hj : 1 ≤ j) : supportCoefficient j 2 = 1 := by
  rw [A_eq_numDerangements (by decide) hj]
  rfl

private theorem A_three {j : ℕ} (hj : 2 ≤ j) : supportCoefficient j 3 = 2 := by
  rw [A_eq_numDerangements (by decide) hj]
  rfl

private theorem A_four {j : ℕ} (hj : 3 ≤ j) : supportCoefficient j 4 = 9 := by
  rw [A_eq_numDerangements (by decide) hj]
  rfl

private theorem A_eq_card_cycleType {j i : ℕ} {m : Multiset ℕ}
    (hm : ∀ σ : Perm (Fin i), σ ∈ coefficientPerms j i ↔ σ.cycleType = m) :
    supportCoefficient j i = (Finset.univ.filter fun σ : Perm (Fin i) => σ.cycleType = m).card := by
  unfold supportCoefficient
  congr 1
  ext σ
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hm σ

private theorem card_of_full_cycleType {i : ℕ} {m : Multiset ℕ}
    (hs : m.sum = i) (h : ∀ a ∈ m, 2 ≤ a) :
    (Finset.univ.filter fun σ : Perm (Fin i) => σ.cycleType = m).card =
      i ! / (m.prod * ∏ a ∈ m.toFinset, (m.count a) !) := by
  have valid : m.sum ≤ Fintype.card (Fin i) ∧ ∀ a ∈ m, 2 ≤ a :=
    ⟨by simp [hs], h⟩
  rw [card_of_cycleType, ite_eq_left valid]
  simp [hs]

private theorem prod_factorial_count_of_mem_pair {m : Multiset ℕ}
    (h : ∀ a ∈ m, a ∈ ({2, 3} : Finset ℕ)) :
    (∏ a ∈ m.toFinset, (m.count a) !) = (m.count 2)! * (m.count 3)! := by
  calc
    (∏ a ∈ m.toFinset, (m.count a) !) =
        ∏ a ∈ ({2, 3} : Finset ℕ), (m.count a) ! := by
      apply Finset.prod_subset
      · simpa only [Finset.subset_iff, Multiset.mem_toFinset] using h
      · intro a _ ha
        rw [Multiset.mem_toFinset] at ha
        rw [Multiset.count_eq_zero_of_notMem ha, Nat.factorial_zero]
    _ = _ := by simp

/-- At size 2j the admissible permutations are exactly the pairings. -/
private theorem mem_coefficientPerms_top {j : ℕ} {σ : Perm (Fin (2 * j))} :
    σ ∈ coefficientPerms j (2 * j) ↔ σ.cycleType = Multiset.replicate j 2 := by
  rw [mem_coefficientPerms_iff]
  constructor
  · rintro ⟨hs, hd⟩
    have hparts : ∀ a ∈ σ.cycleType, 2 ≤ a := fun _ => two_le_of_mem_cycleType
    have hbound := two_mul_card_le_sum hparts
    have hc : σ.cycleType.card = j := by omega
    simpa only [hc] using eq_replicate_two_of_sum_eq hparts (by omega)
  · intro h
    rw [h]
    simp only [Multiset.sum_replicate, Multiset.card_replicate, nsmul_eq_mul, Nat.cast_id]
    omega

/-- At size 2k + 3 the budget k + 2 allows one 3-cycle and k pairs. -/
private theorem mem_coefficientPerms_next {k : ℕ} {σ : Perm (Fin (2 * k + 3))} :
    σ ∈ coefficientPerms (k + 2) (2 * k + 3) ↔
      σ.cycleType = 3 ::ₘ Multiset.replicate k 2 := by
  rw [mem_coefficientPerms_iff]
  constructor
  · rintro ⟨hs, hd⟩
    have hparts : ∀ a ∈ σ.cycleType, 2 ≤ a := fun _ => two_le_of_mem_cycleType
    have hbound := two_mul_card_le_sum hparts
    have hc : σ.cycleType.card - 1 = k := by omega
    simpa only [hc] using eq_three_cons_of_sum_eq hparts (by omega)
  · intro h
    rw [h]
    simp only [Multiset.sum_cons, Multiset.sum_replicate, Multiset.card_cons,
      Multiset.card_replicate, nsmul_eq_mul, Nat.cast_id]
    omega

/-- The number of pairings of 2j labelled points. -/
private theorem A_top_factorial (j : ℕ) :
    supportCoefficient j (2 * j) = (2 * j)! / (2 ^ j * j !) := by
  rw [A_eq_card_cycleType (fun _ => mem_coefficientPerms_top),
    card_of_full_cycleType (by simp [mul_comm]) (fun _ => two_le_of_mem_pairs),
    Multiset.prod_replicate, prod_factorial_count_of_mem_pair]
  · simp [Multiset.count_replicate]
  · intro a ha
    simp [Multiset.eq_of_mem_replicate ha]

/-- The count for one 3-cycle and k disjoint transpositions. -/
private theorem A_next_factorial (k : ℕ) :
    supportCoefficient (k + 2) (2 * k + 3) = (2 * k + 3)! / (3 * 2 ^ k * k !) := by
  rw [A_eq_card_cycleType (fun _ => mem_coefficientPerms_next),
    card_of_full_cycleType (by simp; omega) (fun _ => two_le_of_mem_three_pairs),
    Multiset.prod_cons, Multiset.prod_replicate, prod_factorial_count_of_mem_pair]
  · simp [Multiset.count_replicate]
  · intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · simp
    · simp [Multiset.eq_of_mem_replicate ha]

/-- Sills's double-factorial form for the highest coefficient. -/
private theorem A_top (j : ℕ) : supportCoefficient j (2 * j) = (2 * j - 1)‼ := by
  rw [A_top_factorial, ← Nat.doubleFactorial_two_mul]
  cases j with
  | zero => decide
  | succ j =>
    have h : 2 * (j + 1) - 1 + 1 = 2 * (j + 1) := by omega
    have hfact := Nat.factorial_eq_mul_doubleFactorial (2 * (j + 1) - 1)
    rw [h] at hfact
    rw [hfact, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.doubleFactorial_pos _)]

/-- Sills's second coefficient in the published double-factorial form. -/
private theorem A_second {j : ℕ} (hj : 2 ≤ j) :
    supportCoefficient j (2 * j - 1) = (2 * j + 1)‼ / 3 - (2 * j - 1)‼ := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hsize : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have hplus : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
  rw [hsize, hplus, A_next_factorial]
  have hfact : (2 * k + 3)! = (2 * k + 3)‼ * (2 * k + 2)‼ := by
    convert Nat.factorial_eq_mul_doubleFactorial (2 * k + 2) using 1
  have heven : (2 * k + 2)‼ = 2 ^ (k + 1) * (k + 1)! := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul]
  have hnum : (2 * k + 3)! = ((2 * k + 3)‼ * (2 * k + 2)) * (2 ^ k * k !) := by
    rw [hfact, heven, pow_succ, Nat.factorial_succ]
    ring
  have hsplit : (2 * k + 5)‼ = (2 * k + 3)‼ * (2 * k + 2) + (2 * k + 3)‼ * 3 := by
    rw [show 2 * k + 5 = 2 * k + 3 + 2 by omega, Nat.doubleFactorial_add_two]
    ring
  have hdenom : 0 < 2 ^ k * k ! := by positivity
  have hprod : 3 * 2 ^ k * k ! = 3 * (2 ^ k * k !) := mul_assoc _ _ _
  rw [hnum, hprod, Nat.mul_div_mul_right _ _ hdenom, hsplit,
    Nat.add_mul_div_right _ _ (by decide), Nat.add_sub_cancel]

/-- The subtype count in the expansion equals the finset count in the coefficient formulas. -/
private theorem coefficient_eq_supportCoefficient (j i : ℕ) :
    coefficient j i = supportCoefficient j i := by
  classical
  rw [coefficient, Nat.card_eq_fintype_card, supportCoefficient]
  refine Fintype.card_of_subtype
    (p := fun σ : Equiv.Perm (Fin i) => (∀ x, σ x ≠ x) ∧ cycleDeficit σ ≤ j) _ ?_
  intro σ
  simp [coefficientPerms, derangements, cycleDeficit, cycleCount]

/-- Sills's equation (4.4) for the padded cycle lengths of a uniform permutation,
with the same positive integer coefficients for every permitted ambient size. -/
theorem ranked_cycle_length_expectation (j : ℕ) (hj : 1 ≤ j) :
    ∃ a : ℕ → ℕ,
      a = supportCoefficient j ∧
      (∀ i, 2 ≤ i → i ≤ 2 * j → 0 < a i) ∧
      (∀ n, 2 * j + 1 ≤ n →
        (n.factorial : ℚ) * uniformExpectation n (fun σ => cycleLength σ (n - j)) =
          1 + ∑ i ∈ Finset.Icc 2 (2 * j), (n.choose i : ℚ) * a i) ∧
      a (2 * j) = (2 * j - 1)‼ ∧
      (2 ≤ j → a (2 * j - 1) = (2 * j + 1)‼ / 3 - (2 * j - 1)‼) ∧
      a 2 = 1 ∧ (2 ≤ j → a 3 = 2) ∧ (3 ≤ j → a 4 = 9) := by
  refine ⟨supportCoefficient j, rfl, fun _ hi hij => A_pos hi hij,
    ?_, A_top j, A_second,
    A_two hj, A_three, A_four⟩
  intro n hn
  simpa only [coefficient_eq_supportCoefficient] using binomial_expansion n j hj hn

end D5.S3.Combinatorics.Permutation.SillsCycleLengthExpectation
