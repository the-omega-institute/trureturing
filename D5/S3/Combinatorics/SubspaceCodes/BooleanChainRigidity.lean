/- GID: D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity
   mirror-E: none(waiver:exact-weighted-walsh-plateau-rigidity)
   anchors: []
   utility: none
   digest: Literal Boolean maximal-chain saturation and inverse weighted Walsh plateau. -/

import D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Antichain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity

open Finset
open Equiv

def positions (n r : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < r

def chainCell {n : ℕ} (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  (positions n r).map σ.toEmbedding

theorem positions_card {n r : ℕ} (hr : r ≤ n) : (positions n r).card = r := by
  rw [positions, Fin.card_filter_val_lt, min_eq_right hr]

theorem prefix_card {n r : ℕ} (σ : Perm (Fin n)) (hr : r ≤ n) :
    (chainCell σ r).card = r := (card_map _).trans (positions_card hr)

theorem prefix_mono {n : ℕ} (σ : Perm (Fin n)) {r s : ℕ} (h : r ≤ s) :
    chainCell σ r ⊆ chainCell σ s := by
  apply map_subset_map.mpr
  exact fun _ hmem => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hmem).2 h⟩

private theorem adj_lt_iff {n : ℕ} (i : Fin n) {r : ℕ} (h : r ≠ i.val+1)
    (x : Fin (n+1)) :
    ((Equiv.swap i.castSucc i.succ) x).val < r ↔ x.val < r := by
  by_cases h₁ : x = i.castSucc
  · subst x
    rw [Equiv.swap_apply_left]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  by_cases h₂ : x = i.succ
  · subst x
    rw [Equiv.swap_apply_right]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem prefix_adjacent {n : ℕ} (σ : Perm (Fin (n+1))) (i : Fin n) {r : ℕ}
    (h : r ≠ i.val+1) : chainCell (σ * Equiv.swap i.castSucc i.succ) r = chainCell σ r := by
  ext x
  simp only [chainCell, mem_map, positions, mem_filter, mem_univ, true_and,
    Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (adj_lt_iff i h a).2 ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Equiv.swap i.castSucc i.succ a, (adj_lt_iff i h a).2 ha, ?_⟩
    rw [Equiv.swap_apply_self]

private theorem rank_unique {n : ℕ} {A : Set (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) A) (σ : Perm (Fin n)) {r s : ℕ}
    (hrn : r ≤ n) (hsn : s ≤ n) (hr : chainCell σ r ∈ A) (hs : chainCell σ s ∈ A) :
    r = s := by
  have h' : chainCell σ r = chainCell σ s := by
    rcases le_total r s with h | h
    · by_contra hne
      exact ha hr hs hne (prefix_mono σ h)
    · by_contra hne
      exact ha hs hr (Ne.symm hne) (prefix_mono σ h)
  rw [← prefix_card σ hrn, ← prefix_card σ hsn, h']

private theorem all_adjacent_constant {n : ℕ} (f : Perm (Fin (n+1)) → ℕ)
    (h : ∀ σ (i : Fin n), f (σ * Equiv.swap i.castSucc i.succ) = f σ) :
    ∀ σ, f σ = f 1 := by
  let M : Submonoid (Perm (Fin (n+1))) :=
    { carrier := {τ | ∀ σ, f (σ * τ) = f σ}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb σ => by rw [← mul_assoc, hb, ha] }
  have hm : Submonoid.closure (Set.range fun (i : Fin n) => Equiv.swap i.castSucc i.succ) ≤ M :=
     Submonoid.closure_le.mpr (by rintro _ ⟨i,rfl⟩; exact fun σ => h σ i)
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hm
  intro τ
  have hτ : τ ∈ M := hm (show τ ∈ (⊤ : Submonoid (Perm (Fin (n+1)))) by trivial)
  have ht : f (1 * τ) = f 1 := hτ 1
  simpa only [one_mul] using ht

/-- A Boolean antichain meeting every literal maximal permutation chain must
be a full rank. The proof compares adjacent simplex flags, not fractional weights. -/
theorem rank_of_hits_all_chains {n : ℕ} {A : Set (Finset (Fin (n+1)))}
    (ha : IsAntichain (· ⊆ ·) A)
    (hits : ∀ σ : Perm (Fin (n+1)), ∃ r ≤ n+1, chainCell σ r ∈ A) :
    ∃ r ≤ n+1, ∀ s : Finset (Fin (n+1)), s ∈ A ↔ s.card = r := by
  classical
  choose f hfn hf using hits
  have hstep (σ : Perm (Fin (n+1))) (i : Fin n) :
      f (σ * Equiv.swap i.castSucc i.succ) = f σ := by
    let τ := σ * Equiv.swap i.castSucc i.succ
    by_cases h₁ : f σ = i.val+1
    · by_cases h₂ : f τ = i.val+1
      · exact h₂.trans h₁.symm
      · have hs : chainCell σ (f τ) ∈ A := prefix_adjacent σ i h₂ ▸ hf τ
        exact rank_unique ha σ (hfn τ) (hfn σ) hs (hf σ)
    · have hs : chainCell τ (f σ) ∈ A := (prefix_adjacent σ i h₁).symm ▸ hf σ
      exact rank_unique ha τ (hfn τ) (hfn σ) (hf τ) hs
  refine ⟨f 1, hfn 1, ?_⟩
  intro s
  have hsn : s.card ≤ n+1 := by simpa using Finset.card_le_univ s
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq (positions (n+1) s.card) s (positions_card hsn)
  change chainCell σ s.card = s at hσ
  rw [← hσ]
  constructor
  · intro hs
    have hh := rank_unique ha σ hsn (hfn σ) hs (hf σ)
    rw [prefix_card σ hsn, hh, all_adjacent_constant f hstep σ]
  · rw [prefix_card σ hsn, ← all_adjacent_constant f hstep σ]
    intro hs
    rw [hs]
    exact hf σ

private theorem mem_chainCell_iff {n : ℕ} (σ : Perm (Fin n)) (r : ℕ)
    (x : Fin n) : σ x ∈ chainCell σ r ↔ x ∈ positions n r := by
  simp [chainCell]

private theorem chainCell_eq_iff {n : ℕ} (σ : Perm (Fin n)) {r : ℕ} {s : Finset (Fin n)} :
    chainCell σ r = s ↔ ∀ x, x ∈ positions n r ↔ σ x ∈ s := by
  constructor
  · rintro rfl x
    exact (mem_chainCell_iff σ r x).symm
  · intro h
    ext x
    obtain ⟨a, rfl⟩ := σ.surjective x
    exact (mem_chainCell_iff σ r a).trans (h a)

private theorem subtypeCongr_val_left {α : Type*} {p q : α → Prop}
    [DecidablePred p] [DecidablePred q]
    (l : {x // p x} ≃ {x // q x}) (r : {x // ¬p x} ≃ {x // ¬q x}) (x : α) (h : p x) :
    subtypeCongr l r x = l ⟨x,h⟩ := by
  simp [subtypeCongr, sumCompl_symm_apply_of_pos h]

private theorem subtypeCongr_val_right {α : Type*} {p q : α → Prop}
    [DecidablePred p] [DecidablePred q]
    (l : {x // p x} ≃ {x // q x}) (r : {x // ¬p x} ≃ {x // ¬q x}) (x : α) (h : ¬p x) :
    subtypeCongr l r x = r ⟨x,h⟩ := by
  simp [subtypeCongr, sumCompl_symm_apply_of_neg h]

/-- A literal fiber of the maximal-chain readout splits into its two blocks,
with no choice of an ordering imposed on either block. -/
def fiberEquiv {n : ℕ} (r : ℕ) (s : Finset (Fin n)) :
    {σ : Perm (Fin n) // chainCell σ r = s} ≃
    (({x // x ∈ positions n r} ≃ {x // x ∈ s}) ×
     ({x // x ∉ positions n r} ≃ {x // x ∉ s})) where
  toFun σ :=
    ⟨σ.val.subtypeEquiv (chainCell_eq_iff σ.val |>.mp σ.property),
     σ.val.subtypeEquiv (fun x => not_congr (chainCell_eq_iff σ.val |>.mp σ.property x))⟩
  invFun e := ⟨subtypeCongr e.1 e.2, (chainCell_eq_iff _).2 (fun x => by
    by_cases hx : x ∈ positions n r
    · rw [subtypeCongr_val_left _ _ _ hx]
      exact iff_of_true hx (e.1 ⟨x,hx⟩).property
    · rw [subtypeCongr_val_right _ _ _ hx]
      exact iff_of_false hx (e.2 ⟨x,hx⟩).property)⟩
  left_inv σ := by
    let l := σ.val.subtypeEquiv (chainCell_eq_iff σ.val |>.mp σ.property)
    let c : {x // x ∉ positions n r} ≃ {x // x ∉ s} := σ.val.subtypeEquiv (fun x => not_congr (chainCell_eq_iff σ.val |>.mp σ.property x))
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change subtypeCongr l c x = σ.val x
    by_cases hx : x ∈ positions n r
    · rw [subtypeCongr_val_left l c x hx]
      rfl
    · rw [subtypeCongr_val_right l c x hx]
      rfl
  right_inv e := by
    apply Prod.ext
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      change subtypeCongr e.1 e.2 x.val = (e.1 x).val
      exact subtypeCongr_val_left e.1 e.2 x.val x.property
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      change subtypeCongr e.1 e.2 x.val = (e.2 x).val
      exact subtypeCongr_val_right e.1 e.2 x.val x.property

theorem chain_fiber_card {n : ℕ} (s : Finset (Fin n)) :
    (univ.filter fun σ : Perm (Fin n) => chainCell σ s.card = s).card =
      s.card.factorial * (n-s.card).factorial := by
  classical
  have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
  obtain ⟨σ, hσ⟩ := Perm.exists_map_finset_eq (positions n s.card) s (positions_card hs)
  have hσ' : chainCell σ s.card = s := hσ
  let e := (fiberEquiv s.card s) ⟨σ,hσ'⟩
  rw [← Fintype.card_subtype (fun τ : Perm (Fin n) => chainCell τ s.card = s)]
  rw [Fintype.card_congr (fiberEquiv s.card s), Fintype.card_prod,
    Fintype.card_equiv e.1, Fintype.card_equiv e.2, Fintype.card_subtype_compl,
    Fintype.card_coe, positions_card hs, Fintype.card_fin]

/-- The factorially cleared Lubell sum equals the number of chains hit. -/
theorem exact_hit_count {n : ℕ} (A : Finset (Finset (Fin n)))
    (ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))) :
    (univ.filter fun σ : Perm (Fin n) => ∃ r ≤ n, chainCell σ r ∈ A).card =
      ∑ s ∈ A, s.card.factorial * (n-s.card).factorial := by
  classical
  let fiber := fun s : Finset (Fin n) =>
    univ.filter fun σ : Perm (Fin n) => chainCell σ s.card = s
  have hj : (A : Set (Finset (Fin n))).PairwiseDisjoint fiber := by
    intro s hs t ht hne
    apply Finset.disjoint_left.mpr
    intro σ hσ hτ
    have hσ' : chainCell σ s.card = s := (mem_filter.mp hσ).2
    have hτ' : chainCell σ t.card = t := (mem_filter.mp hτ).2
    rcases le_total s.card t.card with h | h
    · apply ha hs ht hne
      rw [← hσ', ← hτ']
      exact prefix_mono σ h
    · apply ha ht hs (Ne.symm hne)
      rw [← hσ', ← hτ']
      exact prefix_mono σ h
  have he : (univ.filter fun σ : Perm (Fin n) => ∃ r ≤ n, chainCell σ r ∈ A) =
      A.biUnion fiber := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, fiber]
    constructor
    · rintro ⟨r, hr, hmem⟩
      refine ⟨chainCell σ r, hmem, ?_⟩
      rw [prefix_card σ hr]
    · rintro ⟨s, hs, hσ⟩
      exact ⟨s.card, by simpa using Finset.card_le_univ s, hσ.symm ▸ hs⟩
  rw [he, card_biUnion hj]
  exact sum_congr rfl fun s _ => chain_fiber_card s

/-- Equality in the finite Boolean Lubell bound gives an entire rank. -/
theorem rank_of_factorial_saturation {n : ℕ} (A : Finset (Finset (Fin (n+1))))
    (ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin (n+1)))))
    (sat : (∑ s ∈ A, s.card.factorial * ((n+1)-s.card).factorial) = (n+1).factorial) :
    ∃ r ≤ n+1, ∀ s : Finset (Fin (n+1)), s ∈ A ↔ s.card = r := by
  classical
  let hit : Finset (Perm (Fin (n+1))) := univ.filter fun σ =>
    ∃ r ≤ n+1, chainCell σ r ∈ A
  have hc : hit.card = (univ : Finset (Perm (Fin (n+1)))).card := by
    change (univ.filter fun σ : Perm (Fin (n+1)) =>
      ∃ r ≤ n+1, chainCell σ r ∈ A).card = _
    rw [exact_hit_count A ha, sat, card_univ, Fintype.card_perm, Fintype.card_fin]
  have he : hit = univ := eq_of_subset_of_card_le (subset_univ _) hc.ge
  apply rank_of_hits_all_chains ha
  intro σ
  have h : σ ∈ hit := he.symm ▸ mem_univ _
  exact (mem_filter.mp h).2

theorem rank_of_cap_saturation {n M : ℕ} (A : Finset (Finset (Fin (n+1))))
    (ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin (n+1)))))
    (cap : ∀ s ∈ A, (n+1).choose s.card ≤ M)
    (sat : A.card = M) (hM : 0 < M) :
    ∃ r ≤ n+1, ∀ s : Finset (Fin (n+1)), s ∈ A ↔ s.card = r := by
  classical
  let f := fun s : Finset (Fin (n+1)) => s.card.factorial * ((n+1)-s.card).factorial
  have hupper : (∑ s ∈ A, f s) ≤ (n+1).factorial := by
    rw [← exact_hit_count A ha]
    exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_perm,Fintype.card_fin])
  have hterm (s : Finset (Fin (n+1))) (hs : s ∈ A) :
      (n+1).factorial ≤ M * f s := by
    have hsn : s.card ≤ n+1 := by simpa using Finset.card_le_univ s
    calc
      (n+1).factorial = (n+1).choose s.card * f s := by
        simpa [f, Nat.mul_assoc] using (Nat.choose_mul_factorial_mul_factorial hsn).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (cap s hs)
  have hprod : M*(n+1).factorial ≤ M*(∑ s ∈ A, f s) := calc
    _ = ∑ _s ∈ A, (n+1).factorial := by simp [sat]
    _ ≤ ∑ s ∈ A, M*f s := Finset.sum_le_sum hterm
    _ = _ := (Finset.mul_sum ..).symm
  apply rank_of_factorial_saturation A ha
  exact le_antisymm hupper (Nat.le_of_mul_le_mul_left hprod hM)

theorem card_le_of_cap {n M : ℕ} (A : Finset (Finset (Fin (n+1))))
    (ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin (n+1)))))
    (cap : ∀ s ∈ A, (n+1).choose s.card ≤ M) :
    A.card ≤ M := by
  let f := fun s : Finset (Fin (n+1)) => s.card.factorial * ((n+1)-s.card).factorial
  have hf : (∑ s ∈ A, f s) ≤ (n+1).factorial := by
    rw [← exact_hit_count A ha]
    exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_perm,Fintype.card_fin])
  have hprod : A.card * (n+1).factorial ≤ M * (n+1).factorial := calc
    _ = ∑ _s ∈ A, (n+1).factorial := by simp
    _ ≤ ∑ s ∈ A, M * f s := by
      apply sum_le_sum
      intro s hs
      have hsn : s.card ≤ n+1 := by simpa using Finset.card_le_univ s
      calc
        (n+1).factorial = (n+1).choose s.card * f s := by
          simpa [f, Nat.mul_assoc] using (Nat.choose_mul_factorial_mul_factorial hsn).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (cap s hs)
    _ = M * ∑ s ∈ A, f s := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left M hf
  exact Nat.le_of_mul_le_mul_right hprod (Nat.factorial_pos _)

/-- Exact aggregate weight forces both the support rank and equality at each
occupied coordinate. This is the inverse finite rank-cap step for Walsh peaks. -/
theorem plateau_of_weighted_cap_saturation {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n M : ℕ} (A : Finset (Finset (Fin (n+1))))
    (ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin (n+1)))))
    (cap : ∀ s ∈ A, (n+1).choose s.card ≤ M) (hM : 0 < M)
    (b : R) (hb : 0 < b) (score : Finset (Fin (n+1)) → R)
    (pointwise : ∀ s ∈ A, score s ≤ b)
    (sat : (∑ s ∈ A, score s) = (M : R)*b) :
    (∃ r ≤ n+1, ∀ s : Finset (Fin (n+1)), s ∈ A ↔ s.card = r) ∧
      ∀ s ∈ A, score s = b := by
  classical
  have hupper := card_le_of_cap A ha cap
  have hlowerQ : (M : R) ≤ (A.card : R) := by
    apply (mul_le_mul_iff_of_pos_right hb).1
    rw [← sat]
    simpa using (sum_le_sum pointwise)
  have hlower : M ≤ A.card := by exact_mod_cast hlowerQ
  have hcard := le_antisymm hupper hlower
  refine ⟨rank_of_cap_saturation A ha cap hcard hM, ?_⟩
  intro s hs
  have hsum : (∑ u ∈ A, (b-score u)) = 0 := by
    rw [Finset.sum_sub_distrib, sat]
    simp [hcard]
  have hone : b-score s ≤ (∑ u ∈ A, (b-score u)) :=
    single_le_sum (fun u hu => sub_nonneg.mpr (pointwise u hu)) hs
  linarith [pointwise s hs]

/-- Equality in the original sum over every site requires a full active
rank, a saturated score on that rank, and zero score everywhere else. -/
theorem full_rank_response {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n M : ℕ} (A D : Finset (Finset (Fin (n+1)))) (hAD : A ⊆ D)
    (ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin (n+1)))))
    (cap : ∀ s ∈ A, (n+1).choose s.card ≤ M) (hM : 0 < M)
    (b : R) (hb : 0 < b) (score : Finset (Fin (n+1)) → R)
    (pointwise : ∀ s ∈ A, score s ≤ b)
    (off : ∀ s ∈ D \ A, score s ≤ 0)
    (sat : (∑ s ∈ D, score s) = (M : R)*b) :
    (∃ r ≤ n+1, ∀ s : Finset (Fin (n+1)), s ∈ A ↔ s.card = r) ∧
      (∀ s ∈ A, score s = b) ∧ (∀ s ∈ D \ A, score s = 0) := by
  classical
  have hsum := sum_sdiff hAD (f := score)
  have hlo : (∑ s ∈ D \ A, score s) ≤ 0 := sum_nonpos off
  have hhi : (∑ s ∈ A, score s) ≤ (M : R)*b := calc
    _ ≤ ∑ _s ∈ A, b := sum_le_sum pointwise
    _ = (A.card : R)*b := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_of_cap A ha cap) hb.le
  have hA' : (∑ s ∈ A, score s) = (M : R)*b := by linarith
  have hO : (∑ s ∈ D \ A, score s) = 0 := by linarith
  have h := plateau_of_weighted_cap_saturation A ha cap hM b hb score pointwise hA'
  refine ⟨h.1,h.2,?_⟩
  intro s hs
  have hs' : -score s ≤ ∑ u ∈ D \ A, -score u :=
    single_le_sum (fun u hu => neg_nonneg.mpr (off u hu)) hs
  rw [sum_neg_distrib, hO, neg_zero] at hs'
  linarith [off s hs]


open D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity

private theorem score_eq_peak_iff {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (a b x : R) (hb : 0 < b) (hab : b ≤ a) :
    pairParity a b x + discardTent a b x = b ↔ |x| ≤ a := by
  rw [pairParity_trapezoid a b x hb.le hab]
  unfold discardTent tent
  by_cases hx : |x| ≤ a-b
  · rw [abs_of_nonpos (by linarith : |x|-a ≤ 0),
        max_eq_right (by linarith : b- -(|x|-a) ≤ 0),
        max_eq_left (by linarith : 0 ≤ a+b-|x|),
        min_eq_left (by linarith : b ≤ (a+b-|x|)/2)]
    constructor <;> intro h <;> linarith
  · have hlo : a-b < |x| := lt_of_not_ge hx
    by_cases hy : a+b ≤ |x|
    · rw [abs_of_nonneg (by linarith : 0 ≤ |x|-a),
          max_eq_right (by linarith : b-(|x|-a) ≤ 0),
          max_eq_right (by linarith : a+b-|x| ≤ 0),
          min_eq_right (by linarith : 0/2 ≤ b)]
      constructor <;> intro h <;> linarith
    · have hhi : |x| < a+b := lt_of_not_ge hy
      rw [max_eq_left (by linarith : 0 ≤ a+b-|x|),
          min_eq_right (by linarith : (a+b-|x|)/2 ≤ b)]
      by_cases hz : |x| ≤ a
      · rw [abs_of_nonpos (by linarith : |x|-a ≤ 0),
            max_eq_left (by linarith : 0 ≤ b- -(|x|-a))]
        constructor <;> intro h <;> linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ |x|-a),
            max_eq_left (by linarith : 0 ≤ b-(|x|-a))]
        constructor <;> intro h <;> linarith

/-- For the literal unequal-weight shifted Walsh/deletion score, equality at
the parity cap forces every active subset to lie on one full rank, and that
rank lies entirely in the closed plateau window. -/
theorem weightedWalsh_inverse_plateau {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (a b t : R) (hb : 0 < b) (hab : b ≤ a)
    (w : Fin (n+1) → R) (hw : ∀ i, a ≤ w i) (p M : ℕ) (hMpos : 0 < M)
    (hM : ∀ k ≤ n+1, k % 2 = p → (n+1).choose k ≤ M)
    (sat : (∑ U : Finset (Fin (n+1)), ((if U.card % 2 = p then
        pairParity a b (signedShift t w U) else -pairParity a b (signedShift t w U)) +
        discardTent a b (signedShift t w U))) = (M : R)*b) :
    ∃ r ≤ n+1, (r % 2 = p) ∧ (n+1).choose r = M ∧
      (∀ U : Finset (Fin (n+1)),
        (U.card % 2 = p ∧ 0 < pairParity a b (signedShift t w U)) ↔ U.card = r) ∧
      ∀ U : Finset (Fin (n+1)), U.card = r → |signedShift t w U| ≤ a := by
  classical
  let x := signedShift t w
  let A := (univ : Finset (Finset (Fin (n+1)))).filter fun U =>
    U.card % 2 = p ∧ 0 < pairParity a b (x U)
  let score := fun U : Finset (Fin (n+1)) =>
    (if U.card % 2 = p then pairParity a b (x U) else -pairParity a b (x U)) +
      discardTent a b (x U)
  have hAx (U : Finset (Fin (n+1))) : U ∈ A ↔
      U.card % 2 = p ∧ 0 < pairParity a b (x U) := by simp [A]
  have hdiff (U V : Finset (Fin (n+1))) (hsub : U ⊆ V) :
      x V - x U = ∑ i ∈ V \ U, 2*w i := by
    have h := Finset.sum_sdiff hsub (f := fun i => 2*w i)
    simp only [x,signedShift]
    linarith
  have hAC : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin (n+1)))) :=
    separatedActive_antichain a b hb.le hab univ x w hw hdiff p
  have hcap (U : Finset (Fin (n+1))) (hU : U ∈ A) : (n+1).choose U.card ≤ M :=
    hM U.card (by simpa using card_le_univ U) ((hAx U).mp hU).1
  have hon (U : Finset (Fin (n+1))) (hU : U ∈ A) : score U ≤ b := by
    simpa [score,((hAx U).mp hU).1] using
      (discardTent_constraints a b (x U) hb.le hab).2.2
  have hoff (U : Finset (Fin (n+1))) (hU : U ∈ univ \ A) : score U ≤ 0 := by
    have hna := (mem_sdiff.mp hU).2
    have h := (discardTent_constraints a b (x U) hb.le hab).2.1
    by_cases hp : U.card % 2 = p
    · have hn : pairParity a b (x U) ≤ 0 :=
        le_of_not_gt (fun hh => hna ((hAx U).mpr ⟨hp,hh⟩))
      simp only [score,hp,ite_true]
      linarith
    · simp only [score,hp,ite_false]
      linarith
  obtain ⟨⟨r,hr,hRank⟩,hScores,hOff⟩ :=
    full_rank_response A univ (subset_univ A) hAC hcap hMpos b hb score hon hoff sat
  have hCard : A.card = M := by
    have hparts := sum_sdiff (s₁ := A) (s₂ := univ) (subset_univ A) (f := score)
    have h0 : (∑ U ∈ univ \ A, score U) = 0 := sum_eq_zero hOff
    have h1 : (∑ U ∈ A, score U) = (A.card : R)*b := by
      rw [sum_congr rfl hScores]
      simp
    change (∑ U, score U) = (M : R)*b at sat
    rw [h0, h1, zero_add, sat] at hparts
    have hx' : (A.card : R) = (M : R) := mul_right_cancel₀ hb.ne' hparts
    exact_mod_cast hx'
  have hAp : A = (univ : Finset (Fin (n+1))).powersetCard r := by
    ext U
    simp [hRank]
  have hp : r % 2 = p := by
    have hn : A.Nonempty := card_pos.mp (by rw [hCard]; exact hMpos)
    obtain ⟨U, hU⟩ := hn
    rw [← (hRank U).mp hU]
    exact ((hAx U).mp hU).1
  refine ⟨r,hr,hp,?_,fun U => (hAx U).symm.trans (hRank U),?_⟩
  · have hh := congrArg Finset.card hAp
    simpa [hCard,card_powersetCard] using hh.symm
  · intro U hU
    have haU := (hRank U).mpr hU
    have hPU := ((hAx U).mp haU).1
    exact (score_eq_peak_iff a b (x U) hb hab).mp (by simpa [score,hPU] using hScores U haU)
end D5.S3.Combinatorics.SubspaceCodes.BooleanChainRigidity
