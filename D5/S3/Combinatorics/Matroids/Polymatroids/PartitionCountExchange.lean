/- GID: D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral polymatroid bases admit simultaneous reciprocal unit exchanges. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import D5.S3.Combinatorics.Matroids.Rado
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Symmetric exchange of integral partition counts -/

@[expose] public section

namespace D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange

open Finset

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A normalized monotone submodular integer rank on subsets of the label set. -/
structure IsRank (r : Finset L → ℤ) : Prop where
  empty : r ∅ = 0
  mono : ∀ ⦃S T⦄, S ⊆ T → r S ≤ r T
  submod : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T

/-- A nonnegative integral vector satisfying all rank inequalities and total rank equality. -/
def IsIntegralBase (r : Finset L → ℤ) (x : L → ℤ) : Prop :=
  (∀ k, 0 ≤ x k) ∧ (∀ S : Finset L, ∑ k ∈ S, x k ≤ r S) ∧
    ∑ k, x k = r univ

/-- Transfer one unit from label `i` to label `j`. -/
def transfer (x : L → ℤ) (i j : L) : L → ℤ :=
  fun k => x k - (if k = i then 1 else 0) + (if k = j then 1 else 0)

private theorem tight_union_inter {r : Finset L → ℤ} (hr : IsRank r)
    {x : L → ℤ} (hx : IsIntegralBase r x) {S T : Finset L}
    (hS : ∑ k ∈ S, x k = r S) (hT : ∑ k ∈ T, x k = r T) :
    (∑ k ∈ S ∪ T, x k = r (S ∪ T)) ∧
      (∑ k ∈ S ∩ T, x k = r (S ∩ T)) := by
  have hm := Finset.sum_union_inter (f := x) (s₁ := S) (s₂ := T)
  have hu := hx.2.1 (S ∪ T)
  have hi := hx.2.1 (S ∩ T)
  have hs := hr.submod S T
  omega

omit [Fintype L] in
private theorem sum_transfer (x : L → ℤ) (i j : L) (S : Finset L) :
    ∑ k ∈ S, transfer x i j k =
      (∑ k ∈ S, x k) - (if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0) := by
  simp [transfer, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']

private theorem transfer_base {r : Finset L → ℤ} {x : L → ℤ}
    (hx : IsIntegralBase r x) {i j : L} (hpos : 0 < x i)
    (htight : ∀ S : Finset L, (∑ k ∈ S, x k = r S) → j ∈ S → i ∈ S) :
    IsIntegralBase r (transfer x i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hk := hx.1 k
    have hsub : 0 ≤ x k - (if k = i then 1 else 0) := by
      split_ifs with hki
      · subst k
        omega
      · omega
    have hadd : 0 ≤ (if k = j then (1 : ℤ) else 0) := by
      split_ifs <;> omega
    exact add_nonneg hsub hadd
  · intro S
    rw [sum_transfer]
    have h := hx.2.1 S
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    · omega
    · omega
    · have hne : (∑ k ∈ S, x k) ≠ r S := fun he => hi (htight S he hj)
      omega
    · omega
  · rw [sum_transfer]
    simp [hx.2.2]

/-- Two integral bases admit a reciprocal exchange at any prescribed surplus label. -/
theorem symmetric_exchange {r : Finset L → ℤ} (hr : IsRank r)
    {x y : L → ℤ} (hx : IsIntegralBase r x) (hy : IsIntegralBase r y)
    {i : L} (hi : y i < x i) :
    ∃ j, x j < y j ∧ IsIntegralBase r (transfer x i j) ∧
      IsIntegralBase r (transfer y j i) := by
  classical
  -- A contains every x-tight set avoiding i.
  let FA := (univ : Finset L).powerset.filter
    (fun S => i ∉ S ∧ ∑ k ∈ S, x k = r S)
  have hFA : FA.Nonempty := ⟨∅, by simp [FA, hr.empty]⟩
  obtain ⟨A, hA, hmax⟩ := FA.exists_max_image card hFA
  have hAt : i ∉ A ∧ ∑ k ∈ A, x k = r A := (mem_filter.mp hA).2
  have hAall : ∀ S : Finset L, i ∉ S → (∑ k ∈ S, x k = r S) → S ⊆ A := by
    intro S hSi hSt
    have hu := (tight_union_inter hr hx hAt.2 hSt).1
    have hm : A ∪ S ∈ FA := by simp [FA, hAt.1, hSi, hu]
    have heq : A = A ∪ S := eq_of_subset_of_card_le subset_union_left (hmax _ hm)
    exact heq ▸ subset_union_right
  -- B is contained in every y-tight set containing i.
  let FB := (univ : Finset L).powerset.filter
    (fun S => i ∈ S ∧ ∑ k ∈ S, y k = r S)
  have hFB : FB.Nonempty := ⟨univ, by simp [FB, hy.2.2]⟩
  obtain ⟨B, hB, hmin⟩ := FB.exists_min_image card hFB
  have hBt : i ∈ B ∧ ∑ k ∈ B, y k = r B := (mem_filter.mp hB).2
  have hBall : ∀ S : Finset L, i ∈ S → (∑ k ∈ S, y k = r S) → B ⊆ S := by
    intro S hSi hSt
    have hu := (tight_union_inter hr hy hBt.2 hSt).2
    have hm : B ∩ S ∈ FB := by simp [FB, hBt.1, hSi, hu]
    have heq : B ∩ S = B := eq_of_subset_of_card_le inter_subset_left (hmin _ hm)
    exact heq ▸ inter_subset_right
  -- Submodularity compares the two sums on B \ A.
  have hxd := Finset.sum_sdiff (f := x) (show A ⊆ A ∪ B from subset_union_left)
  have hyd := Finset.sum_sdiff (f := y) (show A ∩ B ⊆ B from inter_subset_right)
  have hsetx : (A ∪ B) \ A = B \ A := by ext k; simp; tauto
  have hsety : B \ (A ∩ B) = B \ A := by ext k; simp
  rw [hsetx] at hxd
  rw [hsety] at hyd
  have hxu := hx.2.1 (A ∪ B)
  have hyi := hy.2.1 (A ∩ B)
  have hs := hr.submod A B
  have hsum : (∑ k ∈ B \ A, x k) ≤ ∑ k ∈ B \ A, y k := by omega
  have him : i ∈ B \ A := mem_sdiff.mpr ⟨hBt.1, hAt.1⟩
  have hex : ∃ j ∈ B \ A, x j < y j := by
    by_contra! h
    have hlt : (∑ k ∈ B \ A, y k) < ∑ k ∈ B \ A, x k :=
      sum_lt_sum h ⟨i, him, hi⟩
    omega
  obtain ⟨j, hj, hjlt⟩ := hex
  have hjm := mem_sdiff.mp hj
  refine ⟨j, hjlt, transfer_base hx (lt_of_le_of_lt (hy.1 i) hi) ?_,
    transfer_base hy (lt_of_le_of_lt (hx.1 j) hjlt) ?_⟩
  · intro S ht hjS
    by_contra hn
    exact hjm.2 (hAall S hn ht hjS)
  · intro S ht hiS
    exact hBall S hiS ht hjm.1

section MatroidProjection

variable {E : Type*} [Finite E]

/-- Matroid rank of the union of all parts whose labels lie in the selected subset. -/
noncomputable def partitionRank (M : Matroid E) (p : E → L) (S : Finset L) : ℤ :=
  (M.eRk (p ⁻¹' (S : Set L))).toNat

private theorem rank_ne_top (M : Matroid E) (X : Set E) : M.eRk X ≠ ⊤ :=
  Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_set X)

omit [Fintype L] in
/-- The projected matroid rank is a normalized monotone submodular rank. -/
theorem partitionRank_isRank (M : Matroid E) (p : E → L) :
    IsRank (partitionRank M p) := by
  refine ⟨by simp [partitionRank], ?_, ?_⟩
  · intro S T hST
    unfold partitionRank
    have hle : M.eRk (p ⁻¹' (S : Set L)) ≤ M.eRk (p ⁻¹' (T : Set L)) :=
      M.eRk_mono (Set.preimage_mono (show (S : Set L) ⊆ T from hST))
    exact_mod_cast ENat.toNat_le_toNat hle (rank_ne_top M _)
  · intro S T
    have h := M.eRk_inter_add_eRk_union_le (p ⁻¹' (S : Set L)) (p ⁻¹' (T : Set L))
    have h' := ENat.toNat_le_toNat h
      (ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (rank_ne_top M _),
        lt_top_iff_ne_top.mpr (rank_ne_top M _)⟩).ne
    rw [ENat.toNat_add (rank_ne_top M _) (rank_ne_top M _),
      ENat.toNat_add (rank_ne_top M _) (rank_ne_top M _)] at h'
    unfold partitionRank
    simp only [Finset.coe_union, Finset.coe_inter, Set.preimage_union, Set.preimage_inter]
    exact_mod_cast (add_comm _ _).trans_le h'

/-- Number of selected elements with each partition label. -/
def groupedCount (p : E → L) (B : Finset E) (l : L) : ℤ :=
  (B.filter (fun e => p e = l)).card

omit [Fintype L] [Finite E] in
private theorem sum_groupedCount (p : E → L) (B : Finset E) (S : Finset L) :
    ∑ l ∈ S, groupedCount p B l = ((B.filter (fun e => p e ∈ S)).card : ℤ) := by
  unfold groupedCount
  exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter B S p

/-- Every matroid basis projects to an integral base of its partition rank. -/
theorem groupedCount_isIntegralBase (M : Matroid E) (p : E → L) (B : Finset E)
    (hB : M.IsBase (B : Set E)) : IsIntegralBase (partitionRank M p) (groupedCount p B) := by
  refine ⟨fun l => by simp [groupedCount], ?_, ?_⟩
  · intro S
    rw [sum_groupedCount]
    let C := B.filter (fun e => p e ∈ S)
    have hI : M.Indep (C : Set E) := hB.indep.subset (by
      intro e he
      exact (mem_filter.mp he).1)
    have hle := hI.encard_le_eRk_of_subset (X := p ⁻¹' (S : Set L)) (by
      intro e he
      exact (mem_filter.mp he).2)
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    have h := ENat.toNat_le_toNat hle (rank_ne_top M _)
    simpa [partitionRank, C] using h
  · rw [sum_groupedCount]
    have h := congrArg ENat.toNat hB.encard_eq_eRank
    simpa [partitionRank] using h

/-- Every integral base of a partition rank is the grouped count of a matroid basis,
by Rado's independent-transversal criterion on one demand slot per desired unit. -/
theorem exists_base_groupedCount (M : Matroid E) (p : E → L) {x : L → ℤ}
    (hx : IsIntegralBase (partitionRank M p) x) :
    ∃ B : Finset E, M.IsBase (B : Set E) ∧ groupedCount p B = x := by
  classical
  let I := Σ l : L, Fin (x l).toNat
  let A : I → Set E := fun s => {e | p e = s.1}
  have hcast : ∀ l, ((x l).toNat : ℤ) = x l := fun l => Int.toNat_of_nonneg (hx.1 l)
  have hsum : ∀ S : Finset L, ((∑ l ∈ S, (x l).toNat : ℕ) : ℤ) = ∑ l ∈ S, x l := by
    intro S
    push_cast
    simp only [hcast]
  have hHall : ∀ J : Finset I, (J.card : ℕ∞) ≤ M.eRk (⋃ s ∈ J, A s) := by
    intro J
    let S := J.image Sigma.fst
    have hsub : J ⊆ S.sigma (fun l => (univ : Finset (Fin (x l).toNat))) := by
      intro s hs
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hs, mem_univ _⟩
    have hc := card_le_card hsub
    rw [Finset.card_sigma] at hc
    simp only [card_univ, Fintype.card_fin] at hc
    have hle : (J.card : ℤ) ≤ partitionRank M p S := by
      calc
        (J.card : ℤ) ≤ ((∑ l ∈ S, (x l).toNat : ℕ) : ℤ) := by exact_mod_cast hc
        _ = ∑ l ∈ S, x l := hsum S
        _ ≤ partitionRank M p S := hx.2.1 S
    have hu : (⋃ s ∈ J, A s) = p ⁻¹' (S : Set L) := by
      ext e
      simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, S,
        mem_image]
      constructor
      · rintro ⟨s, hs, he⟩
        exact ⟨s, hs, he.symm⟩
      · rintro ⟨s, hs, he⟩
        exact ⟨s, hs, he.symm⟩
    rw [hu]
    have hnat : J.card ≤ (M.eRk (p ⁻¹' (S : Set L))).toNat := by
      unfold partitionRank at hle
      exact_mod_cast hle
    exact (ENat.natCast_le_natCast.mpr hnat).trans (ENat.natCast_toNat_le_self _)
  obtain ⟨f, hf, hfA, hI⟩ :=
    (D5.S3.Combinatorics.Matroids.Rado.rado_independent_transversal (M := M) A).mpr hHall
  let B : Finset E := univ.image f
  have hB : (B : Set E) = Set.range f := by ext e; simp [B]
  have hcard : Fintype.card I = M.eRank.toNat := by
    have h := hsum (univ : Finset L)
    rw [hx.2.2] at h
    have heq : partitionRank M p univ = (M.eRank.toNat : ℤ) := by simp [partitionRank]
    rw [heq] at h
    have hn : ∑ l : L, (x l).toNat = M.eRank.toNat := by exact_mod_cast h
    simpa [I, Fintype.card_sigma] using hn
  have hrank : M.eRank ≤ M.eRk (Set.range f) := by
    rw [hI.eRk_eq_encard, hf.encard_range, ENat.card_eq_coe_fintype_card, hcard]
    rw [ENat.natCast_toNat ((Matroid.eRank_ne_top_iff M).mpr inferInstance)]
  refine ⟨B, hB ▸ hI.isBase_of_eRk_ge (Set.toFinite _) hrank, ?_⟩
  funext l
  have hfilter : B.filter (fun e => p e = l) =
      univ.image (fun n : Fin (x l).toNat => f ⟨l, n⟩) := by
    ext e
    simp only [B, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨k, n⟩, rfl⟩, he⟩
      have hk : k = l := (hfA ⟨k, n⟩).symm.trans he
      subst k
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨⟨l, n⟩, rfl⟩, hfA ⟨l, n⟩⟩
  rw [groupedCount, hfilter, card_image_of_injective _ (fun a b hab => by
    exact (@sigma_mk_injective L (fun l => Fin (x l).toNat) l) (hf hab)),
    card_univ, Fintype.card_fin, hcast]

omit [Fintype L] in
/-- Split one element into a singleton part. If a basis retaining that element
has no realization omitting it at the same original counts, symmetric exchange
with an omitting basis necessarily transfers between distinct original labels. -/
theorem refined_singleton_exchange [Finite L] (M : Matroid E) (p : E → L)
    (H K : Finset E) (hH : M.IsBase (H : Set E)) (hK : M.IsBase (K : Set E))
    (s : E) (hsH : s ∉ H) (hsK : s ∈ K)
    (hforced : ∀ C : Finset E, M.IsBase (C : Set E) →
      groupedCount p C = groupedCount p K → s ∈ C) :
    ∃ j : L, j ≠ p s ∧ groupedCount p K j < groupedCount p H j ∧
      ∃ H' K' : Finset E, M.IsBase (H' : Set E) ∧ M.IsBase (K' : Set E) ∧
        s ∈ H' ∧ s ∉ K' ∧
        groupedCount p H' = transfer (groupedCount p H) j (p s) ∧
        groupedCount p K' = transfer (groupedCount p K) (p s) j := by
  classical
  letI := Fintype.ofFinite L
  let q : E → Option L := fun e => if e = s then none else some (p e)
  have hnone (C : Finset E) : groupedCount q C none = if s ∈ C then 1 else 0 := by
    have heq : C.filter (fun e => q e = none) = C.filter (fun e => e = s) := by
      ext e
      by_cases he : e = s <;> simp [q, he]
    have hf : C.filter (fun e => e = s) = if s ∈ C then {s} else ∅ := by
      by_cases hs : s ∈ C
      · ext e
        by_cases he : e = s <;> simp [hs, he]
      · ext e
        by_cases he : e = s <;> simp [hs, he]
    rw [groupedCount, heq, hf]
    split_ifs <;> simp
  have hcombine (C : Finset E) (l : L) :
      groupedCount p C l = groupedCount q C (some l) +
        (if l = p s then groupedCount q C none else 0) := by
    have h := (C.filter (fun e => p e = l)).card_filter_add_card_filter_not
      (fun e => e = s)
    have hother : (C.filter (fun e => p e = l)).filter (fun e => e ≠ s) =
        C.filter (fun e => q e = some l) := by
      ext e
      by_cases he : e = s <;> simp [q, he]
    have hsingle : (C.filter (fun e => p e = l)).filter (fun e => e = s) =
        if l = p s then C.filter (fun e => q e = none) else ∅ := by
      ext e
      by_cases he : e = s
      · subst e
        by_cases hl : l = p s <;> simp [q, hl, eq_comm]
      · by_cases hl : l = p s <;> simp [q, he, hl]
    rw [hother, hsingle] at h
    unfold groupedCount
    by_cases hl : l = p s <;> simp [hl] at h ⊢ <;> omega
  have hsurplus : groupedCount q H none < groupedCount q K none := by
    rw [hnone, hnone]
    simp [hsH, hsK]
  obtain ⟨j, hj, hk, hh⟩ := symmetric_exchange (partitionRank_isRank M q)
    (groupedCount_isIntegralBase M q K hK) (groupedCount_isIntegralBase M q H hH) hsurplus
  cases j with
  | none => omega
  | some j =>
    obtain ⟨K', hK', hKc⟩ := exists_base_groupedCount M q hk
    obtain ⟨H', hH', hHc⟩ := exists_base_groupedCount M q hh
    have hkzero : groupedCount q K' none = groupedCount q K none - 1 := by
      simpa [transfer] using congrFun hKc none
    have hhone : groupedCount q H' none = groupedCount q H none + 1 := by
      simpa [transfer] using congrFun hHc none
    have hsK' : s ∉ K' := by
      rw [hnone, hnone] at hkzero
      simpa [hsK] using hkzero
    have hsH' : s ∈ H' := by
      rw [hnone, hnone] at hhone
      simpa [hsH] using hhone
    have hKorig : groupedCount p K' = transfer (groupedCount p K) (p s) j := by
      funext l
      have he : groupedCount q K' (some l) = groupedCount q K (some l) +
          (if l = j then 1 else 0) := by
        simpa [transfer] using congrFun hKc (some l)
      rw [hcombine K' l, he, hkzero]
      unfold transfer
      rw [hcombine K l]
      split_ifs <;> omega
    have hHorig : groupedCount p H' = transfer (groupedCount p H) j (p s) := by
      funext l
      have he : groupedCount q H' (some l) = groupedCount q H (some l) -
          (if l = j then 1 else 0) := by
        simpa [transfer] using congrFun hHc (some l)
      rw [hcombine H' l, he, hhone]
      unfold transfer
      rw [hcombine H l]
      split_ifs <;> omega
    have hjne : j ≠ p s := by
      intro he
      subst j
      have heq : groupedCount p K' = groupedCount p K := by
        rw [hKorig]
        funext l
        simp [transfer]
      exact hsK' (hforced K' hK' heq)
    have hjlt : groupedCount p K j < groupedCount p H j := by
      rw [hcombine K j, hcombine H j]
      simpa [hjne] using hj
    exact ⟨j, hjne, hjlt, H', K', hH', hK', hsH', hsK', hHorig, hKorig⟩

end MatroidProjection

end D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange
