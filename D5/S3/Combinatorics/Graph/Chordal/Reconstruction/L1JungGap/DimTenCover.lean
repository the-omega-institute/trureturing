/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/DimTenCover
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted five-element shores on eleven labels contain a clamping test group. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace SimpleGraph.L1JungGap

open Finset
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private def weight (x : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, x i

omit [Fintype ι] [DecidableEq ι] in
private theorem weight_mono {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {S T : Finset ι} (h : S ⊆ T) : weight x S ≤ weight x T :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hx i

omit [Fintype ι] in
private theorem weight_union_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (S T : Finset ι) : weight x (S ∪ T) ≤ weight x S + weight x T := by
  have h := weight_mono hx (show S \ T ⊆ S from sdiff_subset)
  rw [← sdiff_union_self_eq_union]
  simp only [weight, sum_union sdiff_disjoint]
  exact add_le_add h le_rfl

omit [Fintype ι] in
private theorem weight_biUnion_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (shore : κ → Finset ι)
    (T : Finset κ) : weight x (T.biUnion shore) ≤ ∑ k ∈ T, weight x (shore k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [weight]
  | insert k T hk ih =>
    rw [biUnion_insert, sum_insert hk]
    exact (weight_union_le hx _ _).trans (add_le_add le_rfl ih)

private theorem exists_large_shore_union (shore : κ → Finset ι)
    (hcard : Fintype.card ι = 11) (hshore : ∀ k, (shore k).card = 5)
    (hcover : ∀ i, ∃ k, i ∈ shore k)
    (hsep : ∀ i j, (∀ k, i ∈ shore k ↔ j ∈ shore k) → i = j) :
    ∃ a b, 7 ≤ (shore a ∪ shore b).card := by
  classical
  by_contra! h
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, _⟩ := hcover i
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (show (shore a).card < (univ : Finset ι).card by simp [hshore, hcard])
  obtain ⟨b, hb⟩ := hcover j
  let U := shore a ∪ shore b
  let C := shore a ∩ shore b
  have hU : U.card = 6 := by
    have h₁ := card_lt_card (show shore a ⊂ U by
      apply Finset.ssubset_iff_subset_ne.mpr
      exact ⟨subset_union_left, fun hEq => hj (hEq ▸ mem_union_right _ hb)⟩)
    have h₂ : U.card < 7 := h a b
    rw [hshore] at h₁
    omega
  have hC : C.card = 4 := by
    have hh := card_union_add_card_inter (shore a) (shore b)
    rw [hshore, hshore] at hh
    change U.card + C.card = _ at hh
    omega
  have hInter (k l : κ) : 4 ≤ (shore k ∩ shore l).card := by
    have hh := card_union_add_card_inter (shore k) (shore l)
    rw [hshore, hshore] at hh
    have := h k l
    omega
  have outside (k : κ) (hk : ¬ shore k ⊆ U) : shore k ∩ U = C := by
    have h₁ := card_lt_card (show shore k ∩ U ⊂ shore k by
      apply Finset.ssubset_iff_subset_ne.mpr
      exact ⟨inter_subset_left, fun he => hk fun v hv => (mem_inter.mp (he ▸ hv)).2⟩)
    rw [hshore] at h₁
    have ha : shore k ∩ shore a = shore k ∩ U :=
      eq_of_subset_of_card_le (fun v hv => by
        have hv' := mem_inter.mp hv
        exact mem_inter.mpr ⟨hv'.1, mem_union_left _ hv'.2⟩)
        (by have := hInter k a; omega)
    have hb' : shore k ∩ shore b = shore k ∩ U :=
      eq_of_subset_of_card_le (fun v hv => by
        have hv' := mem_inter.mp hv
        exact mem_inter.mpr ⟨hv'.1, mem_union_right _ hv'.2⟩)
        (by have := hInter k b; omega)
    exact eq_of_subset_of_card_le
      (fun v hv => mem_inter.mpr ⟨(mem_inter.mp (ha.symm ▸ hv)).2,
        (mem_inter.mp (hb'.symm ▸ hv)).2⟩)
      (by rw [hC]; exact (hInter k a).trans (le_of_eq (congrArg card ha)))
  obtain ⟨l, _, hl⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < (univ : Finset ι).card by simp [hU, hcard])
  obtain ⟨c, hc⟩ := hcover l
  have hcU := outside c (fun hs => hl (hs hc))
  have core (k : κ) : C ⊆ shore k := by
    by_cases hk : shore k ⊆ U
    · have hEq : shore k ∩ shore c = C := by
        apply eq_of_subset_of_card_le
        · intro v hv
          have hv' := mem_inter.mp hv
          rw [← hcU]
          exact mem_inter.mpr ⟨hv'.2, hk hv'.1⟩
        · simpa [hC] using hInter k c
      exact hEq ▸ inter_subset_left
    · rw [← outside k hk]
      exact inter_subset_left
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card_iff_nontrivial.mp (by omega : 1 < C.card)
  exact huv (hsep u v fun k => iff_of_true (core k hu) (core k hv))

private theorem exists_six_shore_cover (shore : κ → Finset ι) (x : ι → ℝ)
    (hcard : Fintype.card ι = 11) (hshore : ∀ k, (shore k).card = 5)
    (hcover : ∀ i, ∃ k, i ∈ shore k)
    (hsep : ∀ i j, (∀ k, i ∈ shore k ↔ j ∈ shore k) → i = j)
    (hx : ∀ i, 0 ≤ x i) (hmass : ∀ k, weight x (shore k) = 1)
    (htotal : 5 < weight x univ) :
    (∃ T : Finset κ, T.card = 6 ∧ T.biUnion shore = univ) ∧
      ∀ T : Finset κ, T.card ≤ 5 → T.biUnion shore ≠ univ := by
  classical
  have lower (T : Finset κ) (hT : T.biUnion shore = univ) : 5 < T.card := by
    have hw := weight_biUnion_le hx shore T
    rw [hT] at hw
    simp only [hmass, sum_const, nsmul_eq_mul, mul_one] at hw
    exact_mod_cast htotal.trans_le hw
  obtain ⟨a, b, hab⟩ := exists_large_shore_union shore hcard hshore hcover hsep
  let pick (i : ι) : κ := Classical.choose (hcover i)
  have hpick (i : ι) : i ∈ shore (pick i) := Classical.choose_spec (hcover i)
  let U := shore a ∪ shore b
  let T := insert a (insert b ((univ \ U).image pick))
  have hT : T.biUnion shore = univ := by
    ext i
    simp only [mem_univ, iff_true]
    apply mem_biUnion.mpr
    rcases em (i ∈ U) with hi | hi
    · rcases mem_union.mp hi with ha | hb
      · exact ⟨a, mem_insert_self .., ha⟩
      · exact ⟨b, mem_insert_of_mem (mem_insert_self ..), hb⟩
    · exact ⟨pick i, mem_insert_of_mem (mem_insert_of_mem
        (mem_image_of_mem pick (mem_sdiff.mpr ⟨mem_univ _, hi⟩))), hpick i⟩
  have hTc : T.card ≤ 6 := by
    have h₁ := card_insert_le b ((univ \ U).image pick)
    have h₂ := card_insert_le a (insert b ((univ \ U).image pick))
    have h₃ := card_image_le (s := univ \ U) (f := pick)
    have h₄ := card_sdiff_add_card_eq_card (subset_univ U)
    rw [card_univ, hcard] at h₄
    change 7 ≤ U.card at hab
    dsimp [T]
    omega
  exact ⟨⟨T, by have := lower T hT; omega, hT⟩,
    fun V hV he => (not_lt_of_ge hV) (lower V he)⟩

private structure SixShoreCover (shore : κ → Finset ι) where
  indices : Finset κ
  card_indices : indices.card = 6
  covers : ∀ i, ∃ k ∈ indices, i ∈ shore k
  no_small_cover : ∀ T : Finset κ, T.card ≤ 5 → ∃ i, ∀ k ∈ T, i ∉ shore k

namespace SixShoreCover

variable {shore : κ → Finset ι} (D : SixShoreCover shore)
variable [DecidableEq κ]

private def occurrences (i : ι) : Finset κ := D.indices.filter fun k => i ∈ shore k

omit [Fintype ι] [DecidableEq κ] in
private theorem mem_occurrences {i : ι} {k : κ} :
    k ∈ D.occurrences i ↔ k ∈ D.indices ∧ i ∈ shore k := mem_filter

private def common : Finset ι := univ.filter fun i => 2 ≤ (D.occurrences i).card

omit [DecidableEq κ] in
private theorem mem_common {i : ι} : i ∈ D.common ↔ 2 ≤ (D.occurrences i).card := by
  simp [common]

private def privateLabels (k : κ) : Finset ι := shore k \ D.common

omit [Fintype ι] [DecidableEq κ] in
private theorem occurs_nonempty (i : ι) : (D.occurrences i).Nonempty := by
  obtain ⟨k, hk, hi⟩ := D.covers i
  exact ⟨k, D.mem_occurrences.mpr ⟨hk, hi⟩⟩

omit [DecidableEq κ] in
private theorem private_iff_occurs {k : κ} (hk : k ∈ D.indices) {i : ι} :
    i ∈ D.privateLabels k ↔ D.occurrences i = {k} := by
  constructor
  · intro hi
    have hi' := mem_sdiff.mp hi
    have hm := D.mem_occurrences.mpr ⟨hk, hi'.1⟩
    have hc : ¬ 2 ≤ (D.occurrences i).card := fun h => hi'.2 (D.mem_common.mpr h)
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm)
      (by simp only [card_singleton]; omega)).symm
  · intro he
    have hm : k ∈ D.occurrences i := by simp [he]
    exact mem_sdiff.mpr ⟨(D.mem_occurrences.mp hm).2, by simp [D.mem_common, he]⟩

private theorem private_nonempty {k : κ} (hk : k ∈ D.indices) :
    (D.privateLabels k).Nonempty := by
  have hc := card_erase_of_mem hk
  rw [D.card_indices] at hc
  obtain ⟨i, hi⟩ := D.no_small_cover (D.indices.erase k) (by omega)
  obtain ⟨l, hl, hil⟩ := D.covers i
  have he : l = k := by
    by_contra hn
    exact hi l (mem_erase.mpr ⟨hn, hl⟩) hil
  subst l
  refine ⟨i, (D.private_iff_occurs hk).mpr ?_⟩
  ext l
  simp only [D.mem_occurrences, mem_singleton]
  constructor
  · rintro ⟨hl, hil⟩
    by_contra hn
    exact hi l (mem_erase.mpr ⟨hn, hl⟩) hil
  · rintro rfl
    exact ⟨hk, hil⟩

omit [DecidableEq κ] in
private theorem private_disjoint :
    (D.indices : Set κ).PairwiseDisjoint D.privateLabels := by
  intro a ha b hb hab
  change Disjoint (D.privateLabels a) (D.privateLabels b)
  rw [disjoint_left]
  intro i hi hj
  have he := ((D.private_iff_occurs ha).mp hi).symm.trans ((D.private_iff_occurs hb).mp hj)
  exact hab (singleton_inj.mp he)

omit [DecidableEq κ] in
private theorem private_union :
    D.indices.biUnion D.privateLabels = univ \ D.common := by
  ext i
  simp only [mem_biUnion, privateLabels, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨k, _, _, h⟩
    exact h
  · intro h
    obtain ⟨k, hk, hi⟩ := D.covers i
    exact ⟨k, hk, hi, h⟩

omit [DecidableEq κ] in
private theorem sum_private_cards :
    (∑ k ∈ D.indices, (D.privateLabels k).card) + D.common.card = Fintype.card ι := by
  rw [← card_biUnion D.private_disjoint, D.private_union]
  simpa using card_sdiff_add_card_eq_card (subset_univ D.common)

private theorem replace_pair {a b k : κ} (ha : a ∈ D.indices) (hb : b ∈ D.indices)
    (hab : a ≠ b)
    (h : D.privateLabels a ⊆ shore k ∧ D.privateLabels b ⊆ shore k) :
    ∃ e ∈ D.common, e ∉ shore k ∧ D.occurrences e = {a, b} := by
  let T := (D.indices.erase a).erase b
  have hb' : b ∈ D.indices.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hT : T.card = 4 := by dsimp [T]; rw [card_erase_of_mem hb', card_erase_of_mem ha,
    D.card_indices]
  obtain ⟨e, he⟩ := D.no_small_cover (insert k T)
    (by have := card_insert_le k T; omega)
  have hek := he k (mem_insert_self ..)
  have hsub : D.occurrences e ⊆ {a, b} := by
    intro l hl
    by_contra hl'
    have hl'' := D.mem_occurrences.mp hl
    simp only [mem_insert, mem_singleton, not_or] at hl'
    exact he l (mem_insert_of_mem
      (mem_erase.mpr ⟨hl'.2, mem_erase.mpr ⟨hl'.1, hl''.1⟩⟩)) hl''.2
  have hc : e ∈ D.common := by
    by_contra hnc
    obtain ⟨l, hl⟩ := D.occurs_nonempty e
    have hl' := D.mem_occurrences.mp hl
    rcases (show l = a ∨ l = b by simpa using hsub hl) with rfl | rfl
    · exact hek (h.1 (mem_sdiff.mpr ⟨hl'.2, hnc⟩))
    · exact hek (h.2 (mem_sdiff.mpr ⟨hl'.2, hnc⟩))
  exact ⟨e, hc, hek, eq_of_subset_of_card_le hsub
    (by simpa [hab] using D.mem_common.mp hc)⟩

private theorem private_card_bounds (hcard : Fintype.card ι = 11)
    (hshore : ∀ k, (shore k).card = 5) :
    D.common.card = 4 ∨ D.common.card = 5 := by
  have hp := D.sum_private_cards
  rw [hcard] at hp
  have h₁ : 6 ≤ ∑ k ∈ D.indices, (D.privateLabels k).card := by
    calc
      6 = ∑ _k ∈ D.indices, (1 : ℕ) := by simp [D.card_indices]
      _ ≤ ∑ k ∈ D.indices, (D.privateLabels k).card :=
        sum_le_sum fun k hk => card_pos.mpr (D.private_nonempty hk)
  have h₂ : 4 ≤ D.common.card := by
    by_contra! h
    have hh (k : κ) : 2 ≤ (D.privateLabels k).card := by
      change 2 ≤ (shore k \ D.common).card
      have := card_le_card_sdiff_add_card (s := shore k) (t := D.common)
      rw [hshore] at this
      omega
    have hs := sum_le_sum (s := D.indices) (fun k _ => hh k)
    simp only [sum_const, nsmul_eq_mul, D.card_indices] at hs
    omega
  omega

omit [Fintype ι] in
private theorem weight_sdiff_add {x : ι → ℝ} {S T : Finset ι} (h : S ⊆ T) :
    weight x (T \ S) + weight x S = weight x T := by
  exact sum_sdiff h

omit [Fintype ι] in
private theorem weight_partition {x : ι → ℝ} (S T : Finset ι) :
    weight x (S \ T) + weight x (S ∩ T) = weight x S := by
  have hs : S \ T = S \ (S ∩ T) := by ext i; simp
  rw [hs]
  exact weight_sdiff_add inter_subset_left

omit [Fintype ι] in
private theorem card_missing_le_one {A S : Finset ι} (hA : A.card ≤ 5) (hS : S.card = 5)
    (h : (S \ A).card ≤ 1) : (A \ S).card ≤ 1 := by
  have h₁ := card_sdiff_add_card_inter A S
  have h₂ := card_sdiff_add_card_inter S A
  rw [inter_comm S A] at h₂
  omega

private theorem test_group_seven (hcard : Fintype.card ι = 11)
    (hshore : ∀ k, (shore k).card = 5) (hC : D.common.card = 4)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hmass : ∀ k, weight x (shore k) = 1)
    (htotal : 5 < weight x univ) :
    ∃ A : Finset ι, A.card = 5 ∧ weight x A ≤ 2 ∧ ∀ k, (A \ shore k).card ≤ 1 := by
  let C := D.common
  change C.card = 4 at hC
  have hp : ∑ k ∈ D.indices, (D.privateLabels k).card = 7 := by
    have hh := D.sum_private_cards
    change (∑ k ∈ D.indices, (D.privateLabels k).card) + C.card = _ at hh
    omega
  obtain ⟨b, hb, hb₂⟩ : ∃ b ∈ D.indices, 2 ≤ (D.privateLabels b).card := by
    by_contra! hn
    have hs := sum_le_sum (s := D.indices) (fun k hk =>
      show (D.privateLabels k).card ≤ 1 by have := hn k hk; omega)
    simp only [sum_const, nsmul_eq_mul, mul_one, D.card_indices] at hs
    omega
  let T := D.indices.erase b
  have hT : T.card = 5 := by rw [show T = D.indices.erase b from rfl, card_erase_of_mem hb,
    D.card_indices]
  have hsum : (∑ k ∈ T, (D.privateLabels k).card) + (D.privateLabels b).card = 7 := by
    rw [sum_erase_add _ _ hb, hp]
  have hslo (V : Finset κ) (hV : V ⊆ D.indices) :
      V.card ≤ ∑ k ∈ V, (D.privateLabels k).card := by
    calc
      V.card = ∑ _k ∈ V, (1 : ℕ) := by simp
      _ ≤ ∑ k ∈ V, (D.privateLabels k).card :=
        sum_le_sum fun k hk => card_pos.mpr (D.private_nonempty (hV hk))
  have hb₂' : (D.privateLabels b).card = 2 := by
    have := hslo T (erase_subset ..)
    omega
  have hOrd (k : κ) (hk : k ∈ T) : (D.privateLabels k).card = 1 := by
    have hlow := hslo (T.erase k) ((erase_subset ..).trans (erase_subset ..))
    have ht' := card_erase_of_mem hk
    have he := sum_erase_add T (fun k => (D.privateLabels k).card) hk
    have hpos := card_pos.mpr (D.private_nonempty (erase_subset _ _ hk))
    omega
  have hFull (k : κ) (hk : k ∈ T) : C ⊆ shore k := by
    have hs := card_sdiff_add_card_inter (shore k) C
    have hp' := hOrd k hk
    change (shore k \ C).card = 1 at hp'
    exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right
      (by rw [hshore] at hs; omega))
  have hMissing : (C \ shore b).card = 1 := by
    have h₁ := card_sdiff_add_card_inter (shore b) C
    have h₂ := card_sdiff_add_card_inter C (shore b)
    change (shore b \ C).card = 2 at hb₂'
    rw [hshore] at h₁
    rw [inter_comm C] at h₂
    omega
  obtain ⟨c, hc⟩ := card_eq_one.mp hMissing
  have hcC : c ∈ C := (mem_sdiff.mp (by simp [hc] : c ∈ C \ shore b)).1
  let v := 1 - weight x C
  have hvweight (k : κ) (hk : k ∈ T) : weight x (D.privateLabels k) = v := by
    have he := weight_sdiff_add (x := x) (hFull k hk)
    change weight x (D.privateLabels k) + weight x C = _ at he
    rw [hmass] at he
    dsimp [v]
    linarith
  have hxc : x c ≤ 1 - v := by
    have := weight_mono hx (singleton_subset_iff.mpr hcC)
    simp [weight, v] at *
    linarith
  have hbWeight : weight x (D.privateLabels b) = v + x c := by
    have h₁ := weight_partition (x := x) (shore b) C
    have h₂ := weight_partition (x := x) C (shore b)
    rw [hmass] at h₁
    rw [hc, inter_comm C] at h₂
    simp only [weight, sum_singleton] at h₂
    change weight x (D.privateLabels b) + weight x (shore b ∩ C) = _ at h₁
    change x c + weight x (shore b ∩ C) = weight x C at h₂
    dsimp [v]
    linarith
  have htot : weight x univ = 1 + 5 * v + x c := by
    have h₁ := weight_sdiff_add (x := x) (subset_univ C)
    change weight x (univ \ D.common) + weight x C = _ at h₁
    rw [← D.private_union, weight, sum_biUnion D.private_disjoint] at h₁
    change (∑ k ∈ D.indices, weight x (D.privateLabels k)) + weight x C = _ at h₁
    rw [← sum_erase_add _ (fun k => weight x (D.privateLabels k)) hb] at h₁
    change ((∑ k ∈ T, weight x (D.privateLabels k)) + _) + _ = _ at h₁
    rw [sum_congr rfl hvweight, sum_const, hT, nsmul_eq_mul, hbWeight] at h₁
    dsimp [v] at *
    linarith
  have hv : 3 / 4 < v := by linarith
  obtain ⟨a, z, haz, hpair⟩ := card_eq_two.mp hb₂'
  have hHeavy : ∃ a z, a ≠ z ∧ D.privateLabels b = {a, z} ∧ 1 - v < x a := by
    have hsum' : x a + x z = v + x c := by
      rw [hpair] at hbWeight
      simpa [weight, haz] using hbWeight
    by_cases ha : 1 - v < x a
    · exact ⟨a, z, haz, hpair, ha⟩
    · exact ⟨z, a, haz.symm, hpair.trans (pair_comm a z), by linarith [hx c]⟩
  obtain ⟨a, z, haz, hpair, ha⟩ := hHeavy
  have hzPriv : z ∈ D.privateLabels b := by simp [hpair]
  let A := insert z C
  have hAz : z ∉ C := (mem_sdiff.mp hzPriv).2
  have hAcard : A.card = 5 := by rw [show A = insert z C from rfl, card_insert_of_notMem hAz, hC]
  have hAx : weight x A ≤ 2 := by
    have h₂ := weight_mono hx (singleton_subset_iff.mpr (mem_sdiff.mp hzPriv).1)
    -- The common set lies in every ordinary shore.
    obtain ⟨k, hk⟩ := card_pos.mp (by omega : 0 < T.card)
    have h₃ := weight_mono hx (hFull k hk)
    rw [hmass] at h₂ h₃
    simp only [weight, sum_singleton] at h₂
    change weight x C ≤ 1 at h₃
    change weight x (insert z C) ≤ 2
    rw [weight, sum_insert hAz]
    change x z + weight x C ≤ 2
    linarith
  refine ⟨A, hAcard, hAx, fun k => card_missing_le_one (by omega) (hshore k) ?_⟩
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hij
  have identify (i : ι) (hi : i ∈ shore k \ A) :
      i = a ∨ ∃ l ∈ T, D.privateLabels l = {i} := by
    obtain ⟨l, hl, hil⟩ := D.covers i
    have hiC : i ∉ C := fun hc => (mem_sdiff.mp hi).2 (mem_insert_of_mem hc)
    have hil' : i ∈ D.privateLabels l := mem_sdiff.mpr ⟨hil, hiC⟩
    by_cases hlb : l = b
    · subst l
      have hne : i ≠ z := fun h => (mem_sdiff.mp hi).2 (h ▸ mem_insert_self ..)
      exact Or.inl (by simpa [hpair, hne] using hil')
    · have hl' : l ∈ T := mem_erase.mpr ⟨hlb, hl⟩
      exact Or.inr ⟨l, hl', (eq_of_subset_of_card_le (singleton_subset_iff.mpr hil')
        (by simp [hOrd l hl'])).symm⟩
  have badMixed {i j : ι} (hi : i ∈ shore k) (hj : j ∈ shore k)
      (hie : i = a) (hji : i ≠ j) {l : κ} (hl : l ∈ T)
      (hjw : D.privateLabels l = {j}) : False := by
    have hw := hvweight l hl
    rw [hjw] at hw
    simp only [weight, sum_singleton] at hw
    have hh := weight_mono hx (show {i, j} ⊆ shore k from by
      intro w hw
      rcases mem_insert.mp hw with rfl | h
      · exact hi
      · exact (mem_singleton.mp h).symm ▸ hj)
    rw [hmass, weight, sum_insert (by simpa using hji), sum_singleton, hie, hw] at hh
    linarith
  rcases identify i hi with hia | ⟨l, hl, hli⟩
  · rcases identify j hj with hja | ⟨m, hm, hmj⟩
    · exact hij (hia.trans hja.symm)
    · exact badMixed (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hia hij hm hmj
  · rcases identify j hj with hja | ⟨m, hm, hmj⟩
    · exact badMixed (mem_sdiff.mp hj).1 (mem_sdiff.mp hi).1 hja (Ne.symm hij) hl hli
    · have hlm : l ≠ m := fun he => hij (singleton_inj.mp (hli.symm.trans (he ▸ hmj)))
      obtain ⟨e, he, _, ho⟩ := D.replace_pair (mem_erase.mp hl).2 (mem_erase.mp hm).2 hlm
        ⟨by simpa [hli] using (mem_sdiff.mp hi).1, by simpa [hmj] using (mem_sdiff.mp hj).1⟩
      obtain ⟨n, hn, hnlm⟩ := exists_mem_notMem_of_card_lt_card
        (show ({l, m} : Finset κ).card < T.card by simp [hlm, hT])
      have hen := D.mem_occurrences.mpr ⟨(mem_erase.mp hn).2, hFull n hn he⟩
      exact hnlm (ho ▸ hen)

private theorem test_group_six (hcard : Fintype.card ι = 11)
    (hshore : ∀ k, (shore k).card = 5) (hC : D.common.card = 5)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hmass : ∀ k, weight x (shore k) = 1)
    : ∃ A : Finset ι, (A.card = 5 ∧ weight x A ≤ 2 ∨ A.card = 4 ∧ weight x A ≤ 1) ∧
      ∀ k, (A \ shore k).card ≤ 1 := by
  let C := D.common
  change C.card = 5 at hC
  have hp : ∑ k ∈ D.indices, (D.privateLabels k).card = 6 := by
    have hh := D.sum_private_cards
    change (∑ k ∈ D.indices, (D.privateLabels k).card) + C.card = _ at hh
    omega
  have unitPrivate (k : κ) (hk : k ∈ D.indices) : (shore k \ C).card = 1 := by
    have hlow : (D.indices.erase k).card ≤ ∑ l ∈ D.indices.erase k, (D.privateLabels l).card := by
      calc
        _ = ∑ _l ∈ D.indices.erase k, (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun l hl => card_pos.mpr (D.private_nonempty (mem_erase.mp hl).2)
    have he := sum_erase_add D.indices (fun k => (D.privateLabels k).card) hk
    have hn := card_pos.mpr (D.private_nonempty hk)
    rw [card_erase_of_mem hk, D.card_indices] at hlow
    change (D.privateLabels k).card = 1
    omega
  have unitMissing (k : κ) (hk : k ∈ D.indices) : (C \ shore k).card = 1 := by
    have h₁ := card_sdiff_add_card_inter (shore k) C
    have h₂ := card_sdiff_add_card_inter C (shore k)
    rw [unitPrivate k hk, hshore] at h₁
    rw [inter_comm C] at h₂
    omega
  have privateOf {i : ι} (hi : i ∉ C) :
      ∃ k ∈ D.indices, D.privateLabels k = {i} := by
    obtain ⟨k, hk, hik⟩ := D.covers i
    exact ⟨k, hk, (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hik, hi⟩))
      (by simpa using (unitPrivate k hk).le)).symm⟩
  by_cases hpair : ∃ k i j, i ≠ j ∧ i ∈ shore k \ C ∧ j ∈ shore k \ C
  · obtain ⟨k₀, i₀, j₀, hij₀, hi₀, hj₀⟩ := hpair
    obtain ⟨a, ha, hia⟩ := privateOf (mem_sdiff.mp hi₀).2
    obtain ⟨b, hb, hjb⟩ := privateOf (mem_sdiff.mp hj₀).2
    have hab : a ≠ b := fun h => hij₀ (singleton_inj.mp (hia.symm.trans (h ▸ hjb)))
    obtain ⟨e, he, _, hOcc⟩ := D.replace_pair ha hb hab
      ⟨by simpa [hia] using (mem_sdiff.mp hi₀).1, by simpa [hjb] using (mem_sdiff.mp hj₀).1⟩
    have uniqueLow {f : ι} (hf : f ∈ C) (hfLow : (D.occurrences f).card ≤ 2) : f = e := by
      by_contra hfe
      have heCard : (D.occurrences e).card = 2 := by simp [hOcc, hab]
      have heSub : D.occurrences e ⊆ D.indices := filter_subset ..
      have hfSub : D.occurrences f ⊆ D.indices := filter_subset ..
      have hmissE := card_sdiff_add_card_eq_card heSub
      have hmissF := card_sdiff_add_card_eq_card hfSub
      rw [D.card_indices, heCard] at hmissE
      rw [D.card_indices] at hmissF
      have hdis : Disjoint (D.indices \ D.occurrences e) (D.indices \ D.occurrences f) := by
        apply disjoint_left.mpr
        intro k hk hl
        have hke := mem_sdiff.mp hk
        have hkf := mem_sdiff.mp hl
        have hne : e ∉ shore k := fun h => hke.2 (D.mem_occurrences.mpr ⟨hke.1, h⟩)
        have hnf : f ∉ shore k := fun h => hkf.2 (D.mem_occurrences.mpr ⟨hkf.1, h⟩)
        exact hfe (card_le_one.mp (by rw [unitMissing k hke.1])
          _ (mem_sdiff.mpr ⟨hf, hnf⟩) _ (mem_sdiff.mpr ⟨he, hne⟩))
      have hUnion := card_le_card (show (D.indices \ D.occurrences e) ∪
          (D.indices \ D.occurrences f) ⊆ D.indices from union_subset sdiff_subset sdiff_subset)
      rw [card_union_of_disjoint hdis, D.card_indices] at hUnion
      omega
    have privatePair {k : κ} {i j : ι} (hi : i ∈ shore k \ C) (hj : j ∈ shore k \ C)
        (hij : i ≠ j) :
        ∃ l m, D.privateLabels l = {i} ∧ D.privateLabels m = {j} ∧
          D.occurrences e = {l, m} ∧ e ∉ shore k := by
      obtain ⟨l, hl, hil⟩ := privateOf (mem_sdiff.mp hi).2
      obtain ⟨m, hm, hjm⟩ := privateOf (mem_sdiff.mp hj).2
      have hlm : l ≠ m := fun h => hij (singleton_inj.mp (hil.symm.trans (h ▸ hjm)))
      obtain ⟨f, hf, hfk, hfo⟩ := D.replace_pair hl hm hlm
        ⟨by simpa [hil] using (mem_sdiff.mp hi).1, by simpa [hjm] using (mem_sdiff.mp hj).1⟩
      have hfe : f = e := uniqueLow hf (by simp [hfo, hlm])
      exact ⟨l, m, hil, hjm, hfe ▸ hfo, hfe ▸ hfk⟩
    have noTriple (k : κ) : (shore k \ C).card ≤ 2 := by
      by_contra! h
      obtain ⟨W, hsub, hW⟩ := exists_subset_card_eq (show 3 ≤ (shore k \ C).card by omega)
      obtain ⟨i, j, z, hij, hiz, hjz, rfl⟩ := card_eq_three.mp hW
      have hi := hsub (mem_insert_self i {j, z})
      have hj := hsub (mem_insert_of_mem (mem_insert_self j {z}))
      have hz := hsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))
      obtain ⟨l, m, hil, hjm, hOcc₁, _⟩ := privatePair hi hj hij
      obtain ⟨_, n, _, hzn, hOcc₂, _⟩ := privatePair hi hz hiz
      have hm : n ∈ D.occurrences e := hOcc₂ ▸ mem_insert_of_mem (mem_singleton_self n)
      rw [hOcc₁, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hiz (singleton_inj.mp (hil.symm.trans hzn))
      · exact hjz (singleton_inj.mp (hjm.symm.trans hzn))
    let A := C.erase e
    have hA : A.card = 4 := by dsimp [A]; rw [card_erase_of_mem he, hC]
    let T := D.indices \ {a, b}
    have hT : T.card = 4 := by
      have hsub : ({a, b} : Finset κ) ⊆ D.indices := fun k hk => by
        rcases mem_insert.mp hk with rfl | hk
        · exact ha
        · exact (mem_singleton.mp hk).symm ▸ hb
      have h := card_sdiff_add_card_eq_card hsub
      rw [D.card_indices] at h
      have hp : ({a, b} : Finset κ).card = 2 := by simp [hab]
      change T.card + _ = 6 at h
      omega
    have lacksE (l : κ) (hl : l ∈ T) : e ∉ shore l := fun he' =>
      (mem_sdiff.mp hl).2 (hOcc ▸ D.mem_occurrences.mpr ⟨(mem_sdiff.mp hl).1, he'⟩)
    have ordinary (l : κ) (hl : l ∈ T) : A ⊆ shore l := by
      have heq : C \ shore l = {e} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨he, lacksE l hl⟩))
          (by rw [card_singleton]; exact (unitMissing l (mem_sdiff.mp hl).1).le)).symm
      intro z hz
      by_contra h
      have hz' : z ∈ ({e} : Finset ι) := heq ▸ mem_sdiff.mpr ⟨erase_subset _ _ hz, h⟩
      exact (mem_erase.mp hz).1 (mem_singleton.mp hz')
    obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < T.card)
    have hAx : weight x A ≤ 1 := (weight_mono hx (ordinary l hl)).trans_eq (hmass l)
    have outsideBound (k : κ) : (shore k \ A).card ≤ 2 := by
      by_cases hek : e ∈ shore k
      · have hP : (shore k \ C).card ≤ 1 := by
          apply card_le_one.mpr
          intro i hi j hj
          by_contra hij
          obtain ⟨_, _, _, _, _, he'⟩ := privatePair hi hj hij
          exact he' hek
        have hsub : shore k \ A ⊆ insert e (shore k \ C) := by
          intro i hi
          have ⟨hik, hiA⟩ := mem_sdiff.mp hi
          by_cases h : i = e
          · exact mem_insert.mpr (Or.inl h)
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hik, fun hiC => hiA (mem_erase.mpr ⟨h, hiC⟩)⟩)
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
      · apply (card_le_card ?_).trans (noTriple k)
        intro i hi
        have ⟨hik, hiA⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨hik, fun hiC =>
          hiA (mem_erase.mpr ⟨fun h => hek (h ▸ hik), hiC⟩)⟩
    exact ⟨A, Or.inr ⟨hA, hAx⟩, fun k => by
      have h₁ := card_sdiff_add_card_inter A (shore k)
      have h₂ := card_sdiff_add_card_inter (shore k) A
      rw [inter_comm (shore k), hshore] at h₂
      have := outsideBound k
      omega⟩
  · have hNo (k : κ) : (shore k \ C).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hij
      exact hpair ⟨k, i, j, hij, hi, hj⟩
    have hCWeight : weight x C ≤ 2 := by
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < D.indices.card by simp [D.card_indices])
      obtain ⟨c, hc⟩ := card_eq_one.mp (unitMissing a ha)
      obtain ⟨b, _, hbc⟩ := D.covers c
      have hsub : C ⊆ shore a ∪ shore b := by
        intro i hi
        by_cases hh : i ∈ shore a
        · exact mem_union_left _ hh
        · have hi' : i ∈ ({c} : Finset ι) := hc ▸ mem_sdiff.mpr ⟨hi, hh⟩
          exact mem_union_right _ ((mem_singleton.mp hi').symm ▸ hbc)
      exact (weight_mono hx hsub).trans ((weight_union_le hx _ _).trans_eq (by simp [hmass]; norm_num))
    exact ⟨C, Or.inl ⟨hC, hCWeight⟩, fun k =>
      card_missing_le_one hC.le (hshore k) (hNo k)⟩

end SixShoreCover

/-- A separating cover by five-element shores of weight one on eleven labels has a
five-label clamping test group of weight at most two, or a four-label group of weight
at most one. Each shore omits at most one label of the chosen group. -/
theorem exists_small_shore_test_group (shore : κ → Finset ι) (x : ι → ℝ)
    (hcard : Fintype.card ι = 11) (hshore : ∀ k, (shore k).card = 5)
    (hcover : ∀ i, ∃ k, i ∈ shore k)
    (hsep : ∀ i j, (∀ k, i ∈ shore k ↔ j ∈ shore k) → i = j)
    (hx : ∀ i, 0 ≤ x i) (hmass : ∀ k, ∑ i ∈ shore k, x i = 1)
    (htotal : 5 < ∑ i, x i) :
    ∃ A : Finset ι, (A.card = 5 ∧ (∑ i ∈ A, x i) ≤ 2 ∨
      A.card = 4 ∧ (∑ i ∈ A, x i) ≤ 1) ∧ ∀ k, (A \ shore k).card ≤ 1 := by
  classical
  obtain ⟨⟨T, hT, hcov⟩, hmin⟩ := exists_six_shore_cover shore x hcard hshore hcover hsep hx hmass htotal
  let D : SixShoreCover shore :=
    { indices := T
      card_indices := hT
      covers := fun i => mem_biUnion.mp (hcov.symm ▸ mem_univ i)
      no_small_cover := fun V hV => by
        by_contra! hc
        apply hmin V hV
        ext i
        simpa only [mem_univ, iff_true, mem_biUnion] using hc i }
  rcases D.private_card_bounds hcard hshore with h₄ | h₅
  · obtain ⟨A, hA, hw, hs⟩ := D.test_group_seven hcard hshore h₄ x hx hmass htotal
    exact ⟨A, Or.inl ⟨hA, hw⟩, hs⟩
  · exact D.test_group_six hcard hshore h₅ x hx hmass


end SimpleGraph.L1JungGap
