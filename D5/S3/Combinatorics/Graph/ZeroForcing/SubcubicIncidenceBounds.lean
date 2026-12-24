/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds
   mirror-E: none(waiver:finite-counting)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite]
   utility: none
   digest: Pair overlaps control two lower bounds on the number of successful triples. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts

/-! # Incidence lower bounds for successful triples -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicIncidenceBounds

open Finset SimpleGraph SubcubicLogConcavity SubcubicComponentCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem swap_counts {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    (∑ a ∈ A, (B.filter (R a)).card) = ∑ b ∈ B, (A.filter (R · b)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

omit [Fintype V] in
private theorem pair_overlap {W p r : Finset V}
    (hW : W.card = 3) (hp : p.card = 2) (hr : r.card = 2)
    (hpW : p ⊆ W) (hrW : r ⊆ W) (hne : p ≠ r) :
    p ∪ r = W ∧ (p ∩ r).Nonempty := by
  have hsub := union_subset hpW hrW
  have hlt : p.card < (p ∪ r).card := by
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun h =>
      hne (eq_of_subset_of_card_le (h ▸ subset_union_right) (by omega)).symm⟩
  have he := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨he, card_pos.mp ?_⟩
  have h := card_union_add_card_inter p r
  rw [he] at h
  omega

private theorem overlap_count (E W : Finset (Finset V))
    (hE : ∀ p ∈ E, p.card = 2) (hW : ∀ S ∈ W, S.card = 3) :
    ∑ S ∈ W, ((E.filter (· ⊆ S)).card).choose 2 ≤
      ∑ v : V, ((E.filter (v ∈ ·)).card).choose 2 := by
  classical
  let within (S : Finset V) := (E.filter (· ⊆ S)).powersetCard 2
  let incident (v : V) := (E.filter (v ∈ ·)).powersetCard 2
  have unpack {S A : Finset (Finset V)} (h : A ∈ (S.powersetCard 2)) :
      ∃ p r, p ≠ r ∧ A = {p, r} ∧ p ∈ S ∧ r ∈ S := by
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp h
    obtain ⟨p, r, hne, rfl⟩ := card_eq_two.mp hc
    exact ⟨p, r, hne, rfl, hsub (by simp), hsub (by simp)⟩
  have hdis : (↑W : Set (Finset V)).PairwiseDisjoint within := by
    intro S hS T hT hST
    change Disjoint (within S) (within T)
    rw [Finset.disjoint_left]
    intro A hA hB
    obtain ⟨p, r, hne, rfl, hp, hr⟩ := unpack hA
    have hsub := (mem_powersetCard.mp hB).1
    have hu := (pair_overlap (hW S hS) (hE p (mem_filter.mp hp).1)
      (hE r (mem_filter.mp hr).1) (mem_filter.mp hp).2 (mem_filter.mp hr).2 hne).1
    have hv := (pair_overlap (hW T hT) (hE p (mem_filter.mp hp).1)
      (hE r (mem_filter.mp hr).1) (mem_filter.mp (hsub (by simp))).2
      (mem_filter.mp (hsub (by simp [mem_insert]))).2 hne).1
    exact hST (hu.symm.trans hv)
  have hcover : W.biUnion within ⊆ (univ : Finset V).biUnion incident := by
    intro A hA
    obtain ⟨S, hS, hA⟩ := mem_biUnion.mp hA
    obtain ⟨p, r, hne, rfl, hp, hr⟩ := unpack hA
    obtain ⟨v, hv⟩ := (pair_overlap (hW S hS) (hE p (mem_filter.mp hp).1)
      (hE r (mem_filter.mp hr).1) (mem_filter.mp hp).2 (mem_filter.mp hr).2 hne).2
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_inter.mp hv).1⟩,
        singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_inter.mp hv).2⟩)⟩, by simp [hne]⟩⟩
  simpa only [within, incident, card_powersetCard] using
    (calc
      ∑ S ∈ W, (within S).card = (W.biUnion within).card := (card_biUnion hdis).symm
      _ ≤ ((univ : Finset V).biUnion incident).card := card_le_card hcover
      _ ≤ ∑ v : V, (incident v).card := card_biUnion_le)

/-- Counting pair incidences, then subtracting overlap and adding productive triangles,
gives a bound valid for either of the two pair families. -/
private theorem count_with_overlap (E T W : Finset (Finset V))
    (hE : ∀ p ∈ E, p.card = 2) (hW : ∀ S ∈ W, S.card = 3)
    (hT : T ⊆ W) (hTE : ∀ S ∈ T, S.powersetCard 2 ⊆ E) :
    (∑ p ∈ E, (W.filter (p ⊆ ·)).card) + T.card ≤
      W.card + ∑ v : V, ((E.filter (v ∈ ·)).card).choose 2 := by
  classical
  let d (S : Finset V) := (E.filter (· ⊆ S)).card
  have hrow (S : Finset V) (hS : S ∈ W) :
      d S + (if S ∈ T then 1 else 0) ≤ 1 + (d S).choose 2 := by
    have hsub : E.filter (· ⊆ S) ⊆ S.powersetCard 2 := fun p hp =>
      mem_powersetCard.mpr ⟨(mem_filter.mp hp).2, hE p (mem_filter.mp hp).1⟩
    have hle : d S ≤ 3 := by
      simpa [card_powersetCard, hW S hS] using card_le_card hsub
    split
    · next h =>
        have he := Subset.antisymm hsub (fun p hp =>
          mem_filter.mpr ⟨hTE S h hp, (mem_powersetCard.mp hp).1⟩)
        simp [d, he, hW S hS, card_powersetCard]
    · interval_cases d S <;> decide
  have hsum := sum_le_sum hrow
  have hfilter : W.filter (· ∈ T) = T := by
    ext S
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, hfilter,
    sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.mul_one, Nat.mul_one] at hsum
  rw [swap_counts E W (· ⊆ ·)]
  exact hsum.trans (Nat.add_le_add_left (overlap_count E W hE hW) _)

variable {H : SimpleGraph V} [DecidableRel H.Adj] {C : H.ConnectedComponent}

private theorem card_extendible {k : ℕ} {S : Finset V} (hS : S ∈ extendible H C k) :
    S.card = k := (mem_whiteSets.mp (mem_filter.mp (mem_filter.mp hS).1).1).1

private theorem productive_row {S : Finset V} (hS : S ∈ extendible H C 3) :
    S.powersetCard 2 ⊆ productivePairs H C := fun _ hp => mem_biUnion.mpr ⟨S, hS, hp⟩

private theorem productive_in_family :
    extendible H C 3 ⊆ componentFamily H 3 C := by
  classical
  intro S hS
  obtain ⟨hf, hsub⟩ := mem_filter.mp (mem_filter.mp hS).1
  have hin : S ⊆ inComponent H C S := fun v hv => mem_filter.mpr
    ⟨hv, (mem_vertices H C v).mp (hsub hv)⟩
  refine mem_filter.mpr ⟨hf, ?_⟩
  have hc := card_le_card hin
  rw [card_extendible hS] at hc
  omega

private theorem eligible_extensions (hH : ∀ v, (H.neighborFinset v).card ≤ 3)
    {p : Finset V} (hp : p ∈ extendible H C 2) :
    Fintype.card V - 4 ≤ ((componentFamily H 3 C).filter (p ⊆ ·)).card := by
  classical
  obtain ⟨hi, u, hu⟩ := mem_filter.mp hp
  let A := insert u (H.neighborFinset u)
  have hA : A.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ (hH u))
  have hcard : Fintype.card V - 4 ≤ Aᶜ.card := by rw [card_compl]; omega
  refine hcard.trans (card_le_card_of_injOn (fun w => insert w p) ?_ ?_)
  · intro w hw
    have hnot := mem_compl.mp hw
    have hadj := (compl_adj H u w).mpr ⟨fun h => hnot (by simp [A, h]),
      fun h => hnot (mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr h))⟩
    exact mem_filter.mpr ⟨contributes_of_residue hi hu hadj, subset_insert _ _⟩
  · intro w hw z _ he
    change insert w p = insert z p at he
    have hm : w ∈ insert z p := he ▸ mem_insert_self _ _
    exact (mem_insert.mp hm).resolve_right (fun h => (mem_compl.mp hw) (mem_insert_of_mem (hu h)))

private theorem incidence_lower (hH : ∀ v, (H.neighborFinset v).card ≤ 3)
    (hn : 5 ≤ Fintype.card V) (E : Finset (Finset V))
    (hPE : productivePairs H C ⊆ E) (hEQ : E ⊆ extendible H C 2) :
    (Fintype.card V - 4) * E.card + 3 * (extendible H C 3).card ≤
      ∑ p ∈ E, ((componentFamily H 3 C).filter (p ⊆ ·)).card := by
  classical
  let T := extendible H C 3
  have hrow (S : Finset V) (hS : S ∈ T) : (E.filter (· ⊆ S)).card = 3 := by
    have he : E.filter (· ⊆ S) = S.powersetCard 2 := by
      ext p
      rw [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, card_extendible (hEQ h.1)⟩,
        fun h => ⟨hPE (productive_row hS (mem_powersetCard.mpr h)), h.1⟩⟩
    simp [he, card_powersetCard, card_extendible hS]
  have hcol (p : Finset V) (hp : p ∈ E) :
      Fintype.card V - 4 + (T.filter (p ⊆ ·)).card ≤
        ((componentFamily H 3 C).filter (p ⊆ ·)).card := by
    by_cases hP : p ∈ productivePairs H C
    · exact count_productive_extensions H hH hn C p hP
    · have hzero : T.filter (p ⊆ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hs
        exact hP (productive_row (mem_filter.mp hs).1
          (mem_powersetCard.mpr ⟨(mem_filter.mp hs).2, card_extendible (hEQ hp)⟩))
      simpa [hzero] using eligible_extensions hH (hEQ hp)
  calc
    _ = ∑ p ∈ E, (Fintype.card V - 4 + (T.filter (p ⊆ ·)).card) := by
      rw [sum_add_distrib, swap_counts E T (· ⊆ ·), sum_const_nat hrow]
      simp [T, Nat.mul_comm]
    _ ≤ _ := sum_le_sum hcol

private theorem incidence_with_overlap (hH : ∀ v, (H.neighborFinset v).card ≤ 3)
    (hn : 5 ≤ Fintype.card V) (E : Finset (Finset V))
    (hPE : productivePairs H C ⊆ E) (hEQ : E ⊆ extendible H C 2) :
    (Fintype.card V - 4) * E.card + 4 * (extendible H C 3).card ≤
      componentCount H 3 C + ∑ v : V, ((E.filter (v ∈ ·)).card).choose 2 := by
  classical
  have h₁ := incidence_lower hH hn E hPE hEQ
  have h₂ := count_with_overlap E (extendible H C 3) (componentFamily H 3 C)
    (fun _ hp => card_extendible (hEQ hp))
    (fun _ h => (mem_whiteSets.mp (mem_filter.mp h).1).1)
    productive_in_family (fun _ hS _ hp => hPE (productive_row hS hp))
  unfold componentCount
  omega

private theorem sum_degrees (E : Finset (Finset V)) {k : ℕ} (hE : ∀ p ∈ E, p.card = k) :
    ∑ v : V, (E.filter (v ∈ ·)).card = k * E.card := by
  classical
  rw [swap_counts univ E (· ∈ ·)]
  simp only [filter_mem_eq_inter, univ_inter]
  exact (sum_congr rfl hE).trans (by simp [Nat.mul_comm])

omit [Fintype V] in
private theorem card_eq_two_of_mem {p : Finset V} {v : V} (hp : p.card = 2) (hv : v ∈ p) :
    ∃ w, v ≠ w ∧ p = {v, w} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hp
  rcases (by simpa using hv : v = a ∨ v = b) with rfl | rfl
  · exact ⟨b, hab, rfl⟩
  · exact ⟨a, hab.symm, pair_comm _ _⟩

private theorem eligible_degree (hH : ∀ v, (H.neighborFinset v).card ≤ 3) (v : V) :
    ((extendible H C 2).filter (v ∈ ·)).card ≤ 6 := by
  classical
  let row (u : V) : Finset (Finset V) := ((H.neighborFinset u).erase v).image (fun w => {v, w})
  have hcover : (extendible H C 2).filter (v ∈ ·) ⊆ (H.neighborFinset v).biUnion row := by
    intro p hp
    obtain ⟨hp, hv⟩ := mem_filter.mp hp
    obtain ⟨u, hu⟩ := (mem_filter.mp hp).2
    obtain ⟨w, hw, he⟩ := card_eq_two_of_mem (card_extendible hp) hv
    refine mem_biUnion.mpr ⟨u, (mem_neighborFinset _ _ _).mpr
      ((mem_neighborFinset _ _ _).mp (hu hv)).symm, ?_⟩
    refine mem_image.mpr ⟨w, mem_erase.mpr ⟨?_, hu ?_⟩, he.symm⟩
    · exact hw.symm
    · rw [he]
      simp
  calc
    _ ≤ ((H.neighborFinset v).biUnion row).card := card_le_card hcover
    _ ≤ ∑ u ∈ H.neighborFinset v, (row u).card := card_biUnion_le
    _ ≤ ∑ _ ∈ H.neighborFinset v, 2 := sum_le_sum fun u hu => card_image_le.trans (by
      rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr
        ((mem_neighborFinset _ _ _).mp hu).symm)]
      have := hH u
      omega)
    _ ≤ 6 := by simpa using Nat.mul_le_mul_right 2 (hH v)

/-- Successful triples counted through eligible pairs satisfy the second incidence bound. -/
theorem eligible_lower_bound (hH : ∀ v, (H.neighborFinset v).card ≤ 3)
    (hn : 9 ≤ Fintype.card V) (C : H.ConnectedComponent) :
    (Fintype.card V - 9) * (extendible H C 2).card + 4 * (extendible H C 3).card ≤
      componentCount H 3 C := by
  classical
  let E := extendible H C 2
  have hsum : ∑ v : V, ((E.filter (v ∈ ·)).card).choose 2 ≤ 5 * E.card := by
    have hlocal (v : V) : 2 * ((E.filter (v ∈ ·)).card).choose 2 ≤
        5 * (E.filter (v ∈ ·)).card := by
      have h := eligible_degree (C := C) hH v
      change (E.filter (v ∈ ·)).card ≤ 6 at h
      interval_cases (E.filter (v ∈ ·)).card <;> decide
    have h := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hlocal v)
    rw [← mul_sum, ← mul_sum, sum_degrees E (fun _ hp => card_extendible hp)] at h
    omega
  have h := incidence_with_overlap (C := C) hH (by omega) E
    (fun _ hp => productive_pair_viable hp) Subset.rfl
  have he : (Fintype.card V - 4) * E.card =
      (Fintype.card V - 9) * E.card + 5 * E.card := by
    rw [← Nat.add_mul, show Fintype.card V - 9 + 5 = Fintype.card V - 4 by omega]
  rw [he] at h
  exact (Nat.le_of_add_le_add_right (by omega :
    (Fintype.card V - 9) * E.card + 4 * (extendible H C 3).card + 5 * E.card ≤
      componentCount H 3 C + 5 * E.card))

private theorem productive_local (hH : ∀ v, (H.neighborFinset v).card ≤ 3) (v : V) :
    let R := (extendible H C 3).filter (v ∈ ·)
    let D := (productivePairs H C).filter (v ∈ ·)
    R.card ≤ 3 ∧ R.card ≤ D.card ∧ D.card ≤ 2 * R.card := by
  classical
  let R := (extendible H C 3).filter (v ∈ ·)
  let D := (productivePairs H C).filter (v ∈ ·)
  have hcover : R ⊆ (H.neighborFinset v).image (fun u => H.neighborFinset u) := by
    intro S hS
    obtain ⟨hS, hv⟩ := mem_filter.mp hS
    obtain ⟨_, u, hu⟩ := (mem_productive H hH C S).mp hS
    exact mem_image.mpr ⟨u, (mem_neighborFinset _ _ _).mpr
      ((mem_neighborFinset _ _ _).mp (hu ▸ hv)).symm, hu⟩
  have hrows (S : Finset V) (hS : S ∈ R) : (D.filter (· ⊆ S)).card = 2 := by
    obtain ⟨ht, hv⟩ := mem_filter.mp hS
    have hcard := card_extendible ht
    have he : D.filter (· ⊆ S) = (S.erase v).image (fun w => {v, w}) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hp, hpS⟩ := mem_filter.mp hp
        obtain ⟨hp, hvp⟩ := mem_filter.mp hp
        obtain ⟨w, hw, rfl⟩ := card_eq_two_of_mem (card_extendible (productive_pair_viable hp)) hvp
        exact mem_image.mpr ⟨w, mem_erase.mpr ⟨hw.symm, hpS (by simp)⟩, rfl⟩
      · intro hp
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
        obtain ⟨hwv, hwS⟩ := mem_erase.mp hw
        have hsub := insert_subset_iff.mpr ⟨hv, singleton_subset_iff.mpr hwS⟩
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨productive_row ht (mem_powersetCard.mpr ⟨hsub, by simp [hwv.symm]⟩), by simp⟩, hsub⟩
    have hinj : Set.InjOn (fun w => ({v, w} : Finset V)) ↑(S.erase v) := by
      intro w hw z _ heq
      change ({v, w} : Finset V) = {v, z} at heq
      have hm : w ∈ ({v, z} : Finset V) := heq ▸ (by simp)
      simpa [(mem_erase.mp hw).1] using hm
    rw [he, card_image_of_injOn hinj, card_erase_of_mem hv, hcard]
  have hcols (p : Finset V) (hp : p ∈ D) : 1 ≤ (R.filter (p ⊆ ·)).card ∧
      (R.filter (p ⊆ ·)).card ≤ 2 := by
    obtain ⟨hp, hv⟩ := mem_filter.mp hp
    obtain ⟨S, hs, hps⟩ := mem_biUnion.mp hp
    have hsub := (mem_powersetCard.mp hps).1
    refine ⟨card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_filter.mpr ⟨hs, hsub hv⟩, hsub⟩⟩, ?_⟩
    exact (card_le_card (fun _ h => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)).trans
        (card_productive_supersets_le_two hH (C := C)
          (mem_filter.mp (mem_filter.mp (productive_pair_viable hp)).1).1)
  have hsum : ∑ p ∈ D, (R.filter (p ⊆ ·)).card = 2 * R.card := by
    rw [swap_counts D R (· ⊆ ·), sum_const_nat hrows, Nat.mul_comm]
  have hl := sum_le_sum fun p hp => (hcols p hp).1
  have hu := sum_le_sum fun p hp => (hcols p hp).2
  simp only [sum_const, nsmul_eq_mul, Nat.mul_one, hsum] at hl hu
  change R.card ≤ 3 ∧ R.card ≤ D.card ∧ D.card ≤ 2 * R.card
  change D.card ≤ 2 * R.card at hl
  change 2 * R.card ≤ D.card * 2 at hu
  exact ⟨(card_le_card hcover).trans (card_image_le.trans (hH v)), by omega, hl⟩

/-- The component adaptation of Kishore's Lemma 4(2) bounds successful triples
from below using productive pairs.
The natural-number formulation also includes ambient orders below twelve. -/
theorem productive_lower_bound (hH : ∀ v, (H.neighborFinset v).card ≤ 3)
    (hn : 5 ≤ Fintype.card V) (C : H.ConnectedComponent) :
    (Fintype.card V - 12) * (productivePairs H C).card + 13 * (extendible H C 3).card ≤
      componentCount H 3 C + (12 - Fintype.card V) * (productivePairs H C).card := by
  classical
  let P := productivePairs H C
  let T := extendible H C 3
  have hsum : (∑ v : V, ((P.filter (v ∈ ·)).card).choose 2) + 9 * T.card ≤ 8 * P.card := by
    have hrow (v : V) : ((P.filter (v ∈ ·)).card).choose 2 + 3 * (T.filter (v ∈ ·)).card ≤
        4 * (P.filter (v ∈ ·)).card := by
      obtain ⟨hr, hrd, hdr⟩ := productive_local (C := C) hH v
      change (T.filter (v ∈ ·)).card ≤ 3 at hr
      change (T.filter (v ∈ ·)).card ≤ (P.filter (v ∈ ·)).card at hrd
      change (P.filter (v ∈ ·)).card ≤ 2 * (T.filter (v ∈ ·)).card at hdr
      have hd : (P.filter (v ∈ ·)).card ≤ 6 := by omega
      interval_cases (P.filter (v ∈ ·)).card <;> simp only [show Nat.choose 0 2 = 0 by decide,
        show Nat.choose 1 2 = 0 by decide, show Nat.choose 2 2 = 1 by decide,
        show Nat.choose 3 2 = 3 by decide, show Nat.choose 4 2 = 6 by decide,
        show Nat.choose 5 2 = 10 by decide, show Nat.choose 6 2 = 15 by decide] <;> omega
    have h := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hrow v
    rw [sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_degrees P (fun _ hp => card_extendible (productive_pair_viable hp)),
      sum_degrees T (fun _ hT => card_extendible hT)] at h
    omega
  have h := incidence_with_overlap (C := C) hH hn P Subset.rfl
    (fun _ hp => productive_pair_viable hp)
  have he : (Fintype.card V - 4) * P.card + (12 - Fintype.card V) * P.card =
      (Fintype.card V - 12) * P.card + 8 * P.card := by
    rw [← Nat.add_mul, ← Nat.add_mul, show Fintype.card V - 4 + (12 - Fintype.card V) =
      Fintype.card V - 12 + 8 by omega]
  change (Fintype.card V - 12) * P.card + 13 * T.card ≤
    componentCount H 3 C + (12 - Fintype.card V) * P.card
  change _ + 4 * T.card ≤ _ at h
  omega

#print axioms eligible_lower_bound
#print axioms productive_lower_bound

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicIncidenceBounds
