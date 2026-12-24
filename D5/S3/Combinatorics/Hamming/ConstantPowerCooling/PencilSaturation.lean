/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilSaturation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilSaturation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Full points saturate their pencils and force zero surplus at ten misses. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.MateSurplus

/-! Replication sums for the involution obstruction in Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem pencil_saturation (hv : Fintype.card V = 112)
    (C : Finset I) (W : I → Finset V) (hk : ∀ i ∈ C, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1)
    (many : 104 ≤ C.card) (partner : ∀ i ∈ C, ∃ j ∈ C, Disjoint (W i) (W j))
    (T : Finset V) (ht : T.card = 10) (z q : V) (hz : z ∉ T) (hq : q ∉ T) (ne : z ≠ q)
    (miss : ∀ x ∈ T, ¬ (packedGraph C W).Adj x z)
    (cover : ∀ x : V, x ≠ z → x ≠ q → x ∉ T → (packedGraph C W).Adj x z)
    (deg : (C.filter fun i => z ∈ W i).card = 10)
    (dq : (C.filter fun i => q ∈ W i).card = 10)
    (mate : ∀ i ∈ C, q ∈ W i → ∃ j ∈ C, z ∈ W j ∧ Disjoint (W i) (W j))
    (a : V → ℕ) (rep : ∀ x ∈ T, (C.filter fun i => x ∈ W i).card + a x = 10) :
    (∑ i ∈ C, ((W i ∩ T).card - 1)) = 0 := by
  classical
  let P := fun x => C.filter fun i => x ∈ W i
  let r := fun x => (P x).card
  let R := fun i => ∑ x ∈ W i, r x
  let N := fun x => (P x).biUnion fun i => (W i).erase x
  have count (U : Finset V) : ∑ x ∈ U, r x = ∑ i ∈ C, (W i ∩ U).card := by
    calc
      _ = ∑ x ∈ U, ∑ i ∈ C, if x ∈ W i then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1
        ext x
        simp [and_comm]
  have total : ∑ x, r x = C.card * 11 := by
    rw [count, sum_congr rfl (g := fun _ => 11) (fun i hi => by simp [hk i hi]),
      sum_const, smul_eq_mul]
  have cap (i : I) (hi : i ∈ C) : R i ≤ C.card + 9 := by
    obtain ⟨j, hj, dis⟩ := partner i hi
    have ji : j ≠ i := by
      rintro rfl
      simp at dis
      have := hk j hj
      simp [dis] at this
    have jc := mem_erase.mpr ⟨ji, hj⟩
    have bd : ∑ k ∈ (C.erase i).erase j, (W k ∩ W i).card ≤
        ((C.erase i).erase j).card := by
      calc
        _ ≤ ∑ _k ∈ (C.erase i).erase j, 1 := sum_le_sum fun k h =>
          hl (mem_of_mem_erase (mem_of_mem_erase h)) hi (mem_erase.mp (mem_of_mem_erase h)).1
        _ = _ := by simp
    unfold R
    rw [count, ← sum_erase_add _ _ hi, ← sum_erase_add _ _ jc,
      disjoint_iff_inter_eq_empty.mp dis.symm, inter_self, hk i hi, card_empty]
    rw [card_erase_of_mem jc, card_erase_of_mem hi] at bd
    omega
  have pencil (x : V) : (N x).card = r x * 10 ∧
      (∑ i ∈ P x, R i) + (∑ y ∈ (N x)ᶜ, r y) = C.card * 11 + r x * r x := by
    have dis : Set.PairwiseDisjoint (↑(P x) : Set I) (fun i => (W i).erase x) := by
      intro i hi j hj ij
      obtain ⟨ic, xi⟩ := mem_filter.mp hi
      obtain ⟨jc, xj⟩ := mem_filter.mp hj
      apply disjoint_left.mpr
      intro y yi yj
      exact (mem_erase.mp yi).1 (card_le_one.mp (hl ic jc ij) y
        (mem_inter.mpr ⟨mem_of_mem_erase yi, mem_of_mem_erase yj⟩) x (mem_inter.mpr ⟨xi, xj⟩))
    constructor
    · unfold N
      rw [card_biUnion dis, sum_congr rfl (g := fun _ => 10) (fun i hi => by
        rw [card_erase_of_mem (mem_filter.mp hi).2, hk i (mem_filter.mp hi).1]),
        sum_const, smul_eq_mul]
    · have e : ∑ i ∈ P x, R i = (∑ y ∈ N x, r y) + r x * r x := by
        unfold N
        rw [sum_biUnion dis]
        conv_rhs => rhs; rw [show r x * r x = ∑ _i ∈ P x, r x by
          rw [sum_const, smul_eq_mul]]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i hi => (sum_erase_add _ r (mem_filter.mp hi).2).symm
      have h := sum_add_sum_compl (N x) r
      rw [total] at h
      omega
  have rc (x : V) : r x ≤ 11 := by
    have h := card_le_univ (N x)
    rw [hv, (pencil x).1] at h
    omega
  let D := fun i => C.card + 9 - R i
  have balance (x : V) : (∑ i ∈ P x, D i) + (∑ i ∈ P x, R i) = r x * (C.card + 9) := by
    rw [← sum_add_distrib, sum_congr rfl (g := fun _ => C.card + 9)
      (fun i hi => Nat.sub_add_cancel (cap i (mem_filter.mp hi).1)), sum_const, smul_eq_mul]
  have full (x : V) (rx : r x = 11) (i : I) (hi : i ∈ P x) : D i = 0 := by
    have b : ∑ y ∈ (N x)ᶜ, r y ≤ 22 := by
      calc
        _ ≤ ∑ _y ∈ (N x)ᶜ, 11 := sum_le_sum fun y _ => rc y
        _ = 22 := by rw [sum_const, smul_eq_mul, card_compl, hv, (pencil x).1, rx]
    have h := (pencil x).2
    have e := balance x
    rw [rx] at h e
    have := single_le_sum (f := D) (fun _ _ => Nat.zero_le _) hi
    omega
  have rz : r z = 10 := deg
  have rq : r q = 10 := dq
  have co : (N z)ᶜ = insert z (insert q T) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      by_contra out
      simp only [mem_insert, not_or] at out
      obtain ⟨i, hi, xi, zi⟩ := (packedGraph_adj_iff C W x z).mp
        (cover x out.1 out.2.1 out.2.2)
      exact (mem_compl.mp hx) (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, mem_of_mem_erase zi⟩,
        mem_erase.mpr ⟨out.1, xi⟩⟩)
    · rw [card_compl, hv, (pencil z).1, rz, card_insert_of_notMem (by simp [ne, hz]),
        card_insert_of_notMem hq, ht]
  have sumT := sum_congr (s₁ := T) rfl rep
  change (∑ x ∈ T, (r x + a x)) = ∑ _x ∈ T, 10 at sumT
  rw [sum_add_distrib, sum_const, ht, smul_eq_mul] at sumT
  obtain ⟨idn, low⟩ := mate_surplus hv C W hk hl T ht z q hz miss cover deg mate a rep
  have b := low many
  have e := balance z
  have h := (pencil z).2
  rw [co, sum_insert (by simp [ne, hz]), sum_insert hq, rq, rz] at h
  rw [rz] at e
  have zero : ∑ i ∈ P z, D i = 0 := by
    apply sum_eq_zero
    intro i hi
    have small := single_le_sum (f := D) (fun _ _ => Nat.zero_le _) hi
    by_cases ex : ∃ x ∈ W i, r x = 11
    · obtain ⟨x, xi, rx⟩ := ex
      exact full x rx i (mem_filter.mpr ⟨(mem_filter.mp hi).1, xi⟩)
    · push Not at ex
      have lim : R i ≤ 110 := by
        calc
          _ ≤ ∑ _x ∈ W i, 10 := sum_le_sum fun x hx => by
            have := rc x
            have := ex x hx
            omega
          _ = 110 := by rw [sum_const, smul_eq_mul, hk i (mem_filter.mp hi).1]
      have di : D i = C.card + 9 - R i := rfl
      omega
  omega

end CPECCBridge
