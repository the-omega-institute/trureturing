/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessLinear
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessLinear
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Linear blocks and replication imply irregular witness costs. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.WitnessPairCover

/-! Derive the incidence and overlap estimates from linear blocks. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V I : Type*} [DecidableEq V]

private theorem overlap_sum (T : Finset I) (B : I → Finset V)
    (lin : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ∑ i ∈ T, (B i).card ≤ (T.biUnion B).card + T.card.choose 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have recBound := ih (fun j hj k hk => lin j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have sub : B i ∩ T.biUnion B ⊆ T.biUnion (fun j => B i ∩ B j) := by
      intro x hx
      obtain ⟨xi, xt⟩ := mem_inter.mp hx
      obtain ⟨j, hj, xj⟩ := mem_biUnion.mp xt
      exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨xi, xj⟩⟩
    have bound : (B i ∩ T.biUnion B).card ≤ T.card := by
      calc
        _ ≤ _ := card_le_card sub
        _ ≤ ∑ j ∈ T, (B i ∩ B j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ T, 1 := sum_le_sum fun j hj =>
          lin i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
        _ = _ := by simp
    have := card_union_add_card_inter (B i) (T.biUnion B)
    rw [sum_insert hi, biUnion_insert, card_insert_of_notMem hi, Nat.choose_succ_succ,
      Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega

private theorem pencil_covers [Fintype V] (nv : Fintype.card V = 112)
    (x y z : V) (J : Finset I) (B : I → Finset V)
    (blocks : ∀ i ∈ J, (B i).card = 11 ∧ x ∉ B i)
    (lin : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (B i ∩ B j).card ≤ 1)
    (deg : (J.filter fun i => y ∈ B i).card = 11)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ i ∈ J, y ∈ B i ∧ z ∈ B i := by
  classical
  let T := J.filter fun i => y ∈ B i
  let P := fun i => (B i).erase y
  have dis : Set.PairwiseDisjoint (↑T : Set I) P := by
    intro i hi j hj ne
    obtain ⟨a, yi⟩ := mem_filter.mp hi
    obtain ⟨b, yj⟩ := mem_filter.mp hj
    apply disjoint_left.mpr
    intro u ui uj
    exact (mem_erase.mp ui).1 (card_le_one.mp (lin i a j b ne) u
      (mem_inter.mpr ⟨(mem_erase.mp ui).2, (mem_erase.mp uj).2⟩)
      y (mem_inter.mpr ⟨yi, yj⟩))
  have ten (i : I) (hi : i ∈ T) : (P i).card = 10 := by
    obtain ⟨a, yi⟩ := mem_filter.mp hi
    rw [show P i = (B i).erase y from rfl, card_erase_of_mem yi, (blocks i a).1]
  have total : (T.biUnion P).card = 110 := by
    rw [card_biUnion dis, sum_congr rfl ten, sum_const, show T.card = 11 from deg]
    decide
  let U := (univ.erase x).erase y
  have sub : T.biUnion P ⊆ U := by
    intro u hu
    obtain ⟨i, hi, ui⟩ := mem_biUnion.mp hu
    obtain ⟨ne, ub⟩ := mem_erase.mp ui
    exact mem_erase.mpr ⟨ne, mem_erase.mpr ⟨fun h =>
      (blocks i (mem_filter.mp hi).1).2 (h ▸ ub), mem_univ _⟩⟩
  have nu : U.card = 110 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, nv]
  have eq := eq_of_subset_of_card_le sub (by omega)
  have hz : z ∈ T.biUnion P := eq.symm ▸ (show z ∈ U from
    mem_erase.mpr ⟨yz.symm, mem_erase.mpr ⟨xz.symm, mem_univ _⟩⟩)
  obtain ⟨i, hi, zi⟩ := mem_biUnion.mp hz
  exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2, (mem_erase.mp zi).2⟩

theorem witness_cost_from_linearity [Fintype V] (nv : Fintype.card V = 112)
    (x : V) (N F : Finset V) (J S : Finset I) (B : I → Finset V)
    (t q : I → ℤ) (b C E : ℤ)
    (n : N.card = 11) (xn : x ∉ N) (sub : F ⊆ N)
    (nj : J.card = 97) (witnesses : S ⊆ J) (nonempty : S.Nonempty)
    (blocks : ∀ i ∈ J, (B i).card = 11 ∧ x ∉ B i)
    (lin : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (B i ∩ B j).card ≤ 1)
    (deg : ∀ y ∈ F, (J.filter fun i => y ∈ B i).card = 11)
    (rest : ∀ y ∈ N, y ∉ F → (J.filter fun i => y ∈ B i).card ≤ 10)
    (ordinary : ∀ i ∈ J, i ∉ S → 1 ≤ (B i ∩ N).card ∧ (B i ∩ N).card ≤ 2)
    (size : ∀ i ∈ S, ((B i ∩ N).card : ℤ) = q i + 1)
    (full : ∀ i ∈ S, ((B i ∩ F).card : ℤ) = 11 - t i)
    (lo : ∀ i ∈ S, 2 ≤ q i) (cap : ∀ i ∈ S, q i + 4 - t i ≤ b)
    (costC : 2 * C = ∑ i ∈ S, (t i - 4) * (t i - 5))
    (costE : 2 * E = ∑ i ∈ S, (t i - 3) * (t i - 4)) :
    0 ≤ C ∧ 0 ≤ E ∧ (b ≤ 8 → 1 ≤ E) ∧ (b ≤ 7 → 1 ≤ C ∧ 3 ≤ E) ∧
    (b ≤ 5 → 3 ≤ C ∧ 6 ≤ E) ∧ (b ≤ 4 → 6 ≤ C ∧ 10 ≤ E) := by
  classical
  refine witness_cost_from_cover N F J S (fun i => B i ∩ N) t q b F.card C E
    n sub rfl nj witnesses nonempty ?_ ?_ ordinary size ?_ lo cap ?_ ?_ costC costE
  · have mass : ∑ i ∈ J, (B i ∩ N).card ≤ 110 + F.card := by
      calc
        _ = ∑ i ∈ J, ∑ y ∈ N, if y ∈ B i then 1 else 0 := by
          apply sum_congr rfl
          intro i _
          rw [← sum_filter, sum_const]
          simp [filter_mem_eq_inter, inter_comm]
        _ = ∑ y ∈ N, (J.filter fun i => y ∈ B i).card := by
          rw [sum_comm]
          exact sum_congr rfl fun y _ => by rw [← sum_filter]; simp
        _ ≤ ∑ y ∈ N, (10 + if y ∈ F then 1 else 0) := by
          apply sum_le_sum
          intro y hy
          split
          · rename_i yf
            rw [deg y yf]
          exact rest y hy ‹y ∉ F›
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
          simp [n]
    exact_mod_cast mass
  · intro y yf z zn yz
    obtain ⟨i, hi, yi, zi⟩ := pencil_covers nv x y z J B blocks lin (deg y yf)
      (fun h => xn (h.symm ▸ sub yf)) (fun h => xn (h.symm ▸ zn)) yz
    exact ⟨i, hi, mem_inter.mpr ⟨yi, sub yf⟩, mem_inter.mpr ⟨zi, zn⟩⟩
  · intro i hi
    have eq : (B i ∩ N) ∩ F = B i ∩ F := by rw [inter_assoc, inter_eq_right.mpr sub]
    have h := card_sdiff_add_card_inter (B i ∩ N) F
    rw [eq] at h
    have := size i hi
    have := full i hi
    omega
  · intro i hi j hj ne
    have u : (B i ∩ N) ∪ (B j ∩ N) ⊆ N := union_subset inter_subset_right inter_subset_right
    have v : (B i ∩ N) ∩ (B j ∩ N) ⊆ B i ∩ B j :=
      inter_subset_inter inter_subset_left inter_subset_left
    have := card_le_card u
    have := (card_le_card v).trans (lin i (witnesses hi) j (witnesses hj) ne)
    have := card_union_add_card_inter (B i ∩ N) (B j ∩ N)
    have := size i hi
    have := size j hj
    omega
  intro T ht
  have h := overlap_sum T (fun i => B i ∩ F) (by
    intro i hi j hj ne
    exact (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
      (lin i (witnesses (ht hi)) j (witnesses (ht hj)) ne))
  have u : T.biUnion (fun i => B i ∩ F) ⊆ F := by
    intro y hy
    obtain ⟨i, _, yi⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp yi).2
  have bound := h.trans (Nat.add_le_add_right (card_le_card u) _)
  rw [← sum_congr (s₁ := T) rfl (fun i hi => full i (ht hi))]
  exact_mod_cast bound

end CPECCBridge
