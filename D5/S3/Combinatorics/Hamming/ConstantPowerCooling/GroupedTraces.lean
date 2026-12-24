/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/GroupedTraces
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/GroupedTraces
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two pair-avoiding classes with grouped traces require at least 34 points. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Counting grouped traces in the nineteen-point shadow reduction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V : Type*} [DecidableEq V]

theorem grouped_traces_bound (S T : Finset V) (dis : Disjoint S T)
    (groups : ∀ P ∈ [S, T], ∃ G F : Finset (Finset V),
      (∃ A ∈ G, ∃ B ∈ G, A ≠ B) ∧
      (∀ A ∈ G, A ⊆ P ∧ 8 ≤ A.card) ∧
      (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) ∧
      (∀ M ∈ F, ∃ A ∈ G, 8 ≤ (M ∩ A).card) ∧
      (∀ x y : V, x ≠ y → ∃ M ∈ F, x ∉ M ∧ y ∉ M)) :
    17 ≤ S.card ∧ 17 ≤ T.card ∧ 34 ≤ (S ∪ T).card ∧
      ∀ L : Finset V, L.card ≤ 32 → ¬ S ∪ T ⊆ L := by
  have bound (P : Finset V) (hp : P ∈ [S, T]) : 17 ≤ P.card := by
    obtain ⟨G, F, ⟨A, ha, B, hb, ne⟩, size, sep, trace, avoid⟩ := groups P hp
    obtain ⟨_, na⟩ := size A ha
    obtain ⟨_, nb⟩ := size B hb
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have xy : x ≠ y := fun eq => Finset.disjoint_left.mp (sep A ha B hb ne) hx (eq.symm ▸ hy)
    obtain ⟨M, hm, mx, my⟩ := avoid x y xy
    obtain ⟨C, hc, nc⟩ := trace M hm
    have step (D : Finset V) (hd : D ∈ G) (z : V) (hz : z ∈ D) (mz : z ∉ M)
        (E : Finset V) (he : E ∈ G) (de : D ≠ E) (ce : C ≠ E) : 17 ≤ P.card := by
      have extra : z ∉ M ∩ C := fun h => mz (Finset.mem_inter.mp h).1
      have apart : Disjoint (insert z (M ∩ C)) E := by
        apply Finset.disjoint_left.mpr
        intro v hv ve
        rcases Finset.mem_insert.mp hv with rfl | h
        · exact Finset.disjoint_left.mp (sep D hd E he de) hz ve
        · exact Finset.disjoint_left.mp (sep C hc E he ce) (Finset.mem_inter.mp h).2 ve
      have sub : insert z (M ∩ C) ⊆ P := Finset.insert_subset ((size D hd).1 hz)
        (Finset.Subset.trans Finset.inter_subset_right (size C hc).1)
      have u := Finset.card_le_card (Finset.union_subset sub (size E he).1)
      rw [Finset.card_union_of_disjoint apart, Finset.card_insert_of_notMem extra] at u
      have lower := (size E he).2
      omega
    by_cases ca : C = A
    · exact step A ha x hx mx B hb ne (ca.trans_ne ne)
    · exact step B hb y hy my A ha ne.symm ca
  have s := bound S (by simp)
  have t := bound T (by simp)
  have u := Finset.card_union_of_disjoint dis
  refine ⟨s, t, by omega, fun L hl sub => ?_⟩
  have := Finset.card_le_card sub
  omega

end CPECCBridge
