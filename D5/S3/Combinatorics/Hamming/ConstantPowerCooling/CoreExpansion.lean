/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Restricted core losses force strict expansion outside maximum cliques. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliqueMajority

/-! Restricted core losses for maximum cliques after deletion of a core vertex. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem core_iff {F : Finset (Finset V)} {x : V} :
    x ∈ commonCore F ↔ ∀ A ∈ F, x ∈ A := by simp [commonCore]

theorem restricted_core_loss (G : SimpleGraph V) (r : ℕ) (x : V)
    (bound : ∀ A : Finset V, x ∉ A → G.IsClique (A : Set V) → A.card ≤ r)
    (Y N : Finset V) (hx : x ∉ Y) (hy : G.IsClique (Y : Set V))
    (cross : ∀ y ∈ Y, ∀ z : V, z ≠ x → z ∉ N → y ≠ z → G.Adj y z)
    (F : Finset (Finset V))
    (hf : ∀ A ∈ F, x ∉ A ∧ G.IsClique (A : Set V) ∧ A.card = r) :
    Y.card ≤ (Y ∩ commonCore F).card + (N ∩ F.biUnion id).card := by
  induction F using Finset.induction_on with
  | empty => simp [commonCore]
  | @insert A F _ ih =>
    obtain ⟨xa, ca, na⟩ := hf A (Finset.mem_insert_self _ _)
    have old := ih (fun B hb => hf B (Finset.mem_insert_of_mem hb))
    let S := Y ∩ commonCore F
    let U := N ∩ F.biUnion id
    let D := S \ A
    let E := (N ∩ A) \ U
    have hD (y : V) (h : y ∈ D) : y ∈ Y ∧ y ∈ commonCore F :=
      Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1
    have edge (y : V) (h : y ∈ D) (z : V) (k : z ∈ A \ E) (ne : y ≠ z) :
        G.Adj y z := by
      obtain ⟨za, ze⟩ := Finset.mem_sdiff.mp k
      by_cases zn : z ∈ N
      · have zu : z ∈ U := by
          by_contra hn
          exact ze (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨zn, za⟩, hn⟩)
        obtain ⟨B, hb, zb⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp zu).2
        exact (hf B (Finset.mem_insert_of_mem hb)).2.1
          (core_iff.mp (hD y h).2 B hb) zb ne
      exact cross y (hD y h).1 z (fun e => xa (e ▸ za)) zn ne
    have cl : G.IsClique (↑(D ∪ (A \ E)) : Set V) := by
      intro y h z k ne
      rcases Finset.mem_union.mp h with h | h <;> rcases Finset.mem_union.mp k with k | k
      · exact hy (hD y h).1 (hD z k).1 ne
      · exact edge y h z k ne
      · exact (edge z k y h ne.symm).symm
      · exact ca (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp k).1 ne
    have size := bound _ (by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hx (hD x h).1
      · exact xa (Finset.mem_sdiff.mp h).1) cl
    have dis : Disjoint D (A \ E) := Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
    rw [Finset.card_union_of_disjoint dis] at size
    have es : E ⊆ A := fun _ h => (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2
    have e1 : Y ∩ commonCore (insert A F) = S ∩ A := by
      ext y
      simp only [S, Finset.mem_inter, core_iff, Finset.forall_mem_insert]
      tauto
    have e2 : N ∩ (insert A F).biUnion id = (N ∩ A) ∪ U := by
      ext y
      simp only [U, Finset.biUnion_insert, id_eq, Finset.mem_inter, Finset.mem_union]
      tauto
    rw [e1, e2]
    have n1 : D.card + (S ∩ A).card = S.card := Finset.card_sdiff_add_card_inter S A
    have n2 : E.card + U.card = ((N ∩ A) ∪ U).card := Finset.card_sdiff_add_card _ _
    have n3 := Finset.card_sdiff_add_card_eq_card es
    change Y.card ≤ S.card + U.card at old
    omega

theorem maximum_core_expansion (G : SimpleGraph V) (r : ℕ)
    (nv : Fintype.card V = 2 * r + 1) (free : G.CliqueFree (r + 1 + 1))
    (avoid : ∀ x y : V, x ≠ y → ∃ A : Finset V,
      x ∉ A ∧ y ∉ A ∧ G.IsClique (A : Set V) ∧ A.card = r)
    (F : Finset (Finset V)) (hf : F.Nonempty)
    (full : ∀ A : Finset V, A ∈ F ↔ G.IsClique (A : Set V) ∧ A.card = r + 1) :
    let C := commonCore F
    let U := F.biUnion id
    let R := Finset.univ \ U
    C.Nonempty ∧ R.card + 1 = C.card ∧ (U \ C).card = 2 * (r + 1 - C.card) ∧
      ∀ D ⊆ R, D.Nonempty → ∀ B ⊆ C,
        (∀ y ∈ C \ B, ∀ z ∈ D, G.Adj y z) → D.card + 1 ≤ B.card := by
  let C := commonCore F
  let U := F.biUnion id
  let R := Finset.univ \ U
  have hc := maximum_clique_core_union G (r + 1) free F hf
    (fun A h => (full A).mp h)
  change 2 * (r + 1) ≤ C.card + U.card at hc
  have nu : R.card + U.card = 2 * r + 1 := by
    rw [← nv, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have cn : C.Nonempty := Finset.card_pos.mp (by omega)
  have cu : C ⊆ U := by
    obtain ⟨A, ha⟩ := hf
    exact fun y hy => Finset.mem_biUnion.mpr ⟨A, ha, core_iff.mp hy A ha⟩
  have adj (y : V) (hy : y ∈ C) (z : V) (hz : z ∈ U) (ne : y ≠ z) : G.Adj y z := by
    obtain ⟨A, ha, za⟩ := Finset.mem_biUnion.mp hz
    exact ((full A).mp ha).1 (core_iff.mp hy A ha) za ne
  have hall (x : V) (hx : x ∈ C) (Y : Finset V) (ys : Y ⊆ C) (xy : x ∉ Y)
      (N : Finset V) (hn : ∀ y ∈ Y, ∀ z ∈ R, z ∉ N → G.Adj y z) :
      Y.card ≤ N.card := by
    classical
    have bound (A : Finset V) (xa : x ∉ A) (ca : G.IsClique (A : Set V)) :
        A.card ≤ r := by
      by_contra! gt
      obtain ⟨B, hb, nb⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ A.card from gt)
      have bf := (full B).mpr ⟨fun _ i _ j e => ca (hb i) (hb j) e, nb⟩
      exact xa (hb (core_iff.mp hx B bf))
    let L := Finset.univ.filter fun A : Finset V =>
      x ∉ A ∧ G.IsClique (A : Set V) ∧ A.card = r
    have cl : G.IsClique (Y : Set V) := fun _ i _ j e => adj _ (ys i) _ (cu (ys j)) e
    have h := restricted_core_loss G r x bound Y N xy cl (by
      intro y hy z _ zn ne
      by_cases zu : z ∈ U
      · exact adj y (ys hy) z zu ne
      exact hn y hy z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, zu⟩) zn)
      L (fun _ ha => (Finset.mem_filter.mp ha).2)
    have emp : Y ∩ commonCore L = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨i,j⟩ := Finset.mem_inter.mp hy
      obtain ⟨A, xa, ya, ca, na⟩ := avoid x y (fun e => xy (e.symm ▸ i))
      exact ya (core_iff.mp j A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, xa, ca, na⟩))
    rw [emp, Finset.card_empty, zero_add] at h
    exact h.trans (Finset.card_le_card Finset.inter_subset_left)
  obtain ⟨x, hx⟩ := cn
  have lower := hall x hx (C.erase x) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
    R (fun _ _ _ h n => (n h).elim)
  rw [Finset.card_erase_of_mem hx] at lower
  have eq : R.card + 1 = C.card := by omega
  refine ⟨⟨x, hx⟩, eq, ?_, ?_⟩
  · have np := Finset.card_sdiff_add_card_eq_card cu
    change (U \ C).card = 2 * (r + 1 - C.card)
    omega
  intro D ds dn B bs cross
  have nd : (R \ D).card + D.card = R.card := Finset.card_sdiff_add_card_eq_card ds
  have pos := Finset.card_pos.mpr dn
  have test (a : V) (ha : a ∈ C) :
      ((C \ B).erase a).card ≤ (R \ D).card := by
    apply hall a ha _ (fun _ i => (Finset.mem_sdiff.mp (Finset.mem_erase.mp i).2).1)
      (Finset.notMem_erase _ _)
    intro y hy z hz zn
    exact cross y (Finset.mem_erase.mp hy).2 z
      (by by_contra k; exact zn (Finset.mem_sdiff.mpr ⟨hz, k⟩))
  have nb : (C \ B).card + B.card = C.card := Finset.card_sdiff_add_card_eq_card bs
  by_cases bn : B.Nonempty
  · obtain ⟨a, ha⟩ := bn
    have l := test a (bs ha)
    rw [Finset.erase_eq_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 ha)] at l
    omega
  have l := test x hx
  rw [Finset.not_nonempty_iff_eq_empty.mp bn, Finset.sdiff_empty,
    Finset.card_erase_of_mem hx] at l
  omega

end CPECCBridge
