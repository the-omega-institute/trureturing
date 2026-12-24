/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompatibleReplacement
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CompatibleReplacement
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Light exterior points yield a compatible disjoint ten-plus-nine replacement. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! A packing replacement conditional on the light exterior configuration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem compatible_replacement (hv : Fintype.card V = 112)
    (B : Finset I) (W : I → Finset V) (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (A R S : Finset V) (na : A.card = 10) (nr : R.card = 7) (ns : S.card = 9)
    (rs : R ⊆ S) (p t : V) (pt : p ≠ t) (pr : p ∉ R) (tr : t ∉ R)
    (dis : Disjoint A (insert t (insert p R)))
    (ma : ∀ x ∈ A, ∀ y ∈ A, ¬ (packedGraph B W).Adj x y)
    (ms : ∀ x ∈ S, ∀ y ∈ S, ¬ (packedGraph B W).Adj x y)
    (mn : ∀ x ∈ insert t (insert p R), ∀ y ∈ insert t (insert p R),
      ¬ (packedGraph B W).Adj x y)
    (light : ∀ x ∈ insert p R, (B.filter fun i => x ∈ W i).card = 10)
    (F : Finset (Finset V))
    (other : ∀ M ∈ F, M.card = 9 ∧ (M ∩ A).card ≤ 1 ∧ (M ∩ S).card ≤ 1 ∧
      ∀ x ∈ M, ∀ y ∈ M, ¬ (packedGraph B W).Adj x y) :
    let N := insert t (insert p R)
    A.card = 10 ∧ N.card = 9 ∧ Disjoint A N ∧
      (∀ i ∈ B, (W i ∩ A).card ≤ 1 ∧ (W i ∩ N).card ≤ 1) ∧
      ∀ M ∈ F, Disjoint M R ∧ p ∉ M ∧ (M ∩ A).card ≤ 1 ∧ (M ∩ N).card ≤ 1 := by
  classical
  have cap (x : V) (hx : x ∈ insert p R) (L : Finset V)
      (miss : ∀ y ∈ L, ¬ (packedGraph B W).Adj x y) : L.card ≤ 12 := by
    let X := (packedGraph B W).neighborFinset x
    have dx : Disjoint L X := Finset.disjoint_left.mpr fun y hy k =>
      miss y hy (by simpa only [X, SimpleGraph.mem_neighborFinset] using k)
    have size := Finset.card_le_univ (L ∪ X)
    rw [Finset.card_union_of_disjoint dx, hv] at size
    have deg : X.card = 100 := by
      unfold X
      rw [SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree B W 11 hk hl x,
        light x hx]
    omega
  have sep (i : I) (hi : i ∈ B) (L : Finset V)
      (miss : ∀ x ∈ L, ∀ y ∈ L, ¬ (packedGraph B W).Adj x y) :
      (W i ∩ L).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xi, xl⟩ := Finset.mem_inter.mp hx
    obtain ⟨yi, yl⟩ := Finset.mem_inter.mp hy
    by_contra ne
    exact miss x xl y yl ((packedGraph_adj_iff B W x y).mpr
      ⟨i, hi, xi, Finset.mem_erase.mpr ⟨Ne.symm ne, yi⟩⟩)
  refine ⟨na, ?_, dis, fun i hi => ⟨sep i hi A ma, sep i hi _ mn⟩, ?_⟩
  · have nt : t ∉ insert p R := fun h => (Finset.mem_insert.mp h).elim pt.symm tr
    rw [Finset.card_insert_of_notMem nt, Finset.card_insert_of_notMem pr, nr]
  intro M hm
  obtain ⟨nm, am, sm, mm⟩ := other M hm
  have mr : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro x xm xr
    have u := cap x (Finset.mem_insert_of_mem xr) (M ∪ S)
      (fun y hy => (Finset.mem_union.mp hy).elim (mm x xm y) (ms x (rs xr) y))
    have eq := Finset.card_union_add_card_inter M S
    omega
  have pm : p ∉ M := by
    intro h
    have u := cap p (Finset.mem_insert_self _ _) (M ∪ R) (by
      intro y hy
      rcases Finset.mem_union.mp hy with k | k
      · exact mm p h y k
      exact mn p (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) y
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem k)))
    rw [Finset.card_union_of_disjoint mr] at u
    omega
  refine ⟨mr, pm, am, ?_⟩
  have sub : M ∩ insert t (insert p R) ⊆ {t} := by
    intro y hy
    obtain ⟨ym, k⟩ := Finset.mem_inter.mp hy
    apply Finset.mem_singleton.mpr
    rcases Finset.mem_insert.mp k with e | k
    · exact e
    exact ((Finset.mem_insert.mp k).elim (fun e => pm (e ▸ ym))
      (Finset.disjoint_left.mp mr ym)).elim
  exact (Finset.card_le_card sub).trans (by simp)

end CPECCBridge
