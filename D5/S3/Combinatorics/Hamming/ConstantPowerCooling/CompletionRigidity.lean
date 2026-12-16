/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two points with a unique new block determine that block. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Rigidity of completions in Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V : Type*} [DecidableEq V]

theorem completion_rigidity (B : Finset V) (D : Finset (Finset V))
    (large : 4 ≤ B.card) (size : ∀ A ∈ D, A.card = B.card)
    (lin : ∀ ⦃A E : Finset V⦄, A ∈ D → E ∈ D → A ≠ E → (A ∩ E).card ≤ 1)
    (x y : V) (xy : x ≠ y) (xb : x ∈ B) (yb : y ∈ B)
    (miss : ∀ w ∈ B, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → w ≠ u → w ≠ v →
      ∃ A ∈ D, w ∈ A ∧ (u ∈ A ∨ v ∈ A))
    (single : ∀ u ∈ ({x, y} : Finset V), ∃ A ∈ D, u ∈ A ∧ ∀ E ∈ D, u ∈ E → E = A) :
    B ∈ D := by
  obtain ⟨A, ha, xa, ax⟩ := single x (by simp)
  obtain ⟨E, he, ye, ey⟩ := single y (by simp)
  have near (u : V) (ub : u ∈ B) (F : Finset V) (uf : u ∈ F)
      (one : ∀ G ∈ D, u ∈ G → G = F) : (B \ F).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨vb, vf⟩ := mem_sdiff.mp hv
    obtain ⟨wb, wf⟩ := mem_sdiff.mp hw
    by_contra vw
    obtain ⟨G, hg, ug, either⟩ := miss u ub v vb w wb vw
      (fun h => vf (h ▸ uf)) (fun h => wf (h ▸ uf))
    rw [one G hg ug] at either
    exact either.elim vf wf
  have eq : E = A := by
    by_contra ne
    have sub : B ⊆ ((B \ A) ∪ (B \ E)) ∪ (E ∩ A) := by
      intro w hw
      simp only [mem_union, mem_sdiff, mem_inter]
      by_cases wa : w ∈ A
      · by_cases we : w ∈ E
        · exact .inr ⟨we, wa⟩
        · exact .inl (.inr ⟨hw, we⟩)
      · exact .inl (.inl ⟨hw, wa⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    have a := near x xb A xa ax
    have e := near y yb E ye ey
    have l := lin he ha ne
    have c := card_union_le (B \ A) (B \ E)
    omega
  subst E
  have sub : B ⊆ A := by
    intro w wb
    by_contra wa
    obtain ⟨F, hf, wf, either⟩ := miss w wb x xb y yb xy
      (fun h => wa (h.symm ▸ xa)) (fun h => wa (h.symm ▸ ye))
    have fa := either.elim (ax F hf) (ey F hf)
    exact wa (fa ▸ wf)
  exact (eq_of_subset_of_card_le sub (size A ha).le).symm ▸ ha

variable [Fintype V] {k : ℕ}

private theorem full_replication (hk : 4 ≤ k) (hv : Fintype.card V = k * (k - 1) + 2)
    (C : Finset (Finset V)) (nc : C.card = Fintype.card V)
    (sz : ∀ B ∈ C, B.card = k)
    (lin : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (x : V) : (C.filter fun B => x ∈ B).card = k := by
  classical
  let r := fun y : V => (C.filter fun B => y ∈ B).card
  have bound (y : V) : r y ≤ k := by
    have h := card_le_univ ((packedGraph C id).neighborFinset y)
    rw [SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree C id k sz lin, hv] at h
    change (k - 1) * r y ≤ _ at h
    by_contra! big
    have b := Nat.mul_le_mul_left (k - 1) big
    rw [Nat.mul_succ, Nat.mul_comm (k - 1) k] at b
    omega
  have total : ∑ y, r y = ∑ _y : V, k := by
    calc
      _ = ∑ y, ∑ B ∈ C, if y ∈ B then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro y _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ _B ∈ C, k := by
        rw [sum_comm]
        apply sum_congr rfl
        intro B hb
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        simpa using sz B hb
      _ = _ := by simp [nc]
  exact (sum_eq_sum_iff_of_le (fun y _ => bound y)).mp total x (mem_univ _)

theorem unique_completion (hk : 4 ≤ k) (hv : Fintype.card V = k * (k - 1) + 2)
    (C D : Finset (Finset V)) (nc : C.card = Fintype.card V) (nd : D.card = Fintype.card V)
    (sc : ∀ B ∈ C, B.card = k) (sd : ∀ B ∈ D, B.card = k)
    (lc : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (ld : ∀ ⦃A B : Finset V⦄, A ∈ D → B ∈ D → A ≠ B → (A ∩ B).card ≤ 1)
    (few : (C \ D).card < k) : C = D := by
  classical
  apply eq_of_subset_of_card_le _ (by omega)
  intro B bc
  by_contra bd
  have bn := mem_sdiff.mpr ⟨bc, bd⟩
  let J := (C \ D).erase B
  let U := J.biUnion fun A => A ∩ B
  have small : U.card ≤ J.card := by
    calc
      _ ≤ ∑ A ∈ J, (A ∩ B).card := card_biUnion_le
      _ ≤ ∑ _A ∈ J, 1 := sum_le_sum fun A ha =>
        lc (mem_sdiff.mp (mem_of_mem_erase ha)).1 bc (mem_erase.mp ha).1
      _ = _ := by simp
  have two : 1 < (B \ U).card := by
    have h := card_le_card (show B ⊆ (B \ U) ∪ U from fun w hw => by
      by_cases wu : w ∈ U
      · exact mem_union_right _ wu
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hw, wu⟩))
    have := card_union_le (B \ U) U
    have n : J.card = (C \ D).card - 1 := card_erase_of_mem bn
    have := sc B bc
    omega
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp two
  have fresh (w : V) (hw : w ∈ B \ U) :
      ∃ A ∈ D \ C, w ∈ A ∧ ∀ E ∈ D \ C, w ∈ E → E = A := by
    let P := C.filter fun A => w ∈ A
    let Q := D.filter fun A => w ∈ A
    have pp : P \ Q = {B} := by
      ext A
      constructor
      · intro h
        obtain ⟨ap, aq⟩ := mem_sdiff.mp h
        obtain ⟨ac, wa⟩ := mem_filter.mp ap
        apply mem_singleton.mpr
        by_contra ab
        have ad : A ∉ D := fun d => aq (mem_filter.mpr ⟨d, wa⟩)
        exact (mem_sdiff.mp hw).2 (mem_biUnion.mpr
          ⟨A, mem_erase.mpr ⟨ab, mem_sdiff.mpr ⟨ac, ad⟩⟩, mem_inter.mpr ⟨wa, (mem_sdiff.mp hw).1⟩⟩)
      · intro h
        obtain rfl := mem_singleton.mp h
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨bc, (mem_sdiff.mp hw).1⟩,
          fun e => bd (mem_filter.mp e).1⟩
    have one : (Q \ P).card = 1 := by
      have p : P.card = k := full_replication hk hv C nc sc lc w
      have q : Q.card = k := full_replication hk hv D nd sd ld w
      have h := card_sdiff_add_card_inter P Q
      have g := card_sdiff_add_card_inter Q P
      rw [pp, card_singleton] at h
      rw [inter_comm Q P] at g
      omega
    obtain ⟨A, eq⟩ := card_eq_one.mp one
    obtain ⟨aq, ap⟩ := mem_sdiff.mp (show A ∈ Q \ P by rw [eq]; simp)
    obtain ⟨ad, wa⟩ := mem_filter.mp aq
    refine ⟨A, mem_sdiff.mpr ⟨ad, fun ac => ap (mem_filter.mpr ⟨ac, wa⟩)⟩, wa, ?_⟩
    intro E he we
    obtain ⟨ed, ec⟩ := mem_sdiff.mp he
    apply mem_singleton.mp
    rw [← eq]
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ed, we⟩, fun h => ec (mem_filter.mp h).1⟩
  have meet (w u v : V) (uv : u ≠ v) (wu : w ≠ u) (wv : w ≠ v) :
      (packedGraph D id).Adj w u ∨ (packedGraph D id).Adj w v := by
    let N := (packedGraph D id).neighborFinset w
    have n : Nᶜ.card = 2 := by
      unfold N
      rw [card_compl, SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree D id k sd ld]
      simp only [id_eq]
      rw [full_replication hk hv D nd sd ld w, hv, Nat.mul_comm (k - 1) k]
      omega
    by_contra! h
    have sub : ({w,u,v} : Finset V) ⊆ Nᶜ := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      apply mem_compl.mpr
      simp only [N, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact fun e => e.ne rfl
      · exact h.1
      · exact h.2
    have a := card_le_card sub
    rw [card_insert_of_notMem (by simp [wu,wv]), card_pair uv, n] at a
    omega
  have forced : B ∈ D \ C := by
    apply completion_rigidity B (D \ C) (by rw [sc B bc]; exact hk)
      (fun A ha => (sd A (mem_sdiff.mp ha).1).trans (sc B bc).symm)
      (fun _ _ ha he => ld (mem_sdiff.mp ha).1 (mem_sdiff.mp he).1)
      x y xy (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
    · intro w wb u ub v vb uv wu wv
      have liftEdge (t : V) (tb : t ∈ B) (wt : w ≠ t) (e : (packedGraph D id).Adj w t) :
          ∃ A ∈ D \ C, w ∈ A ∧ t ∈ A := by
        obtain ⟨A, ad, wa, ta⟩ := (packedGraph_adj_iff D id w t).mp e
        have at' : t ∈ A := mem_of_mem_erase ta
        have ac : A ∉ C := fun h => wt (card_le_one.mp (lc h bc (fun eq => bd (eq ▸ ad)))
          w (mem_inter.mpr ⟨wa, wb⟩) t (mem_inter.mpr ⟨at', tb⟩))
        exact ⟨A, mem_sdiff.mpr ⟨ad, ac⟩, wa, at'⟩
      rcases meet w u v uv wu wv with e | e
      · obtain ⟨A, ha, wa, ua⟩ := liftEdge u ub wu e
        exact ⟨A, ha, wa, .inl ua⟩
      · obtain ⟨A, ha, wa, va⟩ := liftEdge v vb wv e
        exact ⟨A, ha, wa, .inr va⟩
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      exact fresh w (hw.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy))
  exact bd (mem_sdiff.mp forced).1

end CPECCBridge
