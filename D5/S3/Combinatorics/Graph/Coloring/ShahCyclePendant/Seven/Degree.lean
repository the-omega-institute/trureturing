/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Degree
   generality: I
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Forcing the octagon with seven leaves at degree ten or eleven. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Graph
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingPath

/-! Forcing the octagon with seven leaves at degree ten or eleven. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
open D5.S3.Combinatorics.Graph.Coloring
open SimpleGraph Set YoshidaTargetRamsey
open D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
open scoped Classical
private theorem copy_of_cycle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (cycle : Fin 8 ↪ V) (hcycle : ∀ i : Fin 8, G.Adj (cycle i) (cycle (i + 1)))
    (leaves : Fin k ↪ V) (hleaves : ∀ j, G.Adj (cycle 0) (leaves j))
    (hdis : ∀ i j, cycle i ≠ leaves j) : octagonPendant k ⊑ G := by
  let f : Fin 8 ⊕ Fin k → V := Sum.elim cycle leaves
  have hinj : Function.Injective f := Sum.elim_injective.mpr ⟨cycle.injective, leaves.injective, hdis⟩
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      rcases h with h | h
      · subst j
        exact hcycle i
      · subst i
        exact (hcycle j).symm
    | inr j =>
      change i = 0 at h
      subst i
      exact hleaves j
  | inr i =>
    cases y with
    | inl j =>
      change j = 0 at h
      subst j
      exact (hleaves i).symm
    | inr j => exact h.elim

section Copies

variable {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}

private theorem copy_of_external_neighbors (f : Fin 8 ↪ V)
    (hf : ∀ i : Fin 8, G.Adj (f i) (f (i + 1))) (i : Fin 8)
    (h : k ≤ (G.neighborSet (f i) \ range f).ncard) : octagonPendant k ⊑ G := by
  obtain ⟨leaves, hleaves⟩ := vertices_in h
  let rotated : Fin 8 ↪ V :=
    ⟨fun j => f (i + j), fun _ _ he => add_left_cancel (f.injective he)⟩
  refine copy_of_cycle rotated (fun j => ?_) leaves (fun j => ?_) ?_
  · change G.Adj (f (i + j)) (f (i + (j + 1)))
    simpa only [add_assoc] using hf (i + j)
  · change G.Adj (f (i + 0)) (leaves j)
    simpa only [add_zero, mem_neighborSet] using (hleaves j).1
  · intro j k he
    exact (hleaves k).2 ⟨i + j, he⟩

private theorem copy_of_seven_path {v : V} (p : Fin 7 ↪ V) (hv : v ∉ range p)
    (hp : ∀ i : Fin 6, G.Adj (p i.castSucc) (p i.succ))
    (h₀ : G.Adj v (p 0)) (h₆ : G.Adj v (p 6))
    (hleaves : k ≤ (G.neighborSet v \ range p).ncard) : octagonPendant k ⊑ G := by
  let f : Fin 8 ↪ V := ⟨Fin.cons v p, Fin.cons_injective_of_injective hv p.injective⟩
  have hset : G.neighborSet v \ range f = G.neighborSet v \ range p := by
    change G.neighborSet v \ range (Fin.cons v p) = _
    rw [Fin.range_cons]
    ext x
    by_cases hx : x = v
    · subst x
      simp [mem_neighborSet]
    · simp [hx]
  refine copy_of_external_neighbors f (fun i => ?_) 0 ?_
  · fin_cases i
    exacts [h₀, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5, h₆.symm]
  · change k ≤ (G.neighborSet v \ range f).ncard
    rwa [hset]

end Copies

section FiniteNeighborhoods

open scoped Classical

variable {V : Type*}

private noncomputable def neighborsIn (G : SimpleGraph V) (x : V) (s : Finset V) :
    Finset V := s.filter (G.Adj x)

@[simp] private theorem mem_neighborsIn {G : SimpleGraph V} {x y : V} {s : Finset V} :
    y ∈ neighborsIn G x s ↔ y ∈ s ∧ G.Adj x y := Finset.mem_filter

private noncomputable def count (G : SimpleGraph V) (x : V) (s : Finset V) : ℕ :=
  (neighborsIn G x s).card

private theorem count_le_card (G : SimpleGraph V) (x : V) (s : Finset V) :
    count G x s ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)

private theorem count_add_one_le {G : SimpleGraph V} {x : V} {s : Finset V} (hx : x ∈ s) :
    count G x s + 1 ≤ s.card := by
  rw [← Finset.card_erase_add_one hx]
  exact Nat.add_le_add_right (Finset.card_le_card (by
    intro y hy
    exact Finset.mem_erase.mpr ⟨(mem_neighborsIn.mp hy).2.ne.symm, (mem_neighborsIn.mp hy).1⟩)) 1

private theorem count_union (G : SimpleGraph V) (x : V) {s t : Finset V}
    (h : Disjoint s t) : count G x (s ∪ t) = count G x s + count G x t := by
  unfold count neighborsIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem neighbors_partition [Fintype V] (G : SimpleGraph V) (x : V) :
    neighborsIn G x Finset.univ ∪ neighborsIn Gᶜ x Finset.univ = Finset.univ.erase x := by
  ext y
  by_cases he : x = y
  · subst y
    simp
  · simp [he, Ne.symm he, SimpleGraph.compl_adj, or_not]

private theorem neighbors_disjoint (G : SimpleGraph V) (x : V) (s : Finset V) :
    Disjoint (neighborsIn G x s) (neighborsIn Gᶜ x s) := by
  rw [Finset.disjoint_left]
  exact fun _ h h' => (mem_neighborsIn.mp h').2.2 (mem_neighborsIn.mp h).2

private theorem degree_sum_compl [Fintype V] (G : SimpleGraph V) (v : V) :
    count G v Finset.univ + count Gᶜ v Finset.univ + 1 = Fintype.card V := by
  have h := Finset.card_union_of_disjoint (neighbors_disjoint G v Finset.univ)
  rw [neighbors_partition G v] at h
  calc
    _ = (Finset.univ.erase v).card + 1 := congrArg (· + 1) h.symm
    _ = _ := (Finset.card_erase_add_one (Finset.mem_univ v)).trans Finset.card_univ

private theorem count_compl (G : SimpleGraph V) {x : V} {s : Finset V} (hx : x ∉ s) :
    count G x s + count Gᶜ x s = s.card := by
  unfold count
  rw [← Finset.card_union_of_disjoint (neighbors_disjoint G x s)]
  congr 1
  ext y
  by_cases hy : y ∈ s
  · have hxy : x ≠ y := fun h => hx (h ▸ hy)
    simp [hy, hxy, SimpleGraph.compl_adj, or_not]
  · simp [hy]

private theorem count_comm (G : SimpleGraph V) (s t : Finset V) :
    (∑ x ∈ s, count G x t) = ∑ y ∈ t, count G y s := by
  simp only [count, neighborsIn, Finset.card_filter]
  rw [Finset.sum_comm]
  congr 1
  funext y
  congr 1
  funext x
  rw [G.adj_comm (u := x) (v := y)]

private theorem sum_count_le (G : SimpleGraph V) {s t : Finset V} {n : ℕ}
    (h : ∀ x ∈ s, count G x t ≤ n) : (∑ x ∈ s, count G x t) ≤ s.card * n := by
  simpa using Finset.sum_le_sum h

private theorem pick_outside {s t : Finset V} (h : t.card < s.card) :
    ∃ x ∈ s, x ∉ t := by
  by_contra! hn
  exact h.not_ge (Finset.card_le_card hn)

private theorem card_le_of_list_mem (xs : List V) : xs.toFinset.card ≤ xs.length :=
  List.toFinset_card_le xs

private theorem pick_outside_list {s : Finset V} (xs : List V) (h : xs.length < s.card) :
    ∃ x ∈ s, x ∉ xs := by
  simpa using pick_outside (lt_of_le_of_lt (card_le_of_list_mem xs) h)

private def HasPathFive (G : SimpleGraph V) (s ends : Finset V) : Prop :=
  ∃ a ∈ ends, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s, ∃ e ∈ ends,
    [a, b, c, d, e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e

private theorem no_pathFive_sum_le {G : SimpleGraph V} {s : Finset V}
    (hpath : ¬ HasPathFive G s s) :
    (∑ x ∈ s, count G x s) ≤ s.card * 3 := by
  by_cases hs : ∀ x ∈ s, count G x s ≤ 3
  · exact sum_count_le G hs
  push Not at hs
  obtain ⟨v, hv, hv4⟩ := hs
  let A := neighborsIn G v s
  let B := (s.erase v) \ A
  have ha4 : 4 ≤ A.card := hv4
  have ha : A ⊆ s.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨(mem_neighborsIn.mp hx).2.ne.symm, (mem_neighborsIn.mp hx).1⟩
  have hab : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = s.erase v := Finset.union_sdiff_of_subset ha
  have hcards : A.card + B.card + 1 = s.card := by
    rw [← Finset.card_union_of_disjoint hab, hunion]
    have := Finset.card_erase_add_one hv
    omega
  have hinA {x : V} (hx : x ∈ A) : x ∈ s := (mem_neighborsIn.mp hx).1
  have hinB {x : V} (hx : x ∈ B) : x ∈ s.erase v := (Finset.mem_sdiff.mp hx).1
  have hnotA {x : V} (hx : x ∈ B) : x ∉ A := (Finset.mem_sdiff.mp hx).2
  have hdA {x : V} (hx : x ∈ A) : G.Adj v x := (mem_neighborsIn.mp hx).2
  have no_two {x y z : V} (hx : x ∈ A) (hy : y ∈ s.erase v) (hz : z ∈ s.erase v)
      (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) : False := by
    obtain ⟨w, hw, hn⟩ := pick_outside_list (s := A) [x, y, z] (by change 3 < A.card; omega)
    have hxv := (hdA hx).ne
    have hwv := (hdA hw).ne.symm
    have hyv := (Finset.mem_erase.mp hy).1
    have hzv := (Finset.mem_erase.mp hz).1
    have hnodup : [w, v, x, y, z].Nodup := by
      simp [List.nodup_cons, hwv, hn, hxv, Ne.symm hyv, Ne.symm hzv,
        hxy.ne, hxz, hyz.ne]
    exact hpath ⟨w, hinA hw, v, hv, x, hinA hx, y, (Finset.mem_erase.mp hy).2,
      z, (Finset.mem_erase.mp hz).2, hnodup, (hdA hw).symm, hdA hx, hxy, hyz⟩
  have hAA : ∀ x ∈ A, count G x A ≤ 1 := by
    intro x hx
    apply Finset.card_le_one.mpr
    intro y hy z hz
    rcases mem_neighborsIn.mp hy with ⟨hy, hxy⟩
    rcases mem_neighborsIn.mp hz with ⟨hz, hxz⟩
    by_contra hne
    exact no_two hy (ha hx) (ha hz) hxy.symm hxz hne
  have hBOne {x y : V} (hx : x ∈ B) (hy : y ∈ A) (hyx : G.Adj y x) :
      ∀ z ∈ s, G.Adj x z → z = y := by
    intro z hz hxz
    have hzv : z ≠ v := by
      rintro rfl
      exact hnotA hx (mem_neighborsIn.mpr ⟨(Finset.mem_erase.mp (hinB hx)).2, hxz.symm⟩)
    by_contra hne
    exact no_two hy (hinB hx) (Finset.mem_erase.mpr ⟨hzv, hz⟩) hyx hxz (Ne.symm hne)
  have hBA : ∀ x ∈ B, count G x A ≤ 1 := by
    intro x hx
    apply Finset.card_le_one.mpr
    intro y hy z hz
    rcases mem_neighborsIn.mp hy with ⟨hy, hxy⟩
    rcases mem_neighborsIn.mp hz with ⟨hz, hxz⟩
    exact (hBOne hx hy hxy.symm z (hinA hz) hxz).symm
  have hsUnion : insert v (A ∪ B) = s := by rw [hunion, Finset.insert_erase hv]
  have hsplit (x : V) : count G x s = count G x {v} + count G x A + count G x B := by
    rw [← hsUnion, ← Finset.singleton_union, count_union, count_union, Nat.add_assoc]
    · exact hab
    · simp [hunion]
  let T := B.filter (fun x => ∃ y ∈ A, G.Adj x y)
  let U := B \ T
  have hT : T ⊆ B := Finset.filter_subset _ _
  have hU : U ⊆ B := Finset.sdiff_subset
  have hBsub : B ⊆ s := fun _ hx => (Finset.mem_erase.mp (hinB hx)).2
  have hTdeg : ∀ x ∈ T, count G x s ≤ 1 := by
    intro x hx
    obtain ⟨hxB, y, hyA, hxy⟩ := Finset.mem_filter.mp hx
    apply Finset.card_le_one.mpr
    intro z hz w hw
    rcases mem_neighborsIn.mp hz with ⟨hz, hxz⟩
    rcases mem_neighborsIn.mp hw with ⟨hw, hxw⟩
    exact (hBOne hxB hyA hxy.symm z hz hxz).trans (hBOne hxB hyA hxy.symm w hw hxw).symm
  have hUdeg : ∀ x ∈ U, count G x s = count G x U := by
    intro x hx
    apply congrArg Finset.card
    apply Finset.Subset.antisymm ?_ (Finset.filter_subset_filter _ (hU.trans hBsub))
    intro z hz
    obtain ⟨hzs, hxz⟩ := mem_neighborsIn.mp hz
    obtain ⟨hxB, hxT⟩ := Finset.mem_sdiff.mp hx
    have hxno : ¬ ∃ y ∈ A, G.Adj x y := fun h => hxT (Finset.mem_filter.mpr ⟨hxB, h⟩)
    have hzv : z ≠ v := by
      rintro rfl
      exact hnotA hxB (mem_neighborsIn.mpr ⟨hBsub hxB, hxz.symm⟩)
    have hzA : z ∉ A := fun h => hxno ⟨z, h, hxz⟩
    have hzB : z ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, hzs⟩, hzA⟩
    have hzT : z ∉ T := by
      intro hh
      obtain ⟨_, y, hy, hzy⟩ := Finset.mem_filter.mp hh
      exact hnotA hxB ((hBOne hzB hy hzy.symm x (hBsub hxB) hxz.symm).symm ▸ hy)
    exact mem_neighborsIn.mpr ⟨Finset.mem_sdiff.mpr ⟨hzB, hzT⟩, hxz⟩
  have hpathU : ¬ HasPathFive G U U := by
    have hu := hU.trans hBsub
    rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, hp⟩
    exact hpath ⟨a, hu ha, b, hu hb, c, hu hc, d, hu hd, e, hu he, hp⟩
  have huSize : U.card < s.card := by
    have := Finset.card_le_card hU
    omega
  have hsumU := no_pathFive_sum_le hpathU
  have hsumT := sum_count_le G hTdeg
  have hsplitB : T ∪ U = B := Finset.union_sdiff_of_subset hT
  have hdisTU : Disjoint T U := Finset.disjoint_sdiff
  have hcardsTU := Finset.card_union_of_disjoint hdisTU
  rw [hsplitB] at hcardsTU
  have hsumB : (∑ x ∈ B, count G x s) ≤ T.card + U.card * 3 := by
    rw [← hsplitB, Finset.sum_union hdisTU]
    rw [Finset.sum_congr rfl hUdeg]
    omega
  have hsumA : (∑ x ∈ A, count G x s) ≤ A.card + A.card + T.card := by
    simp only [hsplit, Finset.sum_add_distrib]
    have h₁ := sum_count_le G (s := A) (fun x _ => count_le_card G x {v})
    simp only [Finset.card_singleton, mul_one] at h₁
    have h₂ := sum_count_le G hAA
    have h₃ := sum_count_le G (s := T) (fun x hx => hBA x (hT hx))
    rw [count_comm G A B, ← hsplitB, Finset.sum_union hdisTU]
    have hz : ∀ x ∈ U, count G x A = 0 := by
      intro x hx
      obtain ⟨hxB, hxT⟩ := Finset.mem_sdiff.mp hx
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro y hy
      obtain ⟨hyA, hxy⟩ := mem_neighborsIn.mp hy
      exact hxT (Finset.mem_filter.mpr ⟨hxB, y, hyA, hxy⟩)
    rw [Finset.sum_eq_zero hz]
    omega
  have hvnot : v ∉ A ∪ B := by simp [hunion]
  conv_lhs =>
    rw [← hsUnion, Finset.sum_insert hvnot, Finset.sum_union hab, hsUnion]
  change A.card + (_ + _) ≤ _
  omega
termination_by s.card
decreasing_by simpa only using huSize

private def IsFull (G : SimpleGraph V) (s : Finset V) (x : V) : Prop :=
  ∀ y ∈ s, x ≠ y → G.Adj x y

private theorem copy_of_path_between_neighbors {G : SimpleGraph V} [Finite V]
    {A B : Finset V} {v a b c d e x y : V}
    (hA : 9 ≤ A.card) (hAv : v ∉ A) (hBv : v ∉ B) (hAB : Disjoint A B)
    (hva : ∀ u ∈ A, G.Adj v u) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (he : e ∈ B)
    (hp : [a, b, c, d, e].Nodup) (hxa : G.Adj x a) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hey : G.Adj e y) :
    octagonPendant 7 ⊑ G := by
  have hsep {i j : V} (hi : i ∈ A) (hj : j ∈ B) : i ≠ j := by
    rintro rfl
    exact Finset.disjoint_left.mp hAB hi hj
  have hvA {i : V} (hi : i ∈ A) : v ≠ i := fun h => hAv (h ▸ hi)
  have hvB {i : V} (hi : i ∈ B) : v ≠ i := fun h => hBv (h ▸ hi)
  let f : Fin 8 → V := ![v, x, a, b, c, d, e, y]
  have hnodup : [v, x, a, b, c, d, e, y].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hp ⊢
    exact ⟨⟨hvA hx, hvB ha, hvB hb, hvB hc, hvB hd, hvB he, hvA hy⟩,
      ⟨hsep hx ha, hsep hx hb, hsep hx hc, hsep hx hd, hsep hx he, hxy⟩,
      ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, (hsep hy ha).symm⟩,
      ⟨hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, (hsep hy hb).symm⟩,
      ⟨hp.2.2.1.1, hp.2.2.1.2, (hsep hy hc).symm⟩,
      ⟨hp.2.2.2, (hsep hy hd).symm⟩, (hsep hy he).symm⟩
  have hf : f = [v, x, a, b, c, d, e, y].get := by
    funext i
    fin_cases i <;> rfl
  let cycle : Fin 8 ↪ V := ⟨f, hf ▸ List.nodup_iff_injective_get.mp hnodup⟩
  let leaves := A \ {x, y}
  have hs : 7 ≤ leaves.card := by
    have hsub : ({x, y} : Finset V) ⊆ A := by simp [Finset.insert_subset_iff, hx, hy]
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hxy] at h
    change leaves.card + 2 = A.card at h
    omega
  have hdis (i : Fin 8) : cycle i ∉ leaves := by
    intro h
    have hin := (Finset.mem_sdiff.mp h).1
    have hnot := (Finset.mem_sdiff.mp h).2
    fin_cases i
    exacts [hAv hin, hnot (by simp [cycle, f]), Finset.disjoint_left.mp hAB hin ha,
      Finset.disjoint_left.mp hAB hin hb, Finset.disjoint_left.mp hAB hin hc,
      Finset.disjoint_left.mp hAB hin hd, Finset.disjoint_left.mp hAB hin he, hnot (by simp [cycle, f])]
  have hsub : (↑leaves : Set V) ⊆ G.neighborSet (cycle 0) \ range cycle := by
    rintro u hu
    refine ⟨hva _ (Finset.mem_sdiff.mp hu).1, ?_⟩
    rintro ⟨i, rfl⟩
    exact hdis i hu
  refine copy_of_external_neighbors cycle (fun i => ?_) 0
    (by exact (by simpa using hs : 7 ≤ (↑leaves : Set V).ncard).trans (ncard_le_ncard hsub))
  · fin_cases i
    exacts [hva x hx, hxa, hab, hbc, hcd, hde, hey, (hva y hy).symm]
private theorem count_univ [Fintype V] (G : SimpleGraph V) (v : V) :
    count G v Finset.univ = (G.neighborSet v).ncard := by
  have h : (↑(neighborsIn G v Finset.univ) : Set V) = G.neighborSet v := by
    ext x
    simp [SimpleGraph.mem_neighborSet]
  rw [← h, Set.ncard_coe_finset]
  rfl

private theorem count_across_partition [Fintype V] {G : SimpleGraph V} {v b : V}
    (hb : b ∈ neighborsIn Gᶜ v Finset.univ) :
    count G b Finset.univ = count G b (neighborsIn G v Finset.univ) +
      count G b (neighborsIn Gᶜ v Finset.univ) := by
  rw [← count_union G b (neighbors_disjoint G v Finset.univ), neighbors_partition]
  have hv : ¬ G.Adj b v := fun h => (mem_neighborsIn.mp hb).2.2 h.symm
  have h : neighborsIn G b Finset.univ = neighborsIn G b (Finset.univ.erase v) := by
    ext x
    by_cases hx : x = v
    · subst x
      simp [hv]
    · simp [hx]
  unfold count
  rw [h]


private theorem attachments_force {G : SimpleGraph (Fin 21)} {v : Fin 21}
    (d : ℕ) (hd : d = 9 ∨ d = 10)
    (hcenter : count Gᶜ v Finset.univ = d)
    (hmin : ∀ x, d ≤ count G x Finset.univ)
    (hmax : ∀ x, count G x Finset.univ ≤ 20 - d)
    (hr : ¬ octagonPendant 7 ⊑ G) (hb : ¬ octagonPendant 7 ⊑ Gᶜ) :
    ¬ HasPathFive G (neighborsIn Gᶜ v Finset.univ) (neighborsIn Gᶜ v Finset.univ) := by
  let A := neighborsIn Gᶜ v Finset.univ
  let B := neighborsIn G v Finset.univ
  have hA : A.card = d := hcenter
  have hB : B.card = 20 - d := by
    have hh := degree_sum_compl G v
    rw [Fintype.card_fin, hcenter] at hh
    change count G v Finset.univ = 20 - d
    omega
  have hvA : v ∉ A := by simp [A]
  have hvB : v ∉ B := by simp [B]
  have hAB : Disjoint A B := (neighbors_disjoint G v Finset.univ).symm
  have hvred : ∀ x ∈ B, G.Adj v x := fun _ hx => (mem_neighborsIn.mp hx).2
  have hattach {a b c e f x y : Fin 21}
      (ha : a ∈ A) (hb' : b ∈ A) (hc : c ∈ A) (he : e ∈ A) (hf : f ∈ A)
      (hp : [a,b,c,e,f].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
      (hce : G.Adj c e) (hef : G.Adj e f)
      (hx : x ∈ neighborsIn G a B) (hy : y ∈ neighborsIn G f B) (hne : x ≠ y) : False :=
    hr (copy_of_path_between_neighbors (by omega) hvB hvA hAB.symm hvred
      (mem_neighborsIn.mp hx).1 (mem_neighborsIn.mp hy).1 hne ha hb' hc he hf hp
      (mem_neighborsIn.mp hx).2.symm hab hbc hce hef (mem_neighborsIn.mp hy).2)
  have htotal {x : Fin 21} (hx : x ∈ A) :
      count G x B + count G x A = count G x Finset.univ := (count_across_partition hx).symm
  have hone {x : Fin 21} (hx : x ∈ A) : (neighborsIn G x B).Nonempty := by
    have h := htotal hx
    have h' := count_add_one_le (G := G) hx
    exact Finset.card_pos.mp (by change 0 < count G x B; have := hmin x; omega)
  have hfull {x : Fin 21} (hx : x ∈ A) (hle : count G x B ≤ 1) : IsFull G A x := by
    intro y hy hne
    by_contra h
    have hs : neighborsIn G x A ⊆ (A.erase x).erase y := by
      intro z hz
      obtain ⟨hzA, hxz⟩ := mem_neighborsIn.mp hz
      exact Finset.mem_erase.mpr ⟨fun he => h (he ▸ hxz), Finset.mem_erase.mpr ⟨hxz.ne.symm, hzA⟩⟩
    have hle' := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hy⟩),
      Finset.card_erase_of_mem hx] at hle'
    change count G x A ≤ A.card - 1 - 1 at hle'
    have := hmin x
    have := htotal hx
    omega
  have hends {a b c e f : Fin 21}
      (ha : a ∈ A) (hb' : b ∈ A) (hc : c ∈ A) (he : e ∈ A) (hf : f ∈ A)
      (hp : [a,b,c,e,f].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
      (hce : G.Adj c e) (hef : G.Adj e f) :
      ∃ z ∈ B, neighborsIn G a B = {z} ∧ neighborsIn G f B = {z} := by
    obtain ⟨z, hz⟩ := hone hf
    have hza : ∀ x ∈ neighborsIn G a B, x = z := fun _ hx => by
      by_contra hne
      exact hattach ha hb' hc he hf hp hab hbc hce hef hx hz hne
    obtain ⟨x, hx⟩ := hone ha
    have hza' : z ∈ neighborsIn G a B := hza x hx ▸ hx
    have hzf : ∀ y ∈ neighborsIn G f B, y = z := fun _ hy => by
      by_contra hne
      exact hattach ha hb' hc he hf hp hab hbc hce hef hza' hy (Ne.symm hne)
    refine ⟨z, (mem_neighborsIn.mp hz).1, ?_, ?_⟩
    · ext w
      simp only [Finset.mem_singleton]
      exact ⟨hza w, fun h => h.symm ▸ hza'⟩
    · ext w
      simp only [Finset.mem_singleton]
      exact ⟨hzf w, fun h => h.symm ▸ hz⟩
  rintro ⟨a, ha, b, hb', c, hc, e, he, f, hf, hp, hab, hbc, hce, hef⟩
  obtain ⟨z, hzB, hza, hzf⟩ := hends ha hb' hc he hf hp hab hbc hce hef
  have haf : a ≠ f := by
    intro hh
    exact (List.nodup_cons.mp hp).1 (by simp [hh])
  have hau := hfull ha (by change (neighborsIn G a B).card ≤ 1; simp [hza])
  have hfu := hfull hf (by change (neighborsIn G f B).card ≤ 1; simp [hzf])
  have hcommon : ∀ x ∈ A, neighborsIn G x B = {z} := by
    intro x hx
    by_cases hxa : x = a
    · simpa [hxa] using hza
    by_cases hxf : x = f
    · simpa [hxf] using hzf
    obtain ⟨y, hy, hny⟩ := pick_outside_list (s := A) [x, a, f] (by simp; omega)
    obtain ⟨w, hw, hnw⟩ := pick_outside_list (s := A) [x, a, f, y] (by simp; omega)
    simp at hny hnw
    have hpath : [x, a, y, f, w].Nodup := by
      simp [List.nodup_cons, hxa, Ne.symm hny.1, hxf, Ne.symm hnw.1, Ne.symm hny.2.1,
        haf, Ne.symm hnw.2.1, hny.2.2, Ne.symm hnw.2.2.2, Ne.symm hnw.2.2.1]
    obtain ⟨_, _, hxone, _⟩ := hends hx ha hy hf hw hpath
      (hau x hx (Ne.symm hxa)).symm (hau y hy (Ne.symm hny.2.1))
      (hfu y hy (Ne.symm hny.2.2)).symm (hfu w hw (Ne.symm hnw.2.2.1))
    have hxu := hfull hx (by change (neighborsIn G x B).card ≤ 1; simp [hxone])
    have hpath' : [x, y, f, w, a].Nodup := by
      simp [List.nodup_cons, hxa, Ne.symm hny.1, hxf, Ne.symm hnw.1, hny.2.1,
        Ne.symm haf, hnw.2.1, hny.2.2, Ne.symm hnw.2.2.2, Ne.symm hnw.2.2.1]
    obtain ⟨z', _, hxx, haa⟩ := hends hx hy hf hw ha hpath'
      (hxu y hy (Ne.symm hny.1)) (hfu y hy (Ne.symm hny.2.2)).symm
      (hfu w hw (Ne.symm hnw.2.2.1)) (hau w hw (Ne.symm hnw.2.1)).symm
    have hzz : z' = z := by simpa using haa.symm.trans hza
    simpa [hzz] using hxx
  have hAz : ∀ x ∈ A, G.Adj z x := by
    intro x hx
    have hz : z ∈ neighborsIn G x B := by rw [hcommon x hx]; simp
    exact (mem_neighborsIn.mp hz).2.symm
  rcases hd with hd | hd
  · let A' := (↑A : Set (Fin 21))
    let B' := (↑(B.erase z) : Set (Fin 21))
    have hB' : B'.ncard = 10 := by
      dsimp [B']; rw [ncard_coe_finset, Finset.card_erase_of_mem hzB]; omega
    obtain ⟨p, hp⟩ := vertices_in (s := A') (k := 4) (by dsimp [A']; rw [ncard_coe_finset]; omega)
    obtain ⟨q, hq⟩ := vertices_in (s := B') (k := 4) (by omega)
    have hdis : Disjoint (range p) (range q) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Finset.disjoint_left.mp hAB (hp i) (Finset.mem_of_mem_erase (hj ▸ hq j))
    have hBlue (x : Fin 21) (hx : x ∈ A') (y : Fin 21) (hy : y ∈ B') : Gᶜ.Adj x y := by
      refine ⟨fun e => Finset.disjoint_left.mp hAB hx (e.symm ▸ Finset.mem_of_mem_erase hy), ?_⟩
      intro hG
      have hy' : y ∈ neighborsIn G x B := mem_neighborsIn.mpr ⟨Finset.mem_of_mem_erase hy, hG⟩
      rw [hcommon x hx, Finset.mem_singleton] at hy'
      exact (Finset.mem_erase.mp hy).1 hy'
    let alt : Fin 8 ≃ Fin 4 ⊕ Fin 4 :=
      Equiv.ofBijective (![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2,
        Sum.inl 3, Sum.inr 3]) (by decide)
    let cycle : Fin 8 ↪ Fin 21 :=
      alt.toEmbedding.trans ⟨Sum.elim p q, Sum.elim_injective.mpr ⟨p.injective, q.injective,
        fun i j h => Set.disjoint_left.mp hdis ⟨i,rfl⟩ ⟨j,h.symm⟩⟩⟩
    have hcycle (i : Fin 8) : Gᶜ.Adj (cycle i) (cycle (i + 1)) := by
      have hh (i j : Fin 4) := hBlue (p i) (hp i) (q j) (hq j)
      fin_cases i
      exacts [hh 0 0, (hh 1 0).symm, hh 1 1, (hh 2 1).symm, hh 2 2, (hh 3 2).symm,
        hh 3 3, (hh 0 3).symm]
    apply hb
    apply copy_of_external_neighbors cycle hcycle 0
    have hsub : insert v (B' \ range q) ⊆ Gᶜ.neighborSet (cycle 0) \ range cycle := by
      have hrange : range cycle = range p ∪ range q := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          cases h : alt i with
          | inl j => exact Or.inl ⟨j, by simp [cycle, h]⟩
          | inr j => exact Or.inr ⟨j, by simp [cycle, h]⟩
        · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨alt.symm (.inl i), by simp [cycle]⟩
          · exact ⟨alt.symm (.inr j), by simp [cycle]⟩
      rw [hrange]
      intro y hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact ⟨(mem_neighborsIn.mp (hp 0)).2.symm, fun h => h.elim
          (fun ⟨i, hi⟩ => hvA (hi ▸ hp i))
          (fun ⟨i, hi⟩ => hvB (hi ▸ Finset.mem_of_mem_erase (hq i)))⟩
      · exact ⟨hBlue _ (hp 0) _ hy.1, fun h => h.elim
          (fun ⟨i, hi⟩ => Finset.disjoint_left.mp hAB (hi ▸ hp i) (Finset.mem_of_mem_erase hy.1)) hy.2⟩
    have hcard := ncard_le_ncard hsub
    rw [ncard_insert_of_notMem (fun hv => hvB (Finset.mem_of_mem_erase hv.1)),
      ncard_sdiff (range_subset_iff.mpr hq), hB', ncard_range_of_injective q.injective, Nat.card_fin] at hcard
    omega
  · have hsub : insert v A ⊆ neighborsIn G z Finset.univ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [ (hvred z hzB).symm ]
      · simp [hAz x hx]
    have hd' := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvA] at hd'
    have := hmax z
    change A.card + 1 ≤ count G z Finset.univ at hd'
    omega

private theorem no_crossingPath_of_avoid {G : SimpleGraph (Fin 21)} {v : Fin 21}
    (hv : 11 ≤ count G v Finset.univ) (hr : ¬ octagonPendant 7 ⊑ G) :
    ¬ CrossingPath G (neighborsIn Gᶜ v Finset.univ) (neighborsIn G v Finset.univ) := by
  let A := neighborsIn Gᶜ v Finset.univ
  let B := neighborsIn G v Finset.univ
  rintro ⟨a,b,ha,hb,hpath⟩
  have hAB : Disjoint A B := (neighbors_disjoint G v Finset.univ).symm
  let e : Fin 7 ≃ Fin 4 ⊕ Fin 3 :=
    Equiv.ofBijective (![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1,
      Sum.inl 2, Sum.inr 2, Sum.inl 3]) (by decide)
  let p : Fin 7 ↪ Fin 21 :=
    e.toEmbedding.trans ⟨Sum.elim b a, Sum.elim_injective.mpr ⟨b.injective,a.injective,
      fun i j h => Finset.disjoint_left.mp hAB (ha j) (h ▸ hb i)⟩⟩
  have hpr : range p = range b ∪ range a := by
    rw [show range p = range (Sum.elim b a) from e.surjective.range_comp _]
    ext x
    constructor
    · rintro ⟨i | j,rfl⟩
      exacts [Or.inl ⟨i,rfl⟩,Or.inr ⟨j,rfl⟩]
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      exacts [⟨Sum.inl i,rfl⟩,⟨Sum.inr j,rfl⟩]
  have hpv : v ∉ range p := by
    rw [hpr]
    rintro (⟨i,hi⟩ | ⟨j,hj⟩)
    · have : v ∈ B := hi ▸ hb i
      exact G.irrefl (mem_neighborsIn.mp this).2
    · have : v ∈ A := hj ▸ ha j
      exact Gᶜ.irrefl (mem_neighborsIn.mp this).2
  apply hr
  refine copy_of_seven_path p hpv (fun i => ?_) (mem_neighborsIn.mp (hb 0)).2
    (mem_neighborsIn.mp (hb 3)).2 ?_
  · fin_cases i
    exacts [(hpath 0).1,(hpath 0).2,(hpath 1).1,(hpath 1).2,(hpath 2).1,(hpath 2).2]
  · have hsubset : (↑B : Set (Fin 21)) \ range b ⊆ G.neighborSet v \ range p := by
      rw [hpr]
      rintro x ⟨hx,hnb⟩
      exact ⟨(mem_neighborsIn.mp hx).2,fun h => h.elim hnb
        (fun ⟨j,hj⟩ => Finset.disjoint_left.mp hAB (hj ▸ ha j) hx)⟩
    have hle := ncard_le_ncard hsubset
    rw [ncard_sdiff (range_subset_iff.mpr hb), ncard_coe_finset,
      ncard_range_of_injective b.injective,Nat.card_fin] at hle
    change B.card - 4 ≤ _ at hle
    change 11 ≤ B.card at hv
    omega

theorem copy_of_degree_eleven {G : SimpleGraph (Fin 21)} {v : Fin 21}
    (hV : count G v Finset.univ = 11)
    (hmin : ∀ x, 9 ≤ count G x Finset.univ)
    (hmax : ∀ x, count G x Finset.univ ≤ 11) :
    octagonPendant 7 ⊑ G ∨ octagonPendant 7 ⊑ Gᶜ := by
  by_contra h
  have hr := fun hred => h (Or.inl hred)
  have hb := fun hblue => h (Or.inr hblue)
  let A := neighborsIn Gᶜ v Finset.univ
  let B := neighborsIn G v Finset.univ
  have hA : A.card = 9 := by
    have he := degree_sum_compl G v
    rw [Fintype.card_fin, hV] at he
    change count Gᶜ v Finset.univ = 9
    omega
  have hB : B.card = 11 := hV
  have hpath := attachments_force 9 (Or.inl rfl) hA hmin hmax hr hb
  have hsum := no_pathFive_sum_le hpath
  have hcross := crossingEdges_add_six_le_of_no_path
    (show 2 ≤ A.card by omega) (show 3 ≤ B.card by omega)
    (no_crossingPath_of_avoid (by omega : 11 ≤ count G v Finset.univ) hr)
  change (∑ x ∈ A, count G x A) ≤ A.card * 3 at hsum
  change (∑ x ∈ A, count G x B) + 6 ≤ 3 * A.card + 2 * B.card at hcross
  have hminsum : A.card * 9 ≤ (∑ x ∈ A, count G x B) + (∑ x ∈ A, count G x A) := by
    rw [← Finset.sum_add_distrib]
    calc
      A.card * 9 = ∑ _ ∈ A, 9 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => (hmin x).trans_eq (count_across_partition hx))
  omega

theorem balanced_forces_twenty_one (R : SimpleGraph (Fin 21))
    (hR : ∀ v, (R.neighborSet v).ncard = 10) :
    ∃ b, octagonPendant 7 ⊑ colorGraph R b := by
  by_contra h
  have havoid (b : Bool) : ¬ octagonPendant 7 ⊑ colorGraph R b := fun hb => h ⟨b, hb⟩
  have hred : ∀ v, count R v Finset.univ = 10 := fun v => (count_univ R v).trans (hR v)
  have hblue : ∀ v, count Rᶜ v Finset.univ = 10 := by
    intro v
    have hc := degree_sum_compl R v
    rw [hred v, Fintype.card_fin] at hc
    omega
  let v : Fin 21 := 0
  let A := neighborsIn R v Finset.univ
  let B := neighborsIn Rᶜ v Finset.univ
  have hA : A.card = 10 := hred v
  have hB : B.card = 10 := hblue v
  have hAB := neighbors_disjoint R v Finset.univ
  have hredsum := no_pathFive_sum_le
    (attachments_force 10 (Or.inr rfl) (hblue v) (fun w => (hred w).ge)
      (fun w => (hred w).le) (havoid true) (havoid false))
  have hbluesum := no_pathFive_sum_le
    (attachments_force (G := Rᶜ) 10 (Or.inr rfl) (by simpa using hred v)
      (fun w => (hblue w).ge) (fun w => (hblue w).le) (havoid false)
      (by simpa [colorGraph] using havoid true))
  change (∑ x ∈ B, count R x B) ≤ B.card * 3 at hredsum
  rw [compl_compl] at hbluesum
  change (∑ x ∈ A, count Rᶜ x A) ≤ A.card * 3 at hbluesum
  have hr : (∑ x ∈ B, count R x A) + (∑ x ∈ B, count R x B) = 100 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ B, 10 := Finset.sum_congr rfl (fun x hx =>
        (count_across_partition hx).symm.trans (hred x))
      _ = 100 := by simp [hB]
  have hb : (∑ x ∈ A, count Rᶜ x B) + (∑ x ∈ A, count Rᶜ x A) = 100 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ A, 10 := Finset.sum_congr rfl (fun x hx => by
        have hx' : x ∈ neighborsIn Rᶜᶜ v Finset.univ := by simpa only [compl_compl] using hx
        simpa only [compl_compl] using (count_across_partition hx').symm.trans (hblue x))
      _ = 100 := by simp [hA]
  have hcross : (∑ x ∈ B, count R x A) + (∑ x ∈ A, count Rᶜ x B) = 100 := by
    rw [count_comm R B A, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ A, 10 := Finset.sum_congr rfl (fun x hx =>
        (count_compl R (fun h => Finset.disjoint_left.mp hAB hx h)).trans hB)
      _ = 100 := by simp [hA]
  omega

theorem forces_twenty_one_of_high_degree
    (high : ∀ {R : SimpleGraph (Fin 21)} {v : Fin 21}, 12 ≤ (R.neighborSet v).ncard →
      octagonPendant 7 ⊑ R ∨ octagonPendant 7 ⊑ Rᶜ) :
    OrdinaryForces (octagonPendant 7) 21 := by
  intro R
  by_cases hred : ∃ v, 12 ≤ count R v Finset.univ
  · obtain ⟨v, hv⟩ := hred
    rw [count_univ] at hv
    exact (high hv).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  by_cases hblue : ∃ v, 12 ≤ count Rᶜ v Finset.univ
  · obtain ⟨v, hv⟩ := hblue
    rw [count_univ] at hv
    exact (high hv).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,by simpa [colorGraph] using h⟩)
  have hbounds (v : Fin 21) : (9 ≤ count R v Finset.univ ∧ count R v Finset.univ ≤ 11) ∧
      (9 ≤ count Rᶜ v Finset.univ ∧ count Rᶜ v Finset.univ ≤ 11) := by
    have hr : ¬ 12 ≤ count R v Finset.univ := fun h => hred ⟨v,h⟩
    have hb : ¬ 12 ≤ count Rᶜ v Finset.univ := fun h => hblue ⟨v,h⟩
    have hx := degree_sum_compl R v
    rw [Fintype.card_fin] at hx
    omega
  by_cases hbal : ∀ v, count R v Finset.univ = 10
  · apply balanced_forces_twenty_one
    intro v
    rw [← count_univ]
    exact hbal v
  push Not at hbal
  obtain ⟨v,hv⟩ := hbal
  by_cases hs : count R v Finset.univ = 11
  · exact (copy_of_degree_eleven hs (fun w => (hbounds w).1.1) (fun w => (hbounds w).1.2)).elim
      (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  have hb : count Rᶜ v Finset.univ = 11 := by
    have hx := degree_sum_compl R v
    rw [Fintype.card_fin] at hx
    obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := hbounds v
    omega
  exact (copy_of_degree_eleven hb (fun w => (hbounds w).2.1) (fun w => (hbounds w).2.2)).elim
    (fun h => ⟨false,h⟩) (fun h => ⟨true,by simpa [colorGraph] using h⟩)


end FiniteNeighborhoods
end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
