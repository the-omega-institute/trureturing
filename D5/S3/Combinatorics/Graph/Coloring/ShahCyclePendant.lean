/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lower and balanced forcing bounds for an octagon with five pendant edges. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey

/-! The case \(n=8, k=5\) of Shah's Question 6.1
(https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1).
The lower coloring is Low and Kapbasov, Theorem 3.6
(https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf#page=8). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open SimpleGraph YoshidaTargetRamsey

private def edges : Fin 13 → Fin 13 × Fin 13 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0),
    (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)]

/-- An eight-cycle on vertices 0 through 7, with five leaves attached to vertex 0. -/
def target : SimpleGraph (Fin 13) where
  Adj x y := ∃ i, s((edges i).1, (edges i).2) = s(x, y)
  symm.symm _ _ := fun ⟨i, h⟩ => ⟨i, h.trans (Sym2.eq_swap)⟩
  loopless.irrefl _ := by
    rintro ⟨i, h⟩
    have hne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    all_goals exact hne i (h₁.trans h₂.symm)

private theorem edge_adj (i : Fin 13) : target.Adj (edges i).1 (edges i).2 := ⟨i, rfl⟩

private def half (v : Fin 16) : Bool := decide (v.val < 8)

private def lowerColoring : SimpleGraph (Fin 16) where
  Adj x y := x ≠ y ∧ half x = half y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private theorem half_card (b : Bool) : Fintype.card {v : Fin 16 // half v = b} = 8 := by
  cases b <;> decide

private theorem no_copy_lower (b : Bool) : ¬ target ⊑ colorGraph lowerColoring b := by
  rintro ⟨f⟩
  cases b with
  | true =>
    have he (i : Fin 13) : half (f (edges i).1) = half (f (edges i).2) :=
      (f.toHom.map_adj (edge_adj i)).2
    have h01 : half (f 0) = half (f 1) := he 0
    have h02 := h01.trans (show half (f 1) = half (f 2) from he 1)
    have h03 := h02.trans (show half (f 2) = half (f 3) from he 2)
    have h04 := h03.trans (show half (f 3) = half (f 4) from he 3)
    have h05 := h04.trans (show half (f 4) = half (f 5) from he 4)
    have h06 := h05.trans (show half (f 5) = half (f 6) from he 5)
    have h07 := h06.trans (show half (f 6) = half (f 7) from he 6)
    have hs (i : Fin 13) : half (f i) = half (f 0) := by
      fin_cases i
      exacts [rfl, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h06.symm, h07.symm,
        (he 8).symm, (he 9).symm, (he 10).symm, (he 11).symm, (he 12).symm]
    have hc := Fintype.card_le_of_injective (fun i => (⟨f i, hs i⟩ : {v // half v = half (f 0)}))
      (fun _ _ h => f.injective (congrArg Subtype.val h))
    rw [Fintype.card_fin, half_card] at hc
    omega
  | false =>
    have he (i : Fin 13) : half (f (edges i).1) ≠ half (f (edges i).2) := by
      have h := f.toHom.map_adj (edge_adj i)
      exact fun hh => h.2 ⟨h.1, hh⟩
    have h12 : half (f 1) ≠ half (f 2) := he 1
    have h23 : half (f 2) ≠ half (f 3) := he 2
    have h34 : half (f 3) ≠ half (f 4) := he 3
    have h45 : half (f 4) ≠ half (f 5) := he 4
    have h56 : half (f 5) ≠ half (f 6) := he 5
    have h67 : half (f 6) ≠ half (f 7) := he 6
    have h01 : half (f 0) ≠ half (f 1) := he 0
    let opposite : Fin 9 → Fin 13 := ![1, 3, 5, 7, 8, 9, 10, 11, 12]
    have hopposite : Function.Injective opposite := by decide
    have hs (i : Fin 9) : half (f (opposite i)) = !half (f 0) := by
      have h1 : half (f 1) = !half (f 0) := by grind
      have h3 : half (f 3) = !half (f 0) := by grind
      have h5 : half (f 5) = !half (f 0) := by grind
      have h7 : half (f 7) = !half (f 0) := by grind
      have hl (i : Fin 13) (h : half (f 0) ≠ half (f i)) :
          half (f i) = !half (f 0) := by grind
      fin_cases i
      exacts [h1, h3, h5, h7, hl 8 (he 8), hl 9 (he 9), hl 10 (he 10),
        hl 11 (he 11), hl 12 (he 12)]
    have hc := Fintype.card_le_of_injective
      (fun i => (⟨f (opposite i), hs i⟩ : {v // half v = !half (f 0)}))
      (fun _ _ h => hopposite (f.injective (congrArg Subtype.val h)))
    rw [Fintype.card_fin, half_card] at hc
    omega

/-- Two red eight-cliques with blue cross edges avoid the target, as do their restrictions. -/
theorem not_ordinaryForces_of_le_sixteen {n : ℕ} (hn : n ≤ 16) : ¬ OrdinaryForces target n := by
  intro h
  let e := Fin.castLEEmb hn
  obtain ⟨b, ⟨f⟩⟩ := h (lowerColoring.comap e)
  apply no_copy_lower b
  refine ⟨⟨⟨fun i => e (f i), ?_⟩, e.injective.comp f.injective⟩⟩
  intro i j hij
  have h' := f.toHom.map_adj hij
  cases b
  · exact ⟨e.injective.ne h'.1, h'.2⟩
  · exact h'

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
    (hsize : s.card = 8) (hpath : ¬ HasPathFive G s s) :
    (∑ x ∈ s, count G x s) ≤ 24 := by
  by_cases hs : ∀ x ∈ s, count G x s ≤ 3
  · simpa [hsize] using sum_count_le G hs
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
  have hcards : A.card + B.card = 7 := by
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
  have hB : ∀ x ∈ B, count G x s ≤ 2 := by
    intro x hx
    by_cases h : ∃ y ∈ A, G.Adj x y
    · obtain ⟨y, hy, hxy⟩ := h
      refine le_trans (Finset.card_le_one.mpr ?_) (by decide)
      intro z hz w hw
      rcases mem_neighborsIn.mp hz with ⟨hz, hxz⟩
      rcases mem_neighborsIn.mp hw with ⟨hw, hxw⟩
      exact (hBOne hx hy hxy.symm z hz hxz).trans (hBOne hx hy hxy.symm w hw hxw).symm
    · have hsub : neighborsIn G x s ⊆ neighborsIn G x B := by
        intro y hy
        rcases mem_neighborsIn.mp hy with ⟨hy, hxy⟩
        have hyv : y ≠ v := by
          rintro rfl
          exact hnotA hx (mem_neighborsIn.mpr ⟨(Finset.mem_erase.mp (hinB hx)).2, hxy.symm⟩)
        exact mem_neighborsIn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩,
          fun hyA => h ⟨y, hyA, hxy⟩⟩, hxy⟩
      have hle := Finset.card_le_card hsub
      have hlt := count_add_one_le (G := G) hx
      change count G x s ≤ count G x B at hle
      omega
  have hsUnion : insert v (A ∪ B) = s := by rw [hunion, Finset.insert_erase hv]
  have hsplit (x : V) : count G x s = count G x {v} + count G x A + count G x B := by
    rw [← hsUnion, ← Finset.singleton_union, count_union, count_union, Nat.add_assoc]
    · exact hab
    · simp [hunion]
  have hA : (∑ x ∈ A, count G x s) ≤ A.card + A.card + B.card := by
    simp only [hsplit, Finset.sum_add_distrib]
    have h₁ := sum_count_le G (s := A) (fun x _ => count_le_card G x {v})
    simp only [Finset.card_singleton, mul_one] at h₁
    have h₂ := sum_count_le G hAA
    have h₃ := sum_count_le G hBA
    rw [← count_comm] at h₃
    omega
  have hsumB := sum_count_le G hB
  have hvnot : v ∉ A ∪ B := by simp [hunion]
  conv_lhs =>
    rw [← hsUnion, Finset.sum_insert hvnot, Finset.sum_union hab, hsUnion]
  change A.card + (_ + _) ≤ _
  omega

private def IsFull (G : SimpleGraph V) (s : Finset V) (x : V) : Prop :=
  ∀ y ∈ s, x ≠ y → G.Adj x y

private noncomputable def nonFull (G : SimpleGraph V) (s : Finset V) : Finset V :=
  s.filter fun x => ¬ IsFull G s x

private theorem nonFull_count_le {G : SimpleGraph V} {s : Finset V} {x : V}
    (hx : x ∈ nonFull G s) : count G x s + 2 ≤ s.card := by
  obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
  unfold IsFull at h
  push Not at h
  obtain ⟨y, hy, hxy, hnot⟩ := h
  have hsub : neighborsIn G x s ⊆ (s.erase x).erase y := by
    intro z hz
    rcases mem_neighborsIn.mp hz with ⟨hz, hxz⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hxz.ne.symm, hz⟩⟩
    rintro rfl
    exact hnot hxz
  have hc := Finset.card_le_card hsub
  have h₁ := Finset.card_erase_add_one hx
  have h₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
  change count G x s ≤ _ at hc
  omega

/-- If a noncomplete eight-vertex graph has no five-vertex path between
non-full vertices, its internal degree sum is at most 26. -/
private theorem noncomplete_sum_le {G : SimpleGraph V} {s : Finset V} (hs : s.card = 8)
    (hnc : ¬ ∀ x ∈ s, IsFull G s x) (hpath : ¬ HasPathFive G s (nonFull G s)) :
    (∑ x ∈ s, count G x s) ≤ 26 := by
  let F := s.filter (IsFull G s)
  let N := nonFull G s
  have hN {x : V} (h : x ∈ N) : x ∈ s := (Finset.mem_filter.mp h).1
  have hF {x : V} (h : x ∈ F) : x ∈ s := (Finset.mem_filter.mp h).1
  have hsep {x y : V} (hx : x ∈ F) (hy : y ∈ N) : x ≠ y := by
    rintro rfl
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have adj {x y : V} (hx : x ∈ F) (hy : y ∈ s) (hne : x ≠ y) : G.Adj x y :=
    (Finset.mem_filter.mp hx).2 y hy hne
  have hadj {x y : V} (hx : x ∈ F) (hy : y ∈ N) : G.Adj x y :=
    adj hx (hN hy) (hsep hx hy)
  have hdis : Disjoint F N := Finset.disjoint_left.mpr (fun _ hx hy => hsep hx hy rfl)
  have hcover : F ∪ N = s := by
    ext x
    by_cases h : IsFull G s x <;> simp [F, N, nonFull, h]
  have hcard : F.card + N.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdis, hcover, hs]
  have hTwo : 2 ≤ N.card := by
    unfold IsFull at hnc
    push Not at hnc
    obtain ⟨x, hx, y, hy, hne, hxy⟩ := hnc
    have hxN : x ∈ N := Finset.mem_filter.mpr ⟨hx, fun h => hxy (h y hy hne)⟩
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hy, fun h => hxy (h x hx hne.symm).symm⟩
    exact Finset.one_lt_card.mpr ⟨x, hxN, y, hyN, hne⟩
  by_cases hthree : 3 ≤ F.card
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hTwo
    obtain ⟨a, ha, _⟩ := pick_outside_list (s := F) ([] : List V) (by change 0 < F.card; omega)
    obtain ⟨b, hbF, hbne⟩ := pick_outside_list (s := F) [a] (by simp; omega)
    obtain ⟨c, hc, hcne⟩ := pick_outside_list (s := F) [a, b] (by simp; omega)
    have hab : a ≠ b := by simpa [eq_comm] using hbne
    have hac : a ≠ c := by
      intro h
      apply hcne
      simp [h]
    have hbc : b ≠ c := by
      intro h
      apply hcne
      simp [h]
    have hnodup : [x, a, b, c, y].Nodup := by
      simp [List.nodup_cons, (hsep ha hx).symm, (hsep hbF hx).symm, (hsep hc hx).symm,
        hxy, hab, hac, hbc, hsep ha hy, hsep hbF hy, hsep hc hy]
    exact (hpath ⟨x, hx, a, hF ha, b, hF hbF, c, hF hc, y, hy, hnodup,
      (hadj ha hx).symm, adj ha (hF hbF) hab, adj hbF (hF hc) hbc, hadj hc hy⟩).elim
  by_cases htwo : 2 ≤ F.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
    have hNoEdge {x y : V} (hx : x ∈ N) (hy : y ∈ N) (hxy : G.Adj x y) : False := by
      obtain ⟨z, hz, hznot⟩ := pick_outside_list (s := N) [x, y] (by simp; omega)
      have hnodup : [x, y, a, b, z].Nodup := by
        simp at hznot
        simp [List.nodup_cons, hxy.ne, (hsep ha hx).symm, (hsep hb hx).symm,
          (hsep ha hy).symm, (hsep hb hy).symm, Ne.symm hznot.1, Ne.symm hznot.2,
          hab, hsep ha hz, hsep hb hz]
      exact hpath ⟨x, hx, y, hN hy, a, hF ha, b, hF hb, z, hz, hnodup, hxy,
        (hadj ha hy).symm, adj ha (hF hb) hab, hadj hb hz⟩
    have hNBound : ∀ x ∈ N, count G x N ≤ 0 := by
      intro x hx
      exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
        (fun _ hy => hNoEdge hx (mem_neighborsIn.mp hy).1 (mem_neighborsIn.mp hy).2)))
    have hFBound : ∀ x ∈ F, count G x s ≤ 7 := by
      intro x hx
      have := count_add_one_le (G := G) (hF hx)
      omega
    have hNF : ∀ x ∈ N, count G x s ≤ 2 := by
      intro x hx
      have := hNBound x hx
      have := count_le_card G x F
      have hh : count G x s = count G x F + count G x N := by
        rw [← hcover, count_union G x hdis]
      omega
    have h₁ := sum_count_le G hFBound
    have h₂ := sum_count_le G hNF
    conv_lhs => rw [← hcover, Finset.sum_union hdis, hcover]
    omega
  by_cases hzero : F.card = 0
  · have hEq : N = s := by
      simpa [Finset.card_eq_zero.mp hzero] using hcover
    change ¬ HasPathFive G s N at hpath
    rw [hEq] at hpath
    exact (no_pathFive_sum_le hs hpath).trans (by decide)
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    have hNBound : ∀ x ∈ N, count G x N ≤ 1 := by
      intro x hx
      apply Finset.card_le_one.mpr
      intro y hy z hz
      rcases mem_neighborsIn.mp hy with ⟨hy, hxy⟩
      rcases mem_neighborsIn.mp hz with ⟨hz, hxz⟩
      by_contra hyz
      obtain ⟨w, hw, hwnot⟩ := pick_outside_list (s := N) [x, y, z] (by simp; omega)
      have hnodup : [y, x, z, a, w].Nodup := by
        simp at hwnot
        simp [List.nodup_cons, hxy.ne.symm, hyz, hxz.ne, (hsep ha hy).symm,
          (hsep ha hx).symm, (hsep ha hz).symm, hsep ha hw,
          Ne.symm hwnot.1, Ne.symm hwnot.2.1, Ne.symm hwnot.2.2]
      exact hpath ⟨y, hy, x, hN hx, z, hN hz, a, hF ha, w, hw,
        hnodup, hxy.symm, hxz, (hadj ha hz).symm, hadj ha hw⟩
    have hNF : ∀ x ∈ N, count G x s ≤ 2 := by
      intro x hx
      have := hNBound x hx
      have := count_le_card G x F
      have hh : count G x s = count G x F + count G x N := by
        rw [← hcover, count_union G x hdis]
      omega
    have h₁ := sum_count_le G (s := F) (t := s) (fun x _ => count_le_card G x s)
    have h₂ := sum_count_le G hNF
    rw [hs] at h₁
    conv_lhs => rw [← hcover, Finset.sum_union hdis, hcover]
    omega

/-- A rooted octagon and five additional neighbors give an ordinary copy. -/
theorem copy_of_cycle {G : SimpleGraph V} (cycle : Fin 8 ↪ V)
    (hcycle : ∀ i : Fin 8, G.Adj (cycle i) (cycle (i + 1)))
    (leaves : Fin 5 ↪ V) (hleaves : ∀ j, G.Adj (cycle 0) (leaves j))
    (hdis : ∀ i j, cycle i ≠ leaves j) : target ⊑ G := by
  let f : Fin 13 → V := Fin.append cycle leaves
  have hf : Function.Injective f :=
    Fin.append_injective_iff.mpr ⟨cycle.injective, leaves.injective, hdis⟩
  have hadj (i : Fin 13) : G.Adj (f (edges i).1) (f (edges i).2) := by
    fin_cases i
    all_goals
      first
      | exact hcycle _
      | exact hleaves _
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  rintro x y ⟨i, hi⟩
  rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj i
  · exact (hadj i).symm

private theorem copy_of_cycle_in {G : SimpleGraph V} [Finite V] (cycle : Fin 8 ↪ V)
    (hcycle : ∀ i : Fin 8, G.Adj (cycle i) (cycle (i + 1)))
    {s : Finset V} (hs : 5 ≤ s.card) (hleaf : ∀ x ∈ s, G.Adj (cycle 0) x)
    (hdis : ∀ i, cycle i ∉ s) : target ⊑ G := by
  obtain ⟨f, hf⟩ := vertices_in (s := (s : Set V)) (by simpa using hs)
  exact copy_of_cycle cycle hcycle f (fun j => hleaf _ (hf j)) (by
    intro i j he
    exact hdis i (he.symm ▸ hf j))

private theorem copy_of_path_between_neighbors {G : SimpleGraph V} [Finite V]
    {A B : Finset V} {v a b c d e x y : V}
    (hA : 7 ≤ A.card) (hAv : v ∉ A) (hBv : v ∉ B) (hAB : Disjoint A B)
    (hva : ∀ u ∈ A, G.Adj v u) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (he : e ∈ B)
    (hp : [a, b, c, d, e].Nodup) (hxa : G.Adj x a) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hey : G.Adj e y) :
    target ⊑ G := by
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
  have hs : 5 ≤ leaves.card := by
    have hsub : ({x, y} : Finset V) ⊆ A := by simp [Finset.insert_subset_iff, hx, hy]
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hxy] at h
    change leaves.card + 2 = A.card at h
    omega
  refine copy_of_cycle_in cycle (fun i => ?_) hs
    (fun u hu => hva _ (Finset.mem_sdiff.mp hu).1) (fun i h => ?_)
  · fin_cases i
    exacts [hva x hx, hxa, hab, hbc, hcd, hde, hey, (hva y hy).symm]
  · have hin := (Finset.mem_sdiff.mp h).1
    have hnot := (Finset.mem_sdiff.mp h).2
    fin_cases i
    exacts [hAv hin, hnot (by simp [cycle, f]), Finset.disjoint_left.mp hAB hin ha,
      Finset.disjoint_left.mp hAB hin hb, Finset.disjoint_left.mp hAB hin hc,
      Finset.disjoint_left.mp hAB hin hd, Finset.disjoint_left.mp hAB hin he, hnot (by simp [cycle, f])]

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

private theorem internal_sum_of_avoids {G : SimpleGraph (Fin 17)} (v : Fin 17)
    (hG : ∀ w, count G w Finset.univ = 8)
    (hcG : ∀ w, count Gᶜ w Finset.univ = 8) (havoid : ¬ target ⊑ G) :
    (∑ x ∈ neighborsIn Gᶜ v Finset.univ, count G x (neighborsIn Gᶜ v Finset.univ)) ≤ 26 := by
  let A := neighborsIn G v Finset.univ
  let B := neighborsIn Gᶜ v Finset.univ
  have hA : A.card = 8 := hG v
  have hB : B.card = 8 := hcG v
  have hAv : v ∉ A := by simp [A]
  have hBv : v ∉ B := by simp [B]
  have hAB : Disjoint A B := neighbors_disjoint G v Finset.univ
  have hvA : ∀ x ∈ A, G.Adj v x := fun _ h => (mem_neighborsIn.mp h).2
  have hsplit {x : Fin 17} (hx : x ∈ B) : count G x A + count G x B = 8 :=
    (count_across_partition hx).symm.trans (hG x)
  have hcross {x : Fin 17} (hx : x ∈ B) : (neighborsIn G x A).Nonempty := by
    have h := hsplit hx
    have h' := count_add_one_le (G := G) hx
    exact Finset.card_pos.mp (by change 0 < count G x A; omega)
  have hattach {a b c d e x y : Fin 17}
      (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (he : e ∈ B)
      (hp : [a, b, c, d, e].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
      (hcd : G.Adj c d) (hde : G.Adj d e)
      (hx : x ∈ neighborsIn G a A) (hy : y ∈ neighborsIn G e A) (hxy : x ≠ y) :
      False :=
    havoid (copy_of_path_between_neighbors (by omega) hAv hBv hAB hvA
      (mem_neighborsIn.mp hx).1 (mem_neighborsIn.mp hy).1 hxy ha hb hc hd he hp
      (mem_neighborsIn.mp hx).2.symm hab hbc hcd hde (mem_neighborsIn.mp hy).2)
  apply noncomplete_sum_le hB
  · intro hfull
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨x, hx⟩ := hcross ha
    have hxA := (mem_neighborsIn.mp hx).1
    have hn : ∃ e ∈ B, ¬ G.Adj x e := by
      by_contra! h
      have hsub : insert v B ⊆ neighborsIn G x Finset.univ := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simp [hvA x hxA |>.symm]
        · simp [h u hu]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hBv] at hle
      change B.card + 1 ≤ count G x Finset.univ at hle
      have := hG x
      omega
    obtain ⟨e, he, hxe⟩ := hn
    obtain ⟨y, hy⟩ := hcross he
    have hxy : x ≠ y := fun h => hxe (h ▸ (mem_neighborsIn.mp hy).2.symm)
    have hae : a ≠ e := fun h => hxe (h ▸ (mem_neighborsIn.mp hx).2.symm)
    obtain ⟨b, hb, hbnot⟩ := pick_outside_list (s := B) [a, e] (by simp [hB])
    obtain ⟨c, hc, hcnot⟩ := pick_outside_list (s := B) [a, e, b] (by simp [hB])
    obtain ⟨d, hd, hdnot⟩ := pick_outside_list (s := B) [a, e, b, c] (by simp [hB])
    simp at hbnot hcnot hdnot
    have hp : [a, b, c, d, e].Nodup := by
      simp [List.nodup_cons, hae, Ne.symm hbnot.1, hbnot.2, Ne.symm hcnot.1,
        hcnot.2.1, Ne.symm hcnot.2.2, Ne.symm hdnot.1, hdnot.2.1,
        Ne.symm hdnot.2.2.1, Ne.symm hdnot.2.2.2]
    exact hattach ha hb hc hd he hp (hfull a ha b hb (Ne.symm hbnot.1))
      (hfull b hb c hc (Ne.symm hcnot.2.2)) (hfull c hc d hd (Ne.symm hdnot.2.2.2))
      (hfull d hd e he hdnot.2.1) hx hy hxy
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, hp, hab, hbc, hcd, hde⟩
    have haB : a ∈ B := (Finset.mem_filter.mp ha).1
    have heB : e ∈ B := (Finset.mem_filter.mp he).1
    have htwo : 1 < (neighborsIn G a A).card := by
      have := nonFull_count_le ha
      have := hsplit haB
      change 1 < count G a A
      omega
    obtain ⟨x, hx, x', hx', hxx'⟩ := Finset.one_lt_card.mp htwo
    obtain ⟨y, hy⟩ := hcross heB
    by_cases hxy : x = y
    · exact hattach haB hb hc hd heB hp hab hbc hcd hde hx' hy (hxy ▸ hxx'.symm)
    · exact hattach haB hb hc hd heB hp hab hbc hcd hde hx hy hxy

/-- Every red–blue coloring of the complete graph on 17 vertices in which each
vertex has eight red neighbors contains an ordinary monochromatic copy.
The other eight neighbors of every vertex are blue. -/
theorem balanced_forces (R : SimpleGraph (Fin 17))
    (hR : ∀ v, (R.neighborSet v).ncard = 8) :
    ∃ b, target ⊑ colorGraph R b := by
  by_contra h
  have havoid (b : Bool) : ¬ target ⊑ colorGraph R b := fun hb => h ⟨b, hb⟩
  have hred : ∀ v, count R v Finset.univ = 8 := fun v => (count_univ R v).trans (hR v)
  have hblue : ∀ v, count Rᶜ v Finset.univ = 8 := by
    intro v
    have hc := degree_sum_compl R v
    rw [hred v, Fintype.card_fin] at hc
    omega
  let v : Fin 17 := 0
  let A := neighborsIn R v Finset.univ
  let B := neighborsIn Rᶜ v Finset.univ
  have hA : A.card = 8 := hred v
  have hB : B.card = 8 := hblue v
  have hAB := neighbors_disjoint R v Finset.univ
  have hredsum : (∑ x ∈ B, count R x B) ≤ 26 := internal_sum_of_avoids v hred hblue (havoid true)
  have hbluesum : (∑ x ∈ A, count Rᶜ x A) ≤ 26 := by
    have hcc : ∀ w, count Rᶜᶜ w Finset.univ = 8 := by simpa using hred
    simpa [A] using internal_sum_of_avoids v hblue hcc (havoid false)
  have hr : (∑ x ∈ B, count R x A) + (∑ x ∈ B, count R x B) = 64 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ B, 8 := Finset.sum_congr rfl (fun x hx =>
        (count_across_partition hx).symm.trans (hred x))
      _ = 64 := by simp [hB]
  have hb : (∑ x ∈ A, count Rᶜ x B) + (∑ x ∈ A, count Rᶜ x A) = 64 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ A, 8 := Finset.sum_congr rfl (fun x hx => by
        have hx' : x ∈ neighborsIn Rᶜᶜ v Finset.univ := by simpa only [compl_compl] using hx
        simpa only [compl_compl] using (count_across_partition hx').symm.trans (hblue x))
      _ = 64 := by simp [hA]
  have hcross : (∑ x ∈ B, count R x A) + (∑ x ∈ A, count Rᶜ x B) = 64 := by
    rw [count_comm R B A, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ A, 8 := Finset.sum_congr rfl (fun x hx =>
        (count_compl R (fun h => Finset.disjoint_left.mp hAB hx h)).trans hB)
      _ = 64 := by simp [hA]
  omega

end FiniteNeighborhoods

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
