/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact adjacent-vertex-distinguishing total-color thresholds for odd-cycle lexicographic products. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.OddLexCycle.ProductColoring

namespace OddLexCycle

open SimpleGraph Finset
open scoped BigOperators

variable {V W α : Type*}

private theorem lex_cycle_maxDegree [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (lex G (cycleGraph (m+3))).maxDegree = (m+3) * G.maxDegree + 2 := by
  have d (x : V × Fin (m+3)) :
      (lex G (cycleGraph (m+3))).degree x = (m+3) * G.degree x.1 + 2 := by
    rw [degree_lex, Fintype.card_fin, cycleGraph_degree_three_le]
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro x
    rw [d]
    gcongr
    exact G.degree_le_maxDegree x.1
  · obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
    have h := (lex G (cycleGraph (m+3))).degree_le_maxDegree (x,0)
    rwa [d, ← hx] at h

theorem lex_cycle_maxDegree_of_three_le [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (hn : 3 ≤ n) :
    (lex G (cycleGraph n)).maxDegree = n * G.maxDegree + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n-3, by omega⟩
  exact lex_cycle_maxDegree G m

private theorem odd_at_least_three {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    ∃ k : ℕ, n = N k := by
  obtain ⟨k,hk⟩ := hodd
  exact ⟨k-1, by dsimp [N]; omega⟩

private theorem lex_odd_cycle_exact_of_odd [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite) (hd : 0 < G.maxDegree)
    (n q : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    AVDColorable (lex G (cycleGraph n)) q ↔ n * G.maxDegree + 4 ≤ q := by
  obtain ⟨k,rfl⟩ := odd_at_least_three hodd hn
  exact lex_odd_cycle_exact G hG hd k q

section Pullback

variable {G : SimpleGraph V} {H : SimpleGraph W}
variable (f : G →g H)

private def mapEdge (e : G.edgeSet) : H.edgeSet :=
  ⟨e.val.map f, by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | h a b => exact f.map_adj (show G.Adj a b from he)⟩

private def Total.pullback (c : Total H α)
    (hi : ∀ x, Set.InjOn f (G.neighborSet x)) : Total G α where
  vertex := c.vertex.comp f
  edge := Coloring.mk (fun e => c.edge (mapEdge f e)) (by
    rintro ⟨e,he⟩ ⟨g,hg⟩ h
    obtain ⟨hne,x,hx,hx'⟩ := lineGraph_adj_iff_exists.mp h
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hx'
    apply c.edge.valid
    apply lineGraph_adj_iff_exists.mpr
    refine ⟨?_, f x, by simp [mapEdge], by simp [mapEdge]⟩
    intro hEq
    have h' : f y = f z := edgeOf_injective (f.map_adj (show G.Adj x y from he))
      (f.map_adj (show G.Adj x z from hg)) hEq
    have heq : y = z := hi x he hg h'
    subst z
    exact hne rfl)
  incident := fun h => c.incident (f.map_adj h)

private theorem Total.pullback_avd (c : Total H α) (hc : c.AVD)
    (hi : ∀ x, Set.InjOn f (G.neighborSet x))
    (hs : ∀ x y, H.Adj (f x) y → ∃ z, G.Adj x z ∧ f z = y) :
    (c.pullback f hi).AVD := by
  have hcolors (x : V) : (c.pullback f hi).colors x = c.colors (f x) := by
    ext a
    constructor
    · rintro ⟨_ | ⟨y,hy⟩,he⟩
      · exact ⟨none,he⟩
      · exact ⟨some ⟨f y, f.map_adj hy⟩,he⟩
    · rintro ⟨_ | ⟨y,hy⟩,he⟩
      · exact ⟨none,he⟩
      · obtain ⟨z,hz,h⟩ := hs x y hy
        subst y
        exact ⟨some ⟨z,hz⟩,he⟩
  intro x y h he
  rw [hcolors,hcolors] at he
  exact hc (f.map_adj h) he

end Pullback

private theorem edgeless_lex_avd_iff [Nonempty V] (H : SimpleGraph W) (q : ℕ) :
    AVDColorable (lex (⊥ : SimpleGraph V) H) q ↔ AVDColorable H q := by
  classical
  let x : V := Classical.choice inferInstance
  constructor
  · rintro ⟨c,hc⟩
    let f : H →g lex (⊥ : SimpleGraph V) H :=
      ⟨fun w => (x,w), fun h => Or.inr ⟨rfl,h⟩⟩
    have hi (w : W) : Set.InjOn f (H.neighborSet w) := fun _ _ _ _ he => congrArg Prod.snd he
    have hs (w : W) (y : V × W) (h : (lex (⊥ : SimpleGraph V) H).Adj (f w) y) :
        ∃ z, H.Adj w z ∧ f z = y := by
      rcases y with ⟨v,z⟩
      rcases h with (h : False) | ⟨(h : x = v),hz⟩
      · exact h.elim
      · subst v
        exact ⟨z,hz,rfl⟩
    exact ⟨c.pullback f hi, c.pullback_avd f hc hi hs⟩
  · rintro ⟨c,hc⟩
    let f : lex (⊥ : SimpleGraph V) H →g H :=
      ⟨Prod.snd, fun h => h.elim False.elim And.right⟩
    have hi (x : V × W) : Set.InjOn f ((lex (⊥ : SimpleGraph V) H).neighborSet x) := by
      intro y hy z hz he
      have hyx : x.1 = y.1 := Or.elim hy False.elim And.left
      have hzx : x.1 = z.1 := Or.elim hz False.elim And.left
      exact Prod.ext (hyx.symm.trans hzx) he
    have hs (x : V × W) (y : W) (h : H.Adj (f x) y) :
        ∃ z, (lex (⊥ : SimpleGraph V) H).Adj x z ∧ f z = y :=
      ⟨(x.1,y), Or.inr ⟨rfl,h⟩,rfl⟩
    exact ⟨c.pullback f hi, c.pullback_avd f hc hi hs⟩

private theorem edgeless_lex_odd_ge_five_exact [Fintype V] [DecidableEq V] [Nonempty V]
    (n q : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    AVDColorable (lex (⊥ : SimpleGraph V) (cycleGraph n)) q ↔ 4 ≤ q := by
  obtain ⟨k,rfl⟩ := odd_at_least_three hodd (by omega)
  have hk : 0 < k := by dsimp [N] at hn; omega
  constructor
  · intro h
    let H := lex (⊥ : SimpleGraph V) (cycleGraph (N k))
    have hmax : H.maxDegree = 2 := by
      simpa [H] using lex_cycle_maxDegree_of_three_le (⊥ : SimpleGraph V) (N k) (by omega)
    obtain ⟨⟨x,i⟩, hi⟩ := H.exists_maximal_degree_vertex
    have hadj : H.Adj (x,i) (x,i+1) := Or.inr ⟨rfl, cycleAdj.mpr (Or.inl rfl)⟩
    have hj : H.degree (x,i+1) = H.maxDegree := by
      rw [hmax]
      simp [H, degree_lex, cycleGraph_degree_three_le, N]
    have hb := avd_adjacent_degree_lower_bound hadj (hi.symm.trans hj.symm) h
    simpa [← hi, hmax] using hb
  · intro h
    rw [edgeless_lex_avd_iff]
    exact avdColorable_mono h ⟨oddCycleTotal k, oddCycleTotal_avd hk⟩


section Triangle

private theorem triangleAdj {i j : Fin 3} (h : i ≠ j) : (cycleGraph 3).Adj i j := by
  rwa [cycleGraph_three_eq_top, top_adj]

private def triangleEdge (c : Total (cycleGraph 3) α) {i j : Fin 3} (h : i ≠ j) : α :=
  c.edge (edgeOf (triangleAdj h))

private theorem triangleEdge_symm (c : Total (cycleGraph 3) α) {i j : Fin 3} (h : i ≠ j) :
    triangleEdge c h.symm = triangleEdge c h :=
  congrArg c.edge (edgeOf_symm (triangleAdj h))

private theorem triangle_exhausts (i j l a : Fin 3) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) : a = i ∨ a = j ∨ a = l := by
  have huniv : ({i,j,l} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, hij, hil, hjl]
  have ha : a ∈ ({i,j,l} : Finset (Fin 3)) := huniv.symm ▸ Finset.mem_univ a
  simpa using ha

private theorem triangle_colors [DecidableEq α] (c : Total (cycleGraph 3) α)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    c.colors i = (↑({c.vertex i, triangleEdge c hij, triangleEdge c hil} : Finset α) : Set α) := by
  ext a
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_ | ⟨x,hx⟩, he⟩
    · exact Or.inl he.symm
    · have ha : (cycleGraph 3).Adj i x := hx
      rcases triangle_exhausts i j l x hij hil hjl with heq | rfl | rfl
      · exact (ha.ne heq.symm).elim
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr he.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨j,triangleAdj hij⟩,rfl⟩
    · exact ⟨some ⟨l,triangleAdj hil⟩,rfl⟩

private theorem triangleFour_obstruction
    (v₀ v₁ v₂ e₀ e₁ e₂ : Fin 4)
    (h : v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₀ ≠ v₂ ∧ e₀ ≠ e₁ ∧ e₁ ≠ e₂ ∧ e₀ ≠ e₂ ∧
      v₀ ≠ e₀ ∧ v₀ ≠ e₂ ∧ v₁ ≠ e₀ ∧ v₁ ≠ e₁ ∧ v₂ ≠ e₁ ∧ v₂ ≠ e₂) :
    ¬ (({v₀,e₀,e₂} : Finset _) ≠ {v₁,e₀,e₁} ∧
       ({v₁,e₀,e₁} : Finset _) ≠ {v₂,e₁,e₂} ∧
       ({v₀,e₀,e₂} : Finset _) ≠ {v₂,e₁,e₂}) := by
  rcases h with ⟨hv01,hv12,hv02,he01,he12,he02,hv0e0,hv0e2,hv1e0,hv1e1,hv2e1,hv2e2⟩
  -- Two distinct colors outside the three edge colors would require five colors.
  have outside (a b : Fin 4) (hab : a ≠ b)
      (ha0 : a ≠ e₀) (ha1 : a ≠ e₁) (ha2 : a ≠ e₂)
      (hb0 : b ≠ e₀) (hb1 : b ≠ e₁) (hb2 : b ≠ e₂) : False := by
    have hcard : ({a,b,e₀,e₁,e₂} : Finset (Fin 4)).card = 5 := by
      simp [Finset.card_insert_of_notMem, hab, ha0, ha1, ha2, hb0, hb1, hb2, he01, he12, he02]
    have hle := Finset.card_le_card (Finset.subset_univ ({a,b,e₀,e₁,e₂} : Finset (Fin 4)))
    simp [hcard] at hle
  rintro ⟨hs01,hs12,hs02⟩
  by_cases h0 : v₀ = e₁
  · by_cases h1 : v₁ = e₂
    · apply hs01
      ext a
      simp [h0, h1, or_comm, or_left_comm]
    · by_cases h2 : v₂ = e₀
      · apply hs02
        ext a
        simp [h0, h2, or_left_comm]
      · exact outside v₁ v₂ hv12 hv1e0 hv1e1 h1 h2 hv2e1 hv2e2
  · by_cases h1 : v₁ = e₂
    · by_cases h2 : v₂ = e₀
      · apply hs12
        ext a
        simp [h1, h2, or_comm, or_left_comm]
      · exact outside v₀ v₂ hv02 hv0e0 h0 hv0e2 h2 hv2e1 hv2e2
    · exact outside v₀ v₁ hv01 hv0e0 h0 hv0e2 hv1e0 hv1e1 h1

private theorem triangle_not_avd_four : ¬ AVDColorable (cycleGraph 3) 4 := by
  rintro ⟨c,hc⟩
  let h01 : (0 : Fin 3) ≠ 1 := by decide
  let h12 : (1 : Fin 3) ≠ 2 := by decide
  let h02 : (0 : Fin 3) ≠ 2 := by decide
  have he {a b z : Fin 3} (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) :
      triangleEdge c ab ≠ triangleEdge c az := by
    apply c.edge.valid
    exact lineGraph_adj_iff_exists.mpr
      ⟨fun h => bz (edgeOf_injective (triangleAdj ab) (triangleAdj az) h),
        a, by simp [edgeOf], by simp [edgeOf]⟩
  apply triangleFour_obstruction (c.vertex 0) (c.vertex 1) (c.vertex 2)
    (triangleEdge c h01) (triangleEdge c h12) (triangleEdge c h02)
  · refine ⟨c.vertex.valid (triangleAdj h01), c.vertex.valid (triangleAdj h12),
      c.vertex.valid (triangleAdj h02), ?_, ?_, he h01 h02 h12,
      c.incident (triangleAdj h01), c.incident (triangleAdj h02), ?_,
      c.incident (triangleAdj h12), ?_, ?_⟩
    · rw [← triangleEdge_symm c h01]
      exact he h01.symm h12 h02
    · rw [← triangleEdge_symm c h12, ← triangleEdge_symm c h02]
      exact he h12.symm h02.symm h01.symm
    · rw [← triangleEdge_symm c h01]
      exact c.incident (triangleAdj h01.symm)
    · rw [← triangleEdge_symm c h12]
      exact c.incident (triangleAdj h12.symm)
    · rw [← triangleEdge_symm c h02]
      exact c.incident (triangleAdj h02.symm)
  · have h₀ := triangle_colors c h01 h02 h12
    have h₁ := triangle_colors c h01.symm h12 h02
    have h₂ := triangle_colors c h12.symm h02.symm h01.symm
    rw [triangleEdge_symm c h01] at h₁
    rw [triangleEdge_symm c h12, triangleEdge_symm c h02] at h₂
    refine ⟨fun h => hc (triangleAdj h01) ?_,
      fun h => hc (triangleAdj h12) ?_, fun h => hc (triangleAdj h02) ?_⟩
    · rw [h₀,h₁,h]
    · rw [h₁,h₂,h]
    · rw [h₀,h₂,h]

private def triangleFiveV (i : Fin 3) : Fin 5 :=
  if i = 0 then 3 else if i = 1 then 4 else 0

private def triangleFiveE (i j : Fin 3) : Fin 5 :=
  if i.val + j.val = 1 then 0 else if i.val + j.val = 3 then 1 else 2

private theorem edgeless_lex_triangle_exact [Nonempty V] (q : ℕ) :
    AVDColorable (lex (⊥ : SimpleGraph V) (cycleGraph 3)) q ↔ 5 ≤ q := by
  rw [edgeless_lex_avd_iff]
  constructor
  · intro hc
    by_contra! h
    exact triangle_not_avd_four (avdColorable_mono (by omega) hc)
  · intro h
    let triangleFiveTotal : Total (cycleGraph 3) (Fin 5) :=
      Total.ofNeighbors _ (Coloring.mk triangleFiveV (by
        have h : ∀ i j, i ≠ j → triangleFiveV i ≠ triangleFiveV j := by decide
        exact fun {_ _} ha => h _ _ ha.ne))
        triangleFiveE (by decide) (by
          have h : ∀ (i j l : Fin 3), i ≠ j → i ≠ l →
              triangleFiveE i j = triangleFiveE i l → j = l := by decide
          exact fun i _ hj _ hl he => h i _ _
            (show (cycleGraph 3).Adj _ _ from hj).ne (show (cycleGraph 3).Adj _ _ from hl).ne he)
        (by
          have h : ∀ i j, i ≠ j → triangleFiveV i ≠ triangleFiveE i j := by decide
          exact fun {_ _} ha => h _ _ ha.ne)
    refine avdColorable_mono h ⟨triangleFiveTotal, ?_⟩
    let h01 : (0 : Fin 3) ≠ 1 := by decide
    let h12 : (1 : Fin 3) ≠ 2 := by decide
    let h02 : (0 : Fin 3) ≠ 2 := by decide
    have h0 : triangleFiveTotal.colors 0 = (↑({3,0,2} : Finset (Fin 5)) : Set (Fin 5)) :=
      triangle_colors triangleFiveTotal h01 h02 h12
    have h1 : triangleFiveTotal.colors 1 = (↑({4,0,1} : Finset (Fin 5)) : Set (Fin 5)) :=
      triangle_colors triangleFiveTotal h01.symm h12 h02
    have h2 : triangleFiveTotal.colors 2 = (↑({0,1,2} : Finset (Fin 5)) : Set (Fin 5)) :=
      triangle_colors triangleFiveTotal h12.symm h02.symm h01.symm
    let S (i : Fin 3) : Finset (Fin 5) :=
      if i = 0 then {3,0,2} else if i = 1 then {4,0,1} else {0,1,2}
    have hsets (i : Fin 3) : triangleFiveTotal.colors i = ↑(S i) := by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hdistinct : ∀ (i j : Fin 3), i ≠ j → S i ≠ S j := by
      dsimp only [S]
      decide
    intro i j h he
    rw [hsets,hsets] at he
    exact hdistinct i j h.ne (Finset.coe_injective he)

end Triangle


/-- The exact palette threshold for each nonempty finite bipartite base and odd cycle. -/
theorem lex_odd_cycle_registered [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite)
    (n q : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    AVDColorable (lex G (cycleGraph n)) q ↔
      (if G.maxDegree = 0 then (if n = 3 then 5 else 4) else n * G.maxDegree + 4) ≤ q := by
  by_cases hd : G.maxDegree = 0
  · rw [ite_eq_left hd]
    have hbot := G.maxDegree_eq_zero_iff.mp hd
    subst G
    by_cases h3 : n = 3
    · subst n
      exact edgeless_lex_triangle_exact q
    · rw [ite_eq_right h3]
      obtain ⟨k,rfl⟩ := odd_at_least_three hodd hn
      exact edgeless_lex_odd_ge_five_exact _ q (by dsimp [N] at *; omega) hodd
  · rw [ite_eq_right hd]
    exact lex_odd_cycle_exact_of_odd G hG (Nat.pos_of_ne_zero hd) n q hn hodd

end OddLexCycle
