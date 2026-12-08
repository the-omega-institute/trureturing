/- GID: D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/BoyerProblemOne
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex]
   utility: none
   digest: The finite well-hued sequence is equivalent to a triangle-free Hall partition. -/

import D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! The well-hued sequence and Hall partition characterization of Boyer et al. Problem 1. -/

namespace D5.S3.Combinatorics.Graph.Coloring.BoyerProblemOne

open SimpleGraph

open WellHuedTutteExposure

section ColoringMatching

variable {V : Type*} {H : SimpleGraph V}

/-- The components of a matching are its edges and its unmatched vertices. -/
private noncomputable def matchingLabel (M : H.Subgraph) (hM : M.IsMatching) (v : V) :
    M.edgeSet ⊕ (M.vertsᶜ : Set V) := by
  classical
  exact if hv : v ∈ M.verts then .inl (hM.toEdge ⟨v, hv⟩) else .inr ⟨v, hv⟩

private theorem matchingLabel_surjective (M : H.Subgraph) (hM : M.IsMatching) :
    Function.Surjective (matchingLabel M hM) := by
  classical
  intro label
  cases label with
  | inl edge =>
    obtain ⟨⟨v, hv⟩, he⟩ := SimpleGraph.Subgraph.IsMatching.toEdge.surjective hM edge
    exact ⟨v, by simp [matchingLabel, hv, he]⟩
  | inr vertex =>
    have hv : (vertex : V) ∉ M.verts := vertex.property
    exact ⟨vertex, by simp [matchingLabel, hv]⟩

private theorem matchingLabel_eq_iff (M : H.Subgraph) (hM : M.IsMatching) {v w : V} :
    matchingLabel M hM v = matchingLabel M hM w ↔ v = w ∨ M.Adj v w := by
  classical
  constructor
  · intro h
    by_cases hv : v ∈ M.verts <;> by_cases hw : w ∈ M.verts
    · by_cases heq : v = w
      · exact Or.inl heq
      · right
        have he : hM.toEdge ⟨v, hv⟩ = hM.toEdge ⟨w, hw⟩ := by
          simpa [matchingLabel, hv, hw] using h
        have hwe : w ∈ (hM.toEdge ⟨v, hv⟩ : Sym2 V) := by
          rw [he]
          exact hM.mem_coe_toEdge hw
        have hp := (Sym2.mem_and_mem_iff heq).mp ⟨hM.mem_coe_toEdge hv, hwe⟩
        exact M.mem_edgeSet.mp (hp ▸ (hM.toEdge ⟨v, hv⟩).property)
    · simp [matchingLabel, hv, hw] at h
    · simp [matchingLabel, hv, hw] at h
    · exact Or.inl (by simpa [matchingLabel, hv, hw] using h)
  · rintro (rfl | hadj)
    · rfl
    · simp [matchingLabel, hadj.fst_mem, hadj.snd_mem, hM.toEdge_eq_toEdge_of_adj hadj]

private theorem matching_label_card [Finite V] (M : H.Subgraph) (hM : M.IsMatching) :
    Nat.card V = Nat.card (M.edgeSet ⊕ (M.vertsᶜ : Set V)) + Nat.card M.edgeSet := by
  have hparts := Set.ncard_add_ncard_compl M.verts
  change Nat.card M.verts + Nat.card (M.vertsᶜ : Set V) = Nat.card V at hparts
  rw [Nat.card_sum]
  have hverts : Nat.card M.verts = 2 * Nat.card M.edgeSet := matching_verts_ncard hM
  omega

/-- Matchings give colorings of the complement, even without triangle-freeness. -/
private theorem colorable_of_matching [Finite V] {j : ℕ}
    (hm : ∃ M : H.Subgraph, M.IsMatching ∧ Nat.card V ≤ j + Nat.card M.edgeSet) :
    Hᶜ.Colorable j := by
  classical
  obtain ⟨M, hM, hbound⟩ := hm
  let := Fintype.ofFinite V
  have hcolors : Nat.card (M.edgeSet ⊕ (M.vertsᶜ : Set V)) ≤ j := by
    have hcard := matching_label_card M hM
    omega
  let C : Hᶜ.Coloring (M.edgeSet ⊕ (M.vertsᶜ : Set V)) :=
    Coloring.mk (matchingLabel M hM) (fun {v w} hvw hlabel => by
      obtain ⟨hne, hnot⟩ := (H.compl_adj v w).mp hvw
      rcases (matchingLabel_eq_iff M hM).mp hlabel with heq | hadj
      · exact hne heq
      · exact hnot hadj.adj_sub)
  exact C.colorable.mono (by simpa only [Nat.card_eq_fintype_card] using hcolors)

/-- In a triangle-free graph, the repeated color classes of a complement coloring are edges. -/
private theorem matching_of_colorable [Finite V] (hH : H.CliqueFree 3) {j : ℕ}
    (hc : Hᶜ.Colorable j) :
    ∃ M : H.Subgraph, M.IsMatching ∧ Nat.card V ≤ j + Nat.card M.edgeSet := by
  classical
  obtain ⟨C⟩ := hc
  have hadj {v w : V} (hne : v ≠ w) (hc : C v = C w) : H.Adj v w := by
    by_contra hn
    exact C.valid ((H.compl_adj v w).mpr ⟨hne, hn⟩) hc
  let M : H.Subgraph :=
    { verts := {v | ∃ w, v ≠ w ∧ C v = C w}
      Adj := fun v w => v ≠ w ∧ C v = C w
      adj_sub := fun h => hadj h.1 h.2
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  have hM : M.IsMatching := by
    intro v hv
    obtain ⟨w, hw⟩ := hv
    refine ⟨w, hw, ?_⟩
    intro u hu
    by_contra hne
    exact (H.isIndepSet_neighborSet_of_triangleFree hH v)
      (hadj hu.1 hu.2) (hadj hw.1 hw.2) hne (hadj hne (hu.2.symm.trans hw.2))
  let vertex := fun label => (matchingLabel_surjective M hM label).choose
  have hvertex (label : M.edgeSet ⊕ (M.vertsᶜ : Set V)) :
      matchingLabel M hM (vertex label) = label :=
    (matchingLabel_surjective M hM label).choose_spec
  have hinj : Function.Injective (fun label => C (vertex label)) := by
    intro a b hab
    change C (vertex a) = C (vertex b) at hab
    have heq : matchingLabel M hM (vertex a) = matchingLabel M hM (vertex b) :=
      (matchingLabel_eq_iff M hM).mpr (by
        by_cases h : vertex a = vertex b
        · exact Or.inl h
        · exact Or.inr ⟨h, hab⟩)
    simpa only [hvertex] using heq
  have hcolors := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at hcolors
  exact ⟨M, hM, by rw [matching_label_card M hM]; omega⟩

/-- The coloring–matching bridge for every induced subgraph of the complement. -/
private theorem colorable_induce_iff_matching [Finite V] (G H : SimpleGraph V) (hG : G = Hᶜ)
    (hH : H.CliqueFree 3) (S : Set V) (j : ℕ) :
    (G.induce S).Colorable j ↔
      ∃ M : (H.induce S).Subgraph, M.IsMatching ∧ Nat.card S ≤ j + Nat.card M.edgeSet := by
  subst G
  have hcompl : Hᶜ.induce S = (H.induce S)ᶜ := by
    ext v w
    have hne : (v : V) ≠ (w : V) ↔ v ≠ w :=
      not_congr Subtype.coe_injective.eq_iff
    simp only [induce_adj, compl_adj, hne]
  have hHS : (H.induce S).CliqueFree 3 :=
    (H.cliqueFree_induce_iff S 3).mpr (fun _ _ hs => hH _ hs)
  rw [hcompl]
  exact ⟨matching_of_colorable hHS, colorable_of_matching⟩

end ColoringMatching

section Augmentation

open scoped symmDiff

variable {V : Type*} {F H : SimpleGraph V} {M P : F.Subgraph}

private lemma symmDiff_adj {u v : V} :
    (M.spanningCoe ∆ P.spanningCoe).Adj u v ↔
      (M.Adj u v ∧ ¬ P.Adj u v) ∨ (P.Adj u v ∧ ¬ M.Adj u v) := by
  simp [symmDiff_def]

private lemma ncard_neighbors_symmDiff_le_two [Finite V] (hM : M.IsMatching)
    (hP : P.IsPerfectMatching) (v : V) :
    ((M.spanningCoe ∆ P.spanningCoe).neighborSet v).ncard ≤ 2 := by
  obtain ⟨p, _, hp⟩ := Subgraph.isPerfectMatching_iff.mp hP v
  by_cases hv : v ∈ M.verts
  · obtain ⟨m, _, hm⟩ := hM hv
    have hs : (M.spanningCoe ∆ P.spanningCoe).neighborSet v ⊆ {m, p} := by
      intro w hw
      rcases symmDiff_adj.mp hw with h | h
      · exact Or.inl (hm _ h.1)
      · exact Or.inr (hp _ h.1)
    exact (Set.ncard_le_ncard hs).trans (by simpa using Set.ncard_insert_le m ({p} : Set V))
  · have hs : (M.spanningCoe ∆ P.spanningCoe).neighborSet v ⊆ {p} := by
      intro w hw
      rcases symmDiff_adj.mp hw with h | h
      · exact (hv (M.edge_vert h.1)).elim
      · exact hp _ h.1
    exact (Set.ncard_le_ncard hs).trans (by simp)

private lemma path_internal_adj [Finite V] {a b : V} {p : H.Walk b a}
    (hp : p.IsPath) (hdeg : ∀ v, (H.neighborSet v).ncard ≤ 2)
    {v w : V} (hv : v ∈ p.support) (hvb : v ≠ b) (hva : v ≠ a)
    (hvw : H.Adj v w) : p.toSubgraph.Adj v w := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hi₀ : i ≠ 0 := by
    rintro rfl
    exact hvb (p.getVert_zero)
  have hi₁ : i < p.length := by
    exact lt_of_le_of_ne hi (fun h => hva (h ▸ p.getVert_length))
  have heq : p.toSubgraph.neighborSet (p.getVert i) = H.neighborSet (p.getVert i) :=
    Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
      (by rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi₀ hi₁]; exact hdeg _)
  change w ∈ p.toSubgraph.neighborSet (p.getVert i)
  rw [heq]
  exact hvw

private lemma fresh_of_adj [Finite V] {a b y : V} {p : H.Walk b a}
    (hp : p.IsPath) (hn : ¬ p.Nil) (ha : ∃! v, H.Adj a v)
    (hdeg : ∀ v, (H.neighborSet v).ncard ≤ 2) (hby : H.Adj b y) (hy : y ≠ p.snd) :
    y ∉ p.support := by
  intro hys
  have hpb : p.toSubgraph.Adj y b := by
    by_cases hya : y = a
    · subst y
      obtain ⟨w, _, hw⟩ := ha
      have he := (p.toSubgraph_adj_penultimate hn).symm
      have hEq : b = p.penultimate := (hw _ hby.symm).trans (hw _ he.adj_sub).symm
      exact Eq.mpr (congrArg (p.toSubgraph.Adj a) hEq) he
    · exact path_internal_adj hp hdeg hys hby.ne.symm hya hby.symm
  exact hy (hp.snd_of_toSubgraph_adj hpb.symm).symm

/-- A longest path stopped at the boundary of S, written from its terminal vertex to a. -/
private lemma exists_terminal_path [Finite V] (S : Set V) {a : V}
    (haS : a ∈ S) (ha : ∃! v, H.Adj a v)
    (hdeg : ∀ v, (H.neighborSet v).ncard ≤ 2) :
    ∃ (b : V) (p : H.Walk b a), p.IsPath ∧ ¬ p.Nil ∧
      (∀ v ∈ p.support, v ≠ b → v ∈ S) ∧
      (b ∈ S → ∀ y, H.Adj b y → y = p.snd) := by
  classical
  let := Fintype.ofFinite V
  let admissible (n : ℕ) : Prop :=
    ∃ (b : V) (p : H.Walk b a), p.IsPath ∧ ¬ p.Nil ∧
      (∀ v ∈ p.support, v ≠ b → v ∈ S) ∧ p.length = n
  let lengths := (Finset.range (Fintype.card V)).filter admissible
  obtain ⟨z, hz⟩ := ha.exists
  have hseed : hz.symm.toWalk.IsPath := Walk.IsPath.of_adj _
  have hnonempty : lengths.Nonempty := by
    refine ⟨hz.symm.toWalk.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hseed.length_lt, ?_⟩⟩
    refine ⟨z, hz.symm.toWalk, hseed, by simp, ?_, rfl⟩
    intro v hv hvz
    have hEq : v = a := by simpa [Adj.toWalk, hvz] using hv
    exact hEq ▸ haS
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image lengths id hnonempty
  obtain ⟨b, p, hp, hpn, hpS, hlen⟩ := (Finset.mem_filter.mp hn).2
  refine ⟨b, p, hp, hpn, hpS, ?_⟩
  intro hb y hby
  by_contra hy
  have hyfresh := fresh_of_adj hp hpn ha hdeg hby hy
  let q := p.cons hby.symm
  have hq : q.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp, hyfresh⟩
  have hqS : ∀ v ∈ q.support, v ≠ y → v ∈ S := by
    intro v hv hvy
    have hvp : v ∈ p.support := by simpa [q, hvy] using hv
    by_cases hvb : v = b
    · exact hvb ▸ hb
    · exact hpS v hvp hvb
  have hqmem : q.length ∈ lengths :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq.length_lt,
      y, q, hq, by simp [q], hqS, rfl⟩
  have hle : q.length ≤ n := hmax _ hqmem
  simp [q, hlen] at hle

private lemma symmDiff_unique_neighbor_of_exposed (hP : P.IsPerfectMatching) {v : V}
    (hv : v ∉ M.verts) :
    ∃! w, (M.spanningCoe ∆ P.spanningCoe).Adj v w := by
  have h (w : V) : ¬ M.Adj v w := fun hw => hv (M.edge_vert hw)
  simpa only [symmDiff_adj, h, false_and, not_false_eq_true, and_true, false_or] using
    Subgraph.isPerfectMatching_iff.mp hP v

private lemma exposed_of_symmDiff_unique_neighbor (hM : M.IsMatching)
    (hP : P.IsPerfectMatching) {v w : V} (hw : (M.spanningCoe ∆ P.spanningCoe).Adj v w)
    (huniq : ∀ y, (M.spanningCoe ∆ P.spanningCoe).Adj v y → y = w) : v ∉ M.verts := by
  intro hv
  rcases symmDiff_adj.mp hw with ⟨hm, hnp⟩ | ⟨hp, hnm⟩
  · obtain ⟨y, hy, _⟩ := Subgraph.isPerfectMatching_iff.mp hP v
    have hyw : y ≠ w := fun he => hnp (he ▸ hy)
    have hny : ¬ M.Adj v y := hM.not_adj_left_of_ne hyw.symm hm
    exact hyw (huniq y (symmDiff_adj.mpr (Or.inr ⟨hy, hny⟩)))
  · obtain ⟨y, hy, _⟩ := hM hv
    have hyw : y ≠ w := fun he => hnm (he ▸ hy)
    have hny : ¬ P.Adj v y := hP.1.not_adj_left_of_ne hyw.symm hp
    exact hyw (huniq y (symmDiff_adj.mpr (Or.inl ⟨hy, hny⟩)))

private lemma internal_partners [Finite V] (hM : M.IsMatching) (hP : P.IsPerfectMatching)
    {a b : V} {p : (M.spanningCoe ∆ P.spanningCoe).Walk b a}
    (hp : p.IsPath) {v : V} (hv : v ∈ p.support) (hvb : v ≠ b) (hva : v ≠ a) :
    (∃ w ∈ p.support, M.Adj v w) ∧ (∃ w ∈ p.support, P.Adj v w) := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hi₀ : i ≠ 0 := by
    rintro rfl
    exact hvb p.getVert_zero
  have hi₁ : i < p.length :=
    lt_of_le_of_ne hi (fun he => hva (he ▸ p.getVert_length))
  obtain ⟨x, y, hxy, hxyset⟩ :=
    Set.ncard_eq_two.mp (hp.ncard_neighborSet_toSubgraph_internal_eq_two hi₀ hi₁)
  have hxd : p.toSubgraph.Adj (p.getVert i) x := by
    change x ∈ p.toSubgraph.neighborSet _
    simp [hxyset]
  have hyd : p.toSubgraph.Adj (p.getVert i) y := by
    change y ∈ p.toSubgraph.neighborSet _
    simp [hxyset]
  have hxs := p.mem_support_of_adj_toSubgraph hxd.symm
  have hys := p.mem_support_of_adj_toSubgraph hyd.symm
  rcases symmDiff_adj.mp hxd.adj_sub with ⟨hxm, _⟩ | ⟨hxp, _⟩
  · have hym := hM.not_adj_left_of_ne hxy hxm
    rcases symmDiff_adj.mp hyd.adj_sub with h | h
    · exact (hym h.1).elim
    · exact ⟨⟨x, hxs, hxm⟩, ⟨y, hys, h.1⟩⟩
  · have hyp := hP.1.not_adj_left_of_ne hxy hxp
    rcases symmDiff_adj.mp hyd.adj_sub with h | h
    · exact ⟨⟨y, hys, h.1⟩, ⟨x, hxs, hxp⟩⟩
    · exact (hyp h.1).elim

/-- Toggle an alternating path by retaining the matching off the path and taking the
perfect matching on its vertices. -/
private lemma flip_path [Finite V] (hM : M.IsMatching) (hP : P.IsPerfectMatching)
    {a b : V} {p : (M.spanningCoe ∆ P.spanningCoe).Walk b a} (hp : p.IsPath) (hn : ¬ p.Nil)
    (ha : a ∉ M.verts) (hb : b ∉ M.verts) :
    ∃ Q : F.Subgraph, Q.IsMatching ∧ Q.verts = insert a (insert b M.verts) := by
  let T : Set V := {v | v ∈ p.support}
  have hMclosed {v w : V} (hv : v ∈ T) (hvw : M.Adj v w) : w ∈ T := by
    have hvb : v ≠ b := fun he => hb (he ▸ M.edge_vert hvw)
    have hva : v ≠ a := fun he => ha (he ▸ M.edge_vert hvw)
    obtain ⟨u, hu, hmu⟩ := (internal_partners hM hP hp hv hvb hva).1
    exact hM.eq_of_adj_left hmu hvw ▸ hu
  have hPclosed {v : V} (hv : v ∈ T) : ∃ w ∈ T, P.Adj v w := by
    by_cases h : v = b
    · subst v
      have hsnd := p.toSubgraph_adj_snd hn
      refine ⟨p.snd, p.mem_support_of_adj_toSubgraph hsnd.symm, ?_⟩
      rcases symmDiff_adj.mp hsnd.adj_sub with hm | hP'
      · exact (hb (M.edge_vert hm.1)).elim
      · exact hP'.1
    by_cases h' : v = a
    · subst v
      have hprev := p.toSubgraph_adj_penultimate hn
      refine ⟨p.penultimate, p.mem_support_of_adj_toSubgraph hprev, ?_⟩
      rcases symmDiff_adj.mp hprev.symm.adj_sub with hm | hP'
      · exact (ha (M.edge_vert hm.1)).elim
      · exact hP'.1
    exact (internal_partners hM hP hp hv h h').2
  have hinside : (P.induce T).IsMatching := by
    intro v hv
    obtain ⟨w, hw, hpw⟩ := hPclosed hv
    exact ⟨w, ⟨hv, hw, hpw⟩, fun _ hy => hP.1.eq_of_adj_left hy.2.2 hpw⟩
  have houtside : (M.deleteVerts T).IsMatching := by
    intro v hv
    obtain ⟨w, hw, hwuniq⟩ := hM hv.1
    have hwT : w ∉ T := fun hwT => hv.2 (hMclosed hwT hw.symm)
    exact ⟨w, ⟨hv, ⟨M.edge_vert hw.symm, hwT⟩, hw⟩, fun y hy => hwuniq y hy.2.2⟩
  have hdisj : Disjoint (P.induce T).support (M.deleteVerts T).support := by
    rw [hinside.support_eq_verts, houtside.support_eq_verts]
    exact Set.disjoint_left.mpr (fun _ hv hw => hw.2 hv)
  refine ⟨P.induce T ⊔ M.deleteVerts T, hinside.sup houtside hdisj, ?_⟩
  change T ∪ (M.verts \ T) = insert a (insert b M.verts)
  ext v
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff]
  constructor
  · rintro (hv | hv)
    · by_cases hva : v = a
      · exact Or.inl hva
      by_cases hvb : v = b
      · exact Or.inr (Or.inl hvb)
      obtain ⟨w, _, hw⟩ := (internal_partners hM hP hp hv hvb hva).1
      exact Or.inr (Or.inr (M.edge_vert hw))
    · exact Or.inr (Or.inr hv.1)
  · rintro (rfl | rfl | hv)
    · exact Or.inl p.end_mem_support
    · exact Or.inl p.start_mem_support
    · by_cases hvT : v ∈ T
      · exact Or.inl hvT
      · exact Or.inr ⟨hv, hvT⟩

/-- A maximum matching supported in S that exposes a vertex of S gains exactly one
edge after extending S by a suitable single vertex outside S. -/
private theorem one_vertex_matching_augmentation [Finite V] (S : Set V)
    (hP : P.IsPerfectMatching) (hM : M.IsMatching) (hMS : M.verts ⊆ S)
    (hmax : ∀ N : F.Subgraph, N.IsMatching → N.verts ⊆ S → N.edgeSet.ncard ≤ M.edgeSet.ncard)
    (ha : ∃ a ∈ S, a ∉ M.verts) :
    ∃ x ∉ S, ∃ N : F.Subgraph, N.IsMatching ∧ N.verts ⊆ insert x S ∧
      N.edgeSet.ncard = M.edgeSet.ncard + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨a, haS, haM⟩ := ha
  obtain ⟨b, p, hp, hn, _, hterminal⟩ :=
    exists_terminal_path S haS (symmDiff_unique_neighbor_of_exposed hP haM)
      (ncard_neighbors_symmDiff_le_two hM hP)
  have hbM : b ∉ M.verts := by
    intro hbM
    exact exposed_of_symmDiff_unique_neighbor hM hP
      (p.toSubgraph_adj_snd hn).adj_sub (hterminal (hMS hbM)) hbM
  obtain ⟨N, hN, hNv⟩ := flip_path hM hP hp hn haM hbM
  have hab : a ≠ b := by
    intro he
    have hendpoints : p.getVert 0 = p.getVert p.length := by simp [he]
    have := hp.getVert_injOn (by simp) (by simp) hendpoints
    exact hn (Walk.length_eq_zero_iff.mp this.symm)
  have hcard := matching_verts_ncard hN
  have hcardM := matching_verts_ncard hM
  rw [hNv, Set.ncard_insert_of_notMem (by simpa [hab] using haM),
    Set.ncard_insert_of_notMem hbM, hcardM] at hcard
  have hgain : N.edgeSet.ncard = M.edgeSet.ncard + 1 := by omega
  have hbS : b ∉ S := by
    intro hbS
    have hNS : N.verts ⊆ S := by
      rw [hNv]
      exact Set.insert_subset haS (Set.insert_subset hbS hMS)
    have := hmax N hN hNS
    omega
  refine ⟨b, hbS, N, hN, ?_, hgain⟩
  rw [hNv]
  exact Set.insert_subset (Set.mem_insert_of_mem _ haS)
    (Set.insert_subset (Set.mem_insert _ _) (hMS.trans (Set.subset_insert _ _)))

end Augmentation

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- The prescribed maximal induced colorable orders, including the saturated levels. -/
private def Profile (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (j : ℕ) (S : Set V), Maximal (fun S => (G.induce S).Colorable j) S →
    S.ncard = min (2 * j) (min (j + k) (Fintype.card V))

/-- The equivalent upper bound and extension condition. -/
private def ExtensionProfile (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (j : ℕ) (S : Set V), (G.induce S).Colorable j →
    S.ncard ≤ min (2 * j) (min (j + k) (Fintype.card V)) ∧
    ∃ T : Set V, S ⊆ T ∧ (G.induce T).Colorable j ∧
      T.ncard = min (2 * j) (min (j + k) (Fintype.card V))

private theorem profile_iff_extension : Profile G k ↔ ExtensionProfile G k := by
  classical
  constructor
  · intro hp j S hs
    let C : Set (Set V) := { T | S ⊆ T ∧ (G.induce T).Colorable j }
    obtain ⟨T, ht⟩ := (Set.toFinite C).exists_maximal ⟨S, Set.Subset.rfl, hs⟩
    have hmax : Maximal (fun U => (G.induce U).Colorable j) T := by
      refine ⟨ht.1.2, ?_⟩
      intro U hu htu
      exact ht.2 (show U ∈ C from ⟨ht.1.1.trans htu, hu⟩) htu
    have hc := hp j T hmax
    exact ⟨hc ▸ Set.ncard_le_ncard ht.1.1, T, ht.1.1, ht.1.2, hc⟩
  · intro hp j S hs
    obtain ⟨_, T, hst, ht, hc⟩ := hp j S hs.1
    have hEq := Set.Subset.antisymm hst (hs.2 ht hst)
    exact hEq ▸ hc

omit [Fintype V] in
private theorem map_matching {W : Type*} {F : SimpleGraph W} (f : H ↪g F)
    {M : H.Subgraph} (hM : M.IsMatching) : (M.map f.toHom).IsMatching := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hxy, hy⟩ := hM hx
  refine ⟨f y, ⟨x, y, hxy, rfl, rfl⟩, ?_⟩
  rintro z ⟨x', y', h', hx', rfl⟩
  have he : x' = x := f.injective hx'
  subst x'
  exact congrArg f (hy _ h')

omit [Fintype V] in
private theorem map_matching_card {W : Type*} [Finite W] {F : SimpleGraph W}
    (f : H ↪g F) (M : H.Subgraph) :
    (M.map f.toHom).edgeSet.ncard = M.edgeSet.ncard := by
  rw [Subgraph.edgeSet_map]
  apply Set.ncard_image_of_injective
  exact Sym2.map.injective f.injective

omit [Fintype V] in
private theorem induce_matching_map [Finite V] {S : Set V} {M : (H.induce S).Subgraph}
    (hM : M.IsMatching) :
    (M.map (Embedding.induce S).toHom).IsMatching ∧
    (M.map (Embedding.induce S).toHom).verts ⊆ S ∧
    (M.map (Embedding.induce S).toHom).edgeSet.ncard = M.edgeSet.ncard := by
  refine ⟨map_matching (Embedding.induce S) hM, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · exact map_matching_card (Embedding.induce S) M

omit [Fintype V] in
private theorem induce_matching_comap [Finite V] {S : Set V} {M : H.Subgraph}
    (hM : M.IsMatching) (hMS : M.verts ⊆ S) :
    (M.comap (Embedding.induce S).toHom).IsMatching ∧
    (M.comap (Embedding.induce S).toHom).edgeSet.ncard = M.edgeSet.ncard := by
  let f : H.induce S ↪g H := Embedding.induce S
  let N := M.comap f.toHom
  have hN : N.IsMatching := by
    intro x hx
    obtain ⟨y, hxy, hy⟩ := hM (show (x : V) ∈ M.verts from hx)
    let y' : S := ⟨y, hMS (M.edge_vert hxy.symm)⟩
    refine ⟨y', ⟨hxy.adj_sub, hxy⟩, ?_⟩
    intro z hz
    exact Subtype.ext (hy _ hz.2)
  have hmap : N.map f.toHom = M := by
    ext v w
    · constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hv
        exact ⟨⟨v, hMS hv⟩, hv, rfl⟩
    · constructor
      · rintro ⟨x, y, hxy, rfl, rfl⟩
        exact hxy.2
      · intro hvw
        exact ⟨⟨v, hMS (M.edge_vert hvw)⟩, ⟨w, hMS (M.edge_vert hvw.symm)⟩,
          ⟨hvw.adj_sub, hvw⟩, rfl, rfl⟩
  exact ⟨hN, (map_matching_card f N).symm.trans (congrArg (fun M => M.edgeSet.ncard) hmap)⟩

omit [Fintype V] in
/-- Ambient supported form of the exact induced coloring and matching bridge. -/
private theorem colorable_iff_supported_matching [Finite V]
    (hH : H.CliqueFree 3) (S : Set V) (j : ℕ) :
    (Hᶜ.induce S).Colorable j ↔
      ∃ M : H.Subgraph, M.IsMatching ∧ M.verts ⊆ S ∧ S.ncard ≤ j + M.edgeSet.ncard := by
  have hb := colorable_induce_iff_matching Hᶜ H rfl hH S j
  constructor
  · intro hc
    obtain ⟨M, hM, hn⟩ := hb.mp hc
    obtain ⟨hm, hsub, hcard⟩ := induce_matching_map hM
    exact ⟨_, hm, hsub, hcard ▸ hn⟩
  · rintro ⟨M, hM, hsub, hcard⟩
    obtain ⟨hm, he⟩ := induce_matching_comap hM hsub
    refine hb.mpr ⟨_, hm, ?_⟩
    change S.ncard ≤ j + (M.comap (Embedding.induce S).toHom).edgeSet.ncard
    rwa [he]

omit [Fintype V] in
private theorem exists_maximum_supported_matching [Finite V] (H : SimpleGraph V) (S : Set V) :
    ∃ M : H.Subgraph, M.IsMatching ∧ M.verts ⊆ S ∧
      ∀ N : H.Subgraph, N.IsMatching → N.verts ⊆ S → N.edgeSet.ncard ≤ M.edgeSet.ncard := by
  classical
  let C : Set H.Subgraph := { M | M.IsMatching ∧ M.verts ⊆ S }
  have hbot : (⊥ : H.Subgraph) ∈ C := by
    change (⊥ : H.Subgraph).IsMatching ∧ (⊥ : H.Subgraph).verts ⊆ S
    simp [Subgraph.IsMatching]
  let s := (Set.toFinite C).toFinset
  obtain ⟨M, hm, hmax⟩ := Finset.exists_max_image s (fun M => M.edgeSet.ncard)
    ⟨⊥, by simpa only [s, Set.Finite.mem_toFinset] using hbot⟩
  have hM : M ∈ C := by simpa only [s, Set.Finite.mem_toFinset] using hm
  refine ⟨M, hM.1, hM.2, fun N hn hns => hmax N ?_⟩
  simpa only [s, Set.Finite.mem_toFinset] using (show N ∈ C from ⟨hn, hns⟩)

/-- The Hall condition stated as perfect cross matchings on every k-subset
of the independent side of the complement. -/
def HallPartition (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ A : Set V, A.ncard = k ∧ H.IsIndepSet Aᶜ ∧
    ∀ Y : Set V, Y ⊆ Aᶜ → Y.ncard = k →
      ∃ M : H.Subgraph, M.IsMatching ∧ M.verts = A ∪ Y ∧
        ∀ ⦃x y : V⦄, M.Adj x y → (x ∈ A ↔ y ∈ Y)

private theorem triangleFree_of_extension (hp : ExtensionProfile Hᶜ k) :
    H.CliqueFree 3 := by
  classical
  intro s hs
  have hcolor : (Hᶜ.induce (s : Set V)).Colorable 1 := by
    rw [colorable_one_iff]
    ext x y
    simp only [induce_adj, compl_adj, bot_adj, iff_false, not_and]
    intro hne
    exact fun h => h (hs.isClique x.property y.property hne)
  have hbound := (hp 1 (s : Set V) hcolor).1
  rw [Set.ncard_coe_finset, hs.card_eq] at hbound
  exact (by omega : False)

private theorem matching_le_of_extension (hH : H.CliqueFree 3)
    (hp : ExtensionProfile Hᶜ k) {M : H.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ k := by
  have hc := (colorable_iff_supported_matching hH M.verts M.edgeSet.ncard).mpr
    ⟨M, hM, Set.Subset.rfl, by rw [matching_verts_ncard hM]; omega⟩
  have h := (hp _ _ hc).1
  rw [matching_verts_ncard hM] at h
  omega

private theorem matching_size_of_extension (hH : H.CliqueFree 3)
    (hp : ExtensionProfile Hᶜ k) (hn : 2 * k + 2 ≤ Fintype.card V) :
    ∃ M : H.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k := by
  have he : (Hᶜ.induce (∅ : Set V)).Colorable k := Colorable.of_isEmpty _
  obtain ⟨_, S, _, hs, hcard⟩ := hp k ∅ he
  have hs' : S.ncard = 2 * k := by omega
  obtain ⟨M, hM, _, hm⟩ := (colorable_iff_supported_matching hH S k).mp hs
  have hmax := matching_le_of_extension hH hp hM
  exact ⟨M, hM, by omega⟩

private theorem exposure_of_extension (hH : H.CliqueFree 3)
    (hp : ExtensionProfile Hᶜ k) (hn : 2 * k + 2 ≤ Fintype.card V)
    {r : ℕ} (hr : r ≤ 2) :
    SimultaneousExposure H k r := by
  intro T hT
  rintro ⟨M, hM, hsub, hcard⟩
  let j := Fintype.card V - k - r
  have hTc := Set.ncard_add_ncard_compl T
  rw [Nat.card_eq_fintype_card] at hTc
  have hc : (Hᶜ.induce Tᶜ).Colorable j :=
    (colorable_iff_supported_matching hH _ _).mpr ⟨M, hM, hsub, by dsimp [j]; omega⟩
  obtain ⟨_, U, hTU, hU, hUc⟩ := hp j Tᶜ hc
  have hUcard : U.ncard = Fintype.card V - r := by dsimp [j] at hUc; omega
  obtain ⟨N, hN, hNU, hcN⟩ := (colorable_iff_supported_matching hH U j).mp hU
  have hmax := matching_le_of_extension hH hp hN
  have hNk : N.edgeSet.ncard = k := by dsimp [j] at hcN; omega
  refine ⟨N, hN, hNk, ?_⟩
  have hincl : Uᶜ ⊆ T \ N.verts := by
    intro x hx
    refine ⟨?_, fun hm => hx (hNU hm)⟩
    by_contra hnot
    exact hx (hTU hnot)
  have hUc' := Set.ncard_add_ncard_compl U
  rw [Nat.card_eq_fintype_card] at hUc'
  have hle := Set.ncard_le_ncard hincl
  omega

omit [Fintype V] in
private theorem indep_card_le_colorable {A S : Set V} (hind : H.IsIndepSet A)
    {j : ℕ} (hc : (Hᶜ.induce S).Colorable j) (hsub : A ⊆ S) :
    A.ncard ≤ j := by
  let f : A → S := fun x => ⟨x, hsub x.property⟩
  apply hc.card_le_of_pairwise_adj f
  intro x y hne
  exact (H.compl_adj _ _).mpr
    ⟨fun he => hne (Subtype.ext he), hind x.property y.property (fun he => hne (Subtype.ext he))⟩

omit [Fintype V] in
private theorem indep_colorable_one_per_vertex [Finite V] {Y : Set V} (j : ℕ) (hY : Y.ncard ≤ j) :
    (Hᶜ.induce Y).Colorable j := by
  classical
  let := Fintype.ofFinite Y
  apply (Hᶜ.induce Y).colorable_of_fintype.mono
  simpa [Set.fintypeCard_eq_ncard] using hY

private theorem hall_of_profile (hn : 2 * k + 2 ≤ Fintype.card V)
    (hp : Profile Hᶜ k) : H.CliqueFree 3 ∧ HallPartition H k := by
  have hp' := profile_iff_extension.mp hp
  have hH := triangleFree_of_extension hp'
  obtain ⟨M, hM, hk⟩ := matching_size_of_extension hH hp' hn
  obtain ⟨A, hA, hind, hbarrier⟩ := exists_barrier_of_exposure M hM hk
    (fun _ hN => matching_le_of_extension hH hp' hN) (by omega)
    (exposure_of_extension hH hp' hn (by decide : 1 ≤ 2))
    (exposure_of_extension hH hp' hn (by decide : 2 ≤ 2))
  refine ⟨hH, A, hA, hind, ?_⟩
  intro Y hY hYcard
  obtain ⟨_, S, hYS, hc, hS⟩ := hp' k Y (indep_colorable_one_per_vertex k hYcard.le)
  have hSc : S.ncard = 2 * k := by omega
  obtain ⟨N, hN, hNS, hNc⟩ := (colorable_iff_supported_matching hH S k).mp hc
  have hmax := matching_le_of_extension hH hp' hN
  have hNk : N.edgeSet.ncard = k := by omega
  have hNv := matching_verts_ncard hN
  have hNS' : N.verts = S := Set.eq_of_subset_of_ncard_le hNS (by omega)
  obtain ⟨hAN, hcross⟩ := hbarrier N hN hNk
  have hAS : A ⊆ S := hAN.trans hNS
  have hdis : Disjoint A Y := Set.disjoint_left.mpr (fun x hx hy => hY hy hx)
  have hUnion := Set.ncard_union_eq hdis
  have hUnionS : A ∪ Y = S := Set.eq_of_subset_of_ncard_le
    (Set.union_subset hAS hYS) (by omega)
  refine ⟨N, hN, hNS'.trans hUnionS.symm, ?_⟩
  intro x y hxy
  have hxyCross := hcross hxy
  have hyS : y ∈ A ∪ Y := hUnionS.symm ▸ hNS (N.edge_vert hxy.symm)
  constructor
  · intro hx
    exact hyS.resolve_left (hxyCross.mp hx)
  · intro hy
    exact hxyCross.mpr (hY hy)

omit [Fintype V] in
/-- Inside the support of a perfect matching, any colorable set of order
less than twice the number of colors can grow by one vertex. -/
private theorem extend_one_inside_perfect_support [Finite V] (hH : H.CliqueFree 3)
    {P : H.Subgraph} (hP : P.IsMatching) {R S : Set V} (hPR : P.verts = R)
    (hSR : S ⊆ R) {j : ℕ} (hc : (Hᶜ.induce S).Colorable j)
    (hsmall : S.ncard < 2 * j) (hR : 2 * j ≤ R.ncard) :
    ∃ x ∈ R, x ∉ S ∧ (Hᶜ.induce (insert x S)).Colorable j := by
  classical
  obtain ⟨M, hM, hMS, hmax⟩ := exists_maximum_supported_matching H S
  obtain ⟨L, hL, hLS, hLc⟩ := (colorable_iff_supported_matching hH S j).mp hc
  have hbound : S.ncard ≤ j + M.edgeSet.ncard := by
    have := hmax L hL hLS
    omega
  by_cases hslack : S.ncard + 1 ≤ j + M.edgeSet.ncard
  · obtain ⟨x, hxR, hxS⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard (show S.ncard < R.ncard by omega)
    refine ⟨x, hxR, hxS, (colorable_iff_supported_matching hH _ _).mpr ⟨M, hM,
      hMS.trans (Set.subset_insert _ _), ?_⟩⟩
    rw [Set.ncard_insert_of_notMem hxS]
    exact hslack
  · have hMv := matching_verts_ncard hM
    have hEx : M.verts.ncard < S.ncard := by omega
    obtain ⟨a, haS, haM⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard hEx
    let f : H.induce R ↪g H := Embedding.induce R
    let P' := P.comap f.toHom
    let M' := M.comap f.toHom
    let S' : Set R := Subtype.val ⁻¹' S
    have hP' : P'.IsPerfectMatching := by
      refine ⟨(induce_matching_comap hP (hPR ▸ Set.Subset.rfl)).1, ?_⟩
      intro v
      change (v : V) ∈ P.verts
      rw [hPR]
      exact v.property
    obtain ⟨hM', hM'card⟩ := induce_matching_comap hM (hMS.trans hSR)
    have hM'S' : M'.verts ⊆ S' := fun _ hv => hMS hv
    have hM'max (N : (H.induce R).Subgraph) (hN : N.IsMatching)
        (hNS' : N.verts ⊆ S') : N.edgeSet.ncard ≤ M'.edgeSet.ncard := by
      have hNM : (N.map f.toHom).verts ⊆ S := by
        rintro _ ⟨v, hv, rfl⟩
        exact hNS' hv
      have hle := hmax _ (map_matching f hN) hNM
      rw [map_matching_card f N] at hle
      exact hM'card.symm ▸ hle
    have ha' : ∃ v ∈ S', v ∉ M'.verts :=
      ⟨⟨a, hSR haS⟩, haS, haM⟩
    obtain ⟨x, hx, N, hN, hNS', hNc⟩ :=
      one_vertex_matching_augmentation S' hP' hM' hM'S' hM'max ha'
    have hxS : (x : V) ∉ S := hx
    refine ⟨(x : V), x.property, hxS, (colorable_iff_supported_matching hH _ _).mpr
      ⟨N.map f.toHom, map_matching f hN, ?_, ?_⟩⟩
    · rintro _ ⟨v, hv, rfl⟩
      rcases Set.mem_insert_iff.mp (hNS' hv) with he | hs
      · exact Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val he))
      · exact Set.mem_insert_of_mem _ hs
    · rw [Set.ncard_insert_of_notMem hxS, map_matching_card f N, hNc]
      change S.ncard + 1 ≤ j + (M'.edgeSet.ncard + 1)
      change M'.edgeSet.ncard = M.edgeSet.ncard at hM'card
      rw [hM'card]
      omega

omit [Fintype V] in
private theorem colorable_order_le_twice [Finite V] (hH : H.CliqueFree 3)
    {S : Set V} {j : ℕ} (hc : (Hᶜ.induce S).Colorable j) :
    S.ncard ≤ 2 * j := by
  obtain ⟨M, hM, hMS, hMc⟩ := (colorable_iff_supported_matching hH S j).mp hc
  have hle := Set.ncard_le_ncard hMS
  rw [matching_verts_ncard hM] at hle
  omega

omit [Fintype V] in
private theorem subset_union_inter_compl (S A : Set V) :
    S ⊆ A ∪ (S ∩ Aᶜ) := by
  intro v hv
  by_cases ha : v ∈ A
  · exact Or.inl ha
  · exact Or.inr ⟨hv, ha⟩

omit [Fintype V] in
private theorem card_union_with_compl_subset [Finite V] {A Y : Set V} (hY : Y ⊆ Aᶜ) :
    (A ∪ Y).ncard = A.ncard + Y.ncard :=
  Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ ha hy => hY hy ha))

omit [Fintype V] in
private theorem union_card_and_matching [Finite V] {A Y : Set V} {P : H.Subgraph}
    (hY : Y ⊆ Aᶜ) (hA : A.ncard = k) (hYc : Y.ncard = k)
    (hP : P.IsMatching) (hPR : P.verts = A ∪ Y) :
    (A ∪ Y).ncard = 2 * k ∧ P.edgeSet.ncard = k := by
  have hc := card_union_with_compl_subset hY
  have hm := matching_verts_ncard hP
  rw [hPR] at hm
  omega

private theorem profile_of_hall (hH : H.CliqueFree 3) (hn : 2 * k + 2 ≤ Fintype.card V)
    (hh : HallPartition H k) : Profile Hᶜ k := by
  classical
  obtain ⟨A, hA, hind, hcross⟩ := hh
  have hBcard := Set.ncard_add_ncard_compl A
  rw [Nat.card_eq_fintype_card] at hBcard
  intro j S hS
  have hc := hS.1
  have hpart : (S ∩ Aᶜ).ncard ≤ j :=
    indep_card_le_colorable (hind.mono Set.inter_subset_right) hc Set.inter_subset_left
  have hSle := colorable_order_le_twice hH hc
  by_cases hj : j ≤ k
  · obtain ⟨Y, hSY, hY, hYc⟩ := Set.exists_subsuperset_card_eq
      (Set.inter_subset_right : S ∩ Aᶜ ⊆ Aᶜ) (hpart.trans hj)
      (show k ≤ Aᶜ.ncard by omega)
    obtain ⟨P, hP, hPR, _⟩ := hcross Y hY hYc
    have hR := (union_card_and_matching hY hA hYc hP hPR).1
    have hSR := (subset_union_inter_compl S A).trans (Set.union_subset_union_right A hSY)
    have hSc : S.ncard = 2 * j := by
      by_contra hne
      obtain ⟨x, _, hxS, hx⟩ := extend_one_inside_perfect_support hH hP hPR hSR hc
        (by omega) (by omega)
      exact hxS (hS.2 hx (Set.subset_insert _ _) (Set.mem_insert _ _))
    omega
  · let m := min j Aᶜ.ncard
    have hkm : k ≤ m := by dsimp [m]; omega
    have hpart' : (S ∩ Aᶜ).ncard ≤ m :=
      le_min hpart (Set.ncard_le_ncard Set.inter_subset_right)
    obtain ⟨Y, hSY, hY, hYc⟩ := Set.exists_subsuperset_card_eq
      (Set.inter_subset_right : S ∩ Aᶜ ⊆ Aᶜ) hpart' (min_le_right _ _)
    obtain ⟨Z, hZY, hZc⟩ := Set.exists_subset_card_eq (show k ≤ Y.ncard by omega)
    obtain ⟨P, hP, hPR, _⟩ := hcross Z (hZY.trans hY) hZc
    have hPc := (union_card_and_matching (hZY.trans hY) hA hZc hP hPR).2
    have hR := card_union_with_compl_subset hY
    have hcolor : (Hᶜ.induce (A ∪ Y)).Colorable j :=
      (colorable_iff_supported_matching hH _ _).mpr
        ⟨P, hP, hPR ▸ Set.union_subset_union_right A hZY, by dsimp [m] at hYc; omega⟩
    have hSR := (subset_union_inter_compl S A).trans (Set.union_subset_union_right A hSY)
    have hEq : S = A ∪ Y := Set.Subset.antisymm hSR (hS.2 hcolor hSR)
    rw [hEq, hR]
    dsimp [m] at hYc
    omega

/-- The finite published sequence, indexed from 1 to the chromatic number. -/
def PaperSequence (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.chromaticNumber = (↑(Fintype.card V - k) : ℕ∞) ∧
    ∀ (j : ℕ), 1 ≤ j → j ≤ Fintype.card V - k → ∀ S : Set V,
      Maximal (fun S => (G.induce S).Colorable j) S →
        S.ncard = if j ≤ k then 2 * j else j + k

/-- The saturated profile and the paper's finite sequence express the same
well-hued condition on the stated order range. -/
private theorem profile_iff_paper_sequence (hn : 2 * k + 2 ≤ Fintype.card V) :
    Profile G k ↔ PaperSequence G k := by
  classical
  let n := Fintype.card V
  have hnk : n - k - 1 + 1 = n - k := by dsimp [n]; omega
  have huc : (Set.univ : Set V).ncard = n := by
    simp [n, Set.ncard_univ, Nat.card_eq_fintype_card]
  constructor
  · intro hp
    have he := profile_iff_extension.mp hp
    obtain ⟨_, S, _, hS, hc⟩ := he (n - k) ∅ (Colorable.of_isEmpty _)
    have hc' : S.ncard = n := by dsimp [n] at *; omega
    have hS' : S = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ S) (by omega)
    have hfull : G.Colorable (n - k) :=
      (colorable_congr G.induceUnivIso).mp (hS' ▸ hS)
    have hnfull : ¬ G.Colorable (n - k - 1) := by
      intro hc
      have h := (he _ Set.univ ((colorable_congr G.induceUnivIso).mpr hc)).1
      dsimp [n] at *
      omega
    have hchr := (chromaticNumber_eq_iff_colorable_not_colorable (G := G) (n := n - k - 1)).mpr
      ⟨hnk.symm ▸ hfull, hnfull⟩
    refine ⟨?_, ?_⟩
    · calc
        G.chromaticNumber = (↑(n - k - 1) : ℕ∞) + 1 := hchr
        _ = ↑(n - k - 1 + 1) := by norm_cast
        _ = ↑(n - k) := congrArg (fun x : ℕ => (x : ℕ∞)) hnk
    · intro j hj hjn T hT
      have h := hp j T hT
      split <;> dsimp [n] at * <;> omega
  · rintro ⟨hchr, hseq⟩ j S hS
    by_cases hj0 : j = 0
    · subst j
      have hem := colorable_zero_iff.mp hS.1
      have hS' : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun v hv => hem.false ⟨v, hv⟩)
      simp [hS']
    · by_cases hj : j ≤ n - k
      · have h := hseq j (by omega) hj S hS
        split at h <;> dsimp [n] at * <;> omega
      · have hfull : G.Colorable (n - k) :=
          chromaticNumber_le_iff_colorable.mp (by rw [hchr])
        have hU : (G.induce Set.univ).Colorable j :=
          (colorable_congr G.induceUnivIso).mpr (hfull.mono (by omega))
        have hEq : S = Set.univ := Set.Subset.antisymm
          (Set.subset_univ S) (hS.2 hU (Set.subset_univ S))
        rw [hEq, huc]
        dsimp [n] at *
        omega

/-- Boyer et al. Problem 1, throughout the range `2 * k + 2 ≤ card V`. -/
theorem result (G : SimpleGraph V) {k : ℕ} (hn : 2 * k + 2 ≤ Fintype.card V) :
    PaperSequence G k ↔ Gᶜ.CliqueFree 3 ∧ HallPartition Gᶜ k := by
  rw [← profile_iff_paper_sequence hn]
  have h : Profile Gᶜᶜ k ↔ Gᶜ.CliqueFree 3 ∧ HallPartition Gᶜ k :=
    ⟨hall_of_profile hn, fun h => profile_of_hall h.1 hn h.2⟩
  simpa only [compl_compl] using h

end D5.S3.Combinatorics.Graph.Coloring.BoyerProblemOne
