/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem1
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/BabuProblem1
   mirror-E: none(waiver:analytical-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: The distance-two mutual-visibility coloring number of a block graph is a minimum over cut-vertex neighborhoods, yielding the equality criterion with the clique partition number. -/

import D5.S3.Combinatorics.Graph.Eccentric.SubgraphCoreBlock
import D5.S3.Combinatorics.Graph.Chordal.EliminationForest
import D5.S3.Combinatorics.Graph.MutualVisibility.DistanceTwoColoring
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem1

open SimpleGraph Finset
open D5.S3.Combinatorics.Graph.Eccentric.SubgraphCoreBlock
open D5.S3.Combinatorics.Graph.Eccentric.DePatraBridge
open D5.S3.Combinatorics.Graph.MutualVisibility.DistanceTwoColoring

variable {V : Type} {G : SimpleGraph V}

/-- Source definition: each maximal connected subgraph without a cut vertex is complete. -/
def BlockGraph (G : SimpleGraph V) : Prop :=
  ∀ B : G.Subgraph, NativeBlock B → B.coe = ⊤

/-- Deleting this vertex separates two other vertices that had been connected.
This handles arbitrary components and does not designate isolated vertices as cut vertices. -/
def CutVertex (G : SimpleGraph V) (z : V) : Prop :=
  ∃ x y : V, x ≠ z ∧ y ≠ z ∧ G.Reachable x y ∧
    ∀ p : G.Walk x y, z ∈ p.support

/-- A cycle remains connected after deleting any one vertex of its support. -/
private theorem cycle_noCut {v : V} (c : G.Walk v v) (hc : c.IsCycle) :
    NoCut c.toSubgraph := by
  classical
  refine ⟨c.toSubgraph_connected, ?_⟩
  intro z
  by_cases hz : z ∈ c.support
  · let r := c.rotate z hz
    have hr : r.IsCycle := hc.rotate hz
    have htail : ¬ r.tail.Nil := by
      rw [← Walk.length_eq_zero_iff, Walk.length_tail]
      have := hr.three_le_length
      omega
    let q := r.tail.dropLast
    have hs : q.support ++ [z] = r.tail.support := Walk.support_dropLast_concat htail
    have hn := hr.isPath_tail.support_nodup
    rw [← hs] at hn
    have hzq : z ∉ q.support := by
      intro hm
      exact (List.nodup_append.mp hn).2.2 z hm z (by simp) rfl
    have hv : q.toSubgraph.verts = (restrict c.toSubgraph ({z}ᶜ : Set V)).verts := by
      ext w
      change w ∈ q.toSubgraph.verts ↔ w ∈ c.toSubgraph.verts ∧ w ≠ z
      rw [q.mem_verts_toSubgraph, c.mem_verts_toSubgraph, ← c.mem_support_rotate_iff z hz,
        ← r.cons_support_tail hr.not_nil, ← hs]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      exact ⟨fun h => ⟨Or.inr (Or.inl h), fun he => hzq (he ▸ h)⟩,
        fun ⟨h, hne⟩ => h.resolve_left hne |>.resolve_right hne⟩
    have hsub : q.toSubgraph ≤ c.toSubgraph := by
      have hq : q.toSubgraph ≤ r.tail.toSubgraph := by
        calc
          q.toSubgraph ≤ (r.tail.dropLast.concat (r.tail.adj_penultimate htail)).toSubgraph := by
            rw [Walk.concat_eq_append, Walk.toSubgraph_append]
            exact le_sup_left
          _ = r.tail.toSubgraph := by rw [Walk.concat_dropLast]
      have ht : r.tail.toSubgraph ≤ r.toSubgraph := by
        calc
          r.tail.toSubgraph ≤ (Walk.cons (r.adj_snd hr.not_nil) r.tail).toSubgraph := le_sup_right
          _ = r.toSubgraph := by rw [r.cons_tail_eq hr.not_nil]
      rw [← c.toSubgraph_rotate hz]
      exact hq.trans ht
    have hle : q.toSubgraph ≤ restrict c.toSubgraph ({z}ᶜ : Set V) :=
      ⟨hv.le, fun _ _ h => ⟨hv.le h.fst_mem, hv.le h.snd_mem, hsub.2 h⟩⟩
    exact (q.toSubgraph_connected.mono hle hv).preconnected
  · have hv : c.toSubgraph.verts = (restrict c.toSubgraph ({z}ᶜ : Set V)).verts := by
      ext w
      change w ∈ c.toSubgraph.verts ↔ w ∈ c.toSubgraph.verts ∧ w ≠ z
      exact ⟨fun h => ⟨h, fun he => hz (he ▸ (c.mem_verts_toSubgraph.mp h))⟩, And.left⟩
    have hle : c.toSubgraph ≤ restrict c.toSubgraph ({z}ᶜ : Set V) :=
      ⟨hv.le, fun _ _ h => ⟨hv.le h.fst_mem, hv.le h.snd_mem, h⟩⟩
    exact (c.toSubgraph_connected.mono hle hv).preconnected

private theorem cycle_clique [Finite V] (hG : BlockGraph G) {v : V} (c : G.Walk v v)
    (hc : c.IsCycle) : G.IsClique {w | w ∈ c.support} := by
  classical
  obtain ⟨B, hle, hB⟩ := Finite.exists_le_maximal (cycle_noCut c hc)
  intro x hx y hy hxy
  have hxB := hle.1 (c.mem_verts_toSubgraph.mpr hx)
  have hyB := hle.1 (c.mem_verts_toSubgraph.mpr hy)
  have ha : B.coe.Adj ⟨x, hxB⟩ ⟨y, hyB⟩ := by
    rw [hG B hB]
    exact fun e => hxy (congrArg Subtype.val e)
  exact B.adj_sub ha

/-- Two nonadjacent neighbors of a vertex lie in distinct components after its deletion. -/
private theorem separates_of_nonadjacent_neighbors [Finite V] (hG : BlockGraph G)
    {x y z : V} (hx : G.Adj z x) (hy : G.Adj z y) (hne : x ≠ y)
    (hn : ¬ G.Adj x y) (p : G.Walk x y) : z ∈ p.support := by
  classical
  by_contra hzp
  let q := p.toPath.val
  have hq : q.IsPath := p.toPath.property
  have hzq : z ∉ q.support := fun h => hzp (p.support_toPath_subset_support h)
  let c : G.Walk z z := .cons hx (q.concat hy.symm)
  have htail : c.tail.IsPath := by
    simpa [c] using hq.concat hzq hy.symm
  have hlen : 0 < q.length := by
    by_contra! h
    exact hne (Walk.length_eq_zero_iff.mp (by omega : q.length = 0)).eq
  have hc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨htail, by simp [c]; omega⟩
  have hxs : x ∈ c.support := by simp [c]
  have hys : y ∈ c.support := by simp [c]
  exact hn (cycle_clique hG c hc hxs hys hne)

private theorem cut_of_nonadjacent_neighbors [Finite V] (hG : BlockGraph G)
    {x y z : V} (hx : G.Adj z x) (hy : G.Adj z y) (hne : x ≠ y)
    (hn : ¬ G.Adj x y) : CutVertex G z :=
  ⟨x, y, hx.ne.symm, hy.ne.symm, hx.symm.reachable.trans hy.reachable,
    separates_of_nonadjacent_neighbors hG hx hy hne hn⟩

private theorem blockGraph_chordal [Finite V] (hG : BlockGraph G) : G.IsChordal := by
  intro v c hc hlen
  have h2 : c.getVert 2 ∈ c.support := c.getVert_mem_support 2
  have hd : c.getVert 2 ≠ v := by
    intro h
    have := (hc.getVert_endpoint_iff (by omega : 2 ≤ c.length)).mp h
    omega
  refine ⟨v, c.getVert 2, c.start_mem_support, h2,
    cycle_clique hG c hc c.start_mem_support h2 hd.symm, ?_⟩
  intro he
  have ha : c.getVert 2 ∈ c.toSubgraph.neighborSet v :=
    (Walk.adj_toSubgraph_iff_mem_edges.mpr he)
  rw [hc.neighborSet_toSubgraph_endpoint] at ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Walk.snd, Walk.penultimate] at ha
  rcases ha with h | h
  · have := hc.getVert_injOn (show 2 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega)
      (show 1 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega) h
    omega
  · have := hc.getVert_injOn (show 2 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega)
      (show c.length - 1 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega) h
    omega

/-- Distance-two mutual visibility in the original host graph. -/
private def DMV (G : SimpleGraph V) (S : Finset V) : Prop :=
  Visible G S ∧ ∀ u ∈ S, ∀ v ∈ S, G.dist u v ≤ 2

private theorem dmv_mono {S T : Finset V} (hST : S ⊆ T) (hT : DMV G T) : DMV G S :=
  ⟨visible_mono hST hT.1, fun u hu v hv => hT.2 u (hST hu) v (hST hv)⟩

/-- For two different vertices, the only possible geodesics are an edge
or a two-edge walk whose middle is outside the color class. -/
private theorem dmv_iff_pair [Finite V] {S : Finset V} : DMV G S ↔
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      G.Adj u v ∨ ∃ m, G.Adj u m ∧ G.Adj m v ∧ m ∉ S := by
  classical
  let := Fintype.ofFinite V
  let color : V → Option V := fun x => if x ∈ S then none else some x
  have hnone : colorFiber color none = S := by
    ext x
    simp [colorFiber, color]
  have hsome (x : V) : colorFiber color (some x) ⊆ {x} := by
    intro y hy
    have hc := mem_colorFiber.mp hy
    by_cases hs : y ∈ S <;> simp_all [color]
  have hvalid : IsColoring G color ↔ DMV G S := by
    constructor
    · intro h
      simpa only [hnone, DMV] using h none
    · intro h c
      cases c with
      | none => simpa only [hnone, DMV] using h
      | some x =>
        constructor
        · exact visible_mono (hsome x) (visible_singleton G x)
        · intro u hu v hv
          have hu' := Finset.mem_singleton.mp (hsome x hu)
          have hv' := Finset.mem_singleton.mp (hsome x hv)
          simp [hu', hv']
  rw [← hvalid, ← pairCheck_iff_isColoring]
  constructor
  · intro h u hu v hv hne
    have hc : color u = color v := by simp [color, hu, hv]
    rcases h u v hne hc with ha | ⟨m, hum, hmv, hm⟩
    · exact Or.inl ha
    · exact Or.inr ⟨m, hum, hmv, fun hs => hm (by simp [color, hu, hs])⟩
  · intro h u v hne hc
    by_cases hu : u ∈ S
    · have hv : v ∈ S := by
        by_contra hv
        simp [color, hu, hv] at hc
      rcases h u hu v hv hne with ha | ⟨m, hum, hmv, hm⟩
      · exact Or.inl ha
      · exact Or.inr ⟨m, hum, hmv, by simp [color, hu, hm]⟩
    · exfalso
      by_cases hv : v ∈ S
      · simp [color, hu, hv] at hc
      · exact hne (by simpa [color, hu, hv] using hc)

private theorem dmv_of_clique [Finite V] {S : Finset V} (h : G.IsClique (S : Set V)) : DMV G S :=
  dmv_iff_pair.mpr (fun _ hu _ hv hne => Or.inl (h hu hv hne))

private theorem dmv_of_neighbors [Finite V] {S : Finset V} {z : V}
    (h : ∀ u ∈ S, G.Adj z u) : DMV G S := by
  apply dmv_iff_pair.mpr
  intro u hu v hv _
  exact Or.inr ⟨z, (h u hu).symm, h v hv, fun hz => G.irrefl (h z hz)⟩

private theorem avoiding_walk [Finite V] {S : Finset V} (h : DMV G S)
    {a b z : V} (ha : a ∈ S) (hb : b ∈ S) (haz : a ≠ z) (hbz : b ≠ z)
    (hzb : ¬ G.Adj z b) : ∃ p : G.Walk a b, z ∉ p.support := by
  by_cases hab : a = b
  · subst b
    exact ⟨.nil, by simpa using haz.symm⟩
  rcases dmv_iff_pair.mp h a ha b hb hab with hadj | ⟨m, ham, hmb, _⟩
  · exact ⟨hadj.toWalk, by simpa using And.intro haz.symm hbz.symm⟩
  · have hm : z ≠ m := fun he => hzb (he.symm ▸ hmb)
    exact ⟨.cons ham (.cons hmb .nil), by simp [haz.symm, hbz.symm, hm]⟩

/-- The exact description of all 2DMV classes, including the empty class. -/
private theorem dmv_iff_clique_or_cut_neighbors [Finite V] (hG : BlockGraph G) (S : Finset V) :
    DMV G S ↔ G.IsClique (S : Set V) ∨
      ∃ z, CutVertex G z ∧ ∀ u ∈ S, G.Adj z u := by
  constructor
  · intro h
    by_cases hc : G.IsClique (S : Set V)
    · exact Or.inl hc
    · right
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, hn⟩ := G.not_isClique_iff.mp hc
      have hne : x ≠ y := fun he => hxy (Subtype.ext he)
      obtain ⟨z, hxz, hzy, hz⟩ := (dmv_iff_pair.mp h x hx y hy hne).resolve_left hn
      refine ⟨z, cut_of_nonadjacent_neighbors hG hxz.symm hzy hne hn, ?_⟩
      intro u hu
      by_contra hzu
      have huz : u ≠ z := fun he => hz (he ▸ hu)
      obtain ⟨p, hp⟩ := avoiding_walk h hx hu hxz.ne huz hzu
      obtain ⟨q, hq⟩ := avoiding_walk h hy hu hzy.ne.symm huz hzu
      have hm := separates_of_nonadjacent_neighbors hG hxz.symm hzy hne hn
        (p.append q.reverse)
      simp [Walk.mem_support_append_iff, Walk.support_reverse, hp, hq] at hm
  · rintro (hc | ⟨z, _, hz⟩)
    · exact dmv_of_clique hc
    · exact dmv_of_neighbors hz

/-- Finite covers may overlap. Under hereditary admissibility this has the same minimum as partitions. -/
private def Covers (P : Finset V → Prop) (U : Finset V) (F : Finset (Finset V)) : Prop :=
  (∀ C ∈ F, P C) ∧ ∀ x ∈ U, ∃ C ∈ F, x ∈ C

private noncomputable def coverNum (P : Finset V → Prop) (U : Finset V) : ℕ :=
  sInf {n | ∃ F : Finset (Finset V), Covers P U F ∧ F.card = n}

private theorem coverNum_le {P : Finset V → Prop} {U : Finset V} {F : Finset (Finset V)}
    (hF : Covers P U F) : coverNum P U ≤ F.card :=
  Nat.sInf_le ⟨F, hF, rfl⟩

private theorem coverNum_attained {P : Finset V → Prop} (hsingle : ∀ x, P {x}) (U : Finset V) :
    ∃ F, Covers P U F ∧ F.card = coverNum P U := by
  classical
  have hF : Covers P U (U.image fun x => {x}) := by
    constructor
    · intro C hC
      obtain ⟨x, _, rfl⟩ := mem_image.mp hC
      exact hsingle x
    · intro x hx
      exact ⟨{x}, mem_image_of_mem _ hx, mem_singleton_self x⟩
  have hn : {n | ∃ F : Finset (Finset V), Covers P U F ∧ F.card = n}.Nonempty :=
    ⟨_, _, hF, rfl⟩
  exact Nat.sInf_mem hn

section Partitions

variable [Fintype V] [DecidableEq V]

/-- Coloring by at most n colors, allowing unused colors. -/
private def Palette (P : Finset V → Prop) (n : ℕ) : Prop :=
  ∃ color : V → Fin n, ∀ c, P (univ.filter fun v => color v = c)

private theorem coverNum_eq_palette (P : Finset V → Prop)
    (hmono : ∀ ⦃S T : Finset V⦄, S ⊆ T → P T → P S)
    (hsingle : ∀ x, P {x}) : coverNum P univ = sInf {n | Palette P n} := by
  classical
  obtain ⟨F, hF, hcard⟩ := coverNum_attained hsingle (univ : Finset V)
  have hpal : Palette P F.card := by
    have ex : ∀ x : V, ∃ C : F, x ∈ C.val := by
      intro x
      obtain ⟨C, hC, hx⟩ := hF.2 x (mem_univ x)
      exact ⟨⟨C,hC⟩, hx⟩
    choose f hf using ex
    let e : F ≃ Fin F.card :=
      (Fintype.equivFin F).trans (finCongr (Fintype.card_coe F))
    refine ⟨fun x => e (f x), fun i => hmono ?_ (hF.1 (e.symm i).val (e.symm i).property)⟩
    intro x hx
    have he : e (f x) = i := (mem_filter.mp hx).2
    have hfi : f x = e.symm i := e.injective (he.trans (e.apply_symm_apply i).symm)
    simpa only [← hfi] using hf x
  have hupper : sInf {n | Palette P n} ≤ coverNum P univ :=
    hcard ▸ Nat.sInf_le hpal
  have hnonempty : {n | Palette P n}.Nonempty := ⟨_, hpal⟩
  obtain ⟨color, hcolor⟩ := Nat.sInf_mem hnonempty
  let F' := (univ : Finset (Fin (sInf {n | Palette P n}))).image
    (fun c => univ.filter fun v => color v = c)
  have hF' : Covers P univ F' := by
    constructor
    · intro C hC
      obtain ⟨i, _, rfl⟩ := mem_image.mp hC
      exact hcolor i
    · intro x _
      exact ⟨_, mem_image_of_mem _ (mem_univ (color x)), by simp⟩
  have hcard' : F'.card ≤ sInf {n | Palette P n} := by
    simpa [F'] using card_image_le (s := (univ : Finset (Fin (sInf {n | Palette P n}))))
      (f := fun c => univ.filter fun v => color v = c)
  exact le_antisymm (le_trans (coverNum_le hF') hcard') hupper

end Partitions

private noncomputable def thetaOn (G : SimpleGraph V) (U : Finset V) : ℕ :=
  coverNum (fun C => G.IsClique (C : Set V)) U

noncomputable def theta (G : SimpleGraph V) [Fintype V] [DecidableEq V] : ℕ :=
  sInf {n | ∃ color : V → Fin n, ∀ c, G.IsClique (↑(univ.filter fun v => color v = c) : Set V)}

private theorem chi_eq_cover [Fintype V] [DecidableEq V] :
    chi G = coverNum (DMV G) univ := by
  rw [coverNum_eq_palette (DMV G) (fun _ _ h => dmv_mono h)]
  · rfl
  · intro x
    apply dmv_of_clique
    simp

private theorem theta_eq_partition [Fintype V] [DecidableEq V] :
    theta G = thetaOn G univ := by
  symm
  apply coverNum_eq_palette
  · intro S T hST hT
    exact fun _ ha _ hb hab => hT (hST ha) (hST hb) hab
  · intro x
    simp

/-- An independent set meets each clique in at most one vertex. -/
private theorem indep_card_le_cover {U I : Finset V} {F : Finset (Finset V)}
    (hF : Covers (fun C => G.IsClique (C : Set V)) U F)
    (hIU : I ⊆ U) (hI : G.IsIndepSet (I : Set V)) : I.card ≤ F.card := by
  classical
  have ex : ∀ x : I, ∃ C : F, x.val ∈ C.val := by
    intro x
    obtain ⟨C, hC, hx⟩ := hF.2 x.val (hIU x.property)
    exact ⟨⟨C,hC⟩, hx⟩
  choose f hf using ex
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    have hadj := hF.1 (f x).val (f x).property (hf x) (by rw [he]; exact hf y) hn
    exact (hI x.property y.property hn) hadj
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

/-- Dirac's simplicial vertex theorem gives the greedy clique and independent-set witnesses. -/
private theorem chordal_greedy (hG : G.IsChordal) (U : Finset V) :
    ∃ I : Finset V, ∃ F : Finset (Finset V),
      I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧
      Covers (fun C => G.IsClique (C : Set V)) U F ∧ F.card ≤ I.card := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases hU : U.Nonempty
    · obtain ⟨z, hz, hsimp⟩ := hG.exists_simplicial_in_finset U hU
      let C := U.filter (fun v => v = z ∨ G.Adj z v)
      let R := U \ C
      have hzC : z ∈ C := mem_filter.mpr ⟨hz, Or.inl rfl⟩
      have hCU : C ⊆ U := filter_subset _ _
      have hRU : R ⊂ U := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset, ?_⟩
        intro he
        exact (mem_sdiff.mp (show z ∈ R from he ▸ hz)).2 hzC
      obtain ⟨I, F, hIR, hI, hF, hcard⟩ := ih R hRU
      have hcl : G.IsClique (C : Set V) := by
        intro a ha b hb hab
        obtain ⟨haU, haz⟩ := mem_filter.mp ha
        obtain ⟨hbU, hbz⟩ := mem_filter.mp hb
        rcases haz with rfl | haz
        · exact hbz.resolve_left hab.symm
        rcases hbz with rfl | hbz
        · exact haz.symm
        exact hsimp a haU b hbU haz hbz hab
      have hzI : z ∉ I := fun h => (mem_sdiff.mp (hIR h)).2 hzC
      have hno : ∀ x ∈ I, ¬ G.Adj z x := by
        intro x hx ha
        obtain ⟨hxU, hxC⟩ := mem_sdiff.mp (hIR hx)
        exact hxC (mem_filter.mpr ⟨hxU, Or.inr ha⟩)
      refine ⟨insert z I, insert C F, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hz
        · exact sdiff_subset (hIR hx)
      · intro a ha b hb hab
        change a ∈ insert z I at ha
        change b ∈ insert z I at hb
        rcases mem_insert.mp ha with he | haI
        · subst a
          exact hno b ((mem_insert.mp hb).resolve_left hab.symm)
        · rcases mem_insert.mp hb with he | hbI
          · subst b
            exact fun hadj => hno a haI hadj.symm
          · exact hI haI hbI hab
      · constructor
        · intro D hD
          rcases mem_insert.mp hD with rfl | hD
          · exact hcl
          · exact hF.1 D hD
        · intro x hx
          by_cases hxC : x ∈ C
          · exact ⟨C, mem_insert_self _ _, hxC⟩
          · obtain ⟨D, hD, hxD⟩ := hF.2 x (mem_sdiff.mpr ⟨hx,hxC⟩)
            exact ⟨D, mem_insert_of_mem hD, hxD⟩
      · rw [card_insert_of_notMem hzI]
        exact (card_insert_le C F).trans (Nat.add_le_add_right hcard 1)
    · have he : U = ∅ := not_nonempty_iff_eq_empty.mp hU
      subst U
      exact ⟨∅, ∅, by simp, by simp, by simp [Covers], by simp⟩

/-- Independence number on precisely the retained vertices. -/
private noncomputable def alphaOn (G : SimpleGraph V) (U : Finset V) : ℕ :=
  (G.induce (U : Set V)).indepNum

private theorem indepOn_witness (G : SimpleGraph V) (U : Finset V) :
    ∃ I : Finset V, I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧ I.card = alphaOn G U := by
  classical
  obtain ⟨I, hI⟩ := (G.induce (U : Set V)).exists_isNIndepSet_indepNum
  let J := I.map (Function.Embedding.subtype (· ∈ (U : Set V)))
  have hJ : J ⊆ U := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact a.property
  refine ⟨J, hJ, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hI.1 ha hb (fun he => hxy (congrArg Subtype.val he))
  · simpa [J, alphaOn] using hI.2

private theorem indepOn_bound {U I : Finset V} (hIU : I ⊆ U)
    (hI : G.IsIndepSet (I : Set V)) : I.card ≤ alphaOn G U := by
  classical
  let J : Finset (U : Set V) := I.subtype (· ∈ (U : Set V))
  have hJ : (G.induce (U : Set V)).IsIndepSet (J : Set (U : Set V)) := by
    intro a ha b hb hab
    exact hI (mem_subtype.mp ha) (mem_subtype.mp hb) (fun he => hab (Subtype.ext he))
  have hcard : J.card = I.card := by
    change (I.subtype (· ∈ (U : Set V))).card = I.card
    rw [card_subtype]
    congr 1
    exact filter_eq_self.mpr (fun x hx => hIU hx)
  rw [← hcard]
  exact hJ.card_le_indepNum

private theorem thetaOn_eq_alphaOn (hG : G.IsChordal) (U : Finset V) :
    thetaOn G U = alphaOn G U := by
  classical
  obtain ⟨I, F, hIU, hI, hF, hk⟩ := chordal_greedy hG U
  have hle : thetaOn G U ≤ alphaOn G U :=
    (coverNum_le hF).trans (hk.trans (indepOn_bound hIU hI))
  obtain ⟨J, hJU, hJ, hcard⟩ := indepOn_witness G U
  obtain ⟨F', hF', hcard'⟩ := coverNum_attained
    (P := fun C => G.IsClique (C : Set V)) (fun x => by simp) U
  have hlower := indep_card_le_cover hF' hJU hJ
  rw [hcard, hcard'] at hlower
  exact le_antisymm hle hlower

private theorem alphaOn_univ [Fintype V] : alphaOn G univ = G.indepNum := by
  classical
  obtain ⟨I, _, hI, hcard⟩ := indepOn_witness G univ
  obtain ⟨J, hJ⟩ := G.exists_isNIndepSet_indepNum
  have h1 := hI.card_le_indepNum
  have h2 := indepOn_bound (G := G) (U := univ) (subset_univ J) hJ.1
  rw [hcard] at h1
  rw [hJ.2] at h2
  exact le_antisymm h1 h2

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The finite set of cut vertices in the original graph. -/
noncomputable def cutVertices (G : SimpleGraph V) : Finset V := by
  classical
  exact univ.filter (CutVertex G)

/-- The vertices remaining after deletion of the union of open neighborhoods. -/
noncomputable def remaining (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact univ.filter (fun u => ∀ z ∈ S, ¬ G.Adj z u)

omit [DecidableEq V] in
@[simp] private theorem mem_cutVertices {z : V} : z ∈ cutVertices G ↔ CutVertex G z := by
  classical
  simp [cutVertices]

@[simp] private theorem mem_remaining {u : V} {S : Finset V} :
    u ∈ remaining G S ↔ ∀ z ∈ S, ¬ G.Adj z u := by
  classical
  simp [remaining]

private theorem remaining_empty : remaining G ∅ = univ := by
  ext u
  simp

/-- Any choice of centers supplies an upper bound, by covering the residual vertices with cliques. -/
private theorem chi2_le_cost (S : Finset V) :
    chi G ≤ S.card + thetaOn G (remaining G S) := by
  classical
  obtain ⟨F, hF, hcard⟩ := coverNum_attained
    (P := fun C => G.IsClique (C : Set V)) (fun x => by simp) (remaining G S)
  let N := S.image (fun z => G.neighborFinset z)
  let K := N ∪ F
  have hK : Covers (DMV G) univ K := by
    constructor
    · intro C hC
      rcases mem_union.mp hC with hN | hC
      · obtain ⟨z, _, rfl⟩ := mem_image.mp hN
        exact dmv_of_neighbors (fun _ hu => (G.mem_neighborFinset _ _).mp hu)
      · exact dmv_of_clique (hF.1 C hC)
    · intro u _
      by_cases h : u ∈ remaining G S
      · obtain ⟨C, hC, hu⟩ := hF.2 u h
        exact ⟨C, mem_union_right N hC, hu⟩
      · have hex : ∃ z ∈ S, G.Adj z u := by
          rw [mem_remaining] at h
          push Not at h
          exact h
        obtain ⟨z, hz, hzu⟩ := hex
        exact ⟨G.neighborFinset z, mem_union_left F (mem_image_of_mem _ hz), (G.mem_neighborFinset z u).mpr hzu⟩
  have hN : N.card ≤ S.card := card_image_le
  have hcost := (card_union_le N F).trans (Nat.add_le_add_right hN F.card)
  rw [hcard] at hcost
  rw [chi_eq_cover]
  exact (coverNum_le hK).trans hcost

/-- From an optimal visibility cover, choose one cut center for each nonclique class.
Repeating a center can only reduce the center count. -/
private theorem exists_cost_le_chi2 (hG : BlockGraph G) :
    ∃ S : Finset V, S ⊆ cutVertices G ∧
      S.card + thetaOn G (remaining G S) ≤ chi G := by
  classical
  obtain ⟨F, hF, hcard⟩ := coverNum_attained (P := DMV G)
    (fun x => dmv_of_clique (by simp)) (univ : Finset V)
  let C := F.filter (fun D : Finset V => G.IsClique (D : Set V))
  let D := F.filter (fun D : Finset V => ¬ G.IsClique (D : Set V))
  have hex : ∀ X : D, ∃ z, CutVertex G z ∧ ∀ u ∈ X.val, G.Adj z u := by
    intro X
    obtain ⟨hXF, hn⟩ := mem_filter.mp X.property
    exact ((dmv_iff_clique_or_cut_neighbors hG X.val).mp (hF.1 X.val hXF)).resolve_left hn
  choose center hcenter using hex
  let S := D.attach.image center
  have hS : S ⊆ cutVertices G := by
    intro z hz
    obtain ⟨X, _, rfl⟩ := mem_image.mp hz
    exact mem_cutVertices.mpr (hcenter X).1
  have hSC : S.card ≤ D.card := card_image_le.trans_eq card_attach
  have hC : Covers (fun X => G.IsClique (X : Set V)) (remaining G S) C := by
    constructor
    · intro X hX
      exact (mem_filter.mp hX).2
    · intro u hu
      obtain ⟨X, hX, huX⟩ := hF.2 u (mem_univ u)
      by_cases hcl : G.IsClique (X : Set V)
      · exact ⟨X, mem_filter.mpr ⟨hX, hcl⟩, huX⟩
      · let Y : D := ⟨X, mem_filter.mpr ⟨hX,hcl⟩⟩
        have hy : center Y ∈ S := mem_image_of_mem _ (mem_attach D Y)
        exact False.elim ((mem_remaining.mp hu _ hy) ((hcenter Y).2 u huX))
  have hRC : thetaOn G (remaining G S) ≤ C.card := coverNum_le hC
  have hsum : C.card + D.card = F.card := card_filter_add_card_filter_not (s := F) _
  have hle : S.card + thetaOn G (remaining G S) ≤ F.card := by omega
  rw [hcard, ← chi_eq_cover] at hle
  exact ⟨S,hS,hle⟩

/-- The costs indexed by subsets of the cut vertices. This set is nonempty since the empty
set is an admissible choice. Taking the natural-number infimum is a minimum. -/
def Costs (G : SimpleGraph V) : Set ℕ :=
  {n | ∃ S : Finset V, S ⊆ cutVertices G ∧ n = S.card + (G.induce (remaining G S : Set V)).indepNum}

private theorem costs_nonempty (G : SimpleGraph V) : (Costs G).Nonempty :=
  ⟨_, ∅, empty_subset _, rfl⟩

/-- Exact formula for all finite block graphs, with no connectedness or nonemptiness assumption. -/
private theorem exact_minimum (hG : BlockGraph G) : chi G = sInf (Costs G) := by
  have hch := blockGraph_chordal hG
  have hupper : chi G ≤ sInf (Costs G) := by
    obtain ⟨S, _, he⟩ := Nat.sInf_mem (costs_nonempty G)
    rw [he]
    change chi G ≤ S.card + alphaOn G (remaining G S)
    rw [← thetaOn_eq_alphaOn hch]
    exact chi2_le_cost S
  obtain ⟨S,hS,hcost⟩ := exists_cost_le_chi2 hG
  rw [thetaOn_eq_alphaOn hch] at hcost
  have hmin : sInf (Costs G) ≤ S.card + alphaOn G (remaining G S) :=
    Nat.sInf_le ⟨S,hS,rfl⟩
  exact le_antisymm hupper (hmin.trans hcost)

private theorem theta_eq_indepNum (hG : G.IsChordal) : theta G = G.indepNum := by
  rw [theta_eq_partition, thetaOn_eq_alphaOn hG, alphaOn_univ]

/-- Babu et al. Problem 1: the exact cut-neighborhood minimum and the equality criterion. -/
theorem result (hG : BlockGraph G) :
    chi G = sInf (Costs G) ∧
      (chi G = theta G ↔
        ∀ S : Finset V, S ⊆ cutVertices G →
          G.indepNum ≤ S.card + (G.induce (remaining G S : Set V)).indepNum) := by
  have hmin := exact_minimum hG
  have htheta := theta_eq_indepNum (blockGraph_chordal hG)
  refine ⟨hmin, ?_⟩
  constructor
  · intro he S hS
    have low : sInf (Costs G) ≤ S.card + alphaOn G (remaining G S) :=
      Nat.sInf_le ⟨S, hS, rfl⟩
    rwa [← hmin, he, htheta] at low
  · intro hall
    have hupper : chi G ≤ theta G := by
      have hle := chi2_le_cost (G := G) ∅
      rwa [remaining_empty, card_empty, zero_add, ← theta_eq_partition] at hle
    obtain ⟨S, hS, hcost⟩ := Nat.sInf_mem (costs_nonempty G)
    have hlow := hall S hS
    rw [hmin, hcost, htheta]
    exact le_antisymm (by simpa [hmin, hcost, htheta] using hupper) hlow

end D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem1
