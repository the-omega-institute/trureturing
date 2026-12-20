/- GID: D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: One-part Petersen replacement of a three-colored bipartite base. -/

import D5.S3.Combinatorics.Graph.CubicGraphs.OddBlockMatchings
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.PetersenReplacement

open SimpleGraph OddBlocks BlockTransfer BlockClosure
open scoped BigOperators

variable {X Y : Type*}

/-- A bipartite base whose three color classes are disjoint perfect matchings. -/
structure Base (X Y : Type*) where
  mate : Fin 3 → X ≃ Y
  distinct (x : X) : Function.Injective (fun i => mate i x)

abbrev RootPort := {v : Petersen.Vertex // Petersen.graph.Adj 0 v}

variable [DecidableEq X]
variable (S : Finset X)

/-- A replaced fiber retains the nine nonroot vertices. An intact fiber contains only the root. -/
def Fiber (x : X) := {v : Petersen.Vertex // if x ∈ S then v ≠ 0 else v = 0}

instance (x : X) : Fintype (Fiber S x) := by
  unfold Fiber
  infer_instance

private theorem fiber_ne_zero {x : X} (hx : x ∈ S) (u : Fiber S x) :
    u.1 ≠ 0 := by simpa [hx] using u.2

private theorem fiber_eq_zero {x : X} (hx : x ∉ S) (u : Fiber S x) :
    u.1 = 0 := by simpa [hx] using u.2

private def deletionEquiv {x : X} (hx : x ∈ S) :
    Fiber S x ≃ Deleted (0 : Petersen.Vertex) where
  toFun u := ⟨u.1, fiber_ne_zero S hx u⟩
  invFun u := ⟨u.1, by simpa [hx] using u.2⟩
  left_inv u := Subtype.ext rfl
  right_inv u := Subtype.ext rfl

private def intactEquiv {x : X} (hx : x ∉ S) : Fiber S x ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0, by simp [hx]⟩
  left_inv u := Subtype.ext (fiber_eq_zero S hx u).symm
  right_inv _ := rfl

private theorem card_fiber (x : X) : Fintype.card (Fiber S x) = if x ∈ S then 9 else 1 := by
  split
  · rename_i hx
    rw [Fintype.card_congr (deletionEquiv S hx)]
    decide
  · rename_i hx
    rw [Fintype.card_congr (intactEquiv S hx)]
    decide

private theorem odd_fiber (x : X) : Odd (Fintype.card (Fiber S x)) := by
  rw [card_fiber]
  split
  · exact ⟨4, rfl⟩
  · exact ⟨0, rfl⟩

abbrev Vertex := OddBlocks.Vertex X Y (Fiber S)

def inside (x : X) : SimpleGraph (Fiber S x) := Petersen.graph.comap Subtype.val

variable (base : Base X Y) (ports : X → Fin 3 ≃ RootPort)

def endpoint (x : X) (i : Fin 3) : Fiber S x :=
  if hx : x ∈ S then
    ⟨(ports x i).1, by
      simp only [ite_eq_left hx]
      exact (Petersen.graph.ne_of_adj (ports x i).2).symm⟩
  else ⟨0, by simp [hx]⟩

@[simp] theorem endpoint_val_of_mem {x : X} (hx : x ∈ S) (i : Fin 3) :
    (endpoint S ports x i).1 = (ports x i).1 := by simp [endpoint, hx]

def port (x : X) (u : Fiber S x) (y : Y) : Prop :=
  ∃ i : Fin 3, u = endpoint S ports x i ∧ y = base.mate i x

abbrev graph : SimpleGraph (Vertex (Y := Y) S) :=
  BlockTransfer.graph (inside S) (port S base ports)

@[simp] theorem adj_external {x : X} {u : Fiber S x} {y : Y} :
    (graph S base ports).Adj (.inr ⟨x,u⟩) (.inl y) ↔
      ∃ i : Fin 3, u = endpoint S ports x i ∧ y = base.mate i x :=
  graph_adj_external

private theorem internal_none {x : X} (hx : x ∉ S) (u v : Fiber S x) :
    ¬ (inside S x).Adj u v := by
  change ¬ Petersen.graph.Adj u.1 v.1
  rw [fiber_eq_zero S hx u, fiber_eq_zero S hx v]
  exact Petersen.graph.irrefl

include base in
theorem card_vertices [Fintype X] [Fintype Y] : Fintype.card (Vertex (Y := Y) S) = 2*Fintype.card X + 8*S.card := by
  classical
  have hYX : Fintype.card Y = Fintype.card X := Fintype.card_congr (base.mate 0).symm
  rw [Fintype.card_sum, hYX, Fintype.card_sigma]
  simp_rw [card_fiber]
  have hsum : (∑ x : X, if x ∈ S then 9 else 1) = Fintype.card X + 8*S.card := by
    calc
      _ = ∑ x : X, (1 + if x ∈ S then 8 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        split <;> simp_all
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp
        omega
  rw [hsum]
  omega

/-- The projection implements reattachment for a selected fiber. -/
private def closeFiber {x : X} (hx : x ∈ S)
    (M : (graph S base ports).Subgraph) (i : Fin 3) : Petersen.graph.Subgraph :=
  let L : (interior Petersen.graph 0).Subgraph := {
    verts := Set.univ
    Adj u v := (restrict M x).Adj ((deletionEquiv S hx).symm u) ((deletionEquiv S hx).symm v)
    symm := ⟨fun _ _ h => (restrict M x).adj_symm h⟩
    adj_sub := fun h => (restrict M x).adj_sub h
    edge_vert := fun _ => Set.mem_univ _
  }
  closeMatching L (deletionEquiv S hx (endpoint S ports x i)) (by
    change Petersen.graph.Adj 0 (endpoint S ports x i).1
    rw [endpoint_val_of_mem S ports hx]
    exact (ports x i).2)

private theorem closeFiber_adj_internal {x : X} (hx : x ∈ S)
    (M : (graph S base ports).Subgraph) (i : Fin 3) (u v : Fiber S x) :
    (closeFiber S base ports hx M i).Adj u.1 v.1 ↔ M.Adj (.inr ⟨x,u⟩) (.inr ⟨x,v⟩) := by
  unfold closeFiber
  refine (close_adj_interior _ _ _ (deletionEquiv S hx u) (deletionEquiv S hx v)).trans ?_
  change M.Adj (.inr ⟨x,(deletionEquiv S hx).symm (deletionEquiv S hx u)⟩)
    (.inr ⟨x,(deletionEquiv S hx).symm (deletionEquiv S hx v)⟩) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem closeFiber_adj_root {x : X} (hx : x ∈ S)
    (M : (graph S base ports).Subgraph) (i : Fin 3) (w : Petersen.Vertex) :
    (closeFiber S base ports hx M i).Adj 0 w ↔ w = (ports x i).1 := by
  unfold closeFiber
  rw [close_adj_root]
  change w = (endpoint S ports x i).1 ↔ _
  rw [endpoint_val_of_mem S ports hx]

private theorem closeFiber_perfect {x : X} (hx : x ∈ S)
    (M : (graph S base ports).Subgraph) (hM : M.IsPerfectMatching)
    (i : Fin 3) (hi : M.Adj (.inr ⟨x,endpoint S ports x i⟩) (.inl (base.mate i x)))
    (hOnly : ∀ (u : Fiber S x) (y : Y), M.Adj (.inr ⟨x,u⟩) (.inl y) →
      u = endpoint S ports x i) :
    (closeFiber S base ports hx M i).IsPerfectMatching := by
  unfold closeFiber
  apply close_isPerfectMatching
  have hNear := restrict_nearPerfect M hM x _ _ hi hOnly
  let e := deletionEquiv S hx
  change (∀ w, ¬ (restrict M x).Adj (e.symm (e (endpoint S ports x i))) (e.symm w)) ∧ _
  rw [e.symm_apply_apply]
  refine ⟨fun w => hNear.1 _, ?_⟩
  intro u hu
  have hu' : e.symm u ≠ endpoint S ports x i := by
    intro h
    apply hu
    rw [← h, e.apply_symm_apply]
  obtain ⟨w, hw, hw'⟩ := hNear.2 _ hu'
  refine ⟨e w, ?_, ?_⟩
  · change (restrict M x).Adj (e.symm u) (e.symm (e w))
    rwa [e.symm_apply_apply]
  · intro z hz
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact hw' _ hz

/-- A chosen base color has a perfect matching lift on the replacement graph. -/
private theorem exists_lift (i : Fin 3) :
    ∃ M : (graph S base ports).Subgraph, M.IsPerfectMatching ∧
      ∀ x, M.Adj (.inr ⟨x,endpoint S ports x i⟩) (.inl (base.mate i x)) := by
  classical
  have hLocal (x : X) : ∃ L : (inside S x).Subgraph, NearPerfect L (endpoint S ports x i) := by
    by_cases hx : x ∈ S
    · obtain ⟨P,hP,hPort⟩ := Petersen.exists_perfect_matching_at_port (ports x i).2
      have hPort' : P.Adj 0 (endpoint S ports x i).1 := by
        rwa [endpoint_val_of_mem S ports hx]
      let p : Deleted (0 : Petersen.Vertex) := deletionEquiv S hx (endpoint S ports x i)
      have hNear := open_nearPerfect P hP p hPort'
      let L : (inside S x).Subgraph := {
        verts := Set.univ
        Adj u v := P.Adj u.1 v.1
        symm := ⟨fun _ _ h => h.symm⟩
        adj_sub := fun h => P.adj_sub h
        edge_vert := fun _ => Set.mem_univ _
      }
      refine ⟨L, fun w h => hNear.1 (deletionEquiv S hx w) h, ?_⟩
      intro u hu
      obtain ⟨w,hw,hUnique⟩ := hNear.2 (deletionEquiv S hx u)
        (fun he => hu ((deletionEquiv S hx).injective he))
      refine ⟨(deletionEquiv S hx).symm w, hw, ?_⟩
      intro z hz
      apply (deletionEquiv S hx).injective
      simpa only [Equiv.apply_symm_apply] using (hUnique (deletionEquiv S hx z) hz)
    · refine ⟨⊥, fun w h => internal_none S hx _ _ ((⊥ : (inside S x).Subgraph).adj_sub h), ?_⟩
      intro u hu
      exact (hu (Subtype.ext ((fiber_eq_zero S hx u).trans
        (fiber_eq_zero S hx (endpoint S ports x i)).symm))).elim
  let L x := (hLocal x).choose
  let hp (x : X) : port S base ports x (endpoint S ports x i) (base.mate i x) :=
    ⟨i,rfl,rfl⟩
  exact ⟨lift (base.mate i) (fun x => endpoint S ports x i) hp L,
    lift_isPerfectMatching _ _ _ _ (fun x => (hLocal x).choose_spec),
    fun x => (lift_adj_external _ _ _ _).mpr ⟨rfl,rfl⟩⟩

section Charge

variable {S base ports}

private def blockIndex : Vertex (Y := Y) S → Option X
  | .inl _ => none
  | .inr u => some u.1

private def Owns (x : X) (e : Sym2 (Vertex (Y := Y) S)) : Prop :=
  some x ∈ e.map blockIndex

noncomputable def charged (E : Finset (Sym2 (Vertex (Y := Y) S))) (x : X) :
    Finset (Sym2 (Vertex (Y := Y) S)) := by
  classical
  exact E.filter (Owns x)

private theorem mem_charged {E : Finset (Sym2 (Vertex (Y := Y) S))}
    {x : X} {e : Sym2 (Vertex (Y := Y) S)} : e ∈ charged E x ↔ e ∈ E ∧ Owns x e := by
  classical
  simp [charged]

private def externalEdge (x : X) (i : Fin 3) : Sym2 (Vertex (Y := Y) S) :=
  s(Sum.inr ⟨x,endpoint S ports x i⟩, Sum.inl (base.mate i x))

private theorem externalEdge_mem (x : X) (i : Fin 3) :
    externalEdge (S := S) (base := base) (ports := ports) x i ∈ (graph S base ports).edgeSet :=
  (graph S base ports).mem_edgeSet.mpr (.toOutside ⟨i,rfl,rfl⟩)

private theorem externalEdge_injective (x : X) :
    Function.Injective (externalEdge (S := S) (base := base) (ports := ports) x) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact base.distinct x (Sum.inl.inj h.2)
  · cases h.1

private theorem owns_internal (x : X) (u v : Fiber S x) :
    Owns (Y := Y) x s(Sum.inr ⟨x,u⟩, Sum.inr ⟨x,v⟩) := by
  simp [Owns, Sym2.map_mk, blockIndex, Sym2.mem_iff]

private theorem owns_external (x : X) (i : Fin 3) :
    Owns x (externalEdge (S := S) (base := base) (ports := ports) x i) := by
  simp [Owns, externalEdge, Sym2.map_mk, blockIndex, Sym2.mem_iff]

private theorem owns_unique {e : Sym2 (Vertex (Y := Y) S)} (he : e ∈ (graph S base ports).edgeSet) :
    ∃! x : X, Owns x e := by
  induction e using Sym2.ind with
  | h u v =>
    have h := (graph S base ports).mem_edgeSet.mp he
    cases h <;> simp [Owns, Sym2.map_mk, blockIndex, Sym2.mem_iff]

private theorem charged_cases {x : X} {e : Sym2 (Vertex (Y := Y) S)}
    (he : e ∈ (graph S base ports).edgeSet) (hx : Owns x e) :
    (∃ u v : Fiber S x, e = s(Sum.inr ⟨x,u⟩, Sum.inr ⟨x,v⟩)) ∨
      ∃ i : Fin 3, e = externalEdge (S := S) (base := base) (ports := ports) x i := by
  induction e using Sym2.ind with
  | h u v =>
    have h := (graph S base ports).mem_edgeSet.mp he
    cases h with
    | @internal j u v _ =>
      have hj : x = j := by simpa [Owns, Sym2.map_mk, blockIndex, Sym2.mem_iff] using hx
      subst j
      exact Or.inl ⟨u,v,rfl⟩
    | @toOutside j u y h =>
      have hj : x = j := by simpa [Owns, Sym2.map_mk, blockIndex, Sym2.mem_iff] using hx
      subst j
      obtain ⟨i,rfl,rfl⟩ := h
      exact Or.inr ⟨i,rfl⟩
    | @fromOutside j u y h =>
      have hj : x = j := by simpa [Owns, Sym2.map_mk, blockIndex, Sym2.mem_iff] using hx
      subst j
      obtain ⟨i,rfl,rfl⟩ := h
      exact Or.inr ⟨i,Sym2.eq_swap⟩

private theorem card_eq_sum_charged [Fintype X] (E : Finset (Sym2 (Vertex (Y := Y) S)))
    (hE : ∀ e ∈ E, e ∈ (graph S base ports).edgeSet) :
    E.card = ∑ x : X, (charged E x).card := by
  classical
  have hUnion : Finset.univ.biUnion (charged E) = E := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_charged]
    exact ⟨fun ⟨_,he,_⟩ => he, fun he => ⟨(owns_unique (hE e he)).exists.choose, he,
      (owns_unique (hE e he)).exists.choose_spec⟩⟩
  have hDisjoint : (↑(Finset.univ : Finset X) : Set X).PairwiseDisjoint (charged E) := by
    intro x _ y _ hne
    change Disjoint (charged E x) (charged E y)
    rw [Finset.disjoint_left]
    intro e hx hy
    obtain ⟨z, _, hz⟩ := owns_unique (hE e (mem_charged.mp hx).1)
    exact hne ((hz _ (mem_charged.mp hx).2).trans (hz _ (mem_charged.mp hy).2).symm)
  rw [← Finset.card_biUnion hDisjoint, hUnion]

private def label : Vertex (Y := Y) S → Petersen.Vertex
  | .inl _ => 0
  | .inr u => u.2.1

private abbrev project := Sym2.map (label (S := S) (Y := Y))

private theorem project_external {x : X} (hx : x ∈ S) (i : Fin 3) :
    project (externalEdge (S := S) (base := base) (ports := ports) x i) = s((ports x i).1,0) := by
  change s((endpoint S ports x i).1,0) = _
  rw [endpoint_val_of_mem S ports hx]

private theorem project_injective {x : X} (hx : x ∈ S)
    {e f : Sym2 (Vertex (Y := Y) S)}
    (he : e ∈ (graph S base ports).edgeSet) (hf : f ∈ (graph S base ports).edgeSet)
    (hex : Owns x e) (hfx : Owns x f) (h : project e = project f) : e = f := by
  rcases charged_cases he hex with ⟨u,v,rfl⟩ | ⟨i,rfl⟩
  · rcases charged_cases hf hfx with ⟨u',v',rfl⟩ | ⟨j,rfl⟩
    · change s(u.1,v.1) = s(u'.1,v'.1) at h
      rcases Sym2.eq_iff.mp h with h | h
      · rw [(Subtype.ext h.1 : u = u'), (Subtype.ext h.2 : v = v')]
      · rw [(Subtype.ext h.1 : u = v'), (Subtype.ext h.2 : v = u'), Sym2.eq_swap]
    · rw [project_external hx] at h
      change s(u.1,v.1) = s((ports x j).1,0) at h
      rcases Sym2.eq_iff.mp h with h | h
      · exact (fiber_ne_zero S hx v h.2).elim
      · exact (fiber_ne_zero S hx u h.1).elim
  · rcases charged_cases hf hfx with ⟨u,v,rfl⟩ | ⟨j,rfl⟩
    · rw [project_external hx] at h
      change s((ports x i).1,0) = s(u.1,v.1) at h
      rcases Sym2.eq_iff.mp h with h | h
      · exact (fiber_ne_zero S hx v h.2.symm).elim
      · exact (fiber_ne_zero S hx u h.2.symm).elim
    · simp only [project_external hx] at h
      rcases Sym2.eq_iff.mp h with h | h
      · rw [((ports x).injective (Subtype.ext h.1) : i = j)]
      · exact ((Petersen.graph.ne_of_adj (ports x i).2) h.1.symm).elim

private theorem charged_card_of_projection {x : X} (hx : x ∈ S)
    {E : Finset (Sym2 (Vertex (Y := Y) S))} {F : Finset Petersen.Edge}
    (hE : ∀ e ∈ E, e ∈ (graph S base ports).edgeSet)
    (hF : ∀ e ∈ F, e ∈ Petersen.graph.edgeSet)
    (hInternal : ∀ u v : Fiber S x, s(Sum.inr ⟨x,u⟩, Sum.inr ⟨x,v⟩) ∈ E ↔ s(u.1,v.1) ∈ F)
    (hExternal : ∀ i, externalEdge (base := base) (ports := ports) x i ∈ E ↔ s((ports x i).1,0) ∈ F) :
    (charged E x).card = F.card := by
  classical
  have hEq : (charged E x).image project = F := by
    ext e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hfE,hfx⟩ := mem_charged.mp hf
      rcases charged_cases (hE f hfE) hfx with ⟨u,v,rfl⟩ | ⟨i,rfl⟩
      · exact (hInternal u v).mp hfE
      · rw [project_external hx]
        exact (hExternal i).mp hfE
    · intro he
      obtain ⟨⟨v,w⟩,rfl⟩ := Sym2.mk_surjective e
      have hAdj := Petersen.graph.mem_edgeSet.mp (hF _ he)
      by_cases hv : v = 0
      · subst v
        let i := (ports x).symm ⟨w,hAdj⟩
        have hi : (ports x i).1 = w := congrArg Subtype.val ((ports x).apply_symm_apply ⟨w,hAdj⟩)
        have hm : s((ports x i).1,0) ∈ F := by rwa [hi, Sym2.eq_swap]
        exact Finset.mem_image.mpr ⟨_, mem_charged.mpr ⟨(hExternal i).mpr hm, owns_external x i⟩,
          (project_external hx i).trans (by rw [hi]; exact Sym2.eq_swap)⟩
      by_cases hw : w = 0
      · subst w
        let i := (ports x).symm ⟨v,hAdj.symm⟩
        have hi : (ports x i).1 = v :=
          congrArg Subtype.val ((ports x).apply_symm_apply ⟨v,hAdj.symm⟩)
        have hm : s((ports x i).1,0) ∈ F := by rwa [hi]
        exact Finset.mem_image.mpr ⟨_, mem_charged.mpr ⟨(hExternal i).mpr hm, owns_external x i⟩,
          (project_external hx i).trans (by rw [hi]; rfl)⟩
      let u := (deletionEquiv S hx).symm ⟨v,hv⟩
      let z := (deletionEquiv S hx).symm ⟨w,hw⟩
      exact Finset.mem_image.mpr ⟨_, mem_charged.mpr ⟨(hInternal u z).mpr he, owns_internal x u z⟩, rfl⟩
  rw [← hEq]
  symm
  apply Finset.card_image_of_injOn
  intro e he f hf h
  have he' := mem_charged.mp he
  have hf' := mem_charged.mp hf
  exact project_injective hx (hE e he'.1) (hE f hf'.1) he'.2 hf'.2 h

/-- The finite union of all edges charged to each block computes global coverage. -/
noncomputable def cover [Fintype X] [Fintype Y] (A B C : (graph S base ports).Subgraph) :
    Finset (Sym2 (Vertex (Y := Y) S)) := by
  classical
  exact matchingEdges A ∪ matchingEdges B ∪ matchingEdges C

private theorem cover_subset [Fintype X] [Fintype Y] (A B C : (graph S base ports).Subgraph)
    {e : Sym2 (Vertex (Y := Y) S)} (he : e ∈ cover A B C) : e ∈ (graph S base ports).edgeSet := by
  simp only [cover, Finset.mem_union, mem_matchingEdges] at he
  rcases he with (h | h) | h
  · exact A.edgeSet_subset h
  · exact B.edgeSet_subset h
  · exact C.edgeSet_subset h

private theorem selected_color [Fintype X] [Fintype Y]
    (M : (graph S base ports).Subgraph) (hM : M.IsPerfectMatching) (x : X) :
    ∃ i : Fin 3, (∀ j, externalEdge (base := base) (ports := ports) x j ∈ matchingEdges M ↔ j = i) ∧
      (∀ u y, M.Adj (.inr ⟨x,u⟩) (.inl y) → u = endpoint S ports x i) := by
  obtain ⟨⟨u,y⟩,h,hu⟩ := existsUnique_crossing
    (noInterblockEdges _ _) (Fintype.card_congr (base.mate 0)).symm.le (odd_fiber S) M hM x
  obtain ⟨i,rfl,rfl⟩ := (adj_external S base ports).mp (M.adj_sub h)
  refine ⟨i,fun j => ?_, fun u y h' => congrArg Prod.fst (hu (u,y) h')⟩
  change s(Sum.inr ⟨x,endpoint S ports x j⟩, Sum.inl (base.mate j x)) ∈ matchingEdges M ↔ j = i
  rw [mem_matchingEdges, Subgraph.mem_edgeSet]
  exact ⟨fun hj => base.distinct x (congrArg Prod.snd (hu (_,_) hj)), fun hj => hj.symm ▸ h⟩

private theorem charged_card_selected [Fintype X] [Fintype Y] {x : X} (hx : x ∈ S)
    (A B C : (graph S base ports).Subgraph) {i j k : Fin 3}
    (hi : ∀ l, externalEdge (base := base) (ports := ports) x l ∈ matchingEdges A ↔ l = i)
    (hj : ∀ l, externalEdge (base := base) (ports := ports) x l ∈ matchingEdges B ↔ l = j)
    (hk : ∀ l, externalEdge (base := base) (ports := ports) x l ∈ matchingEdges C ↔ l = k) :
    (charged (cover A B C) x).card =
      (Petersen.tripleUnion (closeFiber S base ports hx A i)
        (closeFiber S base ports hx B j) (closeFiber S base ports hx C k)).card := by
  apply charged_card_of_projection hx (fun _ h => cover_subset A B C h)
  · intro e he
    simp only [Petersen.tripleUnion, Finset.mem_union, mem_matchingEdges] at he
    rcases he with (h | h) | h
    · exact (closeFiber S base ports hx A i).edgeSet_subset h
    · exact (closeFiber S base ports hx B j).edgeSet_subset h
    · exact (closeFiber S base ports hx C k).edgeSet_subset h
  · intro u v
    simp only [cover, Petersen.tripleUnion, Finset.mem_union, mem_matchingEdges,
      Subgraph.mem_edgeSet, closeFiber_adj_internal]
  · intro l
    have hPort (M : (graph S base ports).Subgraph) (c : Fin 3) :
        s((ports x l).1,0) ∈ matchingEdges (closeFiber S base ports hx M c) ↔ l = c := by
      rw [mem_matchingEdges, Subgraph.mem_edgeSet, (closeFiber S base ports hx M c).adj_comm,
        closeFiber_adj_root]
      exact ⟨fun h => (ports x).injective (Subtype.ext h), fun h => congrArg (fun t => (ports x t).1) h⟩
    simp only [cover, Petersen.tripleUnion, Finset.mem_union, hi, hj, hk, hPort]

private theorem charged_card_intact_le {x : X} (hx : x ∉ S)
    {E : Finset (Sym2 (Vertex (Y := Y) S))} (hE : ∀ e ∈ E, e ∈ (graph S base ports).edgeSet) :
    (charged E x).card ≤ 3 := by
  classical
  let all := Finset.univ.image (externalEdge (S := S) (base := base) (ports := ports) x)
  have hSub : charged E x ⊆ all := by
    intro e he
    obtain ⟨heE,hex⟩ := mem_charged.mp he
    rcases charged_cases (hE e heE) hex with ⟨u,v,rfl⟩ | ⟨i,rfl⟩
    · exact (internal_none S hx u v (graph_adj_internal.mp ((graph S base ports).mem_edgeSet.mp
        (hE _ heE)))).elim
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hc : all.card = 3 := by
    rw [Finset.card_image_of_injective _ (externalEdge_injective x), Finset.card_univ, Fintype.card_fin]
  exact hc ▸ Finset.card_le_card hSub

private theorem charged_card_intact_eq {x : X} (hx : x ∉ S)
    {E : Finset (Sym2 (Vertex (Y := Y) S))} (hE : ∀ e ∈ E, e ∈ (graph S base ports).edgeSet)
    (hExt : ∀ i, externalEdge (base := base) (ports := ports) x i ∈ E) :
    (charged E x).card = 3 := by
  classical
  apply le_antisymm (charged_card_intact_le hx hE)
  let all := Finset.univ.image (externalEdge (S := S) (base := base) (ports := ports) x)
  have hc : all.card = 3 := by
    rw [Finset.card_image_of_injective _ (externalEdge_injective x), Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact mem_charged.mpr ⟨hExt i, owns_external x i⟩

private theorem external_mem_iff [Fintype X] [Fintype Y]
    {M : (graph S base ports).Subgraph} {x : X} {i : Fin 3} :
    externalEdge (base := base) (ports := ports) x i ∈ matchingEdges M ↔
      M.Adj (.inr ⟨x,endpoint S ports x i⟩) (.inl (base.mate i x)) := by
  rw [mem_matchingEdges, externalEdge, Subgraph.mem_edgeSet]

private theorem closeFiber_perfect_from_color [Fintype X] [Fintype Y]
    {x : X} (hx : x ∈ S) (M : (graph S base ports).Subgraph) (hM : M.IsPerfectMatching)
    {i : Fin 3}
    (hi : ∀ j, externalEdge (base := base) (ports := ports) x j ∈ matchingEdges M ↔ j = i) :
    (closeFiber S base ports hx M i).IsPerfectMatching := by
  obtain ⟨j, hj, hOnly⟩ := selected_color M hM x
  have hEdge := (hi i).mpr rfl
  have heq := (hj i).mp hEdge
  subst j
  exact closeFiber_perfect S base ports hx M hM i (external_mem_iff.mp hEdge) hOnly

private theorem sum_block_counts [Fintype X] (lo delta : ℕ) :
    (∑ x : X, if x ∈ S then lo + delta else lo) = lo * Fintype.card X + delta * S.card := by
  classical
  calc
    _ = ∑ x : X, (lo + if x ∈ S then delta else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp_all
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [mul_comm]

/-- Any three perfect matchings of the replacement graph cover at most
`3 * card X + 9 * card S` edges. Repetitions are allowed. -/
private theorem cover_le [Fintype X] [Fintype Y] (A B C : (graph S base ports).Subgraph)
    (hA : A.IsPerfectMatching) (hB : B.IsPerfectMatching) (hC : C.IsPerfectMatching) :
    (cover A B C).card ≤ 3 * Fintype.card X + 9 * S.card := by
  classical
  rw [card_eq_sum_charged _ (fun _ h => cover_subset A B C h), ← sum_block_counts 3 9]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ S
  · obtain ⟨i,hi,_⟩ := selected_color A hA x
    obtain ⟨j,hj,_⟩ := selected_color B hB x
    obtain ⟨k,hk,_⟩ := selected_color C hC x
    rw [ite_eq_left hx, charged_card_selected hx A B C hi hj hk]
    exact Petersen.triple_union_le _ _ _
      (closeFiber_perfect_from_color hx A hA hi) (closeFiber_perfect_from_color hx B hB hj)
      (closeFiber_perfect_from_color hx C hC hk)
  · rw [ite_eq_right hx]
    exact charged_card_intact_le hx (fun _ h => cover_subset A B C h)

/-- The three base matching classes lift to a triple attaining the upper bound. -/
private theorem exists_optimal_cover [Fintype X] [Fintype Y] :
    ∃ A B C : (graph S base ports).Subgraph,
      A.IsPerfectMatching ∧ B.IsPerfectMatching ∧ C.IsPerfectMatching ∧
      (cover A B C).card = 3 * Fintype.card X + 9 * S.card := by
  classical
  obtain ⟨A,hA,ha⟩ := exists_lift S base ports 0
  obtain ⟨B,hB,hb⟩ := exists_lift S base ports 1
  obtain ⟨C,hC,hc⟩ := exists_lift S base ports 2
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  rw [card_eq_sum_charged _ (fun _ h => cover_subset A B C h), ← sum_block_counts 3 9]
  apply Finset.sum_congr rfl
  intro x _
  have hColor (M : (graph S base ports).Subgraph) (hM : M.IsPerfectMatching) (i : Fin 3)
      (h : M.Adj (.inr ⟨x,endpoint S ports x i⟩) (.inl (base.mate i x))) :
      ∀ j, externalEdge (base := base) (ports := ports) x j ∈ matchingEdges M ↔ j = i := by
    obtain ⟨j,hj,_⟩ := selected_color M hM x
    have heq := (hj i).mp (external_mem_iff.mpr h)
    subst j
    exact hj
  have hi := hColor A hA 0 (ha x)
  have hj := hColor B hB 1 (hb x)
  have hk := hColor C hC 2 (hc x)
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx, charged_card_selected hx A B C hi hj hk]
    have hDistinct (M N : (graph S base ports).Subgraph) {i j : Fin 3} (hij : i ≠ j) :
        matchingEdges (closeFiber S base ports hx M i) ≠
          matchingEdges (closeFiber S base ports hx N j) := by
      intro heq
      have hAdj : (closeFiber S base ports hx N j).Adj 0 (ports x j).1 :=
        (closeFiber_adj_root S base ports hx N j _).mpr rfl
      have hEdge : s((0 : Petersen.Vertex), (ports x j).1) ∈
          matchingEdges (closeFiber S base ports hx N j) := by simpa using hAdj
      rw [← heq] at hEdge
      have hAdj' : (closeFiber S base ports hx M i).Adj 0 (ports x j).1 := by simpa using hEdge
      exact hij ((ports x).injective (Subtype.ext
        ((closeFiber_adj_root S base ports hx M i _).mp hAdj').symm))
    exact Petersen.triple_union_eq_of_distinct_matchings _ _ _
      (closeFiber_perfect_from_color hx A hA hi) (closeFiber_perfect_from_color hx B hB hj)
      (closeFiber_perfect_from_color hx C hC hk)
      (hDistinct A B (by decide : (0 : Fin 3) ≠ 1))
      (hDistinct A C (by decide : (0 : Fin 3) ≠ 2))
      (hDistinct B C (by decide : (1 : Fin 3) ≠ 2))
  · rw [ite_eq_right hx]
    apply charged_card_intact_eq hx (fun _ h => cover_subset A B C h)
    intro i
    simp only [cover, Finset.mem_union, hi, hj, hk]
    have hFin : ∀ j : Fin 3, (j = 0 ∨ j = 1) ∨ j = 2 := by decide
    exact hFin i

/-- The ambient edge count is `3 * card X + 12 * card S`. -/
private theorem card_edges [Fintype X] [Fintype Y] :
    (matchingEdges (⊤ : (graph S base ports).Subgraph)).card =
      3 * Fintype.card X + 12 * S.card := by
  classical
  let E := matchingEdges (⊤ : (graph S base ports).Subgraph)
  have hE (e) (he : e ∈ E) : e ∈ (graph S base ports).edgeSet :=
    (⊤ : (graph S base ports).Subgraph).edgeSet_subset (mem_matchingEdges.mp he)
  have hEvery (e) (he : e ∈ (graph S base ports).edgeSet) : e ∈ E := by
    apply mem_matchingEdges.mpr
    induction e using Sym2.ind with
    | h u v => exact Subgraph.mem_edgeSet.mpr (Subgraph.top_adj.mpr ((graph S base ports).mem_edgeSet.mp he))
  change E.card = _
  rw [card_eq_sum_charged E hE, ← sum_block_counts 3 12]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    change (charged E x).card = 15
    rw [← Petersen.card_edges]
    apply charged_card_of_projection hx hE
    · intro e he
      exact (⊤ : Petersen.graph.Subgraph).edgeSet_subset (mem_matchingEdges.mp he)
    · intro u v
      change _ ∈ matchingEdges (⊤ : (graph S base ports).Subgraph) ↔ _
      rw [mem_matchingEdges, mem_matchingEdges, Subgraph.mem_edgeSet, Subgraph.mem_edgeSet]
      rw [Subgraph.top_adj, Subgraph.top_adj, graph_adj_internal]
      rfl
    · intro i
      refine ⟨fun _ => ?_, fun _ => hEvery _ (externalEdge_mem x i)⟩
      apply mem_matchingEdges.mpr
      exact Subgraph.mem_edgeSet.mpr (Subgraph.top_adj.mpr (ports x i).2.symm)
  · rw [ite_eq_right hx]
    exact charged_card_intact_eq hx hE (fun i => hEvery _ (externalEdge_mem x i))

/-- The rational ratio of the maximum number covered to the number of edges,
with total rational division when the edge set is empty. -/
theorem exact_ratio [Fintype X] [Fintype Y] :
    (∀ A B C : (graph S base ports).Subgraph,
      A.IsPerfectMatching → B.IsPerfectMatching → C.IsPerfectMatching →
      ((cover A B C).card : ℚ) / ((matchingEdges (⊤ : (graph S base ports).Subgraph)).card : ℚ) ≤
        ((Fintype.card X + 3*S.card : ℕ) : ℚ) / ((Fintype.card X + 4*S.card : ℕ) : ℚ)) ∧
    ∃ A B C : (graph S base ports).Subgraph,
      A.IsPerfectMatching ∧ B.IsPerfectMatching ∧ C.IsPerfectMatching ∧
      ((cover A B C).card : ℚ) / ((matchingEdges (⊤ : (graph S base ports).Subgraph)).card : ℚ) =
        ((Fintype.card X + 3*S.card : ℕ) : ℚ) / ((Fintype.card X + 4*S.card : ℕ) : ℚ) := by
  have hCounts :
      ((3*Fintype.card X + 9*S.card : ℕ) : ℚ) / ((3*Fintype.card X + 12*S.card : ℕ) : ℚ) =
        ((Fintype.card X + 3*S.card : ℕ) : ℚ) / ((Fintype.card X + 4*S.card : ℕ) : ℚ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = (3 * ((Fintype.card X : ℚ) + 3 * S.card)) /
          (3 * ((Fintype.card X : ℚ) + 4 * S.card)) := by ring
      _ = _ := mul_div_mul_left _ _ (by decide : (3 : ℚ) ≠ 0)
  constructor
  · intro A B C hA hB hC
    rw [card_edges, ← hCounts]
    exact div_le_div_of_nonneg_right (by exact_mod_cast cover_le A B C hA hB hC) (Nat.cast_nonneg _)
  · obtain ⟨A,B,C,hA,hB,hC,hc⟩ := exists_optimal_cover (S := S) (base := base) (ports := ports)
    exact ⟨A,B,C,hA,hB,hC,by rw [card_edges, hc, hCounts]⟩

private theorem endpoint_injective {x : X} (hx : x ∈ S) :
    Function.Injective (endpoint S ports x) := by
  intro i j h
  apply (ports x).injective
  apply Subtype.ext
  simpa only [endpoint_val_of_mem S ports hx] using congrArg Subtype.val h

/-- Every one-part Petersen replacement of a base with three disjoint colors is cubic. -/
theorem cubic [Fintype X] [Fintype Y] :
    letI := Classical.decRel (graph S base ports).Adj
    (graph S base ports).IsRegularOfDegree 3 := by
  classical
  intro v
  rw [← (graph S base ports).card_neighborSet_eq_degree]
  cases v with
  | inl y =>
    let f (i : Fin 3) : (graph S base ports).neighborSet (.inl y) :=
      ⟨.inr ⟨(base.mate i).symm y, endpoint S ports ((base.mate i).symm y) i⟩,
        Adj.fromOutside ⟨i,rfl,((base.mate i).apply_symm_apply y).symm⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i j h
        have hVal := congrArg Subtype.val h
        have hIndex := congrArg Sigma.fst (Sum.inr.inj hVal)
        change (base.mate i).symm y = (base.mate j).symm y at hIndex
        apply base.distinct ((base.mate i).symm y)
        change base.mate i ((base.mate i).symm y) = base.mate j ((base.mate i).symm y)
        rw [(base.mate i).apply_symm_apply, hIndex, (base.mate j).apply_symm_apply]
      · rintro ⟨z,hz⟩
        cases z with
        | inl z => exact (outside_independent _ _ _ _ hz).elim
        | inr z =>
          obtain ⟨x,u⟩ := z
          obtain ⟨i,rfl,rfl⟩ := (adj_external S base ports).mp hz.symm
          refine ⟨i,Subtype.ext ?_⟩
          change (Sum.inr ⟨(base.mate i).symm (base.mate i x),
            endpoint S ports ((base.mate i).symm (base.mate i x)) i⟩ : Vertex (Y := Y) S) = _
          rw [(base.mate i).symm_apply_apply]
    rw [← Fintype.card_of_bijective hf, Fintype.card_fin]
  | inr v =>
    obtain ⟨x,u⟩ := v
    by_cases hx : x ∈ S
    · let f (v : (graph S base ports).neighborSet (.inr ⟨x,u⟩)) : Petersen.graph.neighborSet u.1 :=
        ⟨label v.1, by
          rcases v with ⟨v,hv⟩
          cases hv with
          | internal h => exact h
          | toOutside h =>
            obtain ⟨i,rfl,rfl⟩ := h
            change Petersen.graph.Adj (endpoint S ports x i).1 0
            rw [endpoint_val_of_mem S ports hx]
            exact (ports x i).2.symm⟩
      have hf : Function.Bijective f := by
        constructor
        · rintro ⟨v,hv⟩ ⟨w,hw⟩ he
          have he' := congrArg Subtype.val he
          change label (S := S) v = label w at he'
          apply Subtype.ext
          change v = w
          cases hv with
          | @internal _ _ v hv =>
            cases hw with
            | @internal _ _ w hw =>
              have hh : v = w := Subtype.ext he'
              rw [hh]
            | toOutside hw => exact (fiber_ne_zero S hx v he').elim
          | @toOutside _ _ y hv =>
            cases hw with
            | @internal _ _ w hw => exact (fiber_ne_zero S hx w he'.symm).elim
            | @toOutside _ _ z hw =>
              obtain ⟨i,hi,hy⟩ := hv
              obtain ⟨j,hj,hz⟩ := hw
              have eij := endpoint_injective hx (hi.symm.trans hj)
              rw [hy,hz,eij]
        · rintro ⟨v,hv⟩
          by_cases h0 : v = 0
          · subst v
            let i := (ports x).symm ⟨u.1,hv.symm⟩
            have hEq : endpoint S ports x i = u := by
              apply Subtype.ext
              rw [endpoint_val_of_mem S ports hx]
              exact congrArg Subtype.val ((ports x).apply_symm_apply ⟨u.1,hv.symm⟩)
            exact ⟨⟨.inl (base.mate i x), Adj.toOutside ⟨i,hEq.symm,rfl⟩⟩, Subtype.ext rfl⟩
          · let w := (deletionEquiv S hx).symm ⟨v,h0⟩
            exact ⟨⟨.inr ⟨x,w⟩, Adj.internal hv⟩, Subtype.ext rfl⟩
      rw [Fintype.card_of_bijective hf, Petersen.graph.card_neighborSet_eq_degree]
      exact Petersen.cubic u.1
    · have hEndpoint (i : Fin 3) : u = endpoint S ports x i := by
        apply Subtype.ext
        exact (fiber_eq_zero S hx u).trans (fiber_eq_zero S hx _).symm
      let f (i : Fin 3) : (graph S base ports).neighborSet (.inr ⟨x,u⟩) :=
        ⟨.inl (base.mate i x), Adj.toOutside ⟨i,hEndpoint i,rfl⟩⟩
      have hf : Function.Bijective f := by
        constructor
        · intro i j he
          exact base.distinct x (Sum.inl.inj (congrArg Subtype.val he))
        · rintro ⟨v,hv⟩
          cases hv with
          | internal h => exact (internal_none S hx _ _ h).elim
          | toOutside h =>
            obtain ⟨i,_,rfl⟩ := h
            exact ⟨i,Subtype.ext rfl⟩
      rw [← Fintype.card_of_bijective hf, Fintype.card_fin]

end Charge

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.PetersenReplacement
