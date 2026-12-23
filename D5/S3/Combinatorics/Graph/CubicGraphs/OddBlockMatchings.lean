/- GID: D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Odd-block perfect matching transfer and Petersen matching bounds. -/

import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fin.VecNotation

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.OddBlocks

open SimpleGraph

/-- The untouched side is `Y`. Each vertex of the other side is replaced by one fiber. -/
abbrev Vertex (X Y : Type*) (B : X → Type*) := Y ⊕ (Σ x, B x)

variable {X Y : Type*} {B : X → Type*}
variable {G : SimpleGraph (Vertex X Y B)}

/-- Every adjacency between two block vertices lies within a single block. -/
def NoInterblockEdges (G : SimpleGraph (Vertex X Y B)) : Prop :=
  ∀ (x x' : X) (u : B x) (u' : B x'),
    G.Adj (.inr ⟨x,u⟩) (.inr ⟨x',u'⟩) → x = x'

/-- A block vertex is counted once exactly when it is matched to the outside side. -/
noncomputable def crossingVertices [∀ x, Fintype (B x)] (M : G.Subgraph) (x : X) :
    Finset (B x) := by
  classical
  exact Finset.univ.filter (fun u => ∃ y : Y, M.Adj (.inr ⟨x,u⟩) (.inl y))

@[simp] private theorem mem_crossingVertices [∀ x, Fintype (B x)] {M : G.Subgraph} {x : X}
    {u : B x} : u ∈ crossingVertices M x ↔ ∃ y : Y, M.Adj (.inr ⟨x,u⟩) (.inl y) := by
  classical
  simp [crossingVertices]

/-- Internally matched block vertices occur in pairs. The odd fiber therefore
has an odd number of vertices matched to the outside. -/
private theorem odd_card_crossingVertices [∀ x, Fintype (B x)]
    (hInside : NoInterblockEdges G) (M : G.Subgraph) (hM : M.IsPerfectMatching)
    (x : X) (hOdd : Odd (Fintype.card (B x))) : Odd (crossingVertices M x).card := by
  classical
  let crossing (u : B x) : Prop := ∃ y : Y, M.Adj (.inr ⟨x,u⟩) (.inl y)
  let internal := {u : B x // ¬ crossing u}
  let H : SimpleGraph internal := {
    Adj u w := M.Adj (.inr ⟨x,u.1⟩) (.inr ⟨x,w.1⟩)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => G.irrefl (M.adj_sub h)⟩
  }
  have hUnique := Subgraph.isPerfectMatching_iff.mp hM
  have hInternal : (⊤ : H.Subgraph).IsPerfectMatching := by
    refine Subgraph.isPerfectMatching_iff.mpr (fun u => ?_)
    obtain ⟨w, huw, hu⟩ := hUnique (.inr ⟨x,u.1⟩)
    cases w with
    | inl y => exact (u.2 ⟨y, huw⟩).elim
    | inr w =>
      obtain ⟨x', w⟩ := w
      have heq : x = x' := hInside x x' u.1 w (M.adj_sub huw)
      subst x'
      have hw : ¬ crossing w := by
        rintro ⟨y, hy⟩
        obtain ⟨z, _, hz⟩ := hUnique (.inr ⟨x,w⟩)
        have neq := (hz _ hy).trans (hz _ huw.symm).symm
        cases neq
      refine ⟨⟨w,hw⟩, Subgraph.top_adj.mpr huw, ?_⟩
      intro z hz
      apply Subtype.ext
      have heq := hu _ (Subgraph.top_adj.mp hz)
      simpa only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using heq
  have hEven : Even (Fintype.card internal) := hInternal.even_card
  have hCount : (crossingVertices M x).card + Fintype.card internal = Fintype.card (B x) := by
    have h := Fintype.card_congr (Equiv.sumCompl crossing)
    rw [Fintype.card_sum, Fintype.card_subtype crossing] at h
    exact h
  obtain ⟨j, hj⟩ := hOdd
  obtain ⟨k, hk⟩ := hEven
  exact ⟨j - k, by omega⟩

/-- If there are at most as many outside vertices as odd blocks and no interblock
edges, every perfect matching has a unique crossing endpoint pair per block. -/
theorem existsUnique_crossing [Fintype X] [Fintype Y] [∀ x, Fintype (B x)]
    (hInside : NoInterblockEdges G)
    (hCard : Fintype.card Y ≤ Fintype.card X)
    (hOdd : ∀ x, Odd (Fintype.card (B x)))
    (M : G.Subgraph) (hM : M.IsPerfectMatching) (x : X) :
    ∃! p : B x × Y, M.Adj (.inr ⟨x,p.1⟩) (.inl p.2) := by
  classical
  have hMate := Subgraph.isPerfectMatching_iff.mp hM
  have hNonempty (i : X) : ∃ p : B i × Y, M.Adj (.inr ⟨i,p.1⟩) (.inl p.2) := by
    have hc := odd_card_crossingVertices hInside M hM i (hOdd i)
    obtain ⟨k, hk⟩ := hc
    have hp : 0 < (crossingVertices M i).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hp
    obtain ⟨y, hy⟩ := mem_crossingVertices.mp hu
    exact ⟨(u,y),hy⟩
  let p (i : X) := (hNonempty i).choose
  let f (i : X) := (p i).2
  have hP (i : X) : M.Adj (.inl (f i)) (.inr ⟨i,(p i).1⟩) :=
    (hNonempty i).choose_spec.symm
  have hSame {i j : X} {u : B i} {v : B j} {y : Y}
      (hu : M.Adj (.inl y) (.inr ⟨i,u⟩))
      (hv : M.Adj (.inl y) (.inr ⟨j,v⟩)) : (⟨i,u⟩ : Σ k, B k) = ⟨j,v⟩ := by
    obtain ⟨z, _, hz⟩ := hMate (.inl y)
    exact Sum.inr.inj ((hz _ hu).trans (hz _ hv).symm)
  have hf : Function.Injective f := by
    intro i j hij
    have hpj := hP j
    rw [← hij] at hpj
    exact congrArg Sigma.fst (hSame (hP i) hpj)
  have hSur : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, le_antisymm (Fintype.card_le_of_injective f hf) hCard⟩).2
  refine ⟨p x, (hP x).symm, ?_⟩
  rintro ⟨u,y⟩ hy
  obtain ⟨i, hi⟩ := hSur y
  have hpi := hP i
  rw [hi] at hpi
  have hEq := hSame hpi hy.symm
  have hix : i = x := congrArg Sigma.fst hEq
  subst i
  exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2.symm) hi.symm

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.OddBlocks

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.BlockTransfer

open SimpleGraph OddBlocks

variable {X Y : Type*} {B : X → Type*}

/-- Each internal edge lies in one fiber. The relation `port` supplies external edges. -/
inductive Adj (inside : ∀ x, SimpleGraph (B x)) (port : ∀ x, B x → Y → Prop) :
    Vertex X Y B → Vertex X Y B → Prop
  | internal {x} {u v : B x} : (inside x).Adj u v → Adj inside port (.inr ⟨x,u⟩) (.inr ⟨x,v⟩)
  | toOutside {x} {u : B x} {y : Y} : port x u y → Adj inside port (.inr ⟨x,u⟩) (.inl y)
  | fromOutside {x} {u : B x} {y : Y} : port x u y → Adj inside port (.inl y) (.inr ⟨x,u⟩)

def graph (inside : ∀ x, SimpleGraph (B x)) (port : ∀ x, B x → Y → Prop) :
    SimpleGraph (Vertex X Y B) where
  Adj := Adj inside port
  symm := ⟨by
    intro _ _ h
    cases h with
    | internal h => exact .internal h.symm
    | toOutside h => exact .fromOutside h
    | fromOutside h => exact .toOutside h⟩
  loopless := ⟨by
    intro v h
    cases h with
    | internal h => exact (inside _).irrefl h⟩

theorem noInterblockEdges (inside : ∀ x, SimpleGraph (B x))
    (port : ∀ x, B x → Y → Prop) : NoInterblockEdges (graph inside port) := by
  intro x x' u u' h
  cases h
  rfl

theorem outside_independent (inside : ∀ x, SimpleGraph (B x))
    (port : ∀ x, B x → Y → Prop) (y z : Y) :
    ¬ (graph inside port).Adj (.inl y) (.inl z) := by
  intro h
  cases h

@[simp] theorem graph_adj_internal {inside : ∀ x, SimpleGraph (B x)}
    {port : ∀ x, B x → Y → Prop} {x : X} {u v : B x} :
    (graph inside port).Adj (.inr ⟨x,u⟩) (.inr ⟨x,v⟩) ↔ (inside x).Adj u v := by
  constructor
  · intro h
    cases h with
    | internal h => exact h
  · exact Adj.internal

@[simp] theorem graph_adj_external {inside : ∀ x, SimpleGraph (B x)}
    {port : ∀ x, B x → Y → Prop} {x : X} {u : B x} {y : Y} :
    (graph inside port).Adj (.inr ⟨x,u⟩) (.inl y) ↔ port x u y := by
  constructor
  · intro h
    cases h with
    | toOutside h => exact h
  · exact Adj.toOutside

/-- Every vertex other than the exposed one has exactly one local mate. -/
def NearPerfect {W : Type*} {H : SimpleGraph W} (L : H.Subgraph) (p : W) : Prop :=
  (∀ w, ¬ L.Adj p w) ∧ (∀ u, u ≠ p → ∃! w, L.Adj u w)

/-- Restrict a matching to the interior of a fiber. -/
def restrict {inside : ∀ x, SimpleGraph (B x)} {port : ∀ x, B x → Y → Prop}
    (M : (graph inside port).Subgraph) (x : X) : (inside x).Subgraph where
  verts := Set.univ
  Adj u v := M.Adj (.inr ⟨x,u⟩) (.inr ⟨x,v⟩)
  symm := ⟨fun _ _ h => h.symm⟩
  adj_sub h := graph_adj_internal.mp (M.adj_sub h)
  edge_vert _ := Set.mem_univ _

/-- Restricting a matching with a unique crossing gives a local matching exposed
at the interior endpoint of that crossing. -/
theorem restrict_nearPerfect {inside : ∀ x, SimpleGraph (B x)}
    {port : ∀ x, B x → Y → Prop} (M : (graph inside port).Subgraph)
    (hM : M.IsPerfectMatching) (x : X) (p : B x) (y : Y)
    (hp : M.Adj (.inr ⟨x,p⟩) (.inl y))
    (hOnly : ∀ (u : B x) (z : Y), M.Adj (.inr ⟨x,u⟩) (.inl z) → u = p) :
    NearPerfect (restrict M x) p := by
  have hMate := Subgraph.isPerfectMatching_iff.mp hM
  constructor
  · intro w hw
    obtain ⟨v, _, hv⟩ := hMate (.inr ⟨x,p⟩)
    have heq := (hv _ hw).trans (hv _ hp).symm
    cases heq
  · intro u hu
    obtain ⟨w, hw, hUnique⟩ := hMate (.inr ⟨x,u⟩)
    cases w with
    | inl z => exact (hu (hOnly _ _ hw)).elim
    | inr w =>
      obtain ⟨x', w⟩ := w
      have hx : x = x' := noInterblockEdges inside port x x' u w (M.adj_sub hw)
      subst x'
      refine ⟨w, hw, fun z hz => ?_⟩
      have heq := hUnique _ hz
      simpa only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using heq

/-- Lift a bijective assignment of outside mates and a choice of local matchings.
The only external edges included are the prescribed ones. -/
def lift {inside : ∀ x, SimpleGraph (B x)} {port : ∀ x, B x → Y → Prop}
    (f : X ≃ Y) (p : ∀ x, B x) (hp : ∀ x, port x (p x) (f x))
    (L : ∀ x, (inside x).Subgraph) : (graph inside port).Subgraph where
  verts := Set.univ
  Adj := Adj (fun x => (L x).spanningCoe) (fun x u y => u = p x ∧ y = f x)
  symm := (graph (fun x => (L x).spanningCoe) (fun x u y => u = p x ∧ y = f x)).symm
  adj_sub h := by
    cases h with
    | internal h => exact .internal ((L _).adj_sub h)
    | toOutside h =>
      obtain ⟨rfl,rfl⟩ := h
      exact .toOutside (hp _)
    | fromOutside h =>
      obtain ⟨rfl,rfl⟩ := h
      exact .fromOutside (hp _)
  edge_vert _ := Set.mem_univ _

@[simp] private theorem lift_adj_internal {inside : ∀ x, SimpleGraph (B x)}
    {port : ∀ x, B x → Y → Prop} (f : X ≃ Y) (p : ∀ x, B x)
    (hp : ∀ x, port x (p x) (f x)) (L : ∀ x, (inside x).Subgraph)
    {x : X} {u v : B x} :
    (lift f p hp L).Adj (.inr ⟨x,u⟩) (.inr ⟨x,v⟩) ↔ (L x).Adj u v :=
  graph_adj_internal

@[simp] theorem lift_adj_external {inside : ∀ x, SimpleGraph (B x)}
    {port : ∀ x, B x → Y → Prop} (f : X ≃ Y) (p : ∀ x, B x)
    (hp : ∀ x, port x (p x) (f x)) (L : ∀ x, (inside x).Subgraph)
    {x : X} {u : B x} {y : Y} :
    (lift f p hp L).Adj (.inr ⟨x,u⟩) (.inl y) ↔ u = p x ∧ y = f x :=
  graph_adj_external

/-- The lift is a perfect matching exactly when the local matchings expose their joining vertices. -/
theorem lift_isPerfectMatching {inside : ∀ x, SimpleGraph (B x)}
    {port : ∀ x, B x → Y → Prop} (f : X ≃ Y) (p : ∀ x, B x)
    (hp : ∀ x, port x (p x) (f x)) (L : ∀ x, (inside x).Subgraph) :
    (lift f p hp L).IsPerfectMatching ↔ ∀ x, NearPerfect (L x) (p x) := by
  constructor
  · intro hM x
    obtain ⟨hex, hnear⟩ := restrict_nearPerfect (lift f p hp L) hM x (p x) (f x)
      ((lift_adj_external f p hp L).mpr ⟨rfl, rfl⟩)
      (fun u y h => ((lift_adj_external f p hp L).mp h).1)
    refine ⟨fun w hw => hex w ((lift_adj_internal f p hp L).mpr hw), ?_⟩
    intro u hu
    obtain ⟨w, hw, huniq⟩ := hnear u hu
    exact ⟨w, (lift_adj_internal f p hp L).mp hw,
      fun z hz => huniq z ((lift_adj_internal f p hp L).mpr hz)⟩
  · intro hL
    classical
    apply Subgraph.isPerfectMatching_iff.mpr
    intro v
    cases v with
    | inl y =>
      refine ⟨.inr ⟨f.symm y, p (f.symm y)⟩, Adj.fromOutside ⟨rfl, (f.apply_symm_apply y).symm⟩, ?_⟩
      intro w hw
      cases hw with
      | fromOutside h =>
        obtain ⟨rfl, rfl⟩ := h
        rw [f.symm_apply_apply]
    | inr v =>
      obtain ⟨x,u⟩ := v
      by_cases hu : u = p x
      · subst u
        refine ⟨.inl (f x), Adj.toOutside ⟨rfl,rfl⟩, ?_⟩
        intro w hw
        cases hw with
        | toOutside h => exact congrArg Sum.inl h.2
        | internal h => exact ((hL x).1 _ h).elim
      · obtain ⟨w, hw, hUnique⟩ := (hL x).2 u hu
        refine ⟨.inr ⟨x,w⟩, (lift_adj_internal f p hp L).mpr hw, ?_⟩
        intro z hz
        cases hz with
        | toOutside h => exact (hu h.1).elim
        | internal h => rw [hUnique _ h]

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.BlockTransfer

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.BlockClosure

open SimpleGraph BlockTransfer

variable {W : Type*} {H : SimpleGraph W} {r : W}

/-- The subtype of vertices retained after deleting the marked vertex. -/
abbrev Deleted (r : W) := {v : W // v ≠ r}

abbrev interior (H : SimpleGraph W) (r : W) : SimpleGraph (Deleted r) :=
  H.comap Subtype.val

/-- Forget the edge at the marked vertex of a perfect matching. -/
def openMatching (M : H.Subgraph) : (interior H r).Subgraph where
  verts := Set.univ
  Adj v w := M.Adj v.1 w.1
  symm := ⟨fun _ _ h => h.symm⟩
  adj_sub h := M.adj_sub h
  edge_vert _ := Set.mem_univ _

theorem open_nearPerfect (M : H.Subgraph) (hM : M.IsPerfectMatching)
    (p : Deleted r) (hp : M.Adj r p.1) : NearPerfect (openMatching M) p := by
  have hMate := Subgraph.isPerfectMatching_iff.mp hM
  constructor
  · intro w hw
    obtain ⟨z, _, hz⟩ := hMate p.1
    exact w.2 ((hz _ hw).trans (hz _ hp.symm).symm)
  · intro u hu
    obtain ⟨w, hw, hUnique⟩ := hMate u.1
    have hwr : w ≠ r := by
      intro hwr
      subst w
      obtain ⟨z, _, hz⟩ := hMate r
      exact hu (Subtype.ext ((hz _ hw.symm).trans (hz _ hp).symm))
    exact ⟨⟨w,hwr⟩, hw, fun z hz => Subtype.ext (hUnique z.1 hz)⟩

/-- Restore the marked vertex and connect it to the unique exposed vertex. -/
def closeMatching (L : (interior H r).Subgraph) (p : Deleted r) (hp : H.Adj r p.1) :
    H.Subgraph where
  verts := Set.univ
  Adj v w := (v = r ∧ w = p.1) ∨ (v = p.1 ∧ w = r) ∨
    ∃ (hv : v ≠ r) (hw : w ≠ r), L.Adj ⟨v,hv⟩ ⟨w,hw⟩
  symm := ⟨by
    intro v w h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hv,hw,h⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inr ⟨hw,hv,h.symm⟩)⟩
  adj_sub h := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨_,_,h⟩
    · exact hp
    · exact hp.symm
    · exact L.adj_sub h
  edge_vert _ := Set.mem_univ _

@[simp] theorem close_adj_root (L : (interior H r).Subgraph) (p : Deleted r)
    (hp : H.Adj r p.1) (w : W) :
    (closeMatching L p hp).Adj r w ↔ w = p.1 := by
  show (_ ∧ _) ∨ (_ ∧ _) ∨ (∃ (_ : r ≠ r) (_ : w ≠ r), _) ↔ _
  simp [Ne.symm p.2]

@[simp] theorem close_adj_interior (L : (interior H r).Subgraph) (p : Deleted r)
    (hp : H.Adj r p.1) (v w : Deleted r) :
    (closeMatching L p hp).Adj v.1 w.1 ↔ L.Adj v w := by
  show (_ ∧ _) ∨ (_ ∧ _) ∨ (∃ (_ : v.1 ≠ r) (_ : w.1 ≠ r), _) ↔ _
  simp [v.2, w.2]

theorem close_isPerfectMatching (L : (interior H r).Subgraph) (p : Deleted r)
    (hp : H.Adj r p.1) : (closeMatching L p hp).IsPerfectMatching ↔ NearPerfect L p := by
  constructor
  · intro hM
    obtain ⟨hex, hnear⟩ := open_nearPerfect (closeMatching L p hp) hM p
      ((close_adj_root L p hp p.1).mpr rfl)
    refine ⟨fun w hw => hex w ((close_adj_interior L p hp p w).mpr hw), ?_⟩
    intro u hu
    obtain ⟨w, hw, huniq⟩ := hnear u hu
    exact ⟨w, (close_adj_interior L p hp u w).mp hw,
      fun z hz => huniq z ((close_adj_interior L p hp u z).mpr hz)⟩
  · intro hL
    classical
    apply Subgraph.isPerfectMatching_iff.mpr
    intro v
    by_cases hv : v = r
    · subst v
      simp only [close_adj_root]
      exact ⟨p.1, rfl, fun _ h => h⟩
    let v' : Deleted r := ⟨v,hv⟩
    by_cases hvp : v' = p
    · have hvp' : v = p.1 := congrArg Subtype.val hvp
      refine ⟨r, Or.inr (Or.inl ⟨hvp',rfl⟩), ?_⟩
      intro w hw
      by_contra hwr
      have h := (close_adj_interior L p hp v' ⟨w,hwr⟩).mp hw
      rw [hvp] at h
      exact hL.1 _ h
    · obtain ⟨w, hw, hUnique⟩ := hL.2 v' hvp
      refine ⟨w.1, (close_adj_interior L p hp v' w).mpr hw, ?_⟩
      intro z hz
      by_cases hzr : z = r
      · subst z
        exact (hvp (Subtype.ext ((close_adj_root L p hp _).mp hz.symm))).elim
      · have h := (close_adj_interior L p hp v' ⟨z,hzr⟩).mp hz
        exact congrArg Subtype.val (hUnique _ h)

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.BlockClosure

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching

open SimpleGraph

/-- The finite edge set of a subgraph, retaining Mathlib's unordered edge carrier. -/
noncomputable def matchingEdges {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : G.Subgraph) : Finset (Sym2 V) :=
  (Set.toFinite M.edgeSet).toFinset

@[simp] theorem mem_matchingEdges {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} {e : Sym2 V} : e ∈ matchingEdges M ↔ e ∈ M.edgeSet :=
  Set.Finite.mem_toFinset _

namespace Petersen

abbrev Vertex := Fin 10
abbrev Edge := Sym2 Vertex

/-- Outer pentagon on 0–4, inner pentagram on 5–9, and the five spokes. -/
private def edgeList : List Edge :=
  [s(0,1), s(1,2), s(2,3), s(3,4), s(0,4),
   s(5,7), s(6,8), s(7,9), s(5,8), s(6,9),
   s(0,5), s(1,6), s(2,7), s(3,8), s(4,9)]

def graph : SimpleGraph Vertex := SimpleGraph.fromEdgeSet (↑edgeList.toFinset)

instance : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable (s(u,v) ∈ edgeList.toFinset ∧ u ≠ v))

theorem cubic : graph.IsRegularOfDegree 3 := by
  have h : ∀ v : Vertex, (Finset.univ.filter (fun w => graph.Adj v w)).card = 3 := by
    decide
  intro v
  rw [← graph.card_neighborFinset_eq_degree, graph.neighborFinset_eq_filter]
  exact h v

theorem card_edges : (matchingEdges (⊤ : graph.Subgraph)).card = 15 := by
  have h : matchingEdges (⊤ : graph.Subgraph) = edgeList.toFinset := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_matchingEdges, Subgraph.mem_edgeSet, Subgraph.top_adj]
      change (s(u,v) ∈ edgeList.toFinset ∧ u ≠ v) ↔ s(u,v) ∈ edgeList.toFinset
      refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
      intro huv
      subst v
      have hn : ∀ u : Vertex, s(u,u) ∉ edgeList.toFinset := by decide
      exact hn _ he
  rw [h]
  decide

/-- Three prescribed edges at a common vertex will be used as the ports. -/
noncomputable def tripleUnion (A B C : graph.Subgraph) : Finset Edge :=
  matchingEdges A ∪ matchingEdges B ∪ matchingEdges C

private def disjointEdges (e f : Edge) : Prop := ∀ v : Vertex, v ∈ e → v ∉ f
private instance (e f : Edge) : Decidable (disjointEdges e f) := by
  unfold disjointEdges
  infer_instance

/-- Search at the first vertex still uncovered, following only disjoint edges. -/
private def enumerate : List Vertex → List Edge → List (Finset Edge)
  | [], chosen => [chosen.toFinset]
  | v :: remaining, chosen =>
    if chosen.any (fun e => decide (v ∈ e)) then
      enumerate remaining chosen
    else
      (edgeList.filter (fun e => decide (v ∈ e) &&
        chosen.all (fun f => decide (disjointEdges e f)))).flatMap
        (fun e => enumerate remaining (e :: chosen))

private def candidates : Fin 6 → Finset Edge :=
  ![{s(6,8),s(5,7),s(4,9),s(2,3),s(0,1)},
    {s(6,9),s(5,8),s(3,4),s(2,7),s(0,1)},
    {s(6,9),s(5,7),s(3,8),s(1,2),s(0,4)},
    {s(7,9),s(5,8),s(2,3),s(1,6),s(0,4)},
    {s(7,9),s(6,8),s(3,4),s(1,2),s(0,5)},
    {s(4,9),s(3,8),s(2,7),s(1,6),s(0,5)}]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem enumerate_checked :
    enumerate (List.finRange 10) [] = List.ofFn candidates := by
  decide

private theorem enumerate_complete (S : Finset Edge)
    (allowed : ∀ e ∈ S, e ∈ edgeList)
    (perfect : ∀ v : Vertex, ∃! e : Edge, e ∈ S ∧ v ∈ e)
    (remaining : List Vertex) (chosen : List Edge)
    (chosen_mem : ∀ e ∈ chosen, e ∈ S)
    (covered : ∀ v : Vertex, v ∈ remaining ∨ ∃ e ∈ chosen, v ∈ e) :
    S ∈ enumerate remaining chosen := by
  induction remaining generalizing chosen with
  | nil =>
    have hEq : S = chosen.toFinset := by
      ext e
      rw [List.mem_toFinset]
      refine ⟨fun he => ?_, chosen_mem e⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
      obtain ⟨f, hf, haf⟩ := (covered a).resolve_left (by simp)
      obtain ⟨g, _, hg⟩ := perfect a
      have h1 := hg _ ⟨he, Sym2.mem_mk_left _ _⟩
      have h2 := hg _ ⟨chosen_mem _ hf, haf⟩
      exact (h1.trans h2.symm).symm ▸ hf
    simp [enumerate, hEq]
  | cons v remaining ih =>
    rw [enumerate]
    split
    · rename_i hSeen
      have hSeen' := List.any_eq_true.mp hSeen
      apply ih chosen chosen_mem
      intro w
      rcases covered w with hw | hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · right
          obtain ⟨e, he, hv⟩ := hSeen'
          exact ⟨e, he, of_decide_eq_true hv⟩
        · exact Or.inl hw
      · exact Or.inr hw
    · rename_i hNotSeen
      obtain ⟨e, ⟨he, hve⟩, _⟩ := perfect v
      have heNew : e ∉ chosen := fun h =>
        hNotSeen (List.any_eq_true.mpr ⟨e, h, decide_eq_true hve⟩)
      have hCompatible : chosen.all (fun f => decide (disjointEdges e f)) = true := by
        apply List.all_eq_true.mpr
        intro f hf
        apply decide_eq_true
        intro w hwe hwf
        obtain ⟨g, _, hg⟩ := perfect w
        have hEq := (hg e ⟨he, hwe⟩).trans (hg f ⟨chosen_mem f hf, hwf⟩).symm
        exact heNew (hEq.symm ▸ hf)
      apply List.mem_flatMap.mpr
      refine ⟨e, List.mem_filter.mpr ⟨allowed e he, by simp [hve, hCompatible]⟩, ?_⟩
      apply ih (e :: chosen)
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact he
        · exact chosen_mem f hf
      · intro w
        rcases covered w with hw | ⟨f, hf, hwf⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact Or.inr ⟨e, List.mem_cons_self, hve⟩
          · exact Or.inl hw
        · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hwf⟩

private theorem edge_candidates (M : graph.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ i : Fin 6, matchingEdges M = candidates i := by
  have hIncident (v : Vertex) : ∃! e : Edge, e ∈ matchingEdges M ∧ v ∈ e := by
    obtain ⟨w, hw, hUnique⟩ := Subgraph.isPerfectMatching_iff.mp hM v
    refine ⟨s(v,w), ⟨by simpa using hw, Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro e ⟨he, hv⟩
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have hz : M.Adj v z := by simpa using he
    rw [hUnique z hz]
  have hAllowed (e : Edge) (he : e ∈ matchingEdges M) : e ∈ edgeList := by
    have h := M.edgeSet_subset (mem_matchingEdges.mp he)
    rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at h
    exact List.mem_toFinset.mp h.1
  have hm := enumerate_complete (matchingEdges M) hAllowed hIncident
    (List.finRange 10) [] (by simp) (fun v => Or.inl (List.mem_finRange v))
  rw [enumerate_checked, List.mem_ofFn] at hm
  obtain ⟨i, hi⟩ := hm
  exact ⟨i, hi.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem candidate_allowed :
    ∀ (i : Fin 6) (u v : Vertex), s(u,v) ∈ candidates i → graph.Adj u v := by
  change ∀ (i : Fin 6) (u v : Vertex), s(u,v) ∈ candidates i →
    s(u,v) ∈ edgeList.toFinset ∧ u ≠ v
  decide

private def candidateSubgraph (i : Fin 6) : graph.Subgraph where
  verts := Set.univ
  Adj u v := s(u,v) ∈ candidates i
  symm := ⟨by intro u v h; rw [Sym2.eq_swap]; exact h⟩
  adj_sub := candidate_allowed i _ _
  edge_vert := fun _ => Set.mem_univ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem candidate_perfect (i : Fin 6) : (candidateSubgraph i).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  change ∀ v : Vertex, ∃! w : Vertex, s(v,w) ∈ candidates i
  have h : ∀ (j : Fin 6) (v : Vertex), ∃! w : Vertex, s(v,w) ∈ candidates j := by
    unfold ExistsUnique
    decide
  exact h i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem candidate_ports :
    ∀ (v w : Vertex), graph.Adj v w → ∃ i : Fin 6, s(v,w) ∈ candidates i := by
  change ∀ (v w : Vertex), (s(v,w) ∈ edgeList.toFinset ∧ v ≠ w) →
    ∃ i : Fin 6, s(v,w) ∈ candidates i
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
-- The finite calculation checks all ordered triples of the six candidates.
/-- The Petersen triple union has 5, 9, or 12 edges according to the number of distinct matching edge sets. -/
theorem triple_union_card (A B C : graph.Subgraph)
    (hA : A.IsPerfectMatching) (hB : B.IsPerfectMatching) (hC : C.IsPerfectMatching) :
    (tripleUnion A B C).card =
      if matchingEdges A = matchingEdges B ∧ matchingEdges A = matchingEdges C then 5
      else if matchingEdges A ≠ matchingEdges B ∧ matchingEdges A ≠ matchingEdges C ∧
        matchingEdges B ≠ matchingEdges C then 12 else 9 := by
  have hCounts : ∀ i j k : Fin 6, (candidates i ∪ candidates j ∪ candidates k).card =
      if candidates i = candidates j ∧ candidates i = candidates k then 5
      else if candidates i ≠ candidates j ∧ candidates i ≠ candidates k ∧
        candidates j ≠ candidates k then 12 else 9 := by decide
  obtain ⟨i, hi⟩ := edge_candidates A hA
  obtain ⟨j, hj⟩ := edge_candidates B hB
  obtain ⟨k, hk⟩ := edge_candidates C hC
  simpa [tripleUnion, hi, hj, hk] using hCounts i j k

/-- Three Petersen perfect matchings with pairwise distinct edge sets cover twelve edges. -/
theorem triple_union_eq_of_distinct_matchings (A B C : graph.Subgraph)
    (hA : A.IsPerfectMatching) (hB : B.IsPerfectMatching) (hC : C.IsPerfectMatching)
    (hAB : matchingEdges A ≠ matchingEdges B)
    (hAC : matchingEdges A ≠ matchingEdges C)
    (hBC : matchingEdges B ≠ matchingEdges C) :
    (tripleUnion A B C).card = 12 := by
  simpa [hAB, hAC, hBC] using triple_union_card A B C hA hB hC

/-- Every prescribed Petersen edge extends to a native perfect matching. -/
theorem exists_perfect_matching_at_port {v p : Vertex} (hp : graph.Adj v p) :
    ∃ M : graph.Subgraph, M.IsPerfectMatching ∧ M.Adj v p := by
  obtain ⟨i, hi⟩ := candidate_ports v p hp
  exact ⟨candidateSubgraph i, candidate_perfect i, hi⟩

end Petersen
end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching
