/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Incidence
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Incidence. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Metric

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem component_snd_off (ps : ∀ C : OffComponent s, ComponentPath s C)
    (C : OffComponent s) : (ps C).walk.snd ∉ s.support :=
  (ps C).leaves.2 _ ((ps C).walk.snd_mem_tail_support (ps C).nonempty)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem component_snd_mem (ps : ∀ C : OffComponent s, ComponentPath s C)
    (C : OffComponent s) :
    (⟨(ps C).walk.snd, component_snd_off ps C⟩ : offSpine s) ∈ C.supp :=
  ((ps C).component _).2 ((ps C).walk.snd_mem_tail_support (ps C).nonempty)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include ht in
theorem boundary_unique (ps : ∀ C : OffComponent s, ComponentPath s C)
    {C : OffComponent s} {v : V} {y : offSpine s} (hv : v ∈ s.support)
    (hy : y ∈ C.supp) (he : G.Adj v y.val) :
    v = (ps C).root ∧ y.val = (ps C).walk.snd := by
  obtain ⟨r,x,hr,hx,hadj,huniq⟩ := component_boundary ht s C
  have h1 := huniq hv hy he
  have h2 := huniq (ps C).leaves.1 (component_snd_mem ps C)
    ((ps C).walk.adj_snd (ps C).nonempty)
  exact ⟨h1.1.trans h2.1.symm, congrArg Subtype.val (h1.2.trans h2.2.symm)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
def rootNeighborEquiv (ps : ∀ C : OffComponent s, ComponentPath s C)
    {v : V} (hv : v ∈ s.support) :
    {y : G.neighborSet v // y.val ∉ s.support} ≃
      {C : OffComponent s // (ps C).root = v} where
  toFun y :=
    let z : offSpine s := ⟨y.val.val,y.property⟩
    let C := (G.induce (offSpine s)).connectedComponentMk z
    ⟨C, ((ps C).boundary hv (show z ∈ C.supp from rfl) y.val.property).symm⟩
  invFun C :=
    ⟨⟨(ps C.val).walk.snd, by
        exact (congrArg (fun r : V => G.Adj r (ps C.val).walk.snd) C.property).mp
          ((ps C.val).walk.adj_snd (ps C.val).nonempty)⟩,
      component_snd_off ps C.val⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    let z : offSpine s := ⟨y.val.val,y.property⟩
    let C := (G.induce (offSpine s)).connectedComponentMk z
    exact (boundary_unique ht ps hv (show z ∈ C.supp from rfl) y.val.property).2.symm
  right_inv C := by
    apply Subtype.ext
    exact component_snd_mem ps C.val

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include hw in
theorem prefix_strict (p : G.Walk a b) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    arcPrefix w p i < arcPrefix w p j := by
  have hi : i < p.length := by omega
  have h := prefix_mono w hw p (Nat.succ_le_of_lt hij)
  rw [prefix_succ w p hi] at h
  linarith [hw s(p.getVert i,p.getVert (i+1)) (p.adj_getVert_succ hi)]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include hw in
theorem prefix_inj (p : G.Walk a b) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : arcPrefix w p i = arcPrefix w p j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((prefix_strict hw p hij hj).ne h).elim
  · exact hij
  · exact ((prefix_strict hw p hij hi).ne h.symm).elim

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include ht in
theorem spine_adjacent_indices (hs : s.IsPath) {i j : ℕ}
    (hi : i ≤ s.length) (hj : j ≤ s.length)
    (hadj : G.Adj (s.getVert i) (s.getVert j)) :
    i+1 = j ∨ j+1 = i := by
  obtain ⟨n,hn,he⟩ := List.mem_iff_getElem.mp
    (adj_on_walk_mem_edges ht (s.getVert_mem_support i) (s.getVert_mem_support j) hadj)
  rw [Walk.getElem_edges hn] at he
  have hn' : n < s.length := by simpa using hn
  rcases Sym2.eq_iff.mp he with ⟨he1,he2⟩ | ⟨he1,he2⟩
  · have hni := hs.getVert_injOn hn'.le hi he1
    have hnj := hs.getVert_injOn (show n+1 ≤ s.length by omega) hj he2
    omega
  · have hnj := hs.getVert_injOn hn'.le hj he1
    have hni := hs.getVert_injOn (show n+1 ≤ s.length by omega) hi he2
    omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include ht in
theorem spine_neighbor_iff (hs : s.IsPath) {i : ℕ} (hi : 0 < i) (hj : i < s.length)
    {y : V} (hadj : G.Adj (s.getVert i) y) :
    y ∈ s.support ↔ y = s.getVert (i-1) ∨ y = s.getVert (i+1) := by
  constructor
  · intro hy
    obtain ⟨j,hj',hj''⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    have he := spine_adjacent_indices ht hs hj.le hj'' (hj' ▸ hadj)
    rcases he with h | h
    · right
      rw [h,hj']
    · left
      rw [show i-1 = j by omega,hj']
  · rintro (rfl | rfl) <;> exact s.getVert_mem_support _

include ht in
theorem quiet_of_no_attachment (hs : s.IsPath) (ps : ∀ C : OffComponent s, ComponentPath s C)
    {i : ℕ} (hi : 0 < i) (hj : i < s.length)
    (hn : ∀ C, (ps C).root ≠ s.getVert i) :
    G.degree (s.getVert i) = 2 := by
  classical
  let X := s.getVert (i-1)
  let Y := s.getVert (i+1)
  have hne : X ≠ Y := by
    intro he
    have he' := hs.getVert_injOn (show i-1 ≤ s.length by omega)
      (show i+1 ≤ s.length by omega) he
    omega
  have hX : G.Adj (s.getVert i) X := by
    have he := (s.adj_getVert_succ (i := i-1) (by omega)).symm
    rwa [show i-1+1 = i by omega] at he
  have hY : G.Adj (s.getVert i) Y := s.adj_getVert_succ hj
  have hset : G.neighborFinset (s.getVert i) = {X,Y} := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ha
      by_cases hy : y ∈ s.support
      · exact (spine_neighbor_iff ht hs hi hj ha).1 hy
      · let z : offSpine s := ⟨y,hy⟩
        let C := (G.induce (offSpine s)).connectedComponentMk z
        exact (hn C ((ps C).boundary (s.getVert_mem_support i)
          (show z ∈ C.supp from rfl) ha).symm).elim
    · rintro (rfl | rfl)
      · exact hX
      · exact hY
  rw [← G.card_neighborFinset_eq_degree,hset,Finset.card_pair hne]

end Pineda42339
