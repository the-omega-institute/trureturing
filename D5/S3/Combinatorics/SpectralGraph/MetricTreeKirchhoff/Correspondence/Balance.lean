/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Balance
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Balance. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Spine

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

namespace Pendants
variable {C : Type*} {k : ℝ} {len : C → ℝ}
def ofList (edge : ∀ c : C, CauchyEdge k (len c)) :
    (cs : List C) → Pendants k (cs.map len)
  | [] => .nil
  | c :: cs => .cons (edge c) (ofList edge cs)

theorem ofList_atIndex (edge : ∀ c : C, CauchyEdge k (len c))
    (cs : List C) (i : Fin (cs.map len).length) (t : ℝ) :
    ((ofList edge cs).atIndex i).state t =
      (edge (cs[i.val]'(by simpa using i.isLt))).state t := by
  induction cs with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih j

theorem ofList_satisfies (edge : ∀ c : C, CauchyEdge k (len c))
    (cs : List C) (U : ℝ) (h : ∀ c ∈ cs, (edge c).value 0 = U ∧ (edge c).velocity (len c) = 0) :
    (ofList edge cs).satisfies U := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨(h c (by simp)).1,(h c (by simp)).2,ih (fun c hc => h c (by simp [hc]))⟩

theorem ofList_sum (edge : ∀ c : C, CauchyEdge k (len c))
    (cs : List C) :
    (ofList edge cs).velocitySum = ∑ i : Fin cs.length, (edge cs[i]).velocity 0 := by
  induction cs with
  | nil => simp [ofList,velocitySum]
  | cons c cs ih =>
    rw [show (ofList edge (c::cs)).velocitySum = (edge c).velocity 0 + (ofList edge cs).velocitySum by rfl,
      ih]
    change _ = ∑ i : Fin (cs.length+1), (edge (c::cs)[i]).velocity 0
    rw [Fin.sum_univ_succ]
    rfl
end Pendants

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e) {k : ℝ}
variable (f : GraphMode (G := G) w k)

namespace GraphMode

omit [DecidableEq V] in
def componentVelocity (ps : ∀ C : OffComponent s, ComponentPath s C) (C : OffComponent s) : ℝ :=
  (f.profile ((ps C).walk.adj_snd (ps C).nonempty)).velocity 0

omit [DecidableEq V] in
theorem velocity_eq_of_initial_eq {v r y : V} (hv : G.Adj v y) (hr : G.Adj r y)
    (he : v = r) : (f.profile hv).velocity 0 = (f.profile hr).velocity 0 := by
  subst r
  rfl

include ht hw in
/-- The exact Kirchhoff sum at a spine vertex, indexed by the distinct
off-spine components with this root. -/
theorem component_balance (hs : s.IsPath) (ps : ∀ C : OffComponent s, ComponentPath s C)
    {i : ℕ} (hi : 0 < i) (hj : i < s.length)
    (cs : List (OffComponent s)) (hn : cs.Nodup)
    (hc : ∀ C, C ∈ cs ↔ (ps C).root = s.getVert i) :
    (f.walkEdge s i hj).velocity 0 + (∑ j : Fin cs.length, f.componentVelocity ps cs[j]) =
      (f.walkEdge s (i-1) (by omega)).velocity (w s(s.getVert (i-1),s.getVert i)) := by
  classical
  let v := s.getVert i
  let x := s.getVert (i-1)
  let y := s.getVert (i+1)
  have hx : G.Adj x v := by
    have he := s.adj_getVert_succ (i := i-1) (by omega)
    rwa [show i-1+1 = i by omega] at he
  have hy : G.Adj v y := s.adj_getVert_succ hj
  have hne : x ≠ y := by
    intro he
    have he' := hs.getVert_injOn (show i-1 ≤ s.length by omega)
      (show i+1 ≤ s.length by omega) he
    omega
  let X : G.neighborSet v := ⟨x,hx.symm⟩
  let Y : G.neighborSet v := ⟨y,hy⟩
  let d (z : G.neighborSet v) := (f.profile z.property).velocity 0
  have hbal := f.attachment_velocity_balance hw hx hy hne
  let e : {z : G.neighborSet v // z.val ∉ s.support} ≃
      {C : OffComponent s // (ps C).root = v} := rootNeighborEquiv ht ps (s.getVert_mem_support i)
  let g : Fin cs.length → {C : OffComponent s // (ps C).root = v} :=
    fun j => ⟨cs[j], (hc _).1 (List.getElem_mem j.isLt)⟩
  have hgb : Function.Bijective g := by
    refine ⟨?_,?_⟩
    · intro m n hmn
      exact Fin.ext (hn.getElem_inj_iff.mp (congrArg Subtype.val hmn))
    · intro C
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ((hc _).2 C.property)
      exact ⟨⟨j,hj⟩,Subtype.ext he⟩
  let E := (Equiv.ofBijective g hgb).trans e.symm
  have hmem (z : G.neighborSet v) :
      z ∈ ((Finset.univ : Finset (G.neighborSet v)).erase X).erase Y ↔ z.val ∉ s.support := by
    have he := spine_neighbor_iff ht hs hi hj z.property
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    rw [he, not_or]
    constructor
    · rintro ⟨hy',hx'⟩
      exact ⟨fun h => hx' (Subtype.ext h),fun h => hy' (Subtype.ext h)⟩
    · rintro ⟨hx',hy'⟩
      exact ⟨fun h => hy' (congrArg Subtype.val h),fun h => hx' (congrArg Subtype.val h)⟩
  have hsum :
      (∑ j : Fin cs.length, f.componentVelocity ps cs[j]) =
        ∑ z ∈ ((Finset.univ : Finset (G.neighborSet v)).erase X).erase Y, d z := by
    rw [Finset.sum_subtype _ hmem d]
    apply Fintype.sum_equiv E
    intro j
    change f.componentVelocity ps cs[j] = (f.profile ((E j).val.property)).velocity 0
    unfold componentVelocity
    -- The inverse equivalence selects the initial edge of exactly this component.
    change (f.profile ((ps cs[j]).walk.adj_snd (ps cs[j]).nonempty)).velocity 0 =
      (f.profile (show G.Adj v (ps cs[j]).walk.snd from (E j).val.property)).velocity 0
    exact f.velocity_eq_of_initial_eq _ _ ((hc _).1 (List.getElem_mem j.isLt))
  rw [hsum]
  have hlength : i-1+1 = i := by omega
  have hlast : (f.walkEdge s (i-1) (by omega)).velocity (w s(x,v)) =
      (f.profile hx).velocity (w s(x,v)) := by
    have aux (x' y' : V) (h' : G.Adj x' y') (hx' : x' = x) (hy' : y' = v) :
        (f.profile h').velocity (w s(x,v)) = (f.profile hx).velocity (w s(x,v)) := by
      subst x'
      subst y'
      rfl
    exact aux _ _ _ rfl (congrArg s.getVert hlength)
  change (f.profile hy).velocity 0 + (∑ z ∈ ((Finset.univ : Finset (G.neighborSet v)).erase X).erase Y, d z) = _
  rw [hlast]
  exact hbal

end GraphMode
end Pineda42339
