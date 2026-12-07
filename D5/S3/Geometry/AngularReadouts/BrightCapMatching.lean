/- GID: D5/S3/Geometry/AngularReadouts/BrightCapMatching
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BrightCapMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With a positive exposed cap at each cubic vertex, reversing the bits on leg walls identifies cell witnesses with perfect matchings of the dual graph. -/
import D5.S3.Geometry.AngularReadouts.TetrahedralThreeLiteral
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace D5.S3.Geometry.AngularReadouts.BrightCapMatching
open TetrahedralThreeLiteral TetrahedralPrefixWindow SimpleGraph
set_option autoImplicit false

variable {V : Type*} {G : SimpleGraph V}

def edge {v w : V} (h : G.Adj v w) : G.edgeSet := ⟨s(v,w),h⟩

/-- At both endpoints of a wall the same role bit is used. The first two
    incidences are leg walls and the third is the opposite wall. -/
structure Layout (G : SimpleGraph V) where
  frame : (v : V) → Fin 3 ≃ G.neighborSet v
  low : G.edgeSet → Bool
  role : ∀ v i, low (edge ((frame v i).property)) = decide (i = 2)

variable (L : Layout G)
abbrev Label (G : SimpleGraph V) := G.edgeSet → Bool

def incidence (v : V) (i : Fin 3) := edge (L.frame v i).property
def valid (a : Label G) := ∀ v : V, cell (a (incidence L v 0)) (a (incidence L v 1))
  true (a (incidence L v 2))

def toggle (a : Label G) : Label G := fun e => if L.low e then a e else !(a e)

theorem toggle_twice (a : Label G) : toggle L (toggle L a) = a := by
  funext e
  cases h : L.low e <;> simp [toggle,h]

private theorem local_iff (a b h : Bool) :
    cell a b true h ↔ ∃! i : Fin 3, (![!a,!b,h] : Fin 3 → Bool) i = true := by
  rw [cell,face_order_iff]
  cases a <;> cases b <;> cases h <;> simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ]

/-- A dark cap forces both legs to be selected and the opposite edge to be absent. -/
theorem dark_iff (a b h : Bool) :
    cell a b false h ↔ !a = true ∧ !b = true ∧ h = false := by
  rw [cell, face_order_iff]
  cases a <;> cases b <;> cases h <;> decide

private def selected (x : Label G) : G.Subgraph where
  verts := Set.univ
  Adj v w := ∃ h : G.Adj v w, x (edge h) = true
  adj_sub h := h.choose
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    rintro v w ⟨h,hx⟩
    refine ⟨h.symm,?_⟩
    have eq : edge h.symm = edge h := Subtype.ext (Sym2.eq_swap)
    rwa [eq]⟩

private theorem selected_iff {x : Label G} {v w : V} (h : G.Adj v w) :
    (selected x).Adj v w ↔ x (edge h) = true :=
  ⟨fun p => p.choose_spec,fun p => ⟨h,p⟩⟩

private theorem unique_neighbor (x : Label G) (v : V) :
    (∃! i : Fin 3, x (incidence L v i) = true) ↔ ∃! w : V, (selected x).Adj v w := by
  refine Iff.trans ((L.frame v).existsUnique_congr_right (q := fun w => x (edge w.property) = true)) ?_
  constructor
  · rintro ⟨w,hw,uniq⟩
    refine ⟨w.val,(selected_iff w.property).2 hw,?_⟩
    rintro u ⟨hu,ux⟩
    exact congrArg Subtype.val (uniq ⟨u,hu⟩ ux)
  · rintro ⟨w,hw,uniq⟩
    have e := (selected x).adj_sub hw
    refine ⟨⟨w,e⟩,(selected_iff e).1 hw,?_⟩
    intro u hu
    exact Subtype.ext (uniq u.val ((selected_iff u.property).2 hu))

theorem valid_iff (a : Label G) :
    valid L a ↔ (selected (toggle L a)).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  apply forall_congr'
  intro v
  rw [← unique_neighbor L, local_iff]
  have bits : (fun i => toggle L a (incidence L v i)) =
      ![!(a (incidence L v 0)),!(a (incidence L v 1)),a (incidence L v 2)] := by
    funext i
    fin_cases i <;> simp [toggle,incidence,L.role]
  simp only [← bits]

/-- All three incidences are read in the local ordering supplied by the layout. -/
theorem valid_iff_one (a : Label G) :
    valid L a ↔ ∀ v, ∃! i, toggle L a (incidence L v i) = true := by
  rw [valid_iff, Subgraph.isPerfectMatching_iff]
  exact forall_congr' (fun v => (unique_neighbor L (toggle L a) v).symm)

open scoped Classical

private noncomputable def indicator (M : G.Subgraph) : Label G :=
  fun e => decide (e.val ∈ M.edgeSet)

private theorem indicator_selected (x : Label G) : indicator (selected x) = x := by
  funext e
  obtain ⟨⟨v,w⟩,h⟩ := e
  change decide ((selected x).Adj v w) = x (edge h)
  cases eq : x (edge h) <;> simp [selected_iff h,eq]

private theorem selected_indicator (M : G.Subgraph) (h : M.IsPerfectMatching) :
    selected (indicator M) = M := by
  apply SimpleGraph.Subgraph.ext
  · exact h.2.verts_eq_univ.symm
  · funext v w
    apply propext
    constructor
    · rintro ⟨hw,ok⟩
      exact of_decide_eq_true ok
    · intro ok
      exact ⟨M.adj_sub ok,decide_eq_true ok⟩

noncomputable def matchingEquiv :
    {a : Label G // valid L a} ≃ {M : G.Subgraph // M.IsPerfectMatching} where
  toFun a := ⟨selected (toggle L a.val),(valid_iff L _).1 a.property⟩
  invFun M := ⟨toggle L (indicator M.val),by
    rw [valid_iff,toggle_twice,selected_indicator _ M.property]
    exact M.property⟩
  left_inv a := Subtype.ext (by simp only [indicator_selected,toggle_twice])
  right_inv M := Subtype.ext (by simp only [toggle_twice,selected_indicator _ M.property])

/-- A wall pin can be read directly from matching membership at that edge. -/
theorem matching_bit (a : {x : Label G // valid L x}) (e : G.edgeSet) :
    decide (e.val ∈ ((matchingEquiv L a).val).edgeSet) = toggle L a.val e :=
  congrFun (indicator_selected (toggle L a.val)) e

/-- Transport the product of arbitrary two-state wall weights to the matching sum.
    Each selected leg uses its false weight and each selected opposite edge its true weight. -/
theorem weighted_sum {R : Type*} [CommSemiring R] [Fintype G.edgeSet]
    [Fintype {M : G.Subgraph // M.IsPerfectMatching}] (w : G.edgeSet → Bool → R) :
    (∑ a : {x : Label G // valid L x}, ∏ e, w e (a.val e)) =
      ∑ M : {H : G.Subgraph // H.IsPerfectMatching}, ∏ e, w e (toggle L (indicator M.val) e) := by
  let E := matchingEquiv L
  have h := E.sum_comp (fun M => ∏ e, w e (toggle L (indicator M.val) e))
  simpa only [E, matchingEquiv, Equiv.coe_fn_mk, indicator_selected, toggle_twice] using h

end D5.S3.Geometry.AngularReadouts.BrightCapMatching
