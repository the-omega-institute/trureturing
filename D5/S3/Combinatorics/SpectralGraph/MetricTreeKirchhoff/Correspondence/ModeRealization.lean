/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/ModeRealization
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: ModeRealization. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.ChainSuppression
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.SourceGeometry

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaGeometry PinedaMetric
open scoped Sym2 BigOperators
namespace Pineda42339.GraphMode

variable {V : Type*} {G : SimpleGraph V} {a b : V}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {w : Sym2 V → ℝ} {k : ℝ}
variable (f : GraphMode (G := G) w k) (ht : G.IsTree)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

omit [DecidableEq V] in
/-- Vertex values and the values on one chosen orientation of each real edge. -/
def normalValue : NormalPoint (G := G) w → ℝ
  | .inl x => f.vertexValue x
  | .inr ⟨e,t⟩ => (f.profile (ends_adj e)).value t.val

omit [DecidableEq V] in
/-- The mode as a function of a point of the actual metric realization. -/
def valueOn (P : Realization ht w) : ℝ :=
  f.normalValue ((normalEquiv ht w hw).symm P)

omit [DecidableEq V] in
theorem valueOn_vertex (x : V) : f.valueOn ht hw (vertex ht w x) = f.vertexValue x := by
  let P : NormalPoint (G := G) w := Sum.inl x
  exact congrArg f.normalValue ((normalEquiv ht w hw).symm_apply_apply P)

omit [DecidableEq V] in
theorem valueOn_edge {x y : V} (h : G.Adj x y) (t : Icc 0 (w s(x,y))) :
    f.valueOn ht hw (edge ht w h t) = (f.profile h).value t.val := by
  have hL := (hw s(x,y) h).le
  by_cases h0 : t.val = 0
  · have he : t = ⟨0,le_rfl,hL⟩ := Subtype.ext h0
    subst t
    rw [edge_zero_vertex ht w hw, valueOn_vertex, f.starts]
  by_cases hend : t.val = w s(x,y)
  · have he : t = ⟨w s(x,y),hL,le_rfl⟩ := Subtype.ext hend
    subst t
    rw [edge_length_vertex ht w hw, valueOn_vertex, f.ends h hL]
  let e : G.edgeSet := ⟨s(x,y), h⟩
  have ht0 : 0 < t.val := lt_of_le_of_ne t.property.1 (fun he => h0 he.symm)
  have htL : t.val < w e.val := lt_of_le_of_ne t.property.2 hend
  rcases Sym2.eq_iff.mp (ends_eq e) with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · let P : NormalPoint (G := G) w := Sum.inr ⟨e,⟨t.val,ht0,htL⟩⟩
    have he : normalEquiv ht w hw P = edge ht w h t := by
      apply Subtype.ext
      change PinedaMetric.edgeProfile ht w (PinedaMetric.ends e).1 (PinedaMetric.ends e).2 t.val =
        PinedaMetric.edgeProfile ht w x y t.val
      rw [hx,hy]
    rw [← he, valueOn, Equiv.symm_apply_apply]
    have hp : ∀ (u v : V) (hh : G.Adj u v), u = x → v = y →
        (f.profile hh).value t.val = (f.profile h).value t.val := by
      rintro u v hh rfl rfl
      rfl
    exact hp _ _ (ends_adj e) hx hy
  · let P : NormalPoint (G := G) w := Sum.inr ⟨e,⟨w e.val - t.val,sub_pos.mpr htL,by linarith⟩⟩
    have he : normalEquiv ht w hw P = edge ht w h t := by
      apply Subtype.ext
      change PinedaMetric.edgeProfile ht w (PinedaMetric.ends e).1 (PinedaMetric.ends e).2 (w s(x,y)-t.val) =
        PinedaMetric.edgeProfile ht w x y t.val
      rw [hy,hx,edgeProfile_reverse]
    rw [← he, valueOn, Equiv.symm_apply_apply]
    have hp : ∀ (u v : V) (hh : G.Adj u v), u = y → v = x →
        (f.profile hh).value (w s(x,y)-t.val) = (f.profile h).value t.val := by
      rintro u v hh rfl rfl
      exact congrArg Prod.fst (f.reverse h t.val t.property)
    exact hp _ _ (ends_adj e) hy hx

theorem walk_suppression_valueOn {p : G.Walk a b} (hp : p.IsPath)
    (hquiet : ∀ i, 0 < i → i < p.length → G.degree (p.getVert i) = 2) (h0 : 0 < p.length) :
    ∃ e : CauchyEdge k (walkLength w p),
      e.state 0 = (f.walkEdge p 0 h0).state 0 ∧
      e.value 0 = f.vertexValue a ∧
      e.value (walkLength w p) = f.vertexValue b ∧
      (∀ i (hi : i < p.length) t (_ : t ∈ Icc 0 (w s(p.getVert i,p.getVert (i+1)))),
        e.state (arcPrefix w p i + t) = (f.walkEdge p i hi).state t) ∧
      (∀ c : Icc 0 (walkLength w p), e.value c.val = f.valueOn ht hw (pathPoint ht w hw p c)) ∧
      (G.degree a = 1 → e.velocity 0 = 0) ∧
      (G.degree b = 1 → e.velocity (walkLength w p) = 0) := by
  obtain ⟨e,hstart,hmatch⟩ := f.walk_suppression hw hp hquiet h0
  have hprofile (c : Icc 0 (walkLength w p)) : e.value c.val = f.valueOn ht hw (pathPoint ht w hw p c) := by
    have hn : ¬p.Nil := fun h => (Nat.ne_of_gt h0) (Walk.length_eq_zero_iff.mpr h)
    obtain ⟨i,hi,t,ht0,htL,hc⟩ := walk_interval_coverage w hw p hn c.val c.property.1 c.property.2
    have hi' : i < p.length := by simpa using hi
    rw [Walk.getElem_edges hi] at htL
    have htI : t ∈ Icc 0 (w s(p.getVert i,p.getVert (i+1))) := ⟨ht0,htL⟩
    change c.val = arcPrefix w p i + t at hc
    let E := PinedaMetric.edge ht w (p.adj_getVert_succ hi')
      (⟨t,htI⟩ : Icc 0 (w s(p.getVert i,p.getVert (i+1))))
    have he : E = pathPoint ht w hw p c := eq_pathPoint_of_at ht w hw hp
      (hc.symm ▸ At.edge i hi' t htI : At ht w p E.val c.val)
    rw [← he]
    change e.value c.val = f.valueOn ht hw (edge ht w (p.adj_getVert_succ hi') ⟨t,htI⟩)
    rw [f.valueOn_edge]
    exact (congrArg e.value hc).trans (congrArg Prod.fst (hmatch i hi' t htI))
  refine ⟨e,hstart,?_,?_,hmatch,hprofile,?_,?_⟩
  · have he := hprofile ⟨0,le_rfl,walkLength_nonneg w hw p⟩
    rw [pathPoint_zero ht w hw hp, f.valueOn_vertex] at he
    exact he
  · have he := hprofile ⟨walkLength w p,walkLength_nonneg w hw p,le_rfl⟩
    rw [pathPoint_end ht w hw hp, f.valueOn_vertex] at he
    exact he
  · intro hdeg
    have he := congrArg Prod.snd hstart
    have hd : G.degree (p.getVert 0) = 1 := p.getVert_zero.symm ▸ hdeg
    exact he.trans (f.leaf_velocity_start (p.adj_getVert_succ h0) hd)
  · intro hdeg
    let i := p.length - 1
    have hi : i < p.length := by dsimp [i]; omega
    have hi' : i+1 = p.length := by dsimp [i]; omega
    let L := w s(p.getVert i,p.getVert (i+1))
    have hL : 0 < L := hw s(p.getVert i,p.getVert (i+1)) (p.adj_getVert_succ hi)
    have hD : walkLength w p = arcPrefix w p i + L :=
      (prefix_end w p).symm.trans ((congrArg (arcPrefix w p) hi'.symm).trans (prefix_succ w p hi))
    have he := congrArg Prod.snd (hmatch i hi L ⟨hL.le,le_rfl⟩)
    change e.velocity (arcPrefix w p i + L) = (f.walkEdge p i hi).velocity L at he
    have hd : G.degree (p.getVert (i+1)) = 1 := by rw [hi',Walk.getVert_length,hdeg]
    exact (congrArg e.velocity hD).trans (he.trans (f.leaf_velocity_end hw (p.adj_getVert_succ hi) hd))

omit [DecidableEq V] in
theorem componentPath_tip_degree {s : G.Walk a b} (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support)
    (C : OffComponent s) : G.degree (componentPath ht s hbranch C).tip = 1 :=
  (component_is_pendant ht s hbranch C).choose_spec.choose_spec.choose_spec.2.2.2.1

end Pineda42339.GraphMode
