/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Profiles
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Profiles. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Balance

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e) {k : ℝ}
variable (f : GraphMode (G := G) w k)

namespace GraphMode

theorem segment_value (hs : s.IsPath) {i j : ℕ} (hij : i < j) (hj : j ≤ s.length)
    {e : CauchyEdge k (arcPrefix w s j - arcPrefix w s i)}
    (he : ∀ n (_hin : i ≤ n) (hnj : n < j) t (_ : t ∈ Icc 0 (w s(s.getVert n,s.getVert (n+1)))),
      e.state (arcPrefix w s n - arcPrefix w s i + t) = (f.walkEdge s n (by omega)).state t)
    (t : ℝ) (hI : t ∈ Icc 0 (arcPrefix w s j-arcPrefix w s i)) :
    ∃ h : arcPrefix w s i + t ∈ Icc 0 (walkLength w s),
      e.value t = f.valueOn ht hw (pathPoint ht w hw s ⟨arcPrefix w s i+t,h⟩) := by
  let p := (s.drop i).take (j-i)
  have hl : p.length = j-i := segment_length s hij.le hj
  have hn : ¬p.Nil := fun he => by have := Walk.length_eq_zero_iff.mpr he; omega
  have hL : walkLength w p = arcPrefix w s j - arcPrefix w s i := segment_arc_length s hij.le hj
  obtain ⟨n,hn',u,hu,hul,heq⟩ := walk_interval_coverage w hw p hn t hI.1 (hL.symm ▸ hI.2)
  have hnp : n < p.length := by simpa using hn'
  have hns : i+n < s.length := by omega
  rw [Walk.getElem_edges hn'] at hul
  have h1 : p.getVert n = s.getVert (i+n) := segment_getVert s (by omega : n ≤ j-i)
  have h2 : p.getVert (n+1) = s.getVert (i+n+1) := by
    rw [segment_getVert s (by omega : n+1 ≤ j-i), Nat.add_assoc]
  have huI : u ∈ Icc 0 (w s(s.getVert (i+n),s.getVert (i+n+1))) :=
    ⟨hu, by simpa only [h1,h2] using hul⟩
  change t = arcPrefix w p n + u at heq
  rw [segment_prefix s hij.le hj (by omega : n ≤ j-i)] at heq
  let P := edge ht w (s.adj_getVert_succ hns) ⟨u,huI⟩
  have hAt : At ht w s P.val (arcPrefix w s i+t) := by
    have h' : arcPrefix w s (i+n)+u = arcPrefix w s i+t := by linarith
    exact h' ▸ At.edge (i+n) hns u huI
  refine ⟨at_bounds ht w hw hAt, ?_⟩
  rw [← eq_pathPoint_of_at ht w hw hs (F := P) hAt]
  change e.value t = f.valueOn ht hw (edge ht w (s.adj_getVert_succ hns) ⟨u,huI⟩)
  rw [f.valueOn_edge]
  exact (congrArg e.value heq).trans (congrArg Prod.fst (he (i+n) (by omega) (by omega) u huI))

include ht hw in
theorem segment_end_values (hs : s.IsPath) {i j : ℕ} (hij : i < j) (hj : j ≤ s.length)
    {e : CauchyEdge k (arcPrefix w s j - arcPrefix w s i)}
    (he : ∀ n (_hin : i ≤ n) (hnj : n < j) t (_ : t ∈ Icc 0 (w s(s.getVert n,s.getVert (n+1)))),
      e.state (arcPrefix w s n - arcPrefix w s i + t) = (f.walkEdge s n (by omega)).state t) :
    e.value 0 = f.vertexValue (s.getVert i) ∧
      e.value (arcPrefix w s j-arcPrefix w s i) = f.vertexValue (s.getVert j) := by
  have hpos := (prefix_strict hw s hij hj).le
  have hI : 0 ∈ Icc 0 (arcPrefix w s j - arcPrefix w s i) := ⟨le_rfl,sub_nonneg.mpr hpos⟩
  obtain ⟨h0,hv0⟩ := f.segment_value ht hw hs hij hj he 0 hI
  obtain ⟨hL,hvL⟩ := f.segment_value ht hw hs hij hj he _ ⟨sub_nonneg.mpr hpos,le_rfl⟩
  have hAt0 : At ht w s (vertex ht w (s.getVert i)).val (arcPrefix w s i+0) := by
    rw [add_zero]
    exact At.vertex i (by omega)
  have hAtL : At ht w s (vertex ht w (s.getVert j)).val (arcPrefix w s i+(arcPrefix w s j-arcPrefix w s i)) := by
    rw [show arcPrefix w s i+(arcPrefix w s j-arcPrefix w s i) = arcPrefix w s j by ring]
    exact At.vertex j hj
  rw [← eq_pathPoint_of_at ht w hw hs hAt0, f.valueOn_vertex] at hv0
  rw [← eq_pathPoint_of_at ht w hw hs hAtL, f.valueOn_vertex] at hvL
  exact ⟨hv0,hvL⟩

omit [DecidableEq V] in
theorem pendant_profiles (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support) :
    let ps := componentPath ht s hbranch
    ∃ E : ∀ C : OffComponent s, CauchyEdge k (componentLength w ps C),
      (∀ C, (E C).velocity 0 = f.componentVelocity ps C) ∧
      (∀ C, (E C).value 0 = f.vertexValue (ps C).root ∧ (E C).velocity (componentLength w ps C) = 0) ∧
      ∀ C (t : Icc 0 (componentLength w ps C)),
        (E C).value t.val = f.valueOn ht hw (pathPoint ht w hw (ps C).walk t) := by
  classical
  let ps := componentPath ht s hbranch
  have he (C : OffComponent s) :
      ∃ e : CauchyEdge k (componentLength w ps C),
        e.velocity 0 = f.componentVelocity ps C ∧
        e.value 0 = f.vertexValue (ps C).root ∧ e.velocity (componentLength w ps C) = 0 ∧
        ∀ t : Icc 0 (componentLength w ps C),
          e.value t.val = f.valueOn ht hw (pathPoint ht w hw (ps C).walk t) := by
    obtain ⟨h0,e,hstart,hvalue,hend,hprofile⟩ := f.pendant_suppression ht hw hbranch C
    refine ⟨e,?_,hvalue,hend,hprofile⟩
    have he := congrArg Prod.snd hstart
    change e.velocity 0 = (f.profile ((ps C).walk.adj_getVert_succ h0)).velocity 0 at he
    rw [he]
    have aux (x y x' y' : V) (hxy : G.Adj x y) (hxy' : G.Adj x' y')
        (hx : x = x') (hy : y = y') : (f.profile hxy).velocity 0 = (f.profile hxy').velocity 0 := by
      subst x'
      subst y'
      rfl
    exact aux _ _ _ _ _ _ ((ps C).walk.getVert_zero) rfl
  choose E hE using he
  exact ⟨E,fun C => (hE C).1,fun C => ⟨(hE C).2.1,(hE C).2.2.1⟩, fun C => (hE C).2.2.2⟩

end GraphMode
end Pineda42339
