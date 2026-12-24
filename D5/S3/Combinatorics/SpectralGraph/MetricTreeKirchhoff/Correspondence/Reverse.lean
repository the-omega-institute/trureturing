/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Reverse
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Reverse. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.RefinedKirchhoff
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Endpoint

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339
open GraphLayout

private theorem valueAt_spine_of_index_none {k last : ℝ} {xs : List Attachment}
    (p : ModePoint last xs) (m : SpinalMode k last xs) (h : p.pendantIndex = none) :
    m.valueAt p = m.valueAt (.spine p.cut) := by
  induction p with
  | spine p => rfl
  | pendant _ _ _ _ => simp [ModePoint.pendantIndex] at h
  | later p ih =>
    cases m with
    | cons e P m =>
      simp only [SpinalMode.valueAt, ModePoint.cut, SpinalMode.cutState]
      simpa only [SpinalMode.valueAt] using ih m (Option.map_eq_none_iff.mp h)

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

namespace GraphLayout

/-- Restore every original oriented edge. Both directions preserve the point
values on all representatives of the actual glued metric realization. -/
theorem expand_mode
    (hs : s.IsPath) (hn : ¬s.Nil) (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hd : ∀ x y, treeDist ht w x y ≤ walkLength w s)
    (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support)
    (A : GraphLayout w (componentPath ht s hbranch)) {k : ℝ}
    (m : SpinalMode k A.data.last A.data.xs) (hN : m.initial.2 = 0) (hm : m.satisfies) :
    ∃ f : GraphMode (G := G) w k, ∀ p,
      f.valueOn ht hw (A.toPoint (hw := hw) p) = m.valueAt p := by
  let ps := componentPath ht s hbranch
  have hroot (C : OffComponent s) :
      0 < componentCoordinate w ps C ∧ componentCoordinate w ps C < walkLength w s :=
    let hf := pendant_fits_diameter ht w hw hs hd (ps C)
    ⟨hf.1,hf.2.1⟩
  have h0 : 0 < s.length := Nat.pos_of_ne_zero (fun h => hn (Walk.length_eq_zero_iff.mp h))
  obtain ⟨R⟩ := refine_layout_suffix hw ps hs (fun C => (hroot C).2)
    A.data.labels A.data.gaps_pos A.data.occupied A.nodup m hm 0 h0
    (by simpa only [prefix_zero] using A.data.located)
    (fun C => by simp only [prefix_zero]; exact iff_of_true (A.complete C) (hroot C).1)
    (by simpa only [prefix_zero,sub_zero] using A.total)
  let F := R.slotProfiles hw
  have hK (v : V) : ∑ y : G.neighborSet v, R.outward hw ht hs y = 0 := by
    by_cases h : v ∈ s.support
    · obtain ⟨n,rfl,hn⟩ := Walk.mem_support_iff_exists_getVert.mp h
      rcases Nat.eq_zero_or_pos n with rfl | hi
      · rw [s.getVert_zero]
        exact R.kirchhoff_spine_start hw ht hs h0 ha hN
      by_cases he : n = s.length
      · rw [he,s.getVert_length]
        exact R.kirchhoff_spine_end hw ht hs h0 hb
      · exact R.kirchhoff_spine_internal hw ht hs hi (lt_of_le_of_ne hn he)
    · let X : offSpine s := ⟨v,h⟩
      let C := (G.induce (offSpine s)).connectedComponentMk X
      have hc := List.mem_of_mem_tail (((ps C).component X).1 rfl)
      obtain ⟨n,he,hn⟩ := Walk.mem_support_iff_exists_getVert.mp hc
      change (ps C).walk.getVert n = v at he
      rw [← he]
      have hi : 0 < n := by
        by_contra h'
        have hz : n = 0 := by omega
        rw [hz,(ps C).walk.getVert_zero] at he
        exact h (he ▸ (ps C).leaves.1)
      by_cases htip : n = (ps C).walk.length
      · rw [htip,(ps C).walk.getVert_length]
        exact R.kirchhoff_pendant_end hw ht hs C (A.complete C) (GraphMode.componentPath_tip_degree ht hbranch C)
      · exact R.kirchhoff_pendant_internal hw ht hs C hbranch hi (lt_of_le_of_ne hn htip)
  let f : GraphMode (G := G) w k :=
    { vertexValue := R.vertexValues
      profile := orient ht hs F
      starts := orient_starts ht hs F R.vertexValues (R.slot_endpoint_values hw hs hroot A.complete)
      reverse := fun h t _ => orient_reverse ht hs F h t
      kirchhoff := hK }
  refine ⟨f,?_⟩
  have hf (e : Slot ps) (t : Icc 0 (w (e.edge ps).val)) :
      f.valueOn ht hw (edge ht w (e.adj ps) t) = (F e).value t.val :=
    (f.valueOn_edge ht hw _ _).trans (orient_forward_value ht hs F e t.val)
  intro p
  cases hp : A.data.labels.tag p with
  | none =>
    obtain ⟨n,_,hn,t,ht',he,hv⟩ := R.spine_at p.cut
    let E : Slot ps := ⟨none,⟨n,hn⟩⟩
    let P := edge ht w (E.adj ps) ⟨t,ht'⟩
    have hAt : At ht w s P.val p.position := by
      change 0 + p.position = arcPrefix w s n + t at he
      rw [zero_add] at he
      exact he.symm ▸ At.edge n hn t ht'
    rw [A.toPoint_none p hp,← eq_pathPoint_of_at ht w hw hs hAt]
    rw [show f.valueOn ht hw P = (F E).value t from hf E ⟨t,ht'⟩]
    exact hv.symm.trans (valueAt_spine_of_index_none p m ((A.data.labels.tag_none_iff p).1 hp)).symm
  | some C =>
    have hI := (A.tag_info p hp).2
    have hnp : 0 < (ps C).walk.length := Nat.pos_of_ne_zero
      (fun h => (ps C).nonempty (Walk.length_eq_zero_iff.mp h))
    have hL : arcPrefix w (ps C).walk (ps C).walk.length - arcPrefix w (ps C).walk 0 =
        componentLength w ps C := by rw [prefix_end,prefix_zero,sub_zero]
    obtain ⟨n,_,hn,t,ht',he⟩ := segment_interval_coverage (ps C).walk hw hnp le_rfl hL hI
    change p.depth = arcPrefix w (ps C).walk n - 0 + t at he
    rw [sub_zero] at he
    let E : Slot ps := ⟨some C,⟨n,hn⟩⟩
    let P := edge ht w (E.adj ps) ⟨t,ht'⟩
    have hAt : At ht w (ps C).walk P.val p.depth := he.symm ▸ At.edge n hn t ht'
    rw [A.toPoint_some p hp,← eq_pathPoint_of_at ht w hw (ps C).isPath hAt]
    rw [show f.valueOn ht hw P = (F E).value t from hf E ⟨t,ht'⟩]
    have hval := congrArg Prod.fst (R.slot_pendant hw C n hn t)
    change (F E).value t = (R.pend C).value (arcPrefix w (ps C).walk n+t) at hval
    rw [hval,← he,R.pend_at p C hp]

end GraphLayout
end Pineda42339
