/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Slots
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Slots. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Restrict

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable (ps : ∀ C : OffComponent s, ComponentPath s C)

namespace GraphLayout

def startVertex : Option (OffComponent s) → V
  | none => a
  | some C => (ps C).root

def endVertex : Option (OffComponent s) → V
  | none => b
  | some C => (ps C).tip

def path (C : Option (OffComponent s)) : G.Walk (startVertex ps C) (endVertex ps C) :=
  match C with
  | none => s
  | some C => (ps C).walk

abbrev Slot := Σ C, Fin (path ps C).length

def Slot.src (e : Slot ps) : V := (path ps e.1).getVert e.2.val
def Slot.dst (e : Slot ps) : V := (path ps e.1).getVert (e.2.val+1)

theorem Slot.adj (e : Slot ps) : G.Adj (e.src ps) (e.dst ps) :=
  (path ps e.1).adj_getVert_succ e.2.isLt

def Slot.edge (e : Slot ps) : G.edgeSet := ⟨s(e.src ps,e.dst ps),e.adj ps⟩


theorem pendant_vertex_off (C : OffComponent s) {n : ℕ} (hn : 0 < n)
    (h : n ≤ (ps C).walk.length) :
    (ps C).walk.getVert n ∉ s.support := by
  apply (ps C).leaves.2
  refine support_tail_of_ne ((ps C).walk.getVert_mem_support n) ?_
  intro he
  have he' := (ps C).isPath.getVert_injOn h (Nat.zero_le _) (he.trans (ps C).walk.getVert_zero.symm)
  omega

theorem pendant_vertex_component (C : OffComponent s) {n : ℕ} (hn : 0 < n)
    (h : n ≤ (ps C).walk.length) :
    (⟨(ps C).walk.getVert n,pendant_vertex_off ps C hn h⟩ : offSpine s) ∈ C.supp := by
  apply ((ps C).component _).2
  refine support_tail_of_ne ((ps C).walk.getVert_mem_support n) ?_
  intro he
  have he' := (ps C).isPath.getVert_injOn h (Nat.zero_le _) (he.trans (ps C).walk.getVert_zero.symm)
  omega

theorem pendant_support_inter (C : OffComponent s) {v : V}
    (hv : v ∈ (ps C).walk.support) (hs : v ∈ s.support) :
    v = (ps C).root := by
  by_contra he
  exact (ps C).leaves.2 _ (support_tail_of_ne hv he) hs

theorem edge_slot_injective (hs : s.IsPath) : Function.Injective (Slot.edge ps) := by
  intro ⟨C,i⟩ ⟨E,j⟩ he
  have hEq := congrArg Subtype.val he
  have hCE : C = E := by
    rcases C with _ | C <;> rcases E with _ | E
    · rfl
    · rcases Sym2.eq_iff.mp hEq with ⟨_,h⟩ | ⟨h,_⟩
      · change s.getVert (i.val+1) = (ps E).walk.getVert (j.val+1) at h
        exact (pendant_vertex_off ps E (Nat.succ_pos _) j.isLt (h ▸ s.getVert_mem_support _)).elim
      · change s.getVert i.val = (ps E).walk.getVert (j.val+1) at h
        exact (pendant_vertex_off ps E (Nat.succ_pos _) j.isLt (h ▸ s.getVert_mem_support _)).elim
    · rcases Sym2.eq_iff.mp hEq with ⟨_,h⟩ | ⟨_,h⟩
      · change (ps C).walk.getVert (i.val+1) = s.getVert (j.val+1) at h
        exact (pendant_vertex_off ps C (Nat.succ_pos _) i.isLt (h.symm ▸ s.getVert_mem_support _)).elim
      · change (ps C).walk.getVert (i.val+1) = s.getVert j.val at h
        exact (pendant_vertex_off ps C (Nat.succ_pos _) i.isLt (h.symm ▸ s.getVert_mem_support _)).elim
    · have hi := pendant_vertex_component ps C (Nat.succ_pos _) i.isLt
      have hio := pendant_vertex_off ps C (Nat.succ_pos _) i.isLt
      have hj := pendant_vertex_component ps E (Nat.succ_pos _) j.isLt
      have het (v : offSpine s) (hc : v ∈ C.supp) (he : v ∈ E.supp) : C = E :=
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hc).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff E v).mp he)
      congr 1
      rcases Sym2.eq_iff.mp hEq with ⟨_,hd⟩ | ⟨_,hd⟩
      · have hd' : (⟨(ps C).walk.getVert (i.val+1),hio⟩ : offSpine s) =
            ⟨(ps E).walk.getVert (j.val+1),pendant_vertex_off ps E (Nat.succ_pos _) j.isLt⟩ :=
          Subtype.ext hd
        exact het _ hi (hd'.symm ▸ hj)
      · have hd' : (ps C).walk.getVert (i.val+1) = (ps E).walk.getVert j.val := hd
        have hj0 : 0 < j.val := by
          by_contra hn
          have hz : j.val = 0 := by omega
          rw [hz,(ps E).walk.getVert_zero] at hd'
          exact hio (hd'.symm ▸ (ps E).leaves.1)
        have hj' := pendant_vertex_component ps E hj0 j.isLt.le
        have he' : (⟨(ps C).walk.getVert (i.val+1),hio⟩ : offSpine s) =
            ⟨(ps E).walk.getVert j.val,pendant_vertex_off ps E hj0 j.isLt.le⟩ := Subtype.ext hd'
        exact het _ hi (he'.symm ▸ hj')
  subst E
  have hp : (path ps C).IsPath := by
    cases C with
    | none => exact hs
    | some C => exact (ps C).isPath
  have hi : i.val < (path ps C).edges.length := by simpa only [Walk.length_edges] using i.isLt
  have hj : j.val < (path ps C).edges.length := by simpa only [Walk.length_edges] using j.isLt
  have he' : (path ps C).edges[i.val] = (path ps C).edges[j.val] := by
    rw [Walk.getElem_edges hi, Walk.getElem_edges hj]
    exact hEq
  have he'' := (Walk.edges_nodup_of_support_nodup hp.support_nodup).getElem_inj_iff.mp he'
  have hfin : i = j := Fin.ext he''
  subst j
  rfl

variable (ht : G.IsTree)

include ht in
theorem edge_slot_surjective : Function.Surjective (Slot.edge ps) := by
  intro ⟨e,he⟩
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    have hslot (C : Option (OffComponent s)) (hm : s(x,y) ∈ (path ps C).edges) :
        ∃ d : Slot ps, Slot.edge ps d = ⟨s(x,y),he⟩ := by
      obtain ⟨i,hi,he'⟩ := (path ps C).mk_mem_edges_iff_exists.mp hm
      exact ⟨⟨C,⟨i,hi⟩⟩,Subtype.ext he'⟩
    have cover {x y : V} (h : G.Adj x y) (hy : y ∉ s.support) :
        ∃ C : OffComponent s, s(x,y) ∈ (ps C).walk.edges := by
      let Y : offSpine s := ⟨y,hy⟩
      let C := (G.induce (offSpine s)).connectedComponentMk Y
      have hyc : Y ∈ C.supp := rfl
      have hyp := List.mem_of_mem_tail (((ps C).component Y).1 hyc)
      have hxp : x ∈ (ps C).walk.support := by
        by_cases hx : x ∈ s.support
        · exact ((ps C).boundary hx hyc h) ▸ (ps C).walk.start_mem_support
        · let X : offSpine s := ⟨x,hx⟩
          have hadj : (G.induce (offSpine s)).Adj Y X := h.symm
          exact List.mem_of_mem_tail (((ps C).component X).1
            (C.mem_supp_of_adj_mem_supp hyc hadj))
      exact ⟨C,adj_on_walk_mem_edges ht hxp hyp h⟩
    by_cases hy : y ∈ s.support
    · by_cases hx : x ∈ s.support
      · exact hslot none (adj_on_walk_mem_edges ht hx hy he)
      · obtain ⟨C,hC⟩ := cover he.symm hx
        exact hslot (some C) (Sym2.eq_swap ▸ hC)
    · obtain ⟨C,hC⟩ := cover he hy
      exact hslot (some C) hC

def edgeSlots (hs : s.IsPath) : Slot ps ≃ G.edgeSet :=
  Equiv.ofBijective (Slot.edge ps) ⟨edge_slot_injective ps hs,edge_slot_surjective ps ht⟩

end GraphLayout
end Pineda42339
