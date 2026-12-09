/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/RefinedValues
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: RefinedValues. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Refine
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Orientation

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339
open GraphLayout

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V]
variable {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {k last : ℝ}
variable {ps : ∀ C : OffComponent s, ComponentPath s C}
variable {xs : List Attachment} {L : LayoutLabels (OffComponent s) (componentLength w ps) xs}
variable {m : SpinalMode k last xs}
variable (R : SpineRefinement ps 0 L m)

namespace SpineRefinement

def slotProfiles : SlotProfiles ps w k := fun e =>
  match e with
  | ⟨none,n⟩ => R.spine n.val
  | ⟨some C,n⟩ =>
    segmentEdge (ps C).walk hw (R.pend C) le_rfl
      (by rw [prefix_end,prefix_zero,sub_zero]) n.val (Nat.zero_le _) n.isLt

omit [DecidableEq V] in
@[simp] theorem slot_spine (n : ℕ) (hn : n < s.length) (t : ℝ) :
    (R.slotProfiles hw ⟨none,⟨n,hn⟩⟩).state t = (R.spine n).state t := rfl

omit [DecidableEq V] in
@[simp] theorem slot_pendant (C : OffComponent s) (n : ℕ) (hn : n < (ps C).walk.length) (t : ℝ) :
    (R.slotProfiles hw ⟨some C,⟨n,hn⟩⟩).state t =
      (R.pend C).state (arcPrefix w (ps C).walk n+t) := by
  simp [slotProfiles,segmentEdge,CauchyEdge.state,CauchyEdge.restrict]

def spineVertexValue (n : ℕ) : ℝ :=
  if n < s.length then (R.spine n).value 0 else
    (R.spine (s.length-1)).value (walkEdgeLength (w := w) s (s.length-1))

def vertexValues (x : V) : ℝ := by
  classical
  exact if hx : x ∈ s.support then
    R.spineVertexValue (s.support.idxOf x)
  else
    let X : offSpine s := ⟨x,hx⟩
    let C := (G.induce (offSpine s)).connectedComponentMk X
    (R.pend C).value (walkLength w ((ps C).walk.takeUntil x
      (List.mem_of_mem_tail (((ps C).component X).1 rfl))))

theorem vertexValues_spine (hs : s.IsPath) {n : ℕ} (hn : n ≤ s.length) :
    R.vertexValues (s.getVert n) = R.spineVertexValue n := by
  rw [vertexValues,dite_eq_left (s.getVert_mem_support n)]
  have he : s.support.idxOf (s.getVert n) = n := by
    have hi : s.support.idxOf (s.getVert n) < s.support.length :=
      List.idxOf_lt_length_iff.mpr (s.getVert_mem_support n)
    rw [Walk.length_support] at hi
    exact hs.getVert_injOn (Nat.le_of_lt_succ hi) hn (s.getVert_support_idxOf (s.getVert_mem_support n))
  rw [he]

theorem vertexValues_offSpine (C : OffComponent s) {x : V} (hx : x ∉ s.support)
    (hc : (⟨x,hx⟩ : offSpine s) ∈ C.supp) (hx' : x ∈ (ps C).walk.support) :
    R.vertexValues x = (R.pend C).value (walkLength w ((ps C).walk.takeUntil x hx')) := by
  classical
  rw [vertexValues,dite_eq_right hx]
  have he := (SimpleGraph.ConnectedComponent.mem_supp_iff C ⟨x,hx⟩).mp hc
  have aux (D : OffComponent s) (h : x ∈ (ps D).walk.support) (he : D = C) :
      (R.pend D).value (walkLength w ((ps D).walk.takeUntil x h)) =
      (R.pend C).value (walkLength w ((ps C).walk.takeUntil x hx')) := by
    subst D
    rfl
  exact aux _ _ he

theorem vertexValues_pendant_nonroot (C : OffComponent s) {n : ℕ}
    (hn : 0 < n) (hle : n ≤ (ps C).walk.length) :
    R.vertexValues ((ps C).walk.getVert n) = (R.pend C).value (arcPrefix w (ps C).walk n) := by
  rw [R.vertexValues_offSpine C (pendant_vertex_off ps C hn hle)
    (pendant_vertex_component ps C hn hle) ((ps C).walk.getVert_mem_support n),
    prefix_takeUntil w (ps C).isPath hle]

omit [Fintype V] in
theorem root_inside (hs : s.IsPath)
    (hroot : ∀ C, 0 < componentCoordinate w ps C ∧ componentCoordinate w ps C < walkLength w s)
    (C : OffComponent s) : ∃ n, 0 < n ∧ n < s.length ∧ (ps C).root = s.getVert n := by
  obtain ⟨n,hn,he,hc⟩ := component_root_index ps hs C
  have hh := hroot C
  rw [hc] at hh
  refine ⟨n,?_,?_,he⟩
  · by_contra hz
    have he : n = 0 := by omega
    rw [he,prefix_zero] at hh
    exact lt_irrefl _ hh.1
  · by_contra hz
    have he : n = s.length := by omega
    rw [he,prefix_end] at hh
    exact lt_irrefl _ hh.2

theorem vertexValues_pendant (hs : s.IsPath)
    (hroot : ∀ C, 0 < componentCoordinate w ps C ∧ componentCoordinate w ps C < walkLength w s)
    (hfull : ∀ C, C ∈ L.components)
    (C : OffComponent s) {n : ℕ} (hn : n ≤ (ps C).walk.length) :
    R.vertexValues ((ps C).walk.getVert n) = (R.pend C).value (arcPrefix w (ps C).walk n) := by
  cases n with
  | zero =>
    obtain ⟨j,h0,hj,he⟩ := root_inside (w := w) (ps := ps) hs hroot C
    rw [(ps C).walk.getVert_zero,prefix_zero,congrArg R.vertexValues he,R.vertexValues_spine hs hj.le,
      spineVertexValue,ite_eq_left hj]
    exact (R.root C (hfull C) j h0 hj he).symm
  | succ n => exact R.vertexValues_pendant_nonroot C (Nat.succ_pos _) hn

theorem slot_endpoint_values (hs : s.IsPath)
    (hroot : ∀ C, 0 < componentCoordinate w ps C ∧ componentCoordinate w ps C < walkLength w s)
    (hfull : ∀ C, C ∈ L.components) (e : Slot ps) :
    (R.slotProfiles hw e).value 0 = R.vertexValues (e.src ps) ∧
    (R.slotProfiles hw e).value (w (e.edge ps).val) = R.vertexValues (e.dst ps) := by
  rcases e with ⟨_ | C,⟨n,hn⟩⟩
  · change n < s.length at hn
    change (R.spine n).value 0 = R.vertexValues (s.getVert n) ∧
      (R.spine n).value (walkEdgeLength (w := w) s n) = R.vertexValues (s.getVert (n+1))
    rw [R.vertexValues_spine hs hn.le,R.vertexValues_spine hs hn,spineVertexValue,ite_eq_left hn]
    refine ⟨rfl,?_⟩
    by_cases h : n+1 < s.length
    · rw [spineVertexValue,ite_eq_left h]
      have he := (R.join (n+1) (Nat.succ_pos _) h).1
      rwa [show n+1-1 = n by omega] at he
    · have he : s.length-1 = n := by omega
      rw [spineVertexValue,ite_eq_right h,he]
  · change n < (ps C).walk.length at hn
    have h1 := R.vertexValues_pendant hs hroot hfull C hn.le
    have h2 := R.vertexValues_pendant hs hroot hfull C hn
    change (R.slotProfiles hw ⟨some C,⟨n,hn⟩⟩).value 0 =
        R.vertexValues ((ps C).walk.getVert n) ∧
      (R.slotProfiles hw ⟨some C,⟨n,hn⟩⟩).value (walkEdgeLength (w := w) (ps C).walk n) =
        R.vertexValues ((ps C).walk.getVert (n+1))
    rw [h1,h2,prefix_succ w (ps C).walk hn]
    refine ⟨?_,congrArg Prod.fst (R.slot_pendant hw C n hn _)⟩
    simpa only [CauchyEdge.state,add_zero] using congrArg Prod.fst (R.slot_pendant hw C n hn 0)

end SpineRefinement
end Pineda42339
