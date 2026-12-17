/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/RefinedKirchhoff
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: RefinedKirchhoff. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.RefinedValues

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339
open GraphLayout

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {k last : ℝ}
variable {ps : ∀ C : OffComponent s, ComponentPath s C}
variable {xs : List Attachment} {L : LayoutLabels (OffComponent s) (componentLength w ps) xs}
variable {m : SpinalMode k last xs}
variable (R : SpineRefinement ps 0 L m) (ht : G.IsTree) (hs : s.IsPath)

omit [DecidableEq V] in
private theorem sum_single_neighbor {v y : V} (h : G.Adj v y) (hd : G.degree v = 1)
    (d : G.neighborSet v → ℝ) : ∑ x, d x = d ⟨y,h⟩ := by
  let Y : G.neighborSet v := ⟨y,h⟩
  have hset : (Finset.univ : Finset (G.neighborSet v)) = {Y} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, G.card_neighborSet_eq_degree, hd, Finset.card_singleton]
  rw [hset,Finset.sum_singleton]

private theorem sum_two_neighbors {v : V} (X Y : G.neighborSet v) (hne : X ≠ Y)
    (hd : G.degree v = 2) (d : G.neighborSet v → ℝ) : ∑ x, d x = d X + d Y := by
  have hset : (Finset.univ : Finset (G.neighborSet v)) = {X,Y} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,G.card_neighborSet_eq_degree,hd,Finset.card_pair hne]
  rw [hset,Finset.sum_pair hne]

namespace SpineRefinement

def outward {v : V} (y : G.neighborSet v) : ℝ :=
  (orient ht hs (R.slotProfiles hw) y.property).velocity 0

omit [DecidableRel G.Adj] in
theorem outward_start (e : Slot ps) {v y : V} (h : G.Adj v y)
    (hv : e.src ps = v) (hy : e.dst ps = y) :
    R.outward hw ht hs (⟨y,h⟩ : G.neighborSet v) = (R.slotProfiles hw e).velocity 0 := by
  subst v
  subst y
  exact orient_forward_velocity ht hs _ e 0

omit [DecidableRel G.Adj] in
theorem outward_end (e : Slot ps) {v y : V} (h : G.Adj v y)
    (hv : e.dst ps = v) (hy : e.src ps = y) :
    R.outward hw ht hs (⟨y,h⟩ : G.neighborSet v) = -(R.slotProfiles hw e).velocity (w (e.edge ps).val) := by
  subst v
  subst y
  change (orient ht hs (R.slotProfiles hw) (e.adj ps).symm).velocity 0 = _
  simpa only [sub_zero] using orient_backward_velocity ht hs (R.slotProfiles hw) e 0

omit [DecidableRel G.Adj] in
theorem outward_at_spine_start {n : ℕ} (hn : n < s.length) :
    R.outward hw ht hs (⟨s.getVert (n+1),s.adj_getVert_succ hn⟩ : G.neighborSet (s.getVert n)) =
      (R.spine n).velocity 0 :=
  R.outward_start hw ht hs ⟨none,⟨n,hn⟩⟩ _ rfl rfl

omit [DecidableRel G.Adj] in
theorem outward_at_spine_end {n j : ℕ} (hn : n < s.length) (he : n+1 = j)
    (h : G.Adj (s.getVert j) (s.getVert n)) :
    R.outward hw ht hs (⟨s.getVert n,h⟩ : G.neighborSet (s.getVert j)) =
      -(R.spine n).velocity (walkEdgeLength (w := w) s n) :=
  R.outward_end hw ht hs ⟨none,⟨n,hn⟩⟩ _ (congrArg s.getVert he) rfl

omit [DecidableRel G.Adj] in
theorem outward_at_pendant_start (C : OffComponent s) {n : ℕ} (hn : n < (ps C).walk.length) :
    R.outward hw ht hs (⟨(ps C).walk.getVert (n+1),(ps C).walk.adj_getVert_succ hn⟩ :
      G.neighborSet ((ps C).walk.getVert n)) = (R.pend C).velocity (arcPrefix w (ps C).walk n) := by
  refine (R.outward_start hw ht hs ⟨some C,⟨n,hn⟩⟩ ((ps C).walk.adj_getVert_succ hn) rfl rfl).trans ?_
  simpa only [CauchyEdge.state,add_zero] using congrArg Prod.snd (R.slot_pendant hw C n hn 0)

omit [DecidableRel G.Adj] in
theorem outward_at_pendant_end (C : OffComponent s) {n j : ℕ} (hn : n < (ps C).walk.length)
    (he : n+1 = j) (h : G.Adj ((ps C).walk.getVert j) ((ps C).walk.getVert n)) :
    R.outward hw ht hs (⟨(ps C).walk.getVert n,h⟩ : G.neighborSet ((ps C).walk.getVert j)) =
      -(R.pend C).velocity (arcPrefix w (ps C).walk j) := by
  refine (R.outward_end hw ht hs ⟨some C,⟨n,hn⟩⟩ h (congrArg (ps C).walk.getVert he) rfl).trans ?_
  change -(R.slotProfiles hw ⟨some C,⟨n,hn⟩⟩).velocity (walkEdgeLength (w := w) (ps C).walk n) = _
  have hv := congrArg Prod.snd (R.slot_pendant hw C n hn (walkEdgeLength (w := w) (ps C).walk n))
  change (R.slotProfiles hw ⟨some C,⟨n,hn⟩⟩).velocity (walkEdgeLength (w := w) (ps C).walk n) =
    (R.pend C).velocity (arcPrefix w (ps C).walk n+walkEdgeLength (w := w) (ps C).walk n) at hv
  rw [hv,← prefix_succ w (ps C).walk hn,he]

omit [DecidableRel G.Adj] in
theorem outward_component_root (C : OffComponent s) {v : V} (hv : (ps C).root = v)
    (h : G.Adj v (ps C).walk.snd) :
    R.outward hw ht hs (⟨(ps C).walk.snd,h⟩ : G.neighborSet v) = (R.pend C).velocity 0 := by
  have h0 : 0 < (ps C).walk.length := Nat.pos_of_ne_zero
    (fun h => (ps C).nonempty (Walk.length_eq_zero_iff.mp h))
  refine (R.outward_start hw ht hs ⟨some C,⟨0,h0⟩⟩ h ((ps C).walk.getVert_zero.trans hv) rfl).trans ?_
  simpa only [CauchyEdge.state,prefix_zero,zero_add] using congrArg Prod.snd (R.slot_pendant hw C 0 h0 0)

theorem kirchhoff_spine_internal {n : ℕ} (h0 : 0 < n) (hn : n < s.length) :
    ∑ y : G.neighborSet (s.getVert n), R.outward hw ht hs y = 0 := by
  classical
  let v := s.getVert n
  let x := s.getVert (n-1)
  let y := s.getVert (n+1)
  have hidx : n-1+1 = n := by omega
  have hx : G.Adj v x := by
    have h := (s.adj_getVert_succ (i := n-1) (by omega)).symm
    rwa [hidx] at h
  have hy : G.Adj v y := s.adj_getVert_succ hn
  let X : G.neighborSet v := ⟨x,hx⟩
  let Y : G.neighborSet v := ⟨y,hy⟩
  have hne : X ≠ Y := by
    intro he
    have he' := hs.getVert_injOn (show n-1 ≤ s.length by omega)
      (show n+1 ≤ s.length by omega) (congrArg Subtype.val he : x = y)
    omega
  let d : G.neighborSet v → ℝ := R.outward hw ht hs
  have hY : Y ∈ (Finset.univ : Finset (G.neighborSet v)).erase X :=
    Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ _⟩
  have hh1 := Finset.sum_erase_add _ d (Finset.mem_univ X)
  have hh2 := Finset.sum_erase_add _ d hY
  have hmem (z : G.neighborSet v) :
      z ∈ ((Finset.univ : Finset (G.neighborSet v)).erase X).erase Y ↔ z.val ∉ s.support := by
    have he := spine_neighbor_iff ht hs h0 hn z.property
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    rw [he, not_or]
    constructor
    · rintro ⟨hy',hx'⟩
      exact ⟨fun h => hx' (Subtype.ext h),fun h => hy' (Subtype.ext h)⟩
    · rintro ⟨hx',hy'⟩
      exact ⟨fun h => hy' (congrArg Subtype.val h),fun h => hx' (congrArg Subtype.val h)⟩
  have hsum : (∑ z ∈ ((Finset.univ : Finset (G.neighborSet v)).erase X).erase Y, d z) =
      RootSum ps R.pend v := by
    let E := rootNeighborEquiv ht ps (s.getVert_mem_support n)
    let := rootedFintype ps v
    rw [Finset.sum_subtype _ hmem d]
    apply Fintype.sum_equiv E
    intro z
    let C := E z
    have hEZ : (E.symm C).val = z.val := congrArg Subtype.val (E.symm_apply_apply z)
    rw [← hEZ]
    exact R.outward_component_root hw ht hs C.val C.property (E.symm C).val.property
  have hX' : d X = -(R.spine (n-1)).velocity (walkEdgeLength (w := w) s (n-1)) :=
    R.outward_at_spine_end hw ht hs (by omega) hidx hx
  have hY' : d Y = (R.spine n).velocity 0 := R.outward_at_spine_start hw ht hs hn
  have hh := (R.join n h0 hn).2
  change ∑ y, d y = 0
  linarith

theorem kirchhoff_spine_start (h0 : 0 < s.length) (ha : G.degree a = 1)
    (hN : m.initial.2 = 0) : ∑ y : G.neighborSet a, R.outward hw ht hs y = 0 := by
  have hv : G.degree (s.getVert 0) = 1 := by rw [s.getVert_zero,ha]
  have he : ∑ y : G.neighborSet (s.getVert 0), R.outward hw ht hs y = 0 := by
    rw [sum_single_neighbor (s.adj_getVert_succ h0) hv, R.outward_at_spine_start hw ht hs h0]
    exact (congrArg Prod.snd R.left).trans hN
  rwa [s.getVert_zero] at he

theorem kirchhoff_spine_end (h0 : 0 < s.length) (hb : G.degree b = 1) :
    ∑ y : G.neighborSet b, R.outward hw ht hs y = 0 := by
  have hidx : s.length-1+1 = s.length := by omega
  have ha := (s.adj_getVert_succ (i := s.length-1) (by omega)).symm
  rw [hidx] at ha
  have hv : G.degree (s.getVert s.length) = 1 := by rw [s.getVert_length,hb]
  have he : ∑ y : G.neighborSet (s.getVert s.length), R.outward hw ht hs y = 0 := by
    rw [sum_single_neighbor ha hv,R.outward_at_spine_end hw ht hs (by omega) hidx ha,R.right,neg_zero]
  rwa [s.getVert_length] at he

theorem kirchhoff_pendant_internal (C : OffComponent s)
    (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support) {n : ℕ}
    (h0 : 0 < n) (hn : n < (ps C).walk.length) :
    ∑ y : G.neighborSet ((ps C).walk.getVert n), R.outward hw ht hs y = 0 := by
  let p := (ps C).walk
  change n < p.length at hn
  have hi : n-1+1 = n := by omega
  have hx : G.Adj (p.getVert n) (p.getVert (n-1)) := by
    have h := (p.adj_getVert_succ (i := n-1) (by omega)).symm
    rwa [hi] at h
  let X : G.neighborSet (p.getVert n) := ⟨p.getVert (n-1),hx⟩
  let Y : G.neighborSet (p.getVert n) := ⟨p.getVert (n+1),p.adj_getVert_succ hn⟩
  have hne : X ≠ Y := by
    intro he
    have he' := (ps C).isPath.getVert_injOn (show n-1 ≤ p.length by omega)
      (show n+1 ≤ p.length by omega) (congrArg Subtype.val he : p.getVert (n-1) = p.getVert (n+1))
    omega
  have hd := GraphMode.pendant_degree_two (ps C).isPath (ps C).leaves hbranch n h0 hn
  rw [sum_two_neighbors X Y hne hd]
  change R.outward hw ht hs ⟨p.getVert (n-1),hx⟩ +
    R.outward hw ht hs ⟨p.getVert (n+1),p.adj_getVert_succ hn⟩ = 0
  rw [R.outward_at_pendant_end hw ht hs C (show n-1 < p.length by omega) hi hx,
    R.outward_at_pendant_start hw ht hs C hn,neg_add_cancel]

theorem kirchhoff_pendant_end (C : OffComponent s) (hC : C ∈ L.components)
    (hd : G.degree (ps C).tip = 1) : ∑ y : G.neighborSet (ps C).tip, R.outward hw ht hs y = 0 := by
  let p := (ps C).walk
  have h0 : 0 < p.length := Nat.pos_of_ne_zero (fun h => (ps C).nonempty (Walk.length_eq_zero_iff.mp h))
  have hi : p.length-1+1 = p.length := by omega
  have ha := (p.adj_getVert_succ (i := p.length-1) (by omega)).symm
  rw [hi] at ha
  have hv : G.degree (p.getVert p.length) = 1 := by rw [p.getVert_length,hd]
  have he : ∑ y : G.neighborSet (p.getVert p.length), R.outward hw ht hs y = 0 := by
    have hn : p.length-1 < (ps C).walk.length := by change p.length-1 < p.length; omega
    rw [sum_single_neighbor ha hv,R.outward_at_pendant_end hw ht hs C hn hi ha,
      prefix_end,R.tip C hC,neg_zero]
  rwa [p.getVert_length] at he

end SpineRefinement
end Pineda42339
