/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/CellGeometry
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Cell realizations, symmetries, and separation along a full chord. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.ChordRegions

/-! Cell realizations, symmetries, and separation along a full chord. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (center_mem_iff cells_eq_of_region_eq)
open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem)
open Set

/- The following three auxiliary lemmas are reused from the private portion of
the pinned three-piece NoInteriorTriple proof. Their arguments are independent
of the number of labels. -/

theorem Bounds.strict_eq_interior_region (b : Bounds) : b.strict = interior b.region := by
  apply Subset.antisymm
  · apply interior_maximal _ b.strict_open
    rintro z ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩,h₅.le,h₆.le⟩
  · intro z hz
    exact ⟨interior_of_side (a := .x) (b := true) (fun _ h => h.1.1) hz,
      interior_of_side (a := .x) (b := false) (fun _ h => h.1.2) hz,
      interior_of_side (a := .y) (b := true) (fun _ h => h.2.1.1) hz,
      interior_of_side (a := .y) (b := false) (fun _ h => h.2.1.2) hz,
      interior_of_side (a := .sum) (b := true) (fun _ h => h.2.2.1) hz,
      interior_of_side (a := .sum) (b := false) (fun _ h => h.2.2.2) hz⟩

private theorem rank_plane : 1 < Module.rank ℝ Plane := by
  rw [← Module.finrank_eq_rank]
  norm_num [Plane, Module.finrank_prod]

/-- A polygonal path in an open convex region can avoid a countable set of points. -/
private theorem preconnected_sdiff_countable {U F : Set Plane}
    (hc : Convex ℝ U) (ho : IsOpen U) (hF : F.Countable) : IsPreconnected (U \ F) := by
  by_cases h : (U \ F).Nonempty
  · obtain ⟨a, ha⟩ := h
    apply IsConnected.isPreconnected
    apply IsPathConnected.isConnected
    refine ⟨a, ha, fun b hb => ?_⟩
    rcases eq_or_ne a b with rfl | hab
    · exact JoinedIn.refl ha
    let c := (2 : ℝ)⁻¹ • (a + b)
    let x := (2 : ℝ)⁻¹ • (b - a)
    have Ia : c - x = a := by dsimp [c,x]; module
    have Ib : c + x = b := by dsimp [c,x]; module
    have xc : x ≠ 0 := by simpa [x] using sub_ne_zero.mpr hab.symm
    obtain ⟨y, hy⟩ : ∃ y : Plane, LinearIndependent ℝ ![x, y] :=
      exists_linearIndependent_pair_of_one_lt_rank rank_plane xc
    have hmid : c ∈ U := by
      have h := hc ha.1 hb.1 (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
        (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num)
      simpa only [c, smul_add] using h
    have bad {v : Plane} (hv : c + v ∉ F) (hi : LinearIndependent ℝ ![v,y]) :
        {t : ℝ | (segment ℝ (c + v) (c + t • y) ∩ F).Nonempty}.Countable := by
      apply countable_ofPred_nonempty_of_disjoint _ (fun _ => inter_subset_right) hF
      intro t t' htt'
      change Disjoint (segment ℝ (c + v) (c + t • y) ∩ F) _
      rw [disjoint_left]
      rintro z ⟨hz,hzf⟩ ⟨hz',_⟩
      have he : z ∈ ({c + v} : Set Plane) :=
        (segment_inter_eq_endpoint_of_linearIndependent_of_ne hi htt'.symm c) ▸
          (show z ∈ segment ℝ (c + v) (c + t • y) ∩ segment ℝ (c + v) (c + t' • y)
            from ⟨hz,hz'⟩)
      exact hv ((mem_singleton_iff.mp he) ▸ hzf)
    have hm : c + (-x) = a := by simpa [sub_eq_add_neg] using Ia
    have hneg : LinearIndependent ℝ ![-x,y] := by
      convert hy.units_smul ![-1, 1]
      simp [← List.ofFn_inj]
    have hA := bad (hm.symm ▸ ha.2) hneg
    have hB := bad (Ib.symm ▸ hb.2) hy
    let V := (fun t : ℝ => c + t • y) ⁻¹' U
    have hV : IsOpen V := ho.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : (0 : ℝ) ∈ V := by simpa [V] using hmid
    obtain ⟨t, htV, ht⟩ := ((hA.union hB).dense_compl ℝ).inter_open_nonempty V hV ⟨0, h0⟩
    let z := c + t • y
    have sub (w : Plane) (hw : w ∈ U) (hF' : ¬ (segment ℝ w z ∩ F).Nonempty) :
        segment ℝ w z ⊆ U \ F := fun q hq =>
      ⟨hc.segment_subset hw htV hq, fun hf => hF' ⟨q,hq,hf⟩⟩
    exact (JoinedIn.of_segment_subset (sub a ha.1 (fun h => ht (Or.inl (hm.symm ▸ h))))).trans
      (JoinedIn.of_segment_subset (sub b hb.1 (fun h => ht (Or.inr (Ib.symm ▸ h))))).symm
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

private theorem lattice_countable : {p : Plane | IsLatticePoint p}.Countable := by
  have he : {p : Plane | IsLatticePoint p} =
      Set.range (fun q : ℤ × ℤ => latticePoint q.1 q.2) := by
    ext p
    exact ⟨fun ⟨x,y,h⟩ => ⟨(x,y),h.symm⟩, fun ⟨⟨x,y⟩,h⟩ => ⟨x,y,h.symm⟩⟩
  rw [he]
  exact countable_range _

private theorem contact_in_open {U S T : Set Plane}
    (hc : Convex ℝ U) (ho : IsOpen U) (hS : IsClosed S) (hT : IsClosed T)
    (hcover : U ⊆ S ∪ T) (hs : (U ∩ Tᶜ).Nonempty) (ht : (U ∩ Sᶜ).Nonempty) :
    ∃ z ∈ U, z ∈ S ∩ T ∧ ¬ IsLatticePoint z := by
  by_contra hn
  let F := {p : Plane | IsLatticePoint p}
  have hpre := preconnected_sdiff_countable hc ho lattice_countable
  have witness {Q : Set Plane} (hq : IsOpen Q) (h : (U ∩ Q).Nonempty) :
      ((U \ F) ∩ Q).Nonempty := by
    obtain ⟨z,hz,hnot⟩ := (lattice_countable.dense_compl ℝ).inter_open_nonempty
      _ (ho.inter hq) h
    exact ⟨z, ⟨hz.1,hnot⟩, hz.2⟩
  obtain ⟨z, hz, hzt, hzs⟩ := hpre Tᶜ Sᶜ hT.isOpen_compl hS.isOpen_compl
    (by
      intro z hz
      by_contra h
      exact hn ⟨z,hz.1,⟨by simpa using fun hs => h (Or.inr hs),
        by simpa using fun ht => h (Or.inl ht)⟩,hz.2⟩)
    (witness hT.isOpen_compl hs) (witness hS.isOpen_compl ht)
  exact (hcover hz.1).elim hzs hzt
theorem interior_disjoint_real {s t : Finset Cell} (h : Disjoint s t) :
    Disjoint (interior (realization s)) (realization t) := by
  rw [disjoint_left]
  intro z hz hzt
  obtain ⟨d,hd,hzd⟩ := mem_real.mp hzt
  have hdc : d.center ∈ interior d.region := by
    simpa [realization] using (center_interior (Finset.mem_singleton_self d))
  have hop := d.bounds.convex.openSegment_self_interior_subset_interior hzd hdc
  have hzcl := segment_subset_closure_openSegment (left_mem_segment ℝ z d.center)
  obtain ⟨w, hws, hw⟩ := mem_closure_iff.mp hzcl _ isOpen_interior hz
  have hstrict : w ∈ d.bounds.strict := by
    have hi := hop hw
    have coord (a : Axis) (k l : ℤ) (hl : d.region ⊆ a.upper k)
        (hu : d.region ⊆ a.lower l) : (k : ℝ) < a.coord w ∧ a.coord w < l :=
      ⟨interior_of_side (b := true) hl hi, interior_of_side (b := false) hu hi⟩
    have hx := coord .x d.x (d.x+1) (fun _ h => h.1.1) (fun _ h => h.1.2)
    have hy := coord .y d.y (d.y+1) (fun _ h => h.2.1.1) (fun _ h => h.2.1.2)
    have hs := coord .sum (d.x+d.y+d.bit) (d.x+d.y+d.bit+1)
      (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
    exact ⟨hx.1,hx.2,hy.1,hy.2,hs.1,hs.2⟩
  obtain ⟨c,hc,hwc⟩ := mem_real.mp (interior_subset hws)
  have hw := c.bounds.whole_of_cell_interior d hwc hstrict
  have he : c = d := by
    rcases c with ⟨x,y,_|_⟩ <;> rcases d with ⟨u,v,_|_⟩ <;>
      simp [Bounds.whole, Cell.bounds, Cell.bit] at hw ⊢ <;> omega
  exact Finset.disjoint_left.mp h hc (he ▸ hd)
private theorem coord_combo (a : Axis) (u v : ℝ) (p q : Plane) :
    a.coord (u • p + v • q) = u * a.coord p + v * a.coord q := by
  cases a <;> simp [Axis.coord, smul_eq_mul]
  ring

theorem Partitions.interiors_disjoint {n : ℤ} {p : Pieces4} (hp : Partitions n p) :
    Pairwise fun i j => Disjoint (interior (piece p i)) (piece p j) :=
  fun _ _ hij => interior_disjoint_real (hp.disjoint hij)

theorem partitions_of_regions {n : ℤ} {p : Pieces4}
    (hc : (⋃ i, piece p i) = (hex n).region)
    (hd : Pairwise fun i j => Disjoint (interior (piece p i)) (interior (piece p j)))
    (he : ∀ i, (p i).Nonempty) (hv : ∀ i, Convex ℝ (piece p i)) : Partitions n p := by
  refine ⟨?_, ?_, he, hv⟩
  · ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ← center_mem_iff]
    rw [show (∃ i, c.center ∈ realization (p i)) ↔ c.center ∈ ⋃ i, piece p i by
      simp [piece], hc, center_mem_iff, Bounds.mem_cells, Bounds.whole_iff_center]
    have hs (h : c.center ∈ (hex n).region) : c.center ∈ (hex n).strict :=
      ((hex n).whole_iff_center c).mp ((hex n).whole_of_cell_interior c h c.center_strict)
    exact ⟨hs, fun h => (hex n).whole_subset c ((hex n).whole_iff_center c |>.mpr h)
      (interior_subset (by simpa [realization] using center_interior (Finset.mem_singleton_self c)))⟩
  · intro i j hne
    rw [Finset.disjoint_left]
    intro c hci hcj
    exact Set.disjoint_left.mp (hd hne) (center_interior hci) (center_interior hcj)

def mapped (g : Symmetry) (p : Pieces4) : Pieces4 := fun i => (p i).map g.cell.toEmbedding

theorem mapped_area (g : Symmetry) (p : Pieces4) (i : Fin 4) :
    area (mapped g p) i = area p i := by
  simp [area, mapped]

theorem mapped_piece (g : Symmetry) (p : Pieces4) (i : Fin 4) :
    piece (mapped g p) i = g.plane '' piece p i :=
  g.realization_map (p i)

theorem mapped_defect (g : Symmetry) (p : Pieces4) : defect (mapped g p) = defect p := by
  have h : area (mapped g p) = area p := funext (mapped_area g p)
  simp only [defect, leastArea, greatestArea, areas, h]

theorem Partitions.mapped {p : Pieces4} {n : ℤ} (hp : Partitions n p) (g : Symmetry) :
    Partitions n (mapped g p) := by
  refine ⟨?_, ?_, fun i => (hp.nonempty i).map, ?_⟩
  · have hhex : (hex n).cells.map g.cell.toEmbedding = (hex n).cells := by
      by_cases hn : 0 < n
      · have hs : (hex n).strict.Nonempty := by
          refine ⟨(0,0), ?_⟩
          have hnr : (0 : ℝ) < n := by exact_mod_cast hn
          simp [hex, Bounds.strict, hnr]
        apply cells_eq_of_region_eq
        rw [g.realization_map, Bounds.realization_cells _ hs, image_eq_of_mem g.plane (g.mem_hex n)]
      · have hempty : (hex n).cells = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro c h
          have h' := ((hex n).mem_cells c).mp h
          simp only [Bounds.whole, hex] at h'
          omega
        simp [hempty]
    rw [← hhex, ← hp.cover]
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    change (∃ i, c ∈ (p i).map g.cell.toEmbedding) ↔ ∃ i, g.cell.symm c ∈ p i
    simp only [Finset.mem_map_equiv]
  · intro i j h
    rw [Finset.disjoint_left]
    intro c hci hcj
    exact Finset.disjoint_left.mp (hp.disjoint h)
      (Finset.mem_map_equiv.mp hci) (Finset.mem_map_equiv.mp hcj)
  · intro i
    rw [mapped_piece]
    cases g
    all_goals
      intro x hx y hy a b ha hb hab
      obtain ⟨x',hx',rfl⟩ := hx
      obtain ⟨y',hy',rfl⟩ := hy
      refine ⟨a • x' + b • y', hp.convex i hx' hy' ha hb hab, ?_⟩
      apply Prod.ext <;> simp [Symmetry.plane, Equiv.prodComm, smul_eq_mul] <;> ring

/-- A full lattice chord contained in the union of interfaces. -/
def ChordInNetwork (n : ℤ) (p : Pieces4) (a : Axis) (k : ℤ) : Prop :=
  ∀ z ∈ (hex n).region ∩ a.line k,
    ∃ i j : Fin 4, i ≠ j ∧ z ∈ piece p i ∧ z ∈ piece p j

theorem Partitions.piece_subset_hex {p : Pieces4} {n : ℤ} (hn : 0 < n)
    (hp : Partitions n p) (i : Fin 4) : piece p i ⊆ (hex n).region := by
  rw [← hp.realization_cover hn]
  exact Set.subset_iUnion (piece p) i

theorem Partitions.separated_by_chord {p : Pieces4} {n : ℤ} {a : Axis} {k : ℤ}
    (hn : 0 < n) (hp : Partitions n p) (hc : ChordInNetwork n p a k) (i : Fin 4) :
    piece p i ⊆ a.lower k ∨ piece p i ⊆ a.upper k := by
  obtain ⟨c,hci⟩ := hp.nonempty i
  have hi : c.center ∈ interior (piece p i) := center_interior hci
  have no_interior {z : Plane} (hz : z ∈ interior (piece p i)) (hl : z ∈ a.line k) : False := by
    obtain ⟨j,l,hjl,hj,h_l⟩ := hc z ⟨hp.piece_subset_hex hn i (interior_subset hz), hl⟩
    by_cases hij : i = j
    · subst j
      exact Set.disjoint_left.mp (hp.interiors_disjoint hjl) hz h_l
    · exact Set.disjoint_left.mp (hp.interiors_disjoint hij) hz hj
  have no_cross {q : Plane} (hq : q ∈ piece p i)
      (hcross : (k : ℝ) ∈ openSegment ℝ (a.coord c.center) (a.coord q)) : False := by
    obtain ⟨u,v,hu,hv,huv,he⟩ := hcross
    apply no_interior ((hp.convex i).combo_interior_self_mem_interior hi hq hu hv.le huv)
    exact (coord_combo a u v _ _).trans he
  rcases lt_trichotomy (a.coord c.center) (k : ℝ) with h | h | h
  · left
    intro q hq
    change a.coord q ≤ (k : ℝ)
    by_contra! hq'
    apply no_cross hq
    rw [openSegment_eq_Ioo (h.trans hq')]
    exact ⟨h,hq'⟩
  · exact (no_interior hi h).elim
  · right
    intro q hq
    change (k : ℝ) ≤ a.coord q
    by_contra! hq'
    apply no_cross hq
    rw [openSegment_symm, openSegment_eq_Ioo (hq'.trans h)]
    exact ⟨hq',h⟩

/-- The two-piece separation argument works in any convex lattice region
with nonempty interior. -/
theorem two_cell_pieces_split {s t : Finset Cell} {H : Set Plane}
    (hH : Convex ℝ H) (hcover : realization s ∪ realization t = H)
    (hs : s.Nonempty) (ht : t.Nonempty) (hd : Disjoint s t)
    (hsc : Convex ℝ (realization s)) (htc : Convex ℝ (realization t)) :
    ∃ (a : Axis) (k : ℤ) (b : Bool),
      realization s = H ∩ side a k b ∧ realization t = H ∩ side a k (!b) := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨d,hd'⟩ := ht
  have hsubS : realization s ⊆ H := hcover ▸ Set.subset_union_left
  have hsubT : realization t ⊆ H := hcover ▸ Set.subset_union_right
  have hci := center_interior hc
  have hdi := center_interior hd'
  obtain ⟨z,_,hz,hnz⟩ := contact_in_open hH.interior isOpen_interior
    (closed_real _) (closed_real _) (hcover.symm ▸ interior_subset)
    ⟨c.center, interior_mono hsubS hci, fun h => Finset.disjoint_left.mp hd hc
      (center_mem_iff.mp h)⟩
    ⟨d.center, interior_mono hsubT hdi, fun h => Finset.disjoint_left.mp hd
      (center_mem_iff.mp h) hd'⟩
  obtain ⟨a,k,_,hsep⟩ := separatingLine_of_nonvertex hd hsc htc hz hnz
  have fill {S T : Set Plane} {b : Bool} {x : Plane} (hS : IsClosed S)
      (hsH : S ⊆ H) (hcov : H ⊆ S ∪ T) (hx : x ∈ interior S)
      (hSside : S ⊆ side a k b) (hTside : T ⊆ side a k (!b)) :
      S = H ∩ side a k b := by
    refine Set.Subset.antisymm (fun _ h => ⟨hsH h,hSside h⟩) ?_
    intro w hw
    apply close_openSegment hS (z := x)
    intro y hy
    rcases hcov (hH.openSegment_subset (hsH (interior_subset hx)) hw.1 hy) with h | h
    · exact h
    · exact (Set.disjoint_left.mp (strictSide_excludes a k b)
        (openSegment_side (interior_of_side hSside hx) hw.2 hy) (hTside h)).elim
  have hcover' : H ⊆ realization t ∪ realization s := by rw [← hcover, Set.union_comm]
  rcases hsep with ⟨hl,hr⟩ | ⟨hr,hl⟩
  · exact ⟨a,k,false,fill (closed_real _) hsubS hcover.ge hci hl hr,
      fill (closed_real _) hsubT hcover' hdi hr hl⟩
  · exact ⟨a,k,true,fill (closed_real _) hsubS hcover.ge hci hr hl,
      fill (closed_real _) hsubT hcover' hdi hl hr⟩

end D5.S3.Geometry.Polygons.Roldan.FourPiece
