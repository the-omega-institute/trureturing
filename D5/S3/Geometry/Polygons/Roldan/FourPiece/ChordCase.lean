/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/ChordCase
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The full-chord exclusion for odd side length. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.CellGeometry

/-! The full-chord exclusion for odd side length. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (cells_eq_of_region_eq)
open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem half)
open Set

theorem side_union {p : Pieces4} {n k : ℤ} {a : Axis} {b : Bool}
    (hn : 0 < n) (hp : Partitions n p)
    (hsep : ∀ i, piece p i ⊆ side a k b ∨ piece p i ⊆ side a k (!b))
    (hstrict : ((hex n).region ∩ strictSide a k b).Nonempty) :
    (⋃ i : {i // piece p i ⊆ side a k b}, piece p i) = (hex n).region ∩ side a k b := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact ⟨hp.piece_subset_hex hn i hi, i.property hi⟩
  · obtain ⟨x,hxh,hxb⟩ := hstrict
    have hclosed : IsClosed (⋃ i : {i // piece p i ⊆ side a k b}, piece p i) :=
      isClosed_iUnion_of_finite (fun i => closed_real (p i))
    intro z hz
    apply close_openSegment hclosed (z := x)
    intro w hw
    have hwh := (hex n).convex.openSegment_subset hxh hz.1 hw
    have hwb := openSegment_side hxb hz.2 hw
    rw [← hp.realization_cover hn] at hwh
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hwh
    rcases hsep i with hs | hs
    · exact Set.mem_iUnion.mpr ⟨⟨i,hs⟩,hi⟩
    · exact (Set.disjoint_left.mp (strictSide_excludes a k b) hwb (hs hi)).elim

theorem sideBounds_nonempty {n k : ℤ} (hlo : -n < k) (hhi : k < n) (b : Bool) :
    ((hex n).region ∩ strictSide .y k b).Nonempty := by
  have hlo' : -(n : ℝ) < k := by exact_mod_cast hlo
  have hhi' : (k : ℝ) < n := by exact_mod_cast hhi
  cases b
  · refine ⟨(0,((k:ℝ)-n)/2), ?_⟩
    change (0,((k:ℝ)-n)/2) ∈ (hex n).region ∧ ((k:ℝ)-n)/2 < k
    refine ⟨?_, by linarith⟩
    simp only [hex, Bounds.region, between, Set.mem_ofPred_eq, Int.cast_neg, zero_add]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine ⟨(0,((k:ℝ)+n)/2), ?_⟩
    change (0,((k:ℝ)+n)/2) ∈ (hex n).region ∧ (k:ℝ) < ((k:ℝ)+n)/2
    refine ⟨?_, by linarith⟩
    simp only [hex, Bounds.region, between, Set.mem_ofPred_eq, Int.cast_neg, zero_add]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem side_opposite_excluded {p : Pieces4} {n : ℤ} {a : Axis} {k : ℤ}
    (hp : Partitions n p) (i : Fin 4) (b : Bool)
    (hi : piece p i ⊆ side a k b) : ¬ piece p i ⊆ side a k (!b) := by
  obtain ⟨c,hc⟩ := hp.nonempty i
  have hz := center_interior hc
  intro h
  exact Set.disjoint_left.mp (strictSide_excludes a k b) (interior_of_side hi hz)
    (h (interior_subset hz))

theorem lower_half_area_ge {p : Pieces4} {n k : ℤ} {i : Fin 4} (hn : 0 < n)
    (hk : 0 ≤ k) (h : piece p i = (hex n).region ∩ Axis.lower .y k) :
    3*n^2 ≤ area p i := by
  have hm := mapped_piece .negate p i
  rw [h, Set.image_inter (Symmetry.negate.plane.injective),
    image_eq_of_mem _ (Symmetry.negate.mem_hex n), show
      Symmetry.negate.plane '' Axis.lower .y k = Axis.upper .y (-k) by
      exact image_eq_of_mem _ (Symmetry.negate.mem_half .y k false)] at hm
  have hstrict : (top n n).strict.Nonempty := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨(0,(n : ℝ)/2), ?_⟩
    simp only [top, hex, sub_self, Bounds.strict, Set.mem_ofPred_eq, Int.cast_neg,
      Int.cast_zero, zero_add]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hsubset : realization (top n n).cells ⊆ piece (mapped .negate p) i := by
    have htop := upper_cap_region (n := n) (k := 0) (by omega)
    rw [sub_zero] at htop
    rw [Bounds.realization_cells _ hstrict, ← htop, hm]
    intro z hz
    have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨hz.1, by
      have h0 : (0 : ℝ) ≤ z.2 := by simpa [Axis.upper, Axis.coord] using hz.2
      change ((-k : ℤ) : ℝ) ≤ z.2
      push_cast
      linarith⟩
  have hcard : (top n n).area ≤ area (mapped .negate p) i :=
    Int.ofNat_le.mpr (Finset.card_le_card (cell_subset_of_region_subset hsubset))
  rw [mapped_area] at hcard
  have he : (top n n).area = 3*n^2 := by
    have htop := top_cap_area (n := n) (k := 0) (by omega) (by omega)
    rw [sub_zero] at htop
    linarith
  omega

theorem realization_union (s t : Finset Cell) :
    realization (s ∪ t) = realization s ∪ realization t := by
  ext z
  simp only [mem_real, Set.mem_union, Finset.mem_union]
  constructor
  · rintro ⟨c,h | h,hc⟩
    · exact Or.inl ⟨c,h,hc⟩
    · exact Or.inr ⟨c,h,hc⟩
  · rintro (⟨c,h,hc⟩ | ⟨c,h,hc⟩)
    · exact ⟨c,Or.inl h,hc⟩
    · exact ⟨c,Or.inr h,hc⟩

/-- Two pieces covering the upper half are separated by a lattice cut. -/
theorem Partitions.split_upper_half_by_cut {n : ℤ} {p : Pieces4} {i j : Fin 4}
    (hp : Partitions n p) (hn : 0 ≤ n) (hne : i ≠ j)
    (hcover : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y 0) :
    ∃ (a : Axis) (k : ℤ) (b : Bool),
      piece p i = (hex n).region ∩ Axis.upper .y 0 ∩ side a k b ∧
      piece p j = (hex n).region ∩ Axis.upper .y 0 ∩ side a k (!b) := by
  have hconv : Convex ℝ ((hex n).region ∩ Axis.upper .y 0) := by
    rw [upper_cap_region (show -n ≤ 0 by omega)]
    exact Bounds.convex _
  exact two_cell_pieces_split hconv hcover (hp.nonempty i)
    (hp.nonempty j) (hp.disjoint hne) (hp.convex i) (hp.convex j)

/-- A cut with a nonempty piece on each side has a level strictly between the supports. -/
theorem upper_half_cut_level_bounds {n k : ℤ} {p : Pieces4} {r s : Fin 4} {a : Axis}
    (hp : Partitions n p)
    (hr : piece p r = (hex n).region ∩ Axis.upper .y 0 ∩ a.lower k)
    (hs : piece p s = (hex n).region ∩ Axis.upper .y 0 ∩ a.upper k) :
    -n < k ∧ k < n := by
  have axis_bounds {z : Plane} (hz : z ∈ (hex n).region) :
      -(n : ℝ) ≤ a.coord z ∧ a.coord z ≤ (n : ℝ) := by
    cases a
    · simpa [hex, Axis.coord, between] using hz.1
    · simpa [hex, Axis.coord, between] using hz.2.1
    · simpa [hex, Axis.coord, between] using hz.2.2
  obtain ⟨c,hc⟩ := hp.nonempty r
  obtain ⟨d,hd⟩ := hp.nonempty s
  have hci := center_interior hc
  have hdi := center_interior hd
  have hc' : c.center ∈ (hex n).region ∩ Axis.upper .y 0 ∩ a.lower k :=
    hr ▸ interior_subset hci
  have hd' : d.center ∈ (hex n).region ∩ Axis.upper .y 0 ∩ a.upper k :=
    hs ▸ interior_subset hdi
  have hrl : piece p r ⊆ a.lower k := hr ▸ Set.inter_subset_right
  have hsu : piece p s ⊆ a.upper k := hs ▸ Set.inter_subset_right
  have hcl := interior_of_side (b := false) hrl hci
  have hdu := interior_of_side (b := true) hsu hdi
  constructor
  · exact_mod_cast (axis_bounds hc'.1.1).1.trans_lt
      (show a.coord c.center < (k : ℝ) from hcl)
  · exact_mod_cast (show (k : ℝ) < a.coord d.center from hdu).trans_le
      (axis_bounds hd'.1.1).2

/-- A parallel cut of the upper half gives a strictly off-center upper piece. -/
theorem parallel_upper_half_cut {n k : ℤ} {p : Pieces4} {r s : Fin 4}
    (hp : Partitions n p)
    (hr : piece p r = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.lower .y k)
    (hs : piece p s = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.upper .y k) :
    0 < k ∧ k < n ∧ piece p s = (hex n).region ∩ Axis.upper .y k := by
  obtain ⟨_,hkn⟩ := upper_half_cut_level_bounds hp hr hs
  obtain ⟨c,hc⟩ := hp.nonempty r
  have hci := center_interior hc
  have hrl : piece p r ⊆ Axis.lower .y k := hr ▸ Set.inter_subset_right
  have hl : c.center.2 < (k : ℝ) := interior_of_side (b := false) hrl hci
  have hmem : c.center ∈ (hex n).region ∩ Axis.upper .y 0 ∩ Axis.lower .y k :=
    hr ▸ interior_subset hci
  have hu : (0 : ℝ) ≤ c.center.2 := by simpa [Axis.upper, Axis.coord] using hmem.1.2
  have hpos : 0 < k := by exact_mod_cast hu.trans_lt hl
  refine ⟨hpos,hkn,?_⟩
  rw [hs]
  ext z
  refine ⟨fun hz => ⟨hz.1.1,hz.2⟩, fun hz => ⟨⟨hz.1,?_⟩,hz.2⟩⟩
  change ((0 : ℤ) : ℝ) ≤ z.2
  exact (show ((0 : ℤ) : ℝ) ≤ k by exact_mod_cast hpos.le).trans hz.2

/-- The mirror fixes the upper half and sends a sum-axis cut to an x-axis cut. -/
theorem mirror_upper_half_sum_cut {n k : ℤ} {p : Pieces4} {r s : Fin 4}
    (hr : piece p r = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.lower .sum k)
    (hs : piece p s = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.upper .sum k) :
    piece (mapped .mirror p) s = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.lower .x (-k) ∧
    piece (mapped .mirror p) r = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.upper .x (-k) := by
  have mapHalf (b : Bool) : Symmetry.mirror.plane ''
        ((hex n).region ∩ Axis.upper .y 0 ∩ side .sum k b) =
      (hex n).region ∩ Axis.upper .y 0 ∩ side .x (-k) (!b) := by
    rw [Set.image_inter Symmetry.mirror.plane.injective,
      Set.image_inter Symmetry.mirror.plane.injective,
      image_eq_of_mem _ (Symmetry.mirror.mem_hex n)]
    have h₀ : Symmetry.mirror.plane '' Axis.upper .y 0 = Axis.upper .y 0 :=
      image_eq_of_mem _ (Symmetry.mirror.mem_half .y 0 true)
    have h₁ : Symmetry.mirror.plane '' side .sum k b = side .x (-k) (!b) :=
      image_eq_of_mem _ (Symmetry.mirror.mem_half .sum k b)
    rw [h₀,h₁]
  constructor
  · rw [mapped_piece, hs]
    exact mapHalf true
  · rw [mapped_piece, hr]
    exact mapHalf false

private theorem odd_no_split_upper_half {n : ℤ} {p : Pieces4} {i j : Fin 4}
    (hn : 2 ≤ n) (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1)
    (hne : i ≠ j)
    (hcover : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y 0) : False := by
  obtain ⟨a,k,b,hi,hj⟩ := hp.split_upper_half_by_cut (by omega) hne hcover
  have no_transverse {q : Pieces4} (hq : Partitions n q) (hdq : defect q = 1)
      {r s : Fin 4} (k : ℤ)
      (hr : piece q r = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.lower .x k)
      (hs : piece q s = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.upper .x k) : False := by
    obtain ⟨hlo,hhi⟩ := upper_half_cut_level_bounds hq hr hs
    exact odd_defect_one_no_transverse_split hn ho hq hdq hlo.le hhi.le hr hs
  have no_split {r s : Fin 4} (a : Axis) (k : ℤ)
      (hr : piece p r = (hex n).region ∩ Axis.upper .y 0 ∩ a.lower k)
      (hs : piece p s = (hex n).region ∩ Axis.upper .y 0 ∩ a.upper k) : False := by
    cases a with
    | y =>
      obtain ⟨hpos,hhi,hcap⟩ := parallel_upper_half_cut hp hr hs
      exact odd_defect_one_no_upper_cap (by omega) ho hp hd hpos.le hhi.le hcap
    | x =>
      exact no_transverse hp hd k hr hs
    | sum =>
      obtain ⟨hms,hmr⟩ := mirror_upper_half_sum_cut hr hs
      exact no_transverse (hp.mapped .mirror) ((mapped_defect .mirror p).trans hd) (-k) hms hmr
  cases b
  · exact no_split a k hi hj
  · exact no_split a k hj hi

private theorem odd_no_horizontal_chord {n k : ℤ} {p : Pieces4} (hn : 2 ≤ n)
    (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1)
    (hk : 0 ≤ k) (hkn : k < n) (hc : ChordInNetwork n p .y k) : False := by
  classical
  have hsep := hp.separated_by_chord (show 0 < n by omega) hc
  let U : Finset (Fin 4) := Finset.univ.filter (fun i => piece p i ⊆ Axis.upper .y k)
  let L : Finset (Fin 4) := Finset.univ.filter (fun i => piece p i ⊆ Axis.lower .y k)
  have memU (i : Fin 4) : i ∈ U ↔ piece p i ⊆ Axis.upper .y k := by simp [U]
  have memL (i : Fin 4) : i ∈ L ↔ piece p i ⊆ Axis.lower .y k := by simp [L]
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact side_opposite_excluded hp i true ((memU i).mp hi) ((memL i).mp hj)
  have hunion : U ∪ L = Finset.univ := by
    ext i
    simp only [Finset.mem_union, memU, memL, Finset.mem_univ, iff_true]
    exact (hsep i).symm
  have hU := side_union (show 0 < n by omega) hp (a := .y) (k := k) (b := true)
    (fun i => (hsep i).symm) (sideBounds_nonempty (by omega) hkn true)
  have hL := side_union (show 0 < n by omega) hp (a := .y) (k := k) (b := false)
    hsep (sideBounds_nonempty (by omega) hkn false)
  have nonempty_side (b : Bool)
      (h : (⋃ i : {i // piece p i ⊆ side .y k b}, piece p i) =
        (hex n).region ∩ side .y k b) : ∃ i, piece p i ⊆ side .y k b := by
    obtain ⟨z,hz,hs⟩ := sideBounds_nonempty (by omega : -n < k) hkn b
    have hs' : z ∈ side .y k b := by
      cases b
      · exact le_of_lt (show z.2 < (k : ℝ) from hs)
      · exact le_of_lt (show (k : ℝ) < z.2 from hs)
    have hmem : z ∈ (hex n).region ∩ side .y k b := ⟨hz,hs'⟩
    rw [← h] at hmem
    obtain ⟨i,_⟩ := Set.mem_iUnion.mp hmem
    exact ⟨i,i.property⟩
  have only_side (b : Bool) {i : Fin 4}
      (hi : piece p i ⊆ side .y k b)
      (hu : ∀ j, piece p j ⊆ side .y k b → j = i)
      (hc : (⋃ j : {j // piece p j ⊆ side .y k b}, piece p j) =
        (hex n).region ∩ side .y k b) :
      piece p i = (hex n).region ∩ side .y k b := by
    rw [← hc]
    ext z
    refine ⟨fun hz => Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hz⟩, ?_⟩
    rintro hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    simpa only [hu j j.property] using hj
  have cardU : 2 ≤ U.card := by
    obtain ⟨i,hi⟩ := nonempty_side true hU
    by_contra! h
    have he : U = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(memU i).mpr hi, fun j hj => by
        by_contra hne
        have hc := Finset.one_lt_card.mpr ⟨j,hj,i,(memU i).mpr hi,hne⟩
        omega⟩
    refine odd_defect_one_no_upper_cap (by omega) ho hp hd hk hkn.le
      (only_side true hi (fun j hj => ?_) hU)
    simpa [he] using (memU j).mpr hj
  have cardL : 2 ≤ L.card := by
    obtain ⟨i,hi⟩ := nonempty_side false hL
    by_contra! h
    have he : L = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(memL i).mpr hi, fun j hj => by
        by_contra hne
        have hc := Finset.one_lt_card.mpr ⟨j,hj,i,(memL i).mpr hi,hne⟩
        omega⟩
    have hbig := lower_half_area_ge (by omega) hk (only_side false hi (fun j hj => by
      simpa [he] using (memL j).mpr hj) hL)
    have hsmall := (odd_defect_one_area_bounds hn ho hp hd i).2
    omega
  have hcards := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcards
  obtain ⟨i,j,hij,hUeq⟩ := Finset.card_eq_two.mp (show U.card = 2 by omega)
  have hi : piece p i ⊆ Axis.upper .y k := (memU i).mp (by simp [hUeq])
  have hj : piece p j ⊆ Axis.upper .y k := (memU j).mp (by simp [hUeq])
  have hcov : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y k := by
    change _ = (hex n).region ∩ side .y k true
    rw [← hU]
    ext z
    refine ⟨fun hz => hz.elim (fun h => Set.mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩)
      (fun h => Set.mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩), ?_⟩
    intro hz
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hz
    have hru : r.val ∈ U := (memU r.val).mpr r.property
    rw [hUeq] at hru
    rcases Finset.mem_insert.mp hru with he | he
    · exact Or.inl (he ▸ hr)
    · exact Or.inr ((Finset.mem_singleton.mp he) ▸ hr)
  have hcap : realization (p i ∪ p j) = (top n (n-k)).region := by
    rw [realization_union]
    exact hcov.trans (upper_cap_region (by omega))
  have hsum : area p i + area p j = (2*n-k)^2-n^2 := by
    have he := congrArg Finset.card (cells_eq_of_region_eq hcap)
    rw [Finset.card_union_of_disjoint (hp.disjoint hij)] at he
    rw [← top_cap_area hk hkn.le]
    unfold area Bounds.area
    exact_mod_cast he
  have hmin : 3*n^2-1 ≤ area p i + area p j := by
    rcases odd_defect_one_exact_areas (by omega) ho hp hd i with h₁ | h₁ <;>
      rcases odd_defect_one_exact_areas (by omega) ho hp hd j with h₂ | h₂ <;> omega
  have hk0 : k = 0 := by
    by_contra h
    have hmul : 0 ≤ (k-1)*(4*n-k) := mul_nonneg (by omega) (by omega)
    nlinarith [hmul]
  subst k
  exact odd_no_split_upper_half hn ho hp hd hij hcov

theorem ChordInNetwork.mapped {n k : ℤ} {p : Pieces4} {a : Axis} (g : Symmetry)
    (hc : ChordInNetwork n p a k) :
    ChordInNetwork n (D5.S3.Geometry.Polygons.Roldan.FourPiece.mapped g p) (g.axis a) (g.level a k) := by
  have line_iff (a : Axis) (k : ℤ) (z : Plane) (b : Bool) :
      z ∈ a.line k ↔ z ∈ half a k b ∧ z ∈ half a k (!b) := by
    cases b <;> simp only [half, Bool.not_false, Bool.not_true, ite_true,
      Axis.line, Axis.lower, Axis.upper, Set.mem_ofPred_eq]
    · exact ⟨fun h => ⟨h.le,h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    · exact ⟨fun h => ⟨h.ge,h.le⟩, fun h => le_antisymm h.2 h.1⟩
  have hop : g.side a false = !(g.side a true) := by
    cases g <;> cases a <;> rfl
  have hl (z : Plane) : g.plane z ∈ (g.axis a).line (g.level a k) ↔ z ∈ a.line k := by
    rw [line_iff _ _ _ (g.side a true), ← hop, g.mem_half, g.mem_half]
    exact (line_iff a k z true).symm
  intro z hz
  let w := g.plane.symm z
  have hw : g.plane w = z := g.plane.apply_symm_apply z
  obtain ⟨i,j,hij,hi,hj⟩ := hc w ⟨(g.mem_hex n w).mp (hw.symm ▸ hz.1),
    (hl w).mp (hw.symm ▸ hz.2)⟩
  exact ⟨i,j,hij, (mapped_piece g p i).symm ▸ ⟨w,hi,hw⟩,
    (mapped_piece g p j).symm ▸ ⟨w,hj,hw⟩⟩

theorem odd_defect_one_no_full_chord {n k : ℤ} {p : Pieces4} {a : Axis}
    (hn : 2 ≤ n) (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1)
    (hlo : -n < k) (hhi : k < n) (hc : ChordInNetwork n p a k) : False := by
  have horizontal {q : Pieces4} {k : ℤ} (hq : Partitions n q) (hqd : defect q = 1)
      (hlo : -n < k) (hhi : k < n) (hc : ChordInNetwork n q .y k) : False := by
    by_cases hk : 0 ≤ k
    · exact odd_no_horizontal_chord hn ho hq hqd hk hhi hc
    · exact odd_no_horizontal_chord hn ho (hq.mapped .negate)
        ((mapped_defect .negate q).trans hqd) (k := -k) (by omega) (by omega)
        (hc.mapped .negate)
  cases a with
  | y => exact horizontal hp hd hlo hhi hc
  | x =>
    exact horizontal (hp.mapped .swap) ((mapped_defect .swap p).trans hd)
      hlo hhi (hc.mapped .swap)
  | sum =>
    exact horizontal ((hp.mapped .mirror).mapped .swap)
      ((mapped_defect .swap _).trans ((mapped_defect .mirror p).trans hd))
      (k := -k) (by omega) (by omega) ((hc.mapped .mirror).mapped .swap)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
