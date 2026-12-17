/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Cap
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: An actual cap piece in four-piece hexagon partitions with defect below the side length. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.TwoJunction.Regions
import D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeJunction.Normalization

/-! An actual cap piece in four-piece hexagon partitions with defect below the side length. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord
  (Symmetry image_eq_of_mem congruent_trans congruent_symm cells_eq_of_region_eq)
open Set

/-- An actual piece becomes the smaller side of a strictly off-center chord
under a hexagon symmetry. -/
def HasCap (n : ℤ) (p : Pieces4) : Prop :=
  ∃ (i : Fin 4) (k : ℤ) (g : List Symmetry), 0 < k ∧ k < n ∧
    piece (oriented p g) i = (top n (n-k)).region

private theorem HasCap.of_mapped {n : ℤ} {p : Pieces4} {g : Symmetry}
    (h : HasCap n (mapped g p)) : HasCap n p := by
  obtain ⟨i,k,gs,hpos,hlt,hpiece⟩ := h
  exact ⟨i,k,g :: gs,hpos,hlt,hpiece⟩

private theorem cap_of_upper_piece {n k : ℤ} {p : Pieces4} {i : Fin 4}
    (hk : 0 ≤ k) (hkn : k < n) (hsmall : area p i < 3*n^2)
    (h : piece p i = (hex n).region ∩ Axis.upper .y k) : HasCap n p := by
  have hpiece := h.trans (upper_cap_region (show -n ≤ k by omega))
  have hpos : 0 < k := by
    by_contra! hzero
    have hk0 : k = 0 := by omega
    have ha := (area_of_region hpiece).trans (top_cap_area hk hkn.le)
    subst k
    nlinarith only [ha,hsmall]
  exact ⟨i,k,[],hpos,hkn,hpiece⟩

private theorem split_upper_half {n : ℤ} {p : Pieces4} {i j : Fin 4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hd : defect p < n)
    (hne : i ≠ j)
    (hcover : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y 0) :
    HasCap n p ∨
      ∃ t : Fin 4, (t = i ∨ t = j) ∧ ∃ k : ℤ, -n ≤ k ∧ k ≤ 0 ∧
        area p t = 2*n*(n+k) ∧ Congruent (piece p t) (halfParallelogram n k).region := by
  obtain ⟨a,k,b,hi,hj⟩ := hp.split_upper_half_by_cut (by omega) hne hcover
  have transverse {q : Pieces4} (hq : Partitions n q) (hdq : defect q < n)
      {r s : Fin 4} (k : ℤ)
      (hr : piece q r = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.lower .x k)
      (hs : piece q s = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.upper .x k) :
      -n ≤ k ∧ k ≤ 0 ∧ area q r = 2*n*(n+k) ∧
        piece q r = (halfParallelogram n k).region := by
    obtain ⟨hlo,hhi⟩ := upper_half_cut_level_bounds hq hr hs
    have hk : k ≤ 0 := by
      by_contra! hpos
      have htri := area_of_region (hs.trans (upper_half_triangle hpos.le hhi.le).symm)
      rw [upper_half_triangle_area hpos.le hhi.le] at htri
      have hbig := (hq.small_defect_area_bounds hn hdq s).1
      nlinarith only [htri, hbig, mul_nonneg hpos.le (show 0 ≤ 2*n-k by omega)]
    have he := hr.trans (upper_half_parallelogram hk hlo.le).symm
    exact ⟨hlo.le,hk,(area_of_region he).trans (upper_half_parallelogram_area hk hlo.le),he⟩
  have classify {r s : Fin 4} (hrLabel : r = i ∨ r = j) (hsLabel : s = i ∨ s = j)
      (a : Axis) (k : ℤ)
      (hr : piece p r = (hex n).region ∩ Axis.upper .y 0 ∩ a.lower k)
      (hs : piece p s = (hex n).region ∩ Axis.upper .y 0 ∩ a.upper k) :
      HasCap n p ∨
        ∃ t : Fin 4, (t = i ∨ t = j) ∧ ∃ k : ℤ, -n ≤ k ∧ k ≤ 0 ∧
          area p t = 2*n*(n+k) ∧ Congruent (piece p t) (halfParallelogram n k).region := by
    cases a with
    | y =>
      left
      obtain ⟨hpos,hkn,hcap⟩ := parallel_upper_half_cut hp hr hs
      exact cap_of_upper_piece hpos.le hkn (hp.small_defect_area_bounds hn hd s).2 hcap
    | x =>
      obtain ⟨hlo,hk,ha,he⟩ := transverse hp hd k hr hs
      exact Or.inr ⟨r,hrLabel,k,hlo,hk,ha,⟨Equiv.refl _, by simpa, fun _ _ => rfl⟩⟩
    | sum =>
      obtain ⟨hms,hmr⟩ := mirror_upper_half_sum_cut hr hs
      obtain ⟨hlo,hk,ha,he⟩ := transverse (hp.mapped .mirror)
        ((mapped_defect .mirror p).trans_lt hd) (-k) hms hmr
      rw [mapped_area] at ha
      exact Or.inr ⟨s,hsLabel,-k,hlo,hk,ha,he ▸ piece_congruent_mapped .mirror p s⟩
  cases b
  · exact classify (Or.inl rfl) (Or.inr rfl) a k hi hj
  · exact classify (Or.inr rfl) (Or.inl rfl) a k hj hi

private theorem cap_of_two_central_halves {n : ℤ} {p : Pieces4} {i j r s : Fin 4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p < n)
    (hij : i ≠ j) (hrs : r ≠ s)
    (hne : Disjoint ({i,j} : Finset (Fin 4)) {r,s})
    (hU : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y 0)
    (hL : piece p r ∪ piece p s = (hex n).region ∩ Axis.lower .y 0) :
    HasCap n p := by
  rcases split_upper_half hn hp hd hij hU with h | ⟨u,hu,k,_,_,au,hcu⟩
  · exact h
  have hL' : piece (mapped .negate p) r ∪ piece (mapped .negate p) s =
      (hex n).region ∩ Axis.upper .y 0 := by
    rw [mapped_piece, mapped_piece, ← Set.image_union, hL,
      Set.image_inter Symmetry.negate.plane.injective,
      image_eq_of_mem _ (Symmetry.negate.mem_hex n)]
    exact congrArg ((hex n).region ∩ ·)
      (image_eq_of_mem _ (Symmetry.negate.mem_half .y 0 false))
  rcases split_upper_half hn (hp.mapped .negate) ((mapped_defect .negate p).trans_lt hd)
      hrs hL' with h | ⟨v,hv,l,_,_,av,hcv⟩
  · exact h.of_mapped
  rw [mapped_area] at av
  have level_eq : k = l := by
    have huv := area_le_area_add_defect p u v
    have hvu := area_le_area_add_defect p v u
    rcases lt_trichotomy k l with h | h | h
    · have hgap : area p u + 2*n ≤ area p v := by
        nlinarith only [au, av, mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ l-k-1 by omega)]
      omega
    · exact h
    · have hgap : area p v + 2*n ≤ area p u := by
        nlinarith only [au, av, mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ k-l-1 by omega)]
      omega
  subst l
  have huv : u ≠ v := by
    intro he
    subst v
    exact Finset.disjoint_left.mp hne (by simpa using hu : u ∈ ({i,j} : Finset (Fin 4)))
      (by simpa using hv : u ∈ ({r,s} : Finset (Fin 4)))
  exact (hnc huv (congruent_trans hcu
    (congruent_symm (congruent_trans (piece_congruent_mapped .negate p v) hcv)))).elim

private theorem cap_of_horizontal_chord {n k : ℤ} {p : Pieces4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p < n)
    (hk : 0 ≤ k) (hkn : k < n) (hc : ChordInNetwork n p .y k) : HasCap n p := by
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
  have hstrict (b : Bool) := sideBounds_nonempty (by omega : -n < k) hkn b
  have cover_side (b : Bool) (S : Finset (Fin 4))
      (hmem : ∀ i, i ∈ S ↔ piece p i ⊆ side .y k b) :
      (⋃ i ∈ S, piece p i) = (hex n).region ∩ side .y k b := by
    have hsep' (i : Fin 4) : piece p i ⊆ side .y k b ∨ piece p i ⊆ side .y k (!b) := by
      cases b
      · exact hsep i
      · exact (hsep i).symm
    rw [← side_union (show 0 < n by omega) hp hsep' (hstrict b)]
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,hi,hz⟩ => ⟨⟨i,(hmem i).mp hi⟩,hz⟩,
      fun ⟨i,hz⟩ => ⟨i,(hmem i).mpr i.property,hz⟩⟩
  have hU := cover_side true U memU
  have hL := cover_side false L memL
  have positive_side {S : Finset (Fin 4)} (b : Bool)
      (hcov : (⋃ i ∈ S, piece p i) = (hex n).region ∩ side .y k b) : 0 < S.card := by
    obtain ⟨z,hz,hs⟩ := hstrict b
    have hs' : z ∈ side .y k b := by
      cases b
      · exact le_of_lt (show z.2 < (k : ℝ) from hs)
      · exact le_of_lt (show (k : ℝ) < z.2 from hs)
    have hmem : z ∈ (hex n).region ∩ side .y k b := ⟨hz,hs'⟩
    rw [← hcov] at hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i,hi,_⟩ := hmem
    exact Finset.card_pos.mpr ⟨i,hi⟩
  have hUpos := positive_side true hU
  have hLpos := positive_side false hL
  by_cases hUone : U.card = 1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hUone
    have hcov : piece p i = (hex n).region ∩ Axis.upper .y k := by
      simpa [hi, side] using hU
    exact cap_of_upper_piece hk hkn (hp.small_defect_area_bounds hn hd i).2 hcov
  have hLtwo : 2 ≤ L.card := by
    by_contra! h
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show L.card = 1 by omega)
    have hcov : piece p r = (hex n).region ∩ Axis.lower .y k := by
      simpa [hr, side] using hL
    exact (not_lt_of_ge (lower_half_area_ge (by omega) hk hcov))
      (hp.small_defect_area_bounds hn hd r).2
  have hcards := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcards
  obtain ⟨i,j,hij,hUeq⟩ := Finset.card_eq_two.mp (show U.card = 2 by omega)
  obtain ⟨r,s,hrs,hLeq⟩ := Finset.card_eq_two.mp (show L.card = 2 by omega)
  have hcovU : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y k := by
    simpa [hUeq, side] using hU
  have hcovL : piece p r ∪ piece p s = (hex n).region ∩ Axis.lower .y k := by
    simpa [hLeq, side] using hL
  have hcap : realization (p i ∪ p j) = (top n (n-k)).region := by
    rw [realization_union]
    exact hcovU.trans (upper_cap_region (by omega))
  have hsumU : area p i + area p j = (2*n-k)^2-n^2 := by
    have he := congrArg Finset.card (cells_eq_of_region_eq hcap)
    rw [Finset.card_union_of_disjoint (hp.disjoint hij)] at he
    rw [← top_cap_area hk hkn.le]
    unfold area Bounds.area
    exact_mod_cast he
  have hsum := Finset.sum_union (f := area p) hdisj
  rw [hunion, hp.area_sum (by omega), hUeq, hLeq, Finset.sum_pair hij, Finset.sum_pair hrs] at hsum
  have hmin : 3*n^2 - defect p ≤ area p i + area p j := by
    have hri := area_le_area_add_defect p r i
    have hsj := area_le_area_add_defect p s j
    omega
  have hk0 : k = 0 := by
    by_contra h
    have hmul : 0 ≤ (k-1)*(4*n-k) := mul_nonneg (by omega) (by omega)
    nlinarith only [hsumU, hmin, hd, hmul, hkn, hn]
  subst k
  exact cap_of_two_central_halves hn hp hnc hd hij hrs (by simpa [hUeq,hLeq] using hdisj)
    hcovU hcovL

/-- A full chord gives a cap when the defect is less than the side length. -/
private theorem Partitions.cap_of_full_chord {n : ℤ} {p : Pieces4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p)
    (hd : defect p < n) (hC : HasFullChord n p) : HasCap n p := by
  have horizontal {q : Pieces4} {k : ℤ} (hq : Partitions n q)
      (hncq : Noncongruent q) (hdq : defect q < n)
      (hlo : -n < k) (hhi : k < n) (hc : ChordInNetwork n q .y k) : HasCap n q := by
    by_cases hk : 0 ≤ k
    · exact cap_of_horizontal_chord hn hq hncq hdq hk hhi hc
    · exact (cap_of_horizontal_chord hn (hq.mapped .negate) (oriented_noncongruent hncq [.negate])
        ((mapped_defect .negate q).trans_lt hdq) (k := -k) (by omega) (by omega)
        (hc.mapped .negate)).of_mapped
  obtain ⟨a,k,hlo,hhi,hc⟩ := hC
  cases a with
  | y => exact horizontal hp hnc hd hlo hhi hc
  | x =>
    exact (horizontal (hp.mapped .swap) (oriented_noncongruent hnc [.swap])
      ((mapped_defect .swap p).trans_lt hd) hlo hhi (hc.mapped .swap)).of_mapped
  | sum =>
    have h := horizontal ((hp.mapped .mirror).mapped .swap)
      (oriented_noncongruent hnc [.mirror, .swap])
      ((mapped_defect .swap _).trans_lt ((mapped_defect .mirror p).trans_lt hd))
      (k := -k) (by omega) (by omega) ((hc.mapped .mirror).mapped .swap)
    exact h.of_mapped.of_mapped

/-- A small-defect partition must have a full chord. The graph counts and region
identifications apply to actual partitions independently of area and parity. -/
private theorem Partitions.full_chord_of_small_defect {n : ℤ} {p : Pieces4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p < n) :
    HasFullChord n p := by
  by_contra hC
  have hn' : 0 < n := by omega
  have oriented_area_bounds (g : List Symmetry) (i : Fin 4) :
      n^2 < area (oriented p g) i :=
    ((oriented_partitions hp g).small_defect_area_bounds hn
      ((oriented_defect p g).trans_lt hd) i).1
  rcases hp.graph_counts_without_chord hn' hC with ⟨_,h3,h4,he⟩ | ⟨_,h3,h4,he⟩
  · obtain ⟨g,h | h⟩ := hp.two_junction_region_geometry hn' hC h3 h4 he
    · exact no_close_two_y_regions (oriented_noncongruent hnc g) h
        (Or.inr ⟨(oriented_defect p g).trans_lt hd, oriented_area_bounds g⟩)
    · exact no_close_yt_regions (oriented_noncongruent hnc g) h
        (((oriented_defect p g).trans_lt hd).trans_le (le_max_right 2 n))
  · obtain ⟨g,h⟩ := hp.pinwheel_of_three_junctions hn' hC h3 h4 he
    exact no_close_pinwheel_regions (oriented_noncongruent hnc g)
      (pinwheel_regions_of_large_triangle_regions (oriented_area_bounds g) h)
      (((oriented_defect p g).trans_lt hd).trans_le (by omega))

/-- If the defect is smaller than the side, a piece is an off-center cap
of the original hexagon, up to a hexagon symmetry. -/
theorem Partitions.cap_piece_of_small_defect {n : ℤ} {p : Pieces4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p < n) :
    HasCap n p :=
  hp.cap_of_full_chord hn hnc hd (hp.full_chord_of_small_defect hn hnc hd)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
