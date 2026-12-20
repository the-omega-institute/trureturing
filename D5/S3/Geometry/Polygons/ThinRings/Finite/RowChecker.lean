/- GID: D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/Finite/RowChecker
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/ThinRings/SmallRadii.small_radius_lower; instance=D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases_for_lattice_hull
   digest: Exact clipping and sound neighborhood counts for halfplane rows. -/

module

public import OmegaMath.Geometry.LatticeShell
import all OmegaMath.Geometry.LatticeShell

/-! The finite certificates use OmegaMath's integer row checker. -/

namespace MehrdadSixBases

public section
export Omega.LatticeShell (Point Halfplane Halfplane.mk InBox Poly LatticeShell threshold facets)
end

export Omega.LatticeShell
  (Interval Interval.mk Interval.Holds Interval.empty Interval.length Interval.points Interval.inter
   Halfplane.Holds Halfplane.erode boxSupport window Inner Shell clip clipped Row calcRow RowsCorrect
   rowCount neighborhoodCount inErosion inShell shellNeighbors checkRow directions generator generators
   dot translation support boundingFacets facetPair emptyRow PackedRows decodeEndpoint tableRow
   checkRowsWith checkRows checkCounts BaseBound)

theorem Interval.mem_points (i : Interval) (x : Int) : x ∈ i.points ↔ i.Holds x :=
  @Omega.LatticeShell.Interval.mem_points i x

theorem Interval.length_points (i : Interval) : i.points.length = i.length :=
  @Omega.LatticeShell.Interval.length_points i

private theorem points_sorted (i : Interval) : i.points.Pairwise (· < ·) :=
  @Omega.LatticeShell.points_sorted i

private theorem sorted_ext {as bs : List Int} (ha : as.Pairwise (· < ·))
    (hb : bs.Pairwise (· < ·)) (h : ∀ z, z ∈ as ↔ z ∈ bs) : as = bs :=
  @Omega.LatticeShell.sorted_ext as bs ha hb h

theorem Interval.inter_iff (i j : Interval) (x : Int) :
    (i.inter j).Holds x ↔ i.Holds x ∧ j.Holds x :=
  @Omega.LatticeShell.Interval.inter_iff i j x

theorem Interval.filter_points (i j : Interval) :
    i.points.filter (fun x => decide (j.Holds x)) = (i.inter j).points :=
  @Omega.LatticeShell.Interval.filter_points i j

theorem erode_iff (h : Halfplane) (k : Nat) (p : Point) :
    (h.erode k).Holds p ↔ ∀ q, InBox k p q → h.Holds q :=
  @Omega.LatticeShell.erode_iff h k p

theorem inner_iff (hs : List Halfplane) (k : Nat) (p : Point) :
    Inner hs k p ↔ ∀ q, InBox k p q → Poly hs q :=
  @Omega.LatticeShell.inner_iff hs k p

theorem inner_subset (hs : List Halfplane) (k : Nat) (p : Point) :
    Inner hs k p → Poly hs p :=
  @Omega.LatticeShell.inner_subset hs k p

theorem clip_iff (i : Interval) (y x : Int) (h : Halfplane) :
    (clip i y h).Holds x ↔ i.Holds x ∧ h.Holds (x, y) :=
  @Omega.LatticeShell.clip_iff i y x h

theorem clipped_iff (hs : List Halfplane) (k : Nat) (y x : Int) (i : Interval) :
    (clipped hs k y i).Holds x ↔ i.Holds x ∧ Inner hs k (x, y) :=
  @Omega.LatticeShell.clipped_iff hs k y x i

theorem inner_zero (hs : List Halfplane) (p : Point) :
    Inner hs 0 p ↔ Poly hs p :=
  @Omega.LatticeShell.inner_zero hs p

theorem inErosion_iff (hs : List Halfplane) (k : Nat) (p : Point) :
    inErosion hs k p = true ↔ Inner hs k p :=
  @Omega.LatticeShell.inErosion_iff hs k p

theorem inShell_iff (hs : List Halfplane) (n : Nat) (p : Point) :
    inShell hs n p = true ↔ Shell hs n p :=
  @Omega.LatticeShell.inShell_iff hs n p

theorem mem_shellNeighbors {hs : List Halfplane} {n : Nat} {p q : Point} :
    q ∈ shellNeighbors hs n p ↔ InBox n p q ∧ Shell hs n q :=
  @Omega.LatticeShell.mem_shellNeighbors hs n p q

theorem shellNeighbors_nodup (hs : List Halfplane) (n : Nat) (p : Point) :
    (shellNeighbors hs n p).Nodup :=
  @Omega.LatticeShell.shellNeighbors_nodup hs n p

theorem shell_iff_latticeShell {hs : List Halfplane} {K : Point → Prop}
    (hK : ∀ p, K p ↔ Poly hs p) (n : Nat) (p : Point) :
    LatticeShell K n p ↔ Shell hs n p :=
  @Omega.LatticeShell.shell_iff_latticeShell hs K hK n p

private theorem interval_shell_count (w outer inner : Interval)
    (hsub : ∀ x, inner.Holds x → outer.Holds x) :
    (w.points.filter (fun x => decide (outer.Holds x) && !decide (inner.Holds x))).length =
      (w.inter outer).length - (w.inter inner).length :=
  @Omega.LatticeShell.interval_shell_count w outer inner hsub

theorem neighborhoodCount_eq {hs : List Halfplane} {n : Nat} {rows : Int → Row}
    (hr : RowsCorrect hs n rows) (p : Point) :
    neighborhoodCount n rows p = (shellNeighbors hs n p).length :=
  @Omega.LatticeShell.neighborhoodCount_eq hs n rows hr p

theorem checkRow_sound {hs : List Halfplane} {n : Nat} {rows : Int → Row}
    (hr : RowsCorrect hs n rows) {x y : Int} (hc : checkRow n rows y = true)
    (hp : Shell hs n (x,y)) :
    threshold n ≤ (shellNeighbors hs n (x,y)).length :=
  @Omega.LatticeShell.checkRow_sound hs n rows hr x y hc hp

theorem mem_directions (n : Nat) (a b : Int) :
    (a, b) ∈ directions n ↔
      (0 ≤ a ∧ a ≤ n) ∧ (-(n : Int) ≤ b ∧ b ≤ n) ∧
      (0 < a ∨ 0 < b) ∧ a.natAbs.gcd b.natAbs = 1 :=
  @Omega.LatticeShell.mem_directions n a b

theorem facet_bounds {n w : Nat} {x y : Int} (h : Poly (facets n w) (x, y)) :
    (Interval.mk 0 w).Holds x ∧ (Interval.mk 0 w).Holds y :=
  @Omega.LatticeShell.facet_bounds n w x y h

theorem rowsCorrect_of_table {n w : Nat} {table : PackedRows}
    (hm : ∀ j : Nat, j ≤ w → tableRow w table j = calcRow (facets n w) n w j) :
    RowsCorrect (facets n w) n (tableRow w table) :=
  @Omega.LatticeShell.rowsCorrect_of_table n w table hm

theorem baseBound_of_table {n w : Nat} {table : PackedRows}
    (hm : ∀ j : Nat, j ≤ w → tableRow w table j = calcRow (facets n w) n w j)
    (hc : ∀ j : Nat, j ≤ w → checkRow n (tableRow w table) j = true) : BaseBound n w :=
  @Omega.LatticeShell.baseBound_of_table n w table hm hc

theorem checkRows_at {n w : Nat} {table : PackedRows} {start size j : Nat}
    (h : checkRows n w table start size = true) (hl : start ≤ j) (hr : j < start + size) :
    tableRow w table j = calcRow (facets n w) n w j :=
  @Omega.LatticeShell.checkRows_at n w table start size j h hl hr

theorem checkCounts_at {n w : Nat} {table : PackedRows} {start size j : Nat}
    (h : checkCounts n w table start size = true) (hl : start ≤ j) (hr : j < start + size) :
    checkRow n (tableRow w table) j = true :=
  @Omega.LatticeShell.checkCounts_at n w table start size j h hl hr

private def OnRows (P : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ j : Nat, lo ≤ j → j < hi → P j

private theorem cover {P : Nat → Prop} {lo mid hi : Nat}
    (left : OnRows P lo mid) (right : OnRows P mid hi) : OnRows P lo hi := by
  intro j hlo hhi
  if h : j < mid then exact left j hlo h else exact right j (by omega) hhi

end MehrdadSixBases
