/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Network/Turning
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Total turn of a convex whole-cell region. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Network.Sectors
import Mathlib.Topology.Separation.Connected

/-! Total turn of a convex whole-cell region. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces (latticePoint)
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification (mem_real closed_real)
open Set
open scoped BigOperators

def latticeVertices (s : Finset Cell) : Finset Vertex :=
  s.biUnion cellVertices

@[simp] theorem mem_latticeVertices {s : Finset Cell} {v : Vertex} :
    v ∈ latticeVertices s ↔ v.point ∈ realization s := by
  simp [latticeVertices, mem_real, vertex_mem_region_iff]

theorem convex_three {K : Set Plane} (hK : Convex ℝ K) {p q r : Plane}
    (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    a • p + b • q + c • r ∈ K := by
  let w : Fin 3 → ℝ := ![a,b,c]
  let z : Fin 3 → Plane := ![p,q,r]
  have h := hK.sum_mem (t := Finset.univ) (w := w) (z := z)
    (by intro i _; fin_cases i <;> assumption)
    (by simpa [w, Fin.sum_univ_three] using hs)
    (by intro i _; fin_cases i <;> assumption)
  simpa [w,z,Fin.sum_univ_three,add_assoc] using h

/-- Each closed cell is the convex hull of its three specified lattice vertices. -/
theorem cell_region_eq_hull (c : Cell) :
    c.region = convexHull ℝ (Vertex.point '' (cellVertices c : Set Vertex)) := by
  apply Subset.antisymm
  swap
  · exact convexHull_min (by
      rintro _ ⟨v,hv,rfl⟩
      exact (vertex_mem_region_iff v c).mpr hv) c.bounds.convex
  rintro ⟨x,y⟩ h
  rcases c with ⟨a,b,_|_⟩
  · obtain ⟨⟨hx,_⟩,⟨hy,_⟩,_,hs⟩ := h
    simp only [Cell.bounds, Cell.bit, Bool.false_eq_true, ↓reduceIte, add_zero,
      Int.cast_add, Int.cast_one] at hx hy hs
    let K := convexHull ℝ (Vertex.point '' (cellVertices ⟨a,b,false⟩ : Set Vertex))
    have hK := convex_convexHull ℝ (Vertex.point '' (cellVertices ⟨a,b,false⟩ : Set Vertex))
    have hp : (Vertex.point (a,b)) ∈ K := subset_convexHull ℝ _ (by
      exact ⟨(a,b), by simp [cellVertices], rfl⟩)
    have hq : (Vertex.point (a+1,b)) ∈ K := subset_convexHull ℝ _ (by
      exact ⟨(a+1,b), by simp [cellVertices], rfl⟩)
    have hr : (Vertex.point (a,b+1)) ∈ K := subset_convexHull ℝ _ (by
      exact ⟨(a,b+1), by simp [cellVertices], rfl⟩)
    have hin : (⟨x,y⟩ : Plane) =
        (1-(x-a)-(y-b)) • (Vertex.point (a,b)) +
          (x-a) • (Vertex.point (a+1,b)) + (y-b) • (Vertex.point (a,b+1)) := by
      apply Prod.ext <;> simp [Vertex.point, latticePoint] <;> ring
    rw [hin]
    exact convex_three hK hp hq hr (by linarith only [hx,hy,hs]) (by linarith only [hx]) (by linarith only [hy]) (by ring)
  · obtain ⟨⟨_,hx⟩,⟨_,hy⟩,hs,_⟩ := h
    simp only [Cell.bounds, Cell.bit, ↓reduceIte, Int.cast_add, Int.cast_one] at hx hy hs
    let K := convexHull ℝ (Vertex.point '' (cellVertices ⟨a,b,true⟩ : Set Vertex))
    have hK := convex_convexHull ℝ (Vertex.point '' (cellVertices ⟨a,b,true⟩ : Set Vertex))
    have hp : (Vertex.point (a+1,b+1)) ∈ K := subset_convexHull ℝ _ (by
      exact ⟨(a+1,b+1), by simp [cellVertices], rfl⟩)
    have hq : (Vertex.point (a,b+1)) ∈ K := subset_convexHull ℝ _ (by
      exact ⟨(a,b+1), by simp [cellVertices], rfl⟩)
    have hr : (Vertex.point (a+1,b)) ∈ K := subset_convexHull ℝ _ (by
      exact ⟨(a+1,b), by simp [cellVertices], rfl⟩)
    have hin : (⟨x,y⟩ : Plane) =
        (1-((a:ℝ)+1-x)-((b:ℝ)+1-y)) • (Vertex.point (a+1,b+1)) +
          ((a:ℝ)+1-x) • (Vertex.point (a,b+1)) +
          ((b:ℝ)+1-y) • (Vertex.point (a+1,b)) := by
      apply Prod.ext <;> simp [Vertex.point, latticePoint] <;> ring
    rw [hin]
    exact convex_three hK hp hq hr (by linarith only [hx,hy,hs]) (by linarith only [hx]) (by linarith only [hy]) (by ring)

def heightCoeffs (d : Fin 6) : Vertex :=
  ![(1,2), (-1,1), (-2,-1), (-1,-2), (1,-1), (2,1)] d

def latticeHeight (d : Fin 6) (v : Vertex) : ℤ :=
  (heightCoeffs d).1 * v.1 + (heightCoeffs d).2 * v.2

def MinDirections (S : Finset (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter fun d => ∀ i, occupiedRay S i → 0 < latticeHeight d (ray i)

def sectorTurn (S : Finset (Fin 6)) : ℕ :=
  if S.Nonempty ∧ S ≠ Finset.univ then 3 - S.card else 0

instance (S : Finset (Fin 6)) : Decidable (SectorClosed S) := by
  unfold SectorClosed
  infer_instance

/-- Finite combinatorics of the six sectors. A proper nonempty closed block has
one to three consecutive sectors. Count the generic objective directions
positive on its rays. -/
theorem sector_pattern :
    ∀ S : Finset (Fin 6), SectorClosed S → S.Nonempty →
      (S = Finset.univ ∨
        ∃ a : Fin 6, S = {a} ∨ S = {a,a+1} ∨ S = {a,a+1,a+2}) ∧
      (MinDirections S).card = sectorTurn S := by
  decide

private theorem height_nonzero (d i : Fin 6) : latticeHeight d (ray i) ≠ 0 := by
  fin_cases d <;> fin_cases i <;> decide

private def height (d : Fin 6) (z : Plane) : ℝ :=
  (heightCoeffs d).1 * z.1 + (heightCoeffs d).2 * z.2

private theorem height_vertex (d : Fin 6) (v : Vertex) :
    height d v.point = latticeHeight d v := by
  simp [height, latticeHeight, Vertex.point, latticePoint]

private theorem latticeHeight_add (d : Fin 6) (v w : Vertex) :
    latticeHeight d (v+w) = latticeHeight d v + latticeHeight d w := by
  simp [latticeHeight, mul_add]
  ring

private theorem height_combo (d : Fin 6) (a b : ℝ) (x y : Plane) :
    height d (a • x + b • y) = a * height d x + b * height d y := by
  simp [height, smul_eq_mul]
  ring

private theorem convex_heightLower (d : Fin 6) (t : ℝ) :
    Convex ℝ {x | t ≤ height d x} := by
  intro x hx y hy a b ha hb hab
  change t ≤ height d x at hx
  change t ≤ height d y at hy
  change t ≤ height d (a • x + b • y)
  rw [height_combo]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy),
    congrArg (fun z : ℝ => z*t) hab]

private theorem height_eq_iff_vertex {c : Cell} {v : Vertex} (hv : v ∈ cellVertices c)
    (d : Fin 6) (hmin : ∀ w ∈ cellVertices c, height d v.point ≤ height d w.point)
    {x : Plane} (hx : x ∈ c.region) (he : height d x = height d v.point) :
    x = v.point := by
  -- The three values on a unit triangle are pairwise distinct.
  have hdistinct : ∀ w ∈ cellVertices c, height d w.point = height d v.point → w = v := by
    rcases c with ⟨a,b,u⟩
    intro w hw hwv
    rw [height_vertex, height_vertex, Int.cast_inj] at hwv
    cases u <;> simp only [cellVertices, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton] at hv hw
    all_goals
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      all_goals
        first | rfl | (fin_cases d <;> norm_num [latticeHeight, heightCoeffs] at hwv <;> omega)
  let Q : Set Plane := {z | height d v.point ≤ height d z ∧
    (height d z = height d v.point → z = v.point)}
  have hQ : Convex ℝ Q := by
    intro y hy z hz a b ha hb hab
    change height d v.point ≤ height d y ∧ _ at hy
    change height d v.point ≤ height d z ∧ _ at hz
    change height d v.point ≤ height d (a • y + b • z) ∧ _
    refine ⟨convex_heightLower d _ hy.1 hz.1 ha hb hab, ?_⟩
    intro e
    rw [height_combo] at e
    have hA := mul_nonneg ha (sub_nonneg.mpr hy.1)
    have hB := mul_nonneg hb (sub_nonneg.mpr hz.1)
    have hsum := congrArg (fun t : ℝ => t * height d v.point) hab
    rcases ha.eq_or_lt with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      have hz' : height d z = height d v.point := by rw [← ha0,hb1] at e; linarith
      simp [← ha0,hb1,hz.2 hz']
    rcases hb.eq_or_lt with hb0 | hbpos
    · have ha1 : a = 1 := by linarith
      have hy' : height d y = height d v.point := by rw [← hb0,ha1] at e; linarith
      simp [← hb0,ha1,hy.2 hy']
    have hy' : height d y = height d v.point := by
      by_contra! hneq
      have hh := mul_pos hapos (sub_pos.mpr (lt_of_le_of_ne hy.1 (Ne.symm hneq)))
      nlinarith
    have hz' : height d z = height d v.point := by
      by_contra! hneq
      have hh := mul_pos hbpos (sub_pos.mpr (lt_of_le_of_ne hz.1 (Ne.symm hneq)))
      nlinarith
    rw [hy.2 hy', hz.2 hz', ← add_smul, hab, one_smul]
  have hxQ : x ∈ Q := convexHull_min (by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨hmin w hw, fun h => congrArg Vertex.point (hdistinct w hw h)⟩) hQ
    (cell_region_eq_hull c ▸ hx)
  exact hxQ.2 he

private theorem height_lower_on_cell {c : Cell} {d : Fin 6} {t : ℝ}
    (h : ∀ v ∈ cellVertices c, t ≤ height d v.point) :
    ∀ x ∈ c.region, t ≤ height d x := by
  rw [cell_region_eq_hull]
  exact convexHull_min (by rintro _ ⟨v,hv,rfl⟩; exact h v hv) (convex_heightLower d t)

private theorem mem_minDirections_iff {s : Finset Cell} (h : Convex ℝ (realization s))
    {v : Vertex} (hv : v ∈ latticeVertices s) (d : Fin 6) :
    d ∈ MinDirections (sectors s v) ↔ ∀ x ∈ realization s, height d v.point ≤ height d x := by
  classical
  simp only [MinDirections, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hd x hx
    by_contra! hlt
    let U := (realization (s.filter fun c => v ∉ cellVertices c))ᶜ
    have hU : IsOpen U := (closed_real _).isOpen_compl
    have hvU : v.point ∈ U := by
      intro hu
      obtain ⟨c,hc,hvc⟩ := mem_real.mp hu
      exact (Finset.mem_filter.mp hc).2 ((vertex_mem_region_iff v c).mp hvc)
    have hc := segment_subset_closure_openSegment (left_mem_segment ℝ v.point x)
    obtain ⟨z,hzU,hz⟩ := mem_closure_iff.mp hc U hU hvU
    obtain ⟨c,hc,hzc⟩ := mem_real.mp
      (h.openSegment_subset (mem_latticeVertices.mp hv) hx hz)
    have hvc : v ∈ cellVertices c := by
      by_contra hn
      exact hzU (mem_real.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hn⟩,hzc⟩)
    obtain ⟨i,rfl⟩ := (vertex_mem_region_iff_sector _ _).mp ((vertex_mem_region_iff _ _).mpr hvc)
    have hi := mem_sectors.mpr hc
    have h₁ := hd i (Or.inl hi)
    have h₂ := hd (i+1) (Or.inr (by rw [add_sub_cancel_right]; exact hi))
    have hzge := height_lower_on_cell (c := sectorCell v i) (d := d) (t := height d v.point)
      (by
        intro w hw
        rw [vertices_sectorCell] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · rfl
        · rw [height_vertex, height_vertex, latticeHeight_add]
          exact_mod_cast (show latticeHeight d v ≤ latticeHeight d v + latticeHeight d (ray i) by omega)
        · rw [height_vertex, height_vertex, latticeHeight_add]
          exact_mod_cast (show latticeHeight d v ≤ latticeHeight d v +
            latticeHeight d (ray (i+1)) by omega)) z hzc
    obtain ⟨a,b,_,hb,hab,rfl⟩ := hz
    rw [height_combo] at hzge
    nlinarith [mul_pos hb (sub_pos.mpr hlt), congrArg (fun t : ℝ => t * height d v.point) hab]
  · intro hmin i hi
    have hge := hmin _ (occupiedRay_mem hi)
    rw [height_vertex, height_vertex, latticeHeight_add] at hge
    have hge' : latticeHeight d v ≤ latticeHeight d v + latticeHeight d (ray i) := by
      exact_mod_cast hge
    have hn := height_nonzero d i
    omega

private theorem direction_unique_vertex {s : Finset Cell} (hs : s.Nonempty)
    (h : Convex ℝ (realization s)) (d : Fin 6) :
    ∃! v, v ∈ latticeVertices s ∧ d ∈ MinDirections (sectors s v) := by
  have hne : (latticeVertices s).Nonempty := by
    obtain ⟨c,hc⟩ := hs
    rcases c with ⟨a,b,u⟩
    refine ⟨(a+1,b), Finset.mem_biUnion.mpr ⟨_,hc,?_⟩⟩
    cases u <;> simp [cellVertices]
  obtain ⟨v,hv,hmin⟩ := (latticeVertices s).exists_min_image (latticeHeight d) hne
  have hmin' : ∀ x ∈ realization s, height d v.point ≤ height d x := by
    intro x hx
    obtain ⟨c,hc,hxc⟩ := mem_real.mp hx
    exact height_lower_on_cell
      (fun w hw => by
        rw [height_vertex, height_vertex]
        exact_mod_cast hmin w (Finset.mem_biUnion.mpr ⟨c,hc,hw⟩)) x hxc
  refine ⟨v,⟨hv,(mem_minDirections_iff h hv d).mpr hmin'⟩,?_⟩
  intro w ⟨hw,hd⟩
  let M : Set Plane := {x ∈ realization s | height d x = height d v.point}
  have hM : Convex ℝ M := by
    intro x hx y hy a b ha hb hab
    refine ⟨h hx.1 hy.1 ha hb hab,?_⟩
    change height d (a • x + b • y) = height d v.point
    rw [height_combo,hx.2,hy.2,← add_mul,hab,one_mul]
  have hfinite : M.Finite := by
    apply ((latticeVertices s).finite_toSet.image Vertex.point).subset
    intro x hx
    obtain ⟨c,hc,hxc⟩ := mem_real.mp hx.1
    have hcne : (cellVertices c).Nonempty := by
      rcases c with ⟨a,b,u⟩
      exact ⟨(a+1,b),by cases u <;> simp [cellVertices]⟩
    obtain ⟨u,hu,humin⟩ := (cellVertices c).exists_min_image (height d ∘ Vertex.point) hcne
    have h₁ : height d u.point ≤ height d x := height_lower_on_cell humin x hxc
    have h₂ := hmin' u.point (mem_latticeVertices.mp (Finset.mem_biUnion.mpr ⟨c,hc,hu⟩))
    have he : height d x = height d u.point := by
      have he := hx.2
      linarith
    exact ⟨u,Finset.mem_biUnion.mpr ⟨c,hc,hu⟩,(height_eq_iff_vertex hu d humin hxc he).symm⟩
  have hsingle : M.Subsingleton := by
    by_contra! hn
    exact (hM.isPreconnected.infinite_of_nontrivial hn) hfinite
  have he := hsingle (show w.point ∈ M from ⟨mem_latticeVertices.mp hw, le_antisymm
      ((mem_minDirections_iff h hw d).mp hd _ (mem_latticeVertices.mp hv))
      (hmin' _ (mem_latticeVertices.mp hw))⟩)
    (show v.point ∈ M from ⟨mem_latticeVertices.mp hv,rfl⟩)
  have hfst : (w.1 : ℝ) = v.1 := congrArg Prod.fst he
  have hsnd : (w.2 : ℝ) = v.2 := congrArg Prod.snd he
  exact Prod.ext (by exact_mod_cast hfst) (by exact_mod_cast hsnd)

/-- The six units of total outward turn of a nonempty convex whole-cell piece.
At each occupied vertex the summand is zero for six sectors and is
three minus the local sector count for a proper convex block. -/
theorem convex_cell_total_turn {s : Finset Cell} (hs : s.Nonempty)
    (h : Convex ℝ (realization s)) :
    ∑ v ∈ latticeVertices s, sectorTurn (sectors s v) = 6 := by
  calc
    _ = ∑ v ∈ latticeVertices s, (MinDirections (sectors s v)).card := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (sector_pattern _ (sectors_closed h v)
        ((vertex_mem_realization_iff s v).mp (mem_latticeVertices.mp hv))).2.symm
    _ = ∑ v ∈ latticeVertices s, ∑ d : Fin 6,
        if d ∈ MinDirections (sectors s v) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_boole]
      congr 1
      ext d
      simp [MinDirections]
    _ = ∑ d : Fin 6, ∑ v ∈ latticeVertices s,
        if d ∈ MinDirections (sectors s v) then 1 else 0 := Finset.sum_comm
    _ = ∑ _ : Fin 6, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one_iff_existsUnique]
      simpa using direction_unique_vertex hs h d
    _ = 6 := by simp

end D5.S3.Geometry.Polygons.Roldan.FourPiece
