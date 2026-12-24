/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Network/Sectors
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The six lattice sectors incident at a vertex. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Pinwheel

/-! The six lattice sectors incident at a vertex. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (center_mem_iff)
open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces (latticePoint)
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification (mem_real)
open Set

abbrev Vertex := ℤ × ℤ

def Vertex.point (v : Vertex) : Plane := latticePoint v.1 v.2

def ray (i : Fin 6) : Vertex :=
  ![(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)] i

def sectorCell (v : Vertex) (i : Fin 6) : Cell :=
  Lattice.incidentCell v.1 v.2 i

def sectors (s : Finset Cell) (v : Vertex) : Finset (Fin 6) :=
  Finset.univ.filter fun i => sectorCell v i ∈ s

@[simp] theorem mem_sectors {s : Finset Cell} {v : Vertex} {i : Fin 6} :
    i ∈ sectors s v ↔ sectorCell v i ∈ s := by simp [sectors]

def cellVertices (c : Cell) : Finset Vertex :=
  if c.upper then {(c.x+1,c.y), (c.x,c.y+1), (c.x+1,c.y+1)}
  else {(c.x,c.y), (c.x+1,c.y), (c.x,c.y+1)}

theorem vertex_mem_region_iff (v : Vertex) (c : Cell) :
    v.point ∈ c.region ↔ v ∈ cellVertices c := by
  rcases v with ⟨x,y⟩
  rcases c with ⟨a,b,upper⟩
  cases upper <;>
    simp [Vertex.point, latticePoint, Cell.region, Cell.bounds, Cell.bit, Bounds.region,
      between, cellVertices, Prod.ext_iff] <;> exact_mod_cast (by omega)

theorem vertices_sectorCell (v : Vertex) (i : Fin 6) :
    cellVertices (sectorCell v i) = {v, v + ray i, v + ray (i+1)} := by
  rcases v with ⟨x,y⟩
  fin_cases i <;> ext ⟨a,b⟩ <;>
    simp [ray, sectorCell, Lattice.incidentCell, cellVertices, Prod.ext_iff, Fin.reduceAdd] <;> omega

theorem sectorCell_injective (v : Vertex) : Function.Injective (sectorCell v) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [sectorCell, Lattice.incidentCell, Cell.mk.injEq] at h ⊢ <;> omega

theorem vertex_mem_region_iff_sector (v : Vertex) (c : Cell) :
    v.point ∈ c.region ↔ ∃ i, c = sectorCell v i := by
  rw [vertex_mem_region_iff]
  constructor
  · rcases v with ⟨x,y⟩
    rcases c with ⟨a,b,upper⟩
    cases upper
    · simp [cellVertices, Prod.ext_iff]
      rintro (⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩)
      · exact ⟨0, by simp [sectorCell, Lattice.incidentCell, hx, hy]⟩
      · exact ⟨2, by simp [sectorCell, Lattice.incidentCell, Cell.mk.injEq]; omega⟩
      · exact ⟨4, by simp [sectorCell, Lattice.incidentCell, Cell.mk.injEq]; omega⟩
    · simp [cellVertices, Prod.ext_iff]
      rintro (⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩)
      · exact ⟨1, by simp [sectorCell, Lattice.incidentCell, Cell.mk.injEq]; omega⟩
      · exact ⟨5, by simp [sectorCell, Lattice.incidentCell, Cell.mk.injEq]; omega⟩
      · exact ⟨3, by simp [sectorCell, Lattice.incidentCell, Cell.mk.injEq]; omega⟩
  · rintro ⟨i,rfl⟩
    simp [vertices_sectorCell]

theorem vertex_mem_realization_iff (s : Finset Cell) (v : Vertex) :
    v.point ∈ realization s ↔ (sectors s v).Nonempty := by
  simp only [mem_real, vertex_mem_region_iff_sector, Finset.Nonempty, mem_sectors]
  constructor
  · rintro ⟨c,hc,i,rfl⟩
    exact ⟨i,hc⟩
  · rintro ⟨i,hi⟩
    exact ⟨sectorCell v i, hi, i, rfl⟩

private theorem center_as_average (v : Vertex) (i : Fin 6) :
    (sectorCell v i).center =
      (1/3 : ℝ) • v.point + (1/3 : ℝ) • (v + ray i).point +
      (1/3 : ℝ) • (v + ray (i+1)).point := by
  rcases v with ⟨x,y⟩
  fin_cases i <;> apply Prod.ext <;>
    norm_num [sectorCell, Lattice.incidentCell, Cell.center, Cell.bit, Vertex.point, latticePoint,
      ray, Fin.reduceAdd] <;> ring

private theorem center_as_ray_combo (v : Vertex) (i : Fin 6) :
    (sectorCell v i).center =
      (2/3 : ℝ) • (v + ray i).point + (1/3 : ℝ) • (v + ray (i+2)).point ∧
    (sectorCell v (i+1)).center =
      (1/3 : ℝ) • (v + ray i).point + (2/3 : ℝ) • (v + ray (i+2)).point := by
  rcases v with ⟨x,y⟩
  fin_cases i <;> constructor <;> apply Prod.ext <;>
    norm_num [sectorCell, Lattice.incidentCell, Cell.center, Cell.bit, Vertex.point, latticePoint,
      ray, Fin.reduceAdd] <;> ring

def occupiedRay (S : Finset (Fin 6)) (i : Fin 6) : Prop :=
  i ∈ S ∨ i-1 ∈ S

instance (S : Finset (Fin 6)) (i : Fin 6) : Decidable (occupiedRay S i) := by
  unfold occupiedRay
  infer_instance

theorem occupiedRay_mem {s : Finset Cell} {v : Vertex} {i : Fin 6}
    (h : occupiedRay (sectors s v) i) : (v + ray i).point ∈ realization s := by
  rcases h with h | h
  · exact mem_real.mpr ⟨_, mem_sectors.mp h,
      (vertex_mem_region_iff _ _).mpr (by simp [vertices_sectorCell])⟩
  · exact mem_real.mpr ⟨_, mem_sectors.mp h,
      (vertex_mem_region_iff _ _).mpr (by
        rw [vertices_sectorCell, sub_add_cancel]
        simp)⟩

def SectorClosed (S : Finset (Fin 6)) : Prop :=
  ∀ i : Fin 6,
    (occupiedRay S i → occupiedRay S (i+1) → i ∈ S) ∧
    (occupiedRay S i → occupiedRay S (i+2) → i ∈ S ∧ i+1 ∈ S)

theorem sectors_closed {s : Finset Cell} (h : Convex ℝ (realization s)) (v : Vertex) :
    SectorClosed (sectors s v) := by
  intro i
  constructor
  · intro ha hb
    rw [mem_sectors, ← center_mem_iff, center_as_average]
    have hv : v.point ∈ realization s := (vertex_mem_realization_iff s v).mpr
      (by rcases ha with h | h <;> exact ⟨_,h⟩)
    have hmid := h (occupiedRay_mem ha) (occupiedRay_mem hb)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ)+1/2=1 by norm_num)
    have hc := h hv hmid (show (0 : ℝ) ≤ 1/3 by norm_num)
      (show (0 : ℝ) ≤ 2/3 by norm_num) (show (1/3:ℝ)+2/3=1 by norm_num)
    convert hc using 1
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring
  · intro ha hb
    simp only [mem_sectors, ← center_mem_iff]
    rw [(center_as_ray_combo v i).1, (center_as_ray_combo v i).2]
    refine ⟨h (occupiedRay_mem ha) (occupiedRay_mem hb) ?_ ?_ ?_,
      h (occupiedRay_mem ha) (occupiedRay_mem hb) ?_ ?_ ?_⟩ <;> norm_num

end D5.S3.Geometry.Polygons.Roldan.FourPiece
