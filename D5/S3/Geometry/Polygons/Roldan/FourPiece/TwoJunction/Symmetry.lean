/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/TwoJunction/Symmetry
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The action of hexagon symmetries on interface rays. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.TwoJunction.Incidence

/-! The action of hexagon symmetries on interface rays. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem)
open _root_.D5.S3.Geometry.Polygons.Roldan.YBound
open Set

def symmetryVertex : Symmetry → Vertex → Vertex
  | .swap => fun v => (v.2,v.1)
  | .mirror => fun v => (-v.1-v.2,v.2)
  | .negate => fun v => (-v.1,-v.2)

def symmetryDirection : Symmetry → Fin 6 → Fin 6
  | .swap => ![1,0,5,4,3,2]
  | .mirror => ![3,2,1,0,5,4]
  | .negate => ![3,4,5,0,1,2]

theorem symmetryDirection_involutive (g : Symmetry) :
    Function.Involutive (symmetryDirection g) := by
  intro d
  cases g <;> fin_cases d <;> decide

theorem symmetryDirection_opposite (g : Symmetry) (d : Fin 6) :
    symmetryDirection g (d+3) = symmetryDirection g d+3 := by
  cases g <;> fin_cases d <;> decide

theorem symmetryVertex_add_ray (g : Symmetry) (v : Vertex) (m : ℤ) (d : Fin 6) :
    symmetryVertex g (v + m • ray d) = symmetryVertex g v + m • ray (symmetryDirection g d) := by
  cases g <;> fin_cases d <;>
    apply Prod.ext <;> simp [symmetryVertex,symmetryDirection,ray] <;> ring

theorem symmetryVertex_point (g : Symmetry) (v : Vertex) :
    (symmetryVertex g v).point = g.plane v.point := by
  cases g <;> apply Prod.ext <;> simp [symmetryVertex,Vertex.point,latticePoint,
    Symmetry.plane,Equiv.prodComm]

theorem strict_iff_apex (n : ℤ) (v : Vertex) :
    v.point ∈ (hex n).strict ↔ InteriorApex n v.1 v.2 := by
  simp only [InteriorApex, Vertex.point, latticePoint, Bounds.strict, hex, Set.mem_ofPred_eq]
  norm_cast

theorem symmetryVertex_apex (g : Symmetry) {n : ℤ} {v : Vertex} (hv : InteriorApex n v.1 v.2) :
    InteriorApex n (symmetryVertex g v).1 (symmetryVertex g v).2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hv
  cases g <;> simp only [InteriorApex,symmetryVertex] <;>
    repeat' first | constructor | omega

private theorem symmetryPlane_combo (g : Symmetry) (a b : ℝ) (x y : Plane) :
    g.plane (a • x + b • y) = a • g.plane x + b • g.plane y := by
  cases g <;> apply Prod.ext <;>
    simp [Symmetry.plane,Equiv.prodComm,smul_eq_mul] <;> ring

private theorem symmetryPlane_ray (g : Symmetry) (d : Fin 6) :
    g.plane (ray d).point = (ray (symmetryDirection g d)).point := by
  rw [← symmetryVertex_point]
  cases g <;> fin_cases d <;> rfl

theorem segment_symmetry_mem (g : Symmetry) {x y z : Plane} :
    g.plane z ∈ segment ℝ (g.plane x) (g.plane y) ↔ z ∈ segment ℝ x y := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,h⟩
    exact ⟨a,b,ha,hb,hab,g.plane.injective ((symmetryPlane_combo g a b x y).trans h)⟩
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    exact ⟨a,b,ha,hb,hab,(symmetryPlane_combo g a b x y).symm⟩

theorem symmetry_raySegment_mem (g : Symmetry) (v : Vertex) (d : Fin 6) (z : Plane) :
    g.plane z ∈ raySegment (symmetryVertex g v) (symmetryDirection g d) ↔
      z ∈ raySegment v d := by
  have h := symmetryVertex_add_ray g v 1 d
  simp only [one_zsmul] at h
  change g.plane z ∈ segment ℝ _ _ ↔ z ∈ segment ℝ _ _
  rw [← h, symmetryVertex_point, symmetryVertex_point]
  exact segment_symmetry_mem g

theorem mapped_piece_mem_iff (g : Symmetry) (p : Pieces4) (i : Fin 4) (z : Plane) :
    g.plane z ∈ piece (mapped g p) i ↔ z ∈ piece p i := by
  rw [mapped_piece, Set.mem_image_equiv, Equiv.symm_apply_apply]

theorem mapped_network_mem_iff (g : Symmetry) (p : Pieces4) (z : Plane) :
    g.plane z ∈ InterfaceNetwork (mapped g p) ↔ z ∈ InterfaceNetwork p := by
  simp only [InterfaceNetwork, mem_ofPred_eq, mapped_piece_mem_iff]

theorem mapped_transition_mem_iff {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    (g : Symmetry) (v : Vertex) (d : Fin 6) :
    symmetryDirection g d ∈ transitionRays (mapped g p) (symmetryVertex g v) ↔
      d ∈ transitionRays p v := by
  rw [(hp.mapped g).transition_iff_segment_interface, hp.transition_iff_segment_interface]
  constructor
  · rintro ⟨i,j,hij,hs⟩
    refine ⟨i,j,hij,fun z hz => ?_⟩
    have h := hs ((symmetry_raySegment_mem g v d z).mpr hz)
    exact ⟨(mapped_piece_mem_iff g p i z).mp h.1,(mapped_piece_mem_iff g p j z).mp h.2⟩
  · rintro ⟨i,j,hij,hs⟩
    refine ⟨i,j,hij,?_⟩
    intro z hz
    obtain ⟨y,rfl⟩ := g.plane.surjective z
    have h := hs ((symmetry_raySegment_mem g v d y).mp hz)
    exact ⟨(mapped_piece_mem_iff g p i y).mpr h.1,(mapped_piece_mem_iff g p j y).mpr h.2⟩

theorem mapped_transitionRays {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    (g : Symmetry) (v : Vertex) :
    transitionRays (mapped g p) (symmetryVertex g v) =
      (transitionRays p v).image (symmetryDirection g) := by
  ext d
  obtain ⟨a,rfl⟩ := (symmetryDirection_involutive g).surjective d
  rw [mapped_transition_mem_iff hp]
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨a,h,rfl⟩
  · intro h
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
    exact (symmetryDirection_involutive g).injective he ▸ hb

private theorem symmetry_rayTrace_mem (g : Symmetry) {v : Vertex}
    {S : Finset (Fin 6)} {z : Plane} (hz : z ∈ rayTrace v S) :
    g.plane z ∈ rayTrace (symmetryVertex g v) (S.image (symmetryDirection g)) := by
  obtain ⟨d,hd,t,ht,rfl⟩ := hz
  refine ⟨symmetryDirection g d,Finset.mem_image.mpr ⟨d,hd,rfl⟩,t,ht,?_⟩
  rw [symmetryVertex_point, ← symmetryPlane_ray]
  simpa only [one_smul] using symmetryPlane_combo g 1 t v.point (ray d).point

theorem symmetry_trace_subset (g : Symmetry) {p : Pieces4} {v w : Vertex}
    {S T : Finset (Fin 6)} (h : InterfaceNetwork p ⊆ twoJunctionTrace v w S T) :
    InterfaceNetwork (mapped g p) ⊆ twoJunctionTrace (symmetryVertex g v) (symmetryVertex g w)
      (S.image (symmetryDirection g)) (T.image (symmetryDirection g)) := by
  intro z hz
  obtain ⟨x,rfl⟩ := g.plane.surjective z
  rcases h ((mapped_network_mem_iff g p x).mp hz) with (hx | hx) | hx
  · apply Or.inl ∘ Or.inl
    rw [symmetryVertex_point,symmetryVertex_point]
    exact (segment_symmetry_mem g).mpr hx
  · exact Or.inl (Or.inr (symmetry_rayTrace_mem g hx))
  · exact Or.inr (symmetry_rayTrace_mem g hx)

def orientedVertex (g : List Symmetry) (v : Vertex) : Vertex :=
  g.foldl (fun v g => symmetryVertex g v) v

def orientedDirection (g : List Symmetry) (d : Fin 6) : Fin 6 :=
  g.foldl (fun d g => symmetryDirection g d) d

theorem orientedDirection_injective (g : List Symmetry) :
    Function.Injective (orientedDirection g) := by
  induction g with
  | nil => exact fun _ _ h => h
  | cons s g ih =>
    intro d e h
    exact (symmetryDirection_involutive s).injective (ih h)

theorem orientedDirection_opposite (g : List Symmetry) (d : Fin 6) :
    orientedDirection g (d+3) = orientedDirection g d+3 := by
  induction g generalizing d with
  | nil => rfl
  | cons s g ih =>
    change orientedDirection g (symmetryDirection s (d+3)) =
      orientedDirection g (symmetryDirection s d)+3
    rw [symmetryDirection_opposite,ih]

theorem orientedVertex_add_ray (g : List Symmetry) (v : Vertex) (m : ℤ) (d : Fin 6) :
    orientedVertex g (v + m • ray d) = orientedVertex g v + m • ray (orientedDirection g d) := by
  induction g generalizing v d with
  | nil => rfl
  | cons s g ih =>
    change orientedVertex g (symmetryVertex s (v + m • ray d)) =
      orientedVertex g (symmetryVertex s v) + m • ray (orientedDirection g (symmetryDirection s d))
    rw [symmetryVertex_add_ray,ih]

theorem orientedVertex_apex (g : List Symmetry) {n : ℤ} {v : Vertex} (hv : InteriorApex n v.1 v.2) :
    InteriorApex n (orientedVertex g v).1 (orientedVertex g v).2 := by
  induction g generalizing v with
  | nil => exact hv
  | cons s g ih => exact ih (symmetryVertex_apex s hv)

theorem oriented_transitionRays {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    (g : List Symmetry) (v : Vertex) :
    transitionRays (oriented p g) (orientedVertex g v) =
      (transitionRays p v).image (orientedDirection g) := by
  induction g generalizing p v with
  | nil =>
    change transitionRays p v = Finset.image id (transitionRays p v)
    rw [Finset.image_id]
  | cons s g ih =>
    change transitionRays (oriented (mapped s p) g) (orientedVertex g (symmetryVertex s v)) = _
    rw [ih (hp.mapped s),mapped_transitionRays hp,Finset.image_image]
    rfl

theorem oriented_trace_subset (g : List Symmetry) {p : Pieces4} {v w : Vertex}
    {S T : Finset (Fin 6)} (h : InterfaceNetwork p ⊆ twoJunctionTrace v w S T) :
    InterfaceNetwork (oriented p g) ⊆ twoJunctionTrace (orientedVertex g v) (orientedVertex g w)
      (S.image (orientedDirection g)) (T.image (orientedDirection g)) := by
  induction g generalizing p v w S T with
  | nil =>
    change InterfaceNetwork p ⊆ twoJunctionTrace v w (S.image id) (T.image id)
    simpa only [Finset.image_id] using h
  | cons s g ih =>
    have ht := ih (symmetry_trace_subset s h)
    rw [Finset.image_image,Finset.image_image] at ht
    exact ht

theorem image_erase_direction (g : List Symmetry) (S : Finset (Fin 6)) (d : Fin 6) :
    (S.erase d).image (orientedDirection g) = (S.image (orientedDirection g)).erase
      (orientedDirection g d) := by
  ext a
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨b,⟨hb,hbS⟩,rfl⟩
    exact ⟨fun h => hb (orientedDirection_injective g h),b,hbS,rfl⟩
  · rintro ⟨ha,b,hb,he⟩
    exact ⟨b,⟨fun h => ha (he.symm.trans (congrArg _ h)),hb⟩,he⟩

theorem oriented_yRays (g : List Symmetry) {S : Finset (Fin 6)} (h : YRays S) :
    YRays (S.image (orientedDirection g)) := by
  induction g generalizing S with
  | nil =>
    change YRays (S.image id)
    simpa only [Finset.image_id] using h
  | cons s g ih =>
    have step : YRays (S.image (symmetryDirection s)) := by
      rcases h with h | h <;> rw [h] <;> cases s <;> decide
    have he := ih step
    rw [Finset.image_image] at he
    exact he

def alignDirection (d : Fin 6) : List Symmetry :=
  ![[],[.swap],[.mirror,.swap],[.negate],[.negate,.swap],[.negate,.mirror,.swap]] d

theorem alignedDirection (d : Fin 6) : orientedDirection (alignDirection d) d = 0 := by
  fin_cases d <;> decide

theorem oriented_append (p : Pieces4) (g h : List Symmetry) :
    oriented p (g ++ h) = oriented (oriented p g) h := by
  simp only [oriented,List.foldl_append]

end D5.S3.Geometry.Polygons.Roldan.FourPiece
