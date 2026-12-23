/- GID: D5/S3/Geometry/UnitQuaternions/OctantVertexCensus
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OctantVertexCensus
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: The octant edge-sum subdivision has a closed vertex count and rigid positive-ray representatives. -/

import D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The octant edge-sum vertex count

The child-coordinate maps record barycentric coefficients in the actual integer
basis of the parent fan. A corner dominates one coordinate by the sum of the
other two. The central child satisfies all three triangle inequalities.
The equalities between these regions pick out the very same recursively
subdivided edges on both sides, including their original integer scaling.
-/

namespace D5.S3.Geometry.UnitQuaternions.OctantVertexCensus

open D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame

/-- Ordered leaves after iterating the production split. In particular,
`faces 3 root` is definitionally the production `frame`. -/
def faces : ℕ → Triangle → List Triangle
  | 0, t => [t]
  | n + 1, t => (faces n t).flatMap split

private theorem faces_succ_first (n : ℕ) (t : Triangle) :
    faces (n + 1) t = (split t).flatMap (faces n) := by
  induction n generalizing t with
  | zero => simp [faces]
  | succ n ih =>
    calc
      faces (n + 2) t = ((split t).flatMap (faces n)).flatMap split := by
        rw [faces, ih]
      _ = (split t).flatMap (faces (n + 1)) := by
        rw [List.flatMap_assoc]
        rfl

/-- Every triangle has four ordered children, giving `4 ^ n` leaves. -/
theorem faces_length (n : ℕ) (t : Triangle) : (faces n t).length = 4 ^ n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp [faces_succ_first, split, ih, pow_succ]
    omega

private def points (n : ℕ) (t : Triangle) : Finset Vertex :=
  ((faces n t).flatMap fun s => [s.a, s.b, s.c]).toFinset

private abbrev ea : Vertex := root.a
private abbrev eb : Vertex := root.b
private abbrev ec : Vertex := root.c

private def point (t : Triangle) (v : Vertex) : Vertex :=
  ⟨t.a.x * v.x + t.b.x * v.y + t.c.x * v.z,
    t.a.y * v.x + t.b.y * v.y + t.c.y * v.z,
    t.a.z * v.x + t.b.z * v.y + t.c.z * v.z⟩

private theorem vertex_eq {v w : Vertex} (hx : v.x = w.x)
    (hy : v.y = w.y) (hz : v.z = w.z) : v = w := by
  cases v
  cases w
  simp_all

private theorem point_add (t : Triangle) (v w : Vertex) :
    point t (v.add w) = (point t v).add (point t w) := by
  apply vertex_eq <;> simp [point, Vertex.add] <;> ring

private def mapTriangle (f : Vertex → Vertex) (t : Triangle) : Triangle :=
  ⟨f t.a, f t.b, f t.c⟩

private theorem split_map (t s : Triangle) :
    split (mapTriangle (point t) s) = (split s).map (mapTriangle (point t)) := by
  simp [split, centralChild, mapTriangle, point_add]

private theorem faces_map (t s : Triangle) (n : ℕ) :
    faces n (mapTriangle (point t) s) = (faces n s).map (mapTriangle (point t)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [faces_succ_first, split_map, List.flatMap_map, List.map_flatMap, ih]

private theorem points_map (t : Triangle) (n : ℕ) :
    points n t = (points n root).image (point t) := by
  have hr : mapTriangle (point t) root = t := by
    cases t
    simp [mapTriangle, point, root]
  unfold points
  conv_lhs => rw [← hr, faces_map]
  ext v
  simp only [List.mem_toFinset, Finset.mem_image, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hv⟩
    simp only [mapTriangle, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨s.a, ⟨s, hs, by simp⟩, rfl⟩
    · exact ⟨s.b, ⟨s, hs, by simp⟩, rfl⟩
    · exact ⟨s.c, ⟨s, hs, by simp⟩, rfl⟩
  · rintro ⟨w, ⟨s, hs, hw⟩, rfl⟩
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw <;> subst w <;> simp [mapTriangle]

-- Child maps in the coordinate basis of the root. Each determines a cone
-- by comparing one coordinate with the sum of the other two.
private def cornerA (v : Vertex) : Vertex := ⟨v.x + v.y + v.z, v.y, v.z⟩
private def cornerB (v : Vertex) : Vertex := ⟨v.x, v.x + v.y + v.z, v.z⟩
private def cornerC (v : Vertex) : Vertex := ⟨v.x, v.y, v.x + v.y + v.z⟩
private def center (v : Vertex) : Vertex := ⟨v.x + v.z, v.x + v.y, v.y + v.z⟩

private def ab : Vertex := ea.add eb
private def bc : Vertex := eb.add ec
private def ca : Vertex := ec.add ea


@[simp] private theorem pa (v : Vertex) : point ⟨ea, ab, ca⟩ v = cornerA v := by
  apply vertex_eq <;> simp [point, ea, eb, ec, root, ab, ca, Vertex.add, cornerA]

@[simp] private theorem pb (v : Vertex) : point ⟨ab, eb, bc⟩ v = cornerB v := by
  apply vertex_eq <;> simp [point, ea, eb, ec, root, ab, bc, Vertex.add, cornerB]

@[simp] private theorem pc (v : Vertex) : point ⟨ca, bc, ec⟩ v = cornerC v := by
  apply vertex_eq <;> simp [point, ea, eb, ec, root, bc, ca, Vertex.add, cornerC]

@[simp] private theorem pd (v : Vertex) : point ⟨ab, bc, ca⟩ v = center v := by
  apply vertex_eq <;> simp [point, ea, eb, ec, root, ab, bc, ca, Vertex.add, center]

/-- The finset of actual integer vertices of the depth-`n` octant faces. -/
def verticesAtDepth (n : ℕ) : Finset Vertex := points n root


private theorem mesh_succ (n : ℕ) :
    verticesAtDepth (n + 1) = (((verticesAtDepth n).image cornerA ∪ (verticesAtDepth n).image cornerB) ∪
      (verticesAtDepth n).image cornerC) ∪ (verticesAtDepth n).image center := by
  ext v
  simp only [verticesAtDepth, points, faces_succ_first, (show split root = [⟨ea, ab, ca⟩, ⟨ab, eb, bc⟩, ⟨ca, bc, ec⟩, ⟨ab, bc, ca⟩] from rfl), List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_append, List.toFinset_append, Finset.mem_union]
  change (v ∈ points n ⟨ea, ab, ca⟩ ∨ v ∈ points n ⟨ab, eb, bc⟩ ∨
      v ∈ points n ⟨ca, bc, ec⟩ ∨ v ∈ points n ⟨ab, bc, ca⟩) ↔ _
  rw [points_map ⟨ea, ab, ca⟩ n, points_map ⟨ab, eb, bc⟩ n,
    points_map ⟨ca, bc, ec⟩ n, points_map ⟨ab, bc, ca⟩ n]
  rw [funext pa, funext pb, funext pc, funext pd]
  tauto

private theorem cornerA_injective : Function.Injective cornerA := by
  intro u v h
  have hx := congrArg Vertex.x h
  have hy := congrArg Vertex.y h
  have hz := congrArg Vertex.z h
  simp only [cornerA] at hx hy hz
  exact vertex_eq (by omega) hy hz

private theorem cornerB_injective : Function.Injective cornerB := by
  intro u v h
  have hx := congrArg Vertex.x h
  have hy := congrArg Vertex.y h
  have hz := congrArg Vertex.z h
  simp only [cornerB] at hx hy hz
  exact vertex_eq hx (by omega) hz

private theorem cornerC_injective : Function.Injective cornerC := by
  intro u v h
  have hx := congrArg Vertex.x h
  have hy := congrArg Vertex.y h
  have hz := congrArg Vertex.z h
  simp only [cornerC] at hx hy hz
  exact vertex_eq hx hy (by omega)

private theorem center_injective : Function.Injective center := by
  intro u v h
  have hx := congrArg Vertex.x h
  have hy := congrArg Vertex.y h
  have hz := congrArg Vertex.z h
  simp only [center] at hx hy hz
  exact vertex_eq (by omega) (by omega) (by omega)

private theorem add_comm (v w : Vertex) : v.add w = w.add v := by
  apply vertex_eq <;> simp [Vertex.add, Nat.add_comm]

/-- Edge sums with both endpoints retained at every depth. -/
private def edge : ℕ → Vertex → Vertex → Finset Vertex
  | 0, a, b => {a, b}
  | n + 1, a, b => edge n a (a.add b) ∪ edge n (a.add b) b

private theorem edge_flip (n : ℕ) (a b : Vertex) : edge n a b = edge n b a := by
  induction n generalizing a b with
  | zero => ext; simp [edge, or_comm]
  | succ n ih =>
    simp only [edge]
    rw [add_comm b a, ih a (a.add b), ih (a.add b) b, Finset.union_comm]

private theorem edge_ends (n : ℕ) (a b : Vertex) : a ∈ edge n a b ∧ b ∈ edge n a b := by
  induction n generalizing a b with
  | zero => simp [edge]
  | succ n ih =>
    exact ⟨Finset.mem_union_left _ (ih a (a.add b)).1,
      Finset.mem_union_right _ (ih (a.add b) b).2⟩

private theorem edge_map (f : Vertex → Vertex)
    (hf : ∀ v w, f (v.add w) = (f v).add (f w))
    (n : ℕ) (a b : Vertex) :
    (edge n a b).image f = edge n (f a) (f b) := by
  induction n generalizing a b with
  | zero => simp [edge]
  | succ n ih => simp only [edge, Finset.image_union, ih, hf]

private theorem cornerA_add (v w : Vertex) :
    cornerA (v.add w) = (cornerA v).add (cornerA w) := by rw [← pa, ← pa, ← pa, point_add]

private theorem cornerB_add (v w : Vertex) :
    cornerB (v.add w) = (cornerB v).add (cornerB w) := by rw [← pb, ← pb, ← pb, point_add]

private theorem cornerC_add (v w : Vertex) :
    cornerC (v.add w) = (cornerC v).add (cornerC w) := by rw [← pc, ← pc, ← pc, point_add]

private theorem center_add (v w : Vertex) :
    center (v.add w) = (center v).add (center w) := by rw [← pd, ← pd, ← pd, point_add]

private theorem mesh_ends (n : ℕ) : ea ∈ verticesAtDepth n ∧ eb ∈ verticesAtDepth n ∧ ec ∈ verticesAtDepth n := by
  induction n with
  | zero => simp [(show verticesAtDepth 0 = {ea, eb, ec} from rfl)]
  | succ n ih =>
    rcases ih with ⟨ha, hb, hc⟩
    simp only [mesh_succ, Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem cornerA ha))),
      Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem cornerB hb))),
      Or.inl (Or.inr (Finset.mem_image_of_mem cornerC hc))⟩

private theorem mesh_nonzero (n : ℕ) (v : Vertex) (hv : v ∈ verticesAtDepth n) :
    0 < v.x + v.y + v.z := by
  induction n generalizing v with
  | zero =>
    simp only [(show verticesAtDepth 0 = {ea, eb, ec} from rfl), Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  | succ n ih =>
    simp only [mesh_succ, Finset.mem_union, Finset.mem_image] at hv
    rcases hv with (((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) <;>
      have := ih w hw
    all_goals simp only [cornerA, cornerB, cornerC, center]; omega

private theorem mesh_axes (n : ℕ) (v : Vertex) (hv : v ∈ verticesAtDepth n) :
    (v.y = 0 → v.z = 0 → v = ea) ∧
    (v.x = 0 → v.z = 0 → v = eb) ∧
    (v.x = 0 → v.y = 0 → v = ec) := by
  induction n generalizing v with
  | zero =>
    simp only [(show verticesAtDepth 0 = {ea, eb, ec} from rfl), Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  | succ n ih =>
    simp only [mesh_succ, Finset.mem_union, Finset.mem_image] at hv
    rcases hv with (((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
    all_goals
      have hn := mesh_nonzero n w hw
      obtain ⟨ha, hb, hc⟩ := ih w hw
      refine ⟨?_, ?_, ?_⟩ <;> intro h₁ h₂ <;>
        simp only [cornerA, cornerB, cornerC, center] at h₁ h₂
      all_goals first | omega | (rw [ha h₁ h₂]; rfl) | (rw [hb h₁ h₂]; rfl) | (rw [hc h₁ h₂]; rfl)

private theorem filter_image_of_iff (s : Finset Vertex) (f : Vertex → Vertex)
    (p q : Vertex → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ v ∈ s, p (f v) ↔ q v) :
    (s.image f).filter p = (s.filter q).image f := by
  rw [Finset.filter_image]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact and_congr_right (h v)

private theorem axis_filter (n : ℕ) (p : Vertex → Prop) [DecidablePred p]
    (a : Vertex) (ha : a ∈ verticesAtDepth n) (hp : p a) (h : ∀ v ∈ verticesAtDepth n, p v → v = a) :
    (verticesAtDepth n).filter p = {a} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun hv => h v hv.1 hv.2, fun hv => hv ▸ ⟨ha, hp⟩⟩

private theorem filter_empty (s : Finset Vertex) (p : Vertex → Prop) [DecidablePred p]
    (h : ∀ v ∈ s, ¬ p v) : s.filter p = ∅ := by
  ext v
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
  exact fun hv => h v hv.1 hv.2

private theorem boundary_join {s t : Finset Vertex} {v : Vertex} (hv : v ∈ s) :
    (s ∪ t) ∪ {v} = s ∪ t := by
  ext w
  simp only [Finset.mem_union, Finset.mem_singleton]
  exact ⟨fun h => h.elim id (fun he => he.symm ▸ Or.inl hv), Or.inl⟩

/-- The three outer cuts are exactly the edge-sum meshes on the original edges. -/
private theorem mesh_boundary (n : ℕ) :
    ((verticesAtDepth n).filter fun v => v.x = 0) = edge n eb ec ∧
    ((verticesAtDepth n).filter fun v => v.y = 0) = edge n ea ec ∧
    ((verticesAtDepth n).filter fun v => v.z = 0) = edge n ea eb := by
  induction n with
  | zero =>
    constructor
    · decide
    constructor <;> decide
  | succ n ih =>
    obtain ⟨hx, hy, hz⟩ := ih
    obtain ⟨ha, hb, hc⟩ := mesh_ends n
    have hxA : ((verticesAtDepth n).image cornerA).filter (fun v => v.x = 0) = ∅ := by
      apply filter_empty
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      have := mesh_nonzero n w hw
      simp only [cornerA]
      omega
    have hxB : ((verticesAtDepth n).image cornerB).filter (fun v => v.x = 0) =
        edge n eb bc := by
      rw [filter_image_of_iff _ _ _ (fun v => v.x = 0) (by intros; rfl), hx, edge_map _ cornerB_add]
      rfl
    have hxC : ((verticesAtDepth n).image cornerC).filter (fun v => v.x = 0) =
        edge n bc ec := by
      rw [filter_image_of_iff _ _ _ (fun v => v.x = 0) (by intros; rfl), hx, edge_map _ cornerC_add]
      rfl
    have hxD : ((verticesAtDepth n).image center).filter (fun v => v.x = 0) = {bc} := by
      rw [Finset.filter_image, axis_filter n _ eb hb (by decide) (fun v hv hv' => by
        have axes := mesh_axes n v hv
        have hsum : v.x + v.z = 0 := hv'
        exact axes.2.1 (by omega) (by omega)), Finset.image_singleton]
      rfl
    have hyA : ((verticesAtDepth n).image cornerA).filter (fun v => v.y = 0) =
        edge n ea ca := by
      rw [filter_image_of_iff _ _ _ (fun v => v.y = 0) (by intros; rfl), hy, edge_map _ cornerA_add]
      rfl
    have hyB : ((verticesAtDepth n).image cornerB).filter (fun v => v.y = 0) = ∅ := by
      apply filter_empty
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      have := mesh_nonzero n w hw
      simp only [cornerB]
      omega
    have hyC : ((verticesAtDepth n).image cornerC).filter (fun v => v.y = 0) =
        edge n ca ec := by
      rw [filter_image_of_iff _ _ _ (fun v => v.y = 0) (by intros; rfl), hy, edge_map _ cornerC_add]
      rfl
    have hyD : ((verticesAtDepth n).image center).filter (fun v => v.y = 0) = {ca} := by
      rw [Finset.filter_image, axis_filter n _ ec hc (by decide) (fun v hv hv' => by
        have axes := mesh_axes n v hv
        have hsum : v.x + v.y = 0 := hv'
        exact axes.2.2 (by omega) (by omega)), Finset.image_singleton]
      rfl
    have hzA : ((verticesAtDepth n).image cornerA).filter (fun v => v.z = 0) =
        edge n ea ab := by
      rw [filter_image_of_iff _ _ _ (fun v => v.z = 0) (by intros; rfl), hz, edge_map _ cornerA_add]
      rfl
    have hzB : ((verticesAtDepth n).image cornerB).filter (fun v => v.z = 0) =
        edge n ab eb := by
      rw [filter_image_of_iff _ _ _ (fun v => v.z = 0) (by intros; rfl), hz, edge_map _ cornerB_add]
      rfl
    have hzC : ((verticesAtDepth n).image cornerC).filter (fun v => v.z = 0) = ∅ := by
      apply filter_empty
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      have := mesh_nonzero n w hw
      simp only [cornerC]
      omega
    have hzD : ((verticesAtDepth n).image center).filter (fun v => v.z = 0) = {ab} := by
      rw [Finset.filter_image, axis_filter n _ ea ha (by decide) (fun v hv hv' => by
        have axes := mesh_axes n v hv
        have hsum : v.y + v.z = 0 := hv'
        exact axes.1 (by omega) (by omega)), Finset.image_singleton]
      rfl
    refine ⟨?_, ?_, ?_⟩ <;> rw [mesh_succ] <;> simp only [Finset.filter_union]
    · simp only [hxA, hxB, hxC, hxD, Finset.empty_union]
      rw [boundary_join (edge_ends n eb bc).2]
      rfl
    · simp only [hyA, hyB, hyC, hyD, Finset.union_empty]
      rw [boundary_join (edge_ends n ea ca).2]
      have h : ea.add ec = ca := rfl
      simp only [edge, h]
    · simp only [hzA, hzB, hzC, hzD, Finset.union_empty]
      rw [boundary_join (edge_ends n ea ab).2]
      rfl

/-- Two corner meshes share just their common midpoint. -/
-- Two corner cones share only the ray of their common midpoint.
private theorem interAB (n : ℕ) :
    (verticesAtDepth n).image cornerA ∩ (verticesAtDepth n).image cornerB = {ab} := by
  obtain ⟨ha, hb, hc⟩ := mesh_ends n
  ext v
  simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨w, _, hw⟩⟩
    have hx := congrArg Vertex.x hw
    have hy := congrArg Vertex.y hw
    have hz := congrArg Vertex.z hw
    simp only [cornerA, cornerB] at hx hy hz
    have h := (mesh_axes n u hu).2.1 (by omega) (by omega)
    rw [h]
    rfl
  · rintro rfl
    exact ⟨⟨eb, hb, rfl⟩, ⟨ea, ha, rfl⟩⟩

private theorem interAC (n : ℕ) :
    (verticesAtDepth n).image cornerA ∩ (verticesAtDepth n).image cornerC = {ca} := by
  obtain ⟨ha, hb, hc⟩ := mesh_ends n
  ext v
  simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨w, _, hw⟩⟩
    have hx := congrArg Vertex.x hw
    have hy := congrArg Vertex.y hw
    have hz := congrArg Vertex.z hw
    simp only [cornerA, cornerC] at hx hy hz
    have h := (mesh_axes n u hu).2.2 (by omega) (by omega)
    rw [h]
    rfl
  · rintro rfl
    exact ⟨⟨ec, hc, rfl⟩, ⟨ea, ha, rfl⟩⟩

private theorem interBC (n : ℕ) :
    (verticesAtDepth n).image cornerB ∩ (verticesAtDepth n).image cornerC = {bc} := by
  obtain ⟨ha, hb, hc⟩ := mesh_ends n
  ext v
  simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨w, _, hw⟩⟩
    have hx := congrArg Vertex.x hw
    have hy := congrArg Vertex.y hw
    have hz := congrArg Vertex.z hw
    simp only [cornerB, cornerC] at hx hy hz
    have h := (mesh_axes n u hu).2.2 (by omega) (by omega)
    rw [h]
    rfl
  · rintro rfl
    exact ⟨⟨ec, hc, rfl⟩, ⟨eb, hb, rfl⟩⟩

/-- Both incident children induce the same actual triples on their common edge. -/
-- A corner and the center share the subdivision of a common edge.
private theorem interAD (n : ℕ) :
    (verticesAtDepth n).image cornerA ∩ (verticesAtDepth n).image center = edge n ab ca := by
  obtain ⟨hx, hy, hz⟩ := mesh_boundary n
  have hcorner : ((verticesAtDepth n).filter fun v => v.x = 0).image cornerA =
      edge n ab ca := by
    rw [hx, edge_map _ cornerA_add]
    rfl
  have hcenter : ((verticesAtDepth n).filter fun v => v.y = 0).image center =
      edge n ab ca := by
    rw [hy, edge_map _ center_add]
    rfl
  ext v
  constructor
  · intro h
    obtain ⟨⟨u, hu, rfl⟩, ⟨w, _, hw⟩⟩ :=
      (Finset.mem_inter.mp h).imp Finset.mem_image.mp Finset.mem_image.mp
    have hx' := congrArg Vertex.x hw
    have hy' := congrArg Vertex.y hw
    have hz' := congrArg Vertex.z hw
    simp only [cornerA, center] at hx' hy' hz'
    rw [← hcorner]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, by omega⟩)
  · intro h
    have subset (f : Vertex → Vertex) (p : Vertex → Prop) [DecidablePred p] :
        ((verticesAtDepth n).filter p).image f ⊆ (verticesAtDepth n).image f :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    exact Finset.mem_inter.mpr
      ⟨subset _ _ (hcorner ▸ h), subset _ _ (hcenter ▸ h)⟩

private theorem interBD (n : ℕ) :
    (verticesAtDepth n).image cornerB ∩ (verticesAtDepth n).image center = edge n ab bc := by
  obtain ⟨hx, hy, hz⟩ := mesh_boundary n
  have hcorner : ((verticesAtDepth n).filter fun v => v.y = 0).image cornerB =
      edge n ab bc := by
    rw [hy, edge_map _ cornerB_add]
    rfl
  have hcenter : ((verticesAtDepth n).filter fun v => v.z = 0).image center =
      edge n ab bc := by
    rw [hz, edge_map _ center_add]
    rfl
  ext v
  constructor
  · intro h
    obtain ⟨⟨u, hu, rfl⟩, ⟨w, _, hw⟩⟩ :=
      (Finset.mem_inter.mp h).imp Finset.mem_image.mp Finset.mem_image.mp
    have hx' := congrArg Vertex.x hw
    have hy' := congrArg Vertex.y hw
    have hz' := congrArg Vertex.z hw
    simp only [cornerB, center] at hx' hy' hz'
    rw [← hcorner]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, by omega⟩)
  · intro h
    have subset (f : Vertex → Vertex) (p : Vertex → Prop) [DecidablePred p] :
        ((verticesAtDepth n).filter p).image f ⊆ (verticesAtDepth n).image f :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    exact Finset.mem_inter.mpr
      ⟨subset _ _ (hcorner ▸ h), subset _ _ (hcenter ▸ h)⟩

private theorem interCD (n : ℕ) :
    (verticesAtDepth n).image cornerC ∩ (verticesAtDepth n).image center = edge n ca bc := by
  obtain ⟨hx, hy, hz⟩ := mesh_boundary n
  have hcorner : ((verticesAtDepth n).filter fun v => v.z = 0).image cornerC =
      edge n ca bc := by
    rw [hz, edge_map _ cornerC_add]
    rfl
  have hcenter : ((verticesAtDepth n).filter fun v => v.x = 0).image center =
      edge n ca bc := by
    rw [hx, edge_map _ center_add]
    exact edge_flip n bc ca
  ext v
  constructor
  · intro h
    obtain ⟨⟨u, hu, rfl⟩, ⟨w, _, hw⟩⟩ :=
      (Finset.mem_inter.mp h).imp Finset.mem_image.mp Finset.mem_image.mp
    have hx' := congrArg Vertex.x hw
    have hy' := congrArg Vertex.y hw
    have hz' := congrArg Vertex.z hw
    simp only [cornerC, center] at hx' hy' hz'
    rw [← hcorner]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, by omega⟩)
  · intro h
    have subset (f : Vertex → Vertex) (p : Vertex → Prop) [DecidablePred p] :
        ((verticesAtDepth n).filter p).image f ⊆ (verticesAtDepth n).image f :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    exact Finset.mem_inter.mpr
      ⟨subset _ _ (hcorner ▸ h), subset _ _ (hcenter ▸ h)⟩


private theorem edgeAB_card (n : ℕ) : (edge n ea eb).card = 2 ^ n + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let left := (edge n ea eb).image cornerA
    let right := (edge n ea eb).image cornerB
    have hl : left = edge n ea ab := by
      dsimp [left]
      rw [edge_map _ cornerA_add]
      rfl
    have hr : right = edge n ab eb := by
      dsimp [right]
      rw [edge_map _ cornerB_add]
      rfl
    have hi : left ∩ right = {ab} := by
      apply Finset.Subset.antisymm
      · have hz := (mesh_boundary n).2.2
        have hs : edge n ea eb ⊆ verticesAtDepth n := hz ▸ Finset.filter_subset _ _
        rw [← interAB n]
        exact Finset.inter_subset_inter (Finset.image_subset_image hs) (Finset.image_subset_image hs)
      · rw [hl, hr]
        exact Finset.singleton_subset_iff.mpr
          (Finset.mem_inter.mpr ⟨(edge_ends n ea ab).2, (edge_ends n ab eb).1⟩)
    have h := Finset.card_union_add_card_inter left right
    rw [hi, Finset.card_singleton] at h
    change (left ∪ right).card + 1 = left.card + right.card at h
    have hcl : left.card = (edge n ea eb).card :=
      Finset.card_image_of_injective _ cornerA_injective
    have hcr : right.card = (edge n ea eb).card :=
      Finset.card_image_of_injective _ cornerB_injective
    have hsplit : edge (n + 1) ea eb = left ∪ right := by rw [hl, hr]; rfl
    rw [hsplit, pow_succ]
    omega

private def rotate (v : Vertex) : Vertex := ⟨v.z, v.x, v.y⟩

private theorem rotate_injective : Function.Injective rotate := by
  intro v w h
  exact vertex_eq (congrArg Vertex.y h) (congrArg Vertex.z h) (congrArg Vertex.x h)

private theorem edgeBC_card (n : ℕ) : (edge n eb ec).card = 2 ^ n + 1 := by
  have h := edge_map rotate (fun _ _ => rfl) n ea eb
  change (edge n ea eb).image rotate = edge n eb ec at h
  rw [← h, Finset.card_image_of_injective _ rotate_injective, edgeAB_card]

private theorem edgeAC_card (n : ℕ) : (edge n ea ec).card = 2 ^ n + 1 := by
  have h := edge_map rotate (fun _ _ => rfl) n eb ec
  change (edge n eb ec).image rotate = edge n ec ea at h
  rw [edge_flip n ea ec, ← h, Finset.card_image_of_injective _ rotate_injective, edgeBC_card]

private theorem union_three_card {s t u : Finset Vertex} {p q r : Vertex}
    (hst : s ∩ t = {p}) (hsu : s ∩ u = {q}) (htu : t ∩ u = {r}) (hqr : q ≠ r) :
    ((s ∪ t) ∪ u).card + 3 = s.card + t.card + u.card := by
  have hi : (s ∪ t) ∩ u = {q, r} := by
    rw [Finset.union_inter_distrib_right, hsu, htu]
    ext v
    simp
  have h := Finset.card_union_add_card_inter (s ∪ t) u
  have h' := Finset.card_union_add_card_inter s t
  rw [hi, Finset.card_insert_of_notMem (by simpa using hqr), Finset.card_singleton] at h
  rw [hst, Finset.card_singleton] at h'
  omega

/-- The outer boundary is the union of its three integer edge subdivisions. -/
private def boundary (n : ℕ) : Finset Vertex :=
  ((edge n eb ec ∪ edge n ea ec) ∪ edge n ea eb)

private theorem boundary_card (n : ℕ) : (boundary n).card = 3 * 2 ^ n := by
  obtain ⟨hx, hy, hz⟩ := mesh_boundary n
  have hxy : edge n eb ec ∩ edge n ea ec = {ec} := by
    rw [← hx, ← hy]
    obtain ⟨_, _, hc⟩ := mesh_ends n
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => (mesh_axes n v h.1.1).2.2 h.1.2 h.2.2,
      fun h => h ▸ ⟨⟨hc, rfl⟩, ⟨hc, rfl⟩⟩⟩
  have hxz : edge n eb ec ∩ edge n ea eb = {eb} := by
    rw [← hx, ← hz]
    obtain ⟨_, hb, _⟩ := mesh_ends n
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => (mesh_axes n v h.1.1).2.1 h.1.2 h.2.2,
      fun h => h ▸ ⟨⟨hb, rfl⟩, ⟨hb, rfl⟩⟩⟩
  have hyz : edge n ea ec ∩ edge n ea eb = {ea} := by
    rw [← hy, ← hz]
    obtain ⟨ha, _, _⟩ := mesh_ends n
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => (mesh_axes n v h.1.1).1 h.1.2 h.2.2,
      fun h => h ▸ ⟨⟨ha, rfl⟩, ⟨ha, rfl⟩⟩⟩
  have h := union_three_card hxy hxz hyz (by decide)
  change (boundary n).card + 3 = _ at h
  rw [edgeBC_card, edgeAC_card, edgeAB_card] at h
  omega

-- Add the four child counts and remove the corner overlaps and central boundary.
private theorem mesh_card_step (n : ℕ) :
    (verticesAtDepth (n + 1)).card + 3 + 3 * 2 ^ n = 4 * (verticesAtDepth n).card := by
  let A := (verticesAtDepth n).image cornerA
  let B := (verticesAtDepth n).image cornerB
  let C := (verticesAtDepth n).image cornerC
  let D := (verticesAtDepth n).image center
  have hcorners := union_three_card (interAB n) (interAC n) (interBC n) (by decide)
  change ((A ∪ B) ∪ C).card + 3 = A.card + B.card + C.card at hcorners
  have hcenter : ((A ∪ B) ∪ C) ∩ D = (boundary n).image center := by
    change (((verticesAtDepth n).image cornerA ∪ (verticesAtDepth n).image cornerB) ∪
      (verticesAtDepth n).image cornerC) ∩ (verticesAtDepth n).image center = _
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, interAD, interBD, interCD]
    simp only [boundary, Finset.image_union, edge_map _ center_add]
    change (edge n ab ca ∪ edge n ab bc) ∪ edge n ca bc =
      (edge n bc ca ∪ edge n ab ca) ∪ edge n ab bc
    rw [edge_flip n bc ca]
    ac_rfl
  have hall := Finset.card_union_add_card_inter ((A ∪ B) ∪ C) D
  rw [hcenter, Finset.card_image_of_injective _ center_injective, boundary_card] at hall
  have hA : A.card = (verticesAtDepth n).card := Finset.card_image_of_injective _ cornerA_injective
  have hB : B.card = (verticesAtDepth n).card := Finset.card_image_of_injective _ cornerB_injective
  have hC : C.card = (verticesAtDepth n).card := Finset.card_image_of_injective _ cornerC_injective
  have hD : D.card = (verticesAtDepth n).card := Finset.card_image_of_injective _ center_injective
  rw [mesh_succ]
  change (((A ∪ B) ∪ C) ∪ D).card + 3 + 3 * 2 ^ n = _
  omega

private theorem mesh_card_twice (n : ℕ) :
    2 * (verticesAtDepth n).card = (2 ^ n + 1) * (2 ^ n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := mesh_card_step n
    have hpoly (x : ℕ) : (x * 2 + 1) * (x * 2 + 2) + 6 + 6 * x =
        4 * ((x + 1) * (x + 2)) := by ring
    have hpoly' := hpoly (2 ^ n)
    rw [pow_succ]
    omega

/-- The number of distinct actual integer triples at arbitrary depth. -/
theorem verticesAtDepth_card (n : ℕ) :
    (verticesAtDepth n).card = (2 ^ n + 1) * (2 ^ n + 2) / 2 := by
  have h := mesh_card_twice n
  omega

private def scale (k : ℕ) (v : Vertex) : Vertex := ⟨k * v.x, k * v.y, k * v.z⟩

/-- Positive rational proportionality, expressed with positive integer multipliers. -/
def SamePositiveRay (u v : Vertex) : Prop :=
  ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ scale k u = scale l v

private theorem scaled_zero {k x : ℕ} (hk : 0 < k) (h : k * x = 0) : x = 0 :=
  (Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt hk)

private theorem scaleA (k : ℕ) (v : Vertex) : scale k (cornerA v) = cornerA (scale k v) := by
  apply vertex_eq <;> simp [scale, cornerA, Nat.mul_add]

private theorem scaleB (k : ℕ) (v : Vertex) : scale k (cornerB v) = cornerB (scale k v) := by
  apply vertex_eq <;> simp [scale, cornerB, Nat.mul_add]

private theorem scaleC (k : ℕ) (v : Vertex) : scale k (cornerC v) = cornerC (scale k v) := by
  apply vertex_eq <;> simp [scale, cornerC, Nat.mul_add]

private theorem scaleD (k : ℕ) (v : Vertex) : scale k (center v) = center (scale k v) := by
  apply vertex_eq <;> simp [scale, center, Nat.mul_add]

private theorem sameRay_pullback {f : Vertex → Vertex} (hf : Function.Injective f)
    (hscale : ∀ k v, scale k (f v) = f (scale k v)) {u v : Vertex}
    (h : SamePositiveRay (f u) (f v)) : SamePositiveRay u v := by
  obtain ⟨k, l, hk, hl, h⟩ := h
  exact ⟨k, l, hk, hl, hf (by simpa only [hscale] using h)⟩

private theorem sameRay_symm {u v : Vertex} (h : SamePositiveRay u v) : SamePositiveRay v u := by
  obtain ⟨k, l, hk, hl, h⟩ := h
  exact ⟨l, k, hl, hk, h.symm⟩

-- Positive scaling preserves a common cone boundary. Glue the corner triple
-- into the central mesh before using the induction hypothesis there.
private theorem sameRay_corner_center {n : ℕ} {f : Vertex → Vertex}
    (hs : ∀ k v, scale k (f v) = f (scale k v))
    (p : Vertex → Prop) [DecidablePred p]
    (hcut : ∀ k u w, 0 < k → f (scale k u) = center w → p u)
    (hglue : ((verticesAtDepth n).filter p).image f ⊆ (verticesAtDepth n).image center)
    (ih : ∀ u v, u ∈ verticesAtDepth n → v ∈ verticesAtDepth n → SamePositiveRay u v → u = v)
    {u w : Vertex} (hu : u ∈ verticesAtDepth n) (hw : w ∈ verticesAtDepth n) (h : SamePositiveRay (f u) (center w)) :
    f u = center w := by
  have hp : p u := by
    obtain ⟨k, l, hk, _, he⟩ := h
    rw [hs, scaleD] at he
    exact hcut k u (scale l w) hk he
  obtain ⟨v, hv, he⟩ := Finset.mem_image.mp
    (hglue (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hp⟩)))
  rw [← he] at h ⊢
  exact congrArg center (ih v w hv hw (sameRay_pullback center_injective scaleD h))

private theorem sameRayAB {n : ℕ} {u v : Vertex} (hu : u ∈ verticesAtDepth n) (hv : v ∈ verticesAtDepth n)
    (h : SamePositiveRay (cornerA u) (cornerB v)) : cornerA u = cornerB v := by
  obtain ⟨k, l, hk, hl, h⟩ := h
  rw [scaleA, scaleB] at h
  have hx := congrArg Vertex.x h
  have hy := congrArg Vertex.y h
  have hz := congrArg Vertex.z h
  simp only [cornerA, cornerB] at hx hy hz
  have hx : (scale k u).x = 0 := by omega
  have hz : (scale k u).z = 0 := by omega
  have hy' : (scale l v).y = 0 := by omega
  have hz' : (scale l v).z = 0 := by omega
  have hu' := (mesh_axes n u hu).2.1 (scaled_zero hk hx) (scaled_zero hk hz)
  have hv' := (mesh_axes n v hv).1 (scaled_zero hl hy') (scaled_zero hl hz')
  rw [hu', hv']
  rfl

private theorem sameRayAC {n : ℕ} {u v : Vertex} (hu : u ∈ verticesAtDepth n) (hv : v ∈ verticesAtDepth n)
    (h : SamePositiveRay (cornerA u) (cornerC v)) : cornerA u = cornerC v := by
  obtain ⟨k, l, hk, hl, h⟩ := h
  rw [scaleA, scaleC] at h
  have hx := congrArg Vertex.x h
  have hy := congrArg Vertex.y h
  have hz := congrArg Vertex.z h
  simp only [cornerA, cornerC] at hx hy hz
  have hx : (scale k u).x = 0 := by omega
  have hy : (scale k u).y = 0 := by omega
  have hy' : (scale l v).y = 0 := by omega
  have hz' : (scale l v).z = 0 := by omega
  have hu' := (mesh_axes n u hu).2.2 (scaled_zero hk hx) (scaled_zero hk hy)
  have hv' := (mesh_axes n v hv).1 (scaled_zero hl hy') (scaled_zero hl hz')
  rw [hu', hv']
  rfl

private theorem sameRayBC {n : ℕ} {u v : Vertex} (hu : u ∈ verticesAtDepth n) (hv : v ∈ verticesAtDepth n)
    (h : SamePositiveRay (cornerB u) (cornerC v)) : cornerB u = cornerC v := by
  obtain ⟨k, l, hk, hl, h⟩ := h
  rw [scaleB, scaleC] at h
  have hx := congrArg Vertex.x h
  have hy := congrArg Vertex.y h
  have hz := congrArg Vertex.z h
  simp only [cornerB, cornerC] at hx hy hz
  have hx : (scale k u).x = 0 := by omega
  have hy : (scale k u).y = 0 := by omega
  have hx' : (scale l v).x = 0 := by omega
  have hz' : (scale l v).z = 0 := by omega
  have hu' := (mesh_axes n u hu).2.2 (scaled_zero hk hx) (scaled_zero hk hy)
  have hv' := (mesh_axes n v hv).2.1 (scaled_zero hl hx') (scaled_zero hl hz')
  rw [hu', hv']
  rfl

private theorem sameRayAD {n : ℕ} {u w : Vertex} (hu : u ∈ verticesAtDepth n) (hw : w ∈ verticesAtDepth n)
    (ih : ∀ u v, u ∈ verticesAtDepth n → v ∈ verticesAtDepth n → SamePositiveRay u v → u = v)
    (h : SamePositiveRay (cornerA u) (center w)) : cornerA u = center w := by
  refine sameRay_corner_center scaleA (fun v => v.x = 0) ?_ ?_ ih hu hw h
  · intro k v s hk he
    have hx := congrArg Vertex.x he
    have hy := congrArg Vertex.y he
    have hz := congrArg Vertex.z he
    simp only [cornerA, center] at hx hy hz
    have hzero : (scale k v).x = 0 := by omega
    exact scaled_zero hk hzero
  · rw [(mesh_boundary n).1, edge_map _ cornerA_add]
    change edge n ab ca ⊆ (verticesAtDepth n).image center
    rw [← interAD n]
    exact Finset.inter_subset_right

private theorem sameRayBD {n : ℕ} {u w : Vertex} (hu : u ∈ verticesAtDepth n) (hw : w ∈ verticesAtDepth n)
    (ih : ∀ u v, u ∈ verticesAtDepth n → v ∈ verticesAtDepth n → SamePositiveRay u v → u = v)
    (h : SamePositiveRay (cornerB u) (center w)) : cornerB u = center w := by
  refine sameRay_corner_center scaleB (fun v => v.y = 0) ?_ ?_ ih hu hw h
  · intro k v s hk he
    have hx := congrArg Vertex.x he
    have hy := congrArg Vertex.y he
    have hz := congrArg Vertex.z he
    simp only [cornerB, center] at hx hy hz
    have hzero : (scale k v).y = 0 := by omega
    exact scaled_zero hk hzero
  · rw [(mesh_boundary n).2.1, edge_map _ cornerB_add]
    change edge n ab bc ⊆ (verticesAtDepth n).image center
    rw [← interBD n]
    exact Finset.inter_subset_right

private theorem sameRayCD {n : ℕ} {u w : Vertex} (hu : u ∈ verticesAtDepth n) (hw : w ∈ verticesAtDepth n)
    (ih : ∀ u v, u ∈ verticesAtDepth n → v ∈ verticesAtDepth n → SamePositiveRay u v → u = v)
    (h : SamePositiveRay (cornerC u) (center w)) : cornerC u = center w := by
  refine sameRay_corner_center scaleC (fun v => v.z = 0) ?_ ?_ ih hu hw h
  · intro k v s hk he
    have hx := congrArg Vertex.x he
    have hy := congrArg Vertex.y he
    have hz := congrArg Vertex.z he
    simp only [cornerC, center] at hx hy hz
    have hzero : (scale k v).z = 0 := by omega
    exact scaled_zero hk hzero
  · rw [(mesh_boundary n).2.2, edge_map _ cornerC_add]
    change edge n ca bc ⊆ (verticesAtDepth n).image center
    rw [← interCD n]
    exact Finset.inter_subset_right

/-- Every ray represented in the depth-`n` fan has exactly one triple there. -/
private theorem mesh_ray_unique (n : ℕ) (u v : Vertex) (hu : u ∈ verticesAtDepth n) (hv : v ∈ verticesAtDepth n)
    (h : SamePositiveRay u v) : u = v := by
  induction n generalizing u v with
  | zero =>
    simp only [(show verticesAtDepth 0 = {ea, eb, ec} from rfl), Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | rfl | (
      obtain ⟨k, l, hk, hl, he⟩ := h
      have hx := congrArg Vertex.x he
      have hy := congrArg Vertex.y he
      have hz := congrArg Vertex.z he
      simp [scale, ea, eb, ec, root] at hx hy hz
      omega)
  | succ n ih =>
    simp only [mesh_succ, Finset.mem_union, Finset.mem_image] at hu hv
    rcases hu with (((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) <;>
      rcases hv with (((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩)
    · exact congrArg cornerA (ih u v hu hv (sameRay_pullback cornerA_injective scaleA h))
    · exact sameRayAB hu hv h
    · exact sameRayAC hu hv h
    · exact sameRayAD hu hv ih h
    · exact (sameRayAB hv hu (sameRay_symm h)).symm
    · exact congrArg cornerB (ih u v hu hv (sameRay_pullback cornerB_injective scaleB h))
    · exact sameRayBC hu hv h
    · exact sameRayBD hu hv ih h
    · exact (sameRayAC hv hu (sameRay_symm h)).symm
    · exact (sameRayBC hv hu (sameRay_symm h)).symm
    · exact congrArg cornerC (ih u v hu hv (sameRay_pullback cornerC_injective scaleC h))
    · exact sameRayCD hu hv ih h
    · exact (sameRayAD hv hu ih (sameRay_symm h)).symm
    · exact (sameRayBD hv hu ih (sameRay_symm h)).symm
    · exact (sameRayCD hv hu ih (sameRay_symm h)).symm
    · exact congrArg center (ih u v hu hv (sameRay_pullback center_injective scaleD h))

private theorem mesh_subset_succ (n : ℕ) : verticesAtDepth n ⊆ verticesAtDepth (n + 1) := by
  intro v hv
  simp only [verticesAtDepth, points, List.mem_toFinset, List.mem_flatMap] at hv ⊢
  obtain ⟨t, ht, hv⟩ := hv
  simp only [faces, List.mem_flatMap]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨⟨t.a, (centralChild t).a, (centralChild t).c⟩, ⟨t, ht, by simp [split]⟩, by simp⟩
  · exact ⟨⟨(centralChild t).a, t.b, (centralChild t).b⟩, ⟨t, ht, by simp [split]⟩, by simp⟩
  · exact ⟨⟨(centralChild t).c, (centralChild t).b, t.c⟩, ⟨t, ht, by simp [split]⟩, by simp⟩

private theorem mesh_mono {m n : ℕ} (h : m ≤ n) : verticesAtDepth m ⊆ verticesAtDepth n := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih => exact ih.trans (mesh_subset_succ k)

/-- A ray keeps its integer representative even when compared across different depths. -/
theorem positive_ray_representative_unique {m n : ℕ} {u v : Vertex}
    (hu : u ∈ verticesAtDepth m) (hv : v ∈ verticesAtDepth n) (h : SamePositiveRay u v) : u = v :=
  mesh_ray_unique (max m n) u v
    (mesh_mono (Nat.le_max_left ..) hu) (mesh_mono (Nat.le_max_right ..) hv) h

-- At least one coordinate is even and at least one is odd.
private theorem mesh_mixed_parity (n : ℕ) (v : Vertex) (hv : v ∈ verticesAtDepth n) :
    ¬ (v.x % 2 = v.y % 2 ∧ v.y % 2 = v.z % 2) := by
  induction n generalizing v with
  | zero =>
    simp only [(show verticesAtDepth 0 = {ea, eb, ec} from rfl), Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  | succ n ih =>
    simp only [mesh_succ, Finset.mem_union, Finset.mem_image] at hv
    rcases hv with (((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
    all_goals
      have h := ih w hw
      simp only [cornerA, cornerB, cornerC, center]
      omega

-- Adding two central coordinates and subtracting the third recovers twice an input.
private theorem dvd_of_center_sums {p a b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hab : p ∣ a + b) (hac : p ∣ a + c) (hbc : p ∣ b + c) : p ∣ a := by
  have h : p ∣ 2 * a := by
    rw [show 2 * a = (a + b) + (a + c) - (b + c) by omega]
    exact Nat.dvd_sub (Nat.dvd_add hab hac) hbc
  exact (hp.dvd_mul.mp h).resolve_left fun h₂ =>
    hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h₂)

private theorem mesh_no_common_prime (p : ℕ) (hp : p.Prime) (n : ℕ)
    (v : Vertex) (hv : v ∈ verticesAtDepth n) :
    p ∣ v.x → p ∣ v.y → p ∣ v.z → False := by
  induction n generalizing v with
  | zero =>
    simp only [(show verticesAtDepth 0 = {ea, eb, ec} from rfl), Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · intro hx _ _
      exact hp.ne_one (Nat.dvd_one.mp hx)
    · intro _ hy _
      exact hp.ne_one (Nat.dvd_one.mp hy)
    · intro _ _ hz
      exact hp.ne_one (Nat.dvd_one.mp hz)
  | succ n ih =>
    simp only [mesh_succ, Finset.mem_union, Finset.mem_image] at hv
    rcases hv with (((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
    all_goals simp only [cornerA, cornerB, cornerC, center]
    · intro hx hy hz
      exact ih w hw ((Nat.dvd_add_iff_left hy).mpr ((Nat.dvd_add_iff_left hz).mpr hx)) hy hz
    · intro hx hy hz
      exact ih w hw hx ((Nat.dvd_add_iff_right hx).mpr ((Nat.dvd_add_iff_left hz).mpr hy)) hz
    · intro hx hy hz
      exact ih w hw hx hy ((Nat.dvd_add_iff_right (Nat.dvd_add hx hy)).mpr hz)
    · intro hx hy hz
      have hp2 : p ≠ 2 := by
        rintro rfl
        have hparity := mesh_mixed_parity n w hw
        simp only [Nat.dvd_iff_mod_eq_zero] at hx hy hz
        omega
      refine ih w hw (dvd_of_center_sums hp hp2 hy hx hz) ?_ ?_
      · exact dvd_of_center_sums hp hp2 (by simpa [Nat.add_comm] using hy) hz hx
      · exact dvd_of_center_sums hp hp2 (by simpa [Nat.add_comm] using hx)
          (by simpa [Nat.add_comm] using hz) hy

/-- Every natural number dividing all three coordinates of a generated vertex is one. -/
theorem verticesAtDepth_primitive (n : ℕ) (v : Vertex) (hv : v ∈ verticesAtDepth n)
    (d : ℕ) (hx : d ∣ v.x) (hy : d ∣ v.y) (hz : d ∣ v.z) : d = 1 := by
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  exact mesh_no_common_prime p hp n v hv (hpd.trans hx) (hpd.trans hy) (hpd.trans hz)

end D5.S3.Geometry.UnitQuaternions.OctantVertexCensus
