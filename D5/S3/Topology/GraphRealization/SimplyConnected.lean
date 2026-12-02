/- GID: D5/S3/Topology/GraphRealization/SimplyConnected
   generality: G
   mirror-B: D5/B/S3/Topology/GraphRealization/SimplyConnected
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite graph realization maps nullhomotopically to a simply connected space. -/

import D5.S3.Geometry.FiniteVertexCylinder
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.Set.UnionLift
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Subpath

/-!
# Homotopies out of finite graph realizations
-/

namespace D5.S3.Topology.GraphRealization.SimplyConnected

open D5.S3.Geometry
open FiniteConeCollapse (faceSimplex realization_mem_iff)
open FiniteVertexCylinder (Space vertexPoint)
open Set
open scoped BigOperators ContinuousMap unitInterval

set_option autoImplicit false

noncomputable section

variable {Y : Type*} [TopologicalSpace Y]

private def secondTime (t : I) : I :=
  projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)

private theorem secondTime_of_le {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    secondTime t = 0 :=
  projIcc_of_le_left zero_le_one (by linarith)

private theorem secondTime_value (t : I) (ht : 1 / 2 ≤ (t : ℝ)) :
    (secondTime t : ℝ) = 2 * (t : ℝ) - 1 := by
  change (projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) : ℝ) = _
  rw [projIcc_of_mem zero_le_one (show 2 * (t : ℝ) - 1 ∈ Icc 0 1 from
    ⟨by linarith, by linarith [t.property.2]⟩)]

@[simp] private theorem secondTime_zero : secondTime 0 = 0 :=
  secondTime_of_le (by norm_num)

@[simp] private theorem secondTime_one : secondTime 1 = 1 := by
  apply Subtype.ext
  rw [secondTime_value]
  · norm_num
  · norm_num

variable {a b y : Y}

/-- The remaining part of the first vertex path followed by the reverse
of the remaining part of the second vertex path. -/
private def tailPath (p : Path a y) (q : Path b y) (t : I) : Path (p t) (q t) :=
  ((p.subpath t 1).cast rfl p.target.symm).trans ((q.subpath 1 t).cast q.target.symm rfl)

private theorem continuous_tailPath (p : Path a y) (q : Path b y) :
    Continuous (fun z : I × I => tailPath p q z.1 z.2) := by
  refine Path.trans_continuous_family
    (fun t => (p.subpath t 1).cast rfl p.target.symm) ?_
    (fun t => (q.subpath 1 t).cast q.target.symm rfl) ?_
  · exact p.subpath_continuous_family.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  · exact q.subpath_continuous_family.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))

private theorem tailPath_one (p : Path a y) (q : Path b y) (s : I) :
    tailPath p q 1 s = y := by
  change ((p.subpath 1 1).cast rfl p.target.symm).trans
    ((q.subpath 1 1).cast q.target.symm rfl) s = y
  rw [Path.trans_apply]
  split_ifs <;> simp [Path.cast]

/-- Fill an edge cylinder with prescribed vertex paths, run at double speed
during the second half. The first half fixes the vertices while homotoping
the edge to the concatenation through the prescribed target. -/
private theorem exists_edgeHomotopy [SimplyConnectedSpace Y]
    (e : Path a b) (p : Path a y) (q : Path b y) :
    ∃ H : C(I × I, Y),
      (∀ s, H (0, s) = e s) ∧ (∀ s, H (1, s) = y) ∧
      (∀ t, H (t, 0) = p (secondTime t)) ∧
      (∀ t, H (t, 1) = q (secondTime t)) := by
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic e
    ((tailPath p q 0).cast p.source.symm q.source.symm)
  let G : ContinuousMap.Homotopy
      ((tailPath p q 0).cast p.source.symm q.source.symm).toContinuousMap
      (ContinuousMap.const I y) :=
    { toFun := fun z => tailPath p q z.1 z.2
      continuous_toFun := continuous_tailPath p q
      map_zero_left := fun _ => rfl
      map_one_left := tailPath_one p q }
  let H := F.toHomotopy.trans G
  refine ⟨H.toContinuousMap, H.apply_zero, H.apply_one, ?_, ?_⟩
  · intro t
    change H (t, 0) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with ht
    · rw [secondTime_of_le ht]
      exact (F.source _).trans p.source.symm
    · have he : (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.mp ht).le, t.property.2⟩⟩ : I) = secondTime t :=
        Subtype.ext (secondTime_value t (not_le.mp ht).le).symm
      rw [he]
      exact (tailPath p q (secondTime t)).source
  · intro t
    change H (t, 1) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with ht
    · rw [secondTime_of_le ht]
      exact (F.target _).trans q.source.symm
    · have he : (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.mp ht).le, t.property.2⟩⟩ : I) = secondTime t :=
        Subtype.ext (secondTime_value t (not_le.mp ht).le).symm
      rw [he]
      exact (tailPath p q (secondTime t)).target

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {M : PreAbstractSimplicialComplex V}

private abbrev Vertex (M : PreAbstractSimplicialComplex V) :=
  {v : V // ({v} : Finset V) ∈ M}

private abbrev Face (M : PreAbstractSimplicialComplex V) :=
  {s : Finset V // s ∈ M}

private def faceVertex {s : Finset V} (hs : s ∈ M) {v : V} (hv : v ∈ s) : Vertex M :=
  ⟨v, (M.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)⟩

private def point (v : Vertex M) : Space M := vertexPoint M v.val v.property

omit [DecidableEq V] in
private theorem sum_eq_one_on {s : Finset V} {x : V → ℝ} (hx : x ∈ faceSimplex s) :
    ∑ v ∈ s, x v = 1 :=
  (Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => hx.2.2 v hv)).trans hx.2.1

private theorem eq_vertex_of_mem_singleton {v : Vertex M} {x : Space M}
    (hx : x.val ∈ faceSimplex {v.val}) : x = point v := by
  have hv : x.val v.val = 1 := by simpa using sum_eq_one_on hx
  apply Subtype.ext
  funext w
  change x.val w = (Pi.single v.val (1 : ℝ) : V → ℝ) w
  by_cases hw : w = v.val
  · subst w
    simpa using hv
  · rw [hx.2.2 w (by simpa using hw)]
    simp [hw]

private def coord (x : Space M) (v : V) : I :=
  ⟨x.val v, by
    obtain ⟨s, _, hx⟩ := (realization_mem_iff M x.val).mp x.property
    refine ⟨hx.1 v, ?_⟩
    rw [← hx.2.1]
    exact Finset.single_le_sum (fun w _ => hx.1 w) (Finset.mem_univ v)⟩

private theorem continuous_coord (v : V) : Continuous (fun x : Space M => coord x v) :=
  (continuous_apply v |>.comp continuous_subtype_val).subtype_mk _

private def edgePoint {u v : V} (huv : u ≠ v) (hs : ({u, v} : Finset V) ∈ M)
    (s : I) : Space M :=
  ⟨fun w => if w = u then 1 - (s : ℝ) else if w = v then (s : ℝ) else 0, by
    apply (realization_mem_iff M _).mpr
    refine ⟨{u, v}, hs, ?_, ?_, ?_⟩
    · intro w
      change 0 ≤ (if w = u then 1 - (s : ℝ) else if w = v then (s : ℝ) else 0)
      split_ifs
      · exact sub_nonneg.mpr s.property.2
      · exact s.property.1
      · exact le_rfl
    · rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V))
        (fun w _ hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          simp [hw.1, hw.2]), Finset.sum_pair huv]
      simp [Ne.symm huv]
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]⟩

private theorem continuous_edgePoint {u v : V} (huv : u ≠ v)
    (hs : ({u, v} : Finset V) ∈ M) : Continuous (edgePoint huv hs) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  change Continuous (fun s : I =>
    if w = u then 1 - (s : ℝ) else if w = v then (s : ℝ) else 0)
  split_ifs <;> fun_prop

private theorem edgePoint_zero {u v : V} (huv : u ≠ v)
    (hs : ({u, v} : Finset V) ∈ M) :
    edgePoint huv hs 0 = point (faceVertex hs (by simp : u ∈ ({u, v} : Finset V))) := by
  apply Subtype.ext
  funext w
  change (if w = u then 1 - ((0 : I) : ℝ) else if w = v then ((0 : I) : ℝ) else 0) =
    (Pi.single u (1 : ℝ) : V → ℝ) w
  by_cases hw : w = u
  · simp [hw]
  · simp [hw]

private theorem edgePoint_one {u v : V} (huv : u ≠ v)
    (hs : ({u, v} : Finset V) ∈ M) :
    edgePoint huv hs 1 = point (faceVertex hs (by simp : v ∈ ({u, v} : Finset V))) := by
  apply Subtype.ext
  funext w
  change (if w = u then 1 - ((1 : I) : ℝ) else if w = v then ((1 : I) : ℝ) else 0) =
    (Pi.single v (1 : ℝ) : V → ℝ) w
  by_cases hu : w = u
  · subst w
    simp [huv]
  · by_cases hv : w = v
    · subst w
      simp [Ne.symm huv]
    · simp [hu, hv]

private theorem edgePoint_coord {u v : V} (huv : u ≠ v)
    (hs : ({u, v} : Finset V) ∈ M) {x : Space M}
    (hx : x.val ∈ faceSimplex ({u, v} : Finset V)) :
    edgePoint huv hs (coord x v) = x := by
  have hsum := sum_eq_one_on hx
  rw [Finset.sum_pair huv] at hsum
  apply Subtype.ext
  funext w
  change (if w = u then 1 - x.val v else if w = v then x.val v else 0) = x.val w
  split_ifs with hu hv
  · subst w
    linarith
  · subst w
    rfl
  · rw [hx.2.2 w (by simp [hu, hv])]

private structure FaceHomotopy (f : C(Space M, Y)) (y : Y)
    (p : ∀ v : Vertex M, Path (f (point v)) y) {s : Finset V} (hs : s ∈ M) where
  map : C(I × Space M, Y)
  at_zero : ∀ x : Space M, x.val ∈ faceSimplex s → map (0, x) = f x
  at_one : ∀ x : Space M, x.val ∈ faceSimplex s → map (1, x) = y
  at_vertex : ∀ (v : V) (hv : v ∈ s) (t : I),
    map (t, point (faceVertex hs hv)) = p (faceVertex hs hv) (secondTime t)

private theorem faceHomotopy_nonempty [SimplyConnectedSpace Y]
    (f : C(Space M, Y)) (y : Y) (p : ∀ v : Vertex M, Path (f (point v)) y)
    {s : Finset V} (hs : s ∈ M) (hcard : s.card ≤ 2) :
    Nonempty (FaceHomotopy f y p hs) := by
  have hpos := Finset.card_pos.mpr (M.isRelLowerSet_faces hs).1
  by_cases hone : s.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
    let w := faceVertex hs (Finset.mem_singleton_self v)
    refine ⟨⟨
      ⟨fun z => p w (secondTime z.1), (p w).continuous.comp ?_⟩, ?_, ?_, ?_⟩⟩
    · unfold secondTime
      exact (continuous_projIcc).comp (by fun_prop)
    · intro x hx
      have hx' : x = point w := eq_vertex_of_mem_singleton hx
      change p w (secondTime 0) = f x
      rw [hx', secondTime_zero, Path.source]
    · intro x _
      change p w (secondTime 1) = y
      rw [secondTime_one, Path.target]
    · intro u hu t
      obtain rfl := Finset.mem_singleton.mp hu
      rfl
  · have htwo : s.card = 2 := by omega
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp htwo
    let u' := faceVertex hs (by simp : u ∈ ({u, v} : Finset V))
    let v' := faceVertex hs (by simp : v ∈ ({u, v} : Finset V))
    let e : Path (f (point u')) (f (point v')) :=
      { toFun := fun t => f (edgePoint huv hs t)
        continuous_toFun := f.continuous.comp (continuous_edgePoint huv hs)
        source' := congrArg f (edgePoint_zero huv hs)
        target' := congrArg f (edgePoint_one huv hs) }
    obtain ⟨H, hzero, hone, hu, hv⟩ := exists_edgeHomotopy e (p u') (p v')
    refine ⟨⟨⟨fun z => H (z.1, coord z.2 v), H.continuous.comp
      (continuous_fst.prodMk ((continuous_coord v).comp continuous_snd))⟩, ?_, ?_, ?_⟩⟩
    · intro x hx
      change H (0, coord x v) = f x
      rw [hzero]
      exact congrArg f (edgePoint_coord huv hs hx)
    · intro x _
      exact hone (coord x v)
    · intro w hw t
      rcases Finset.mem_insert.mp hw with hwu | hw
      · subst w
        change H (t, coord (point u') v) = p u' (secondTime t)
        have hc : coord (point u') v = 0 := by
          apply Subtype.ext
          change (Pi.single u (1 : ℝ) : V → ℝ) v = 0
          simp [Ne.symm huv]
        rw [hc, hu]
      · have hwv := Finset.mem_singleton.mp hw
        subst w
        change H (t, coord (point v') v) = p v' (secondTime t)
        have hc : coord (point v') v = 1 := by
          apply Subtype.ext
          change (Pi.single v (1 : ℝ) : V → ℝ) v = 1
          simp
        rw [hc, hv]

private theorem exists_common_vertex_of_ne
    (s t : Face M) (hs : s.val.card ≤ 2) (ht : t.val.card ≤ 2) (hne : s ≠ t)
    {x : Space M} (hx : x.val ∈ faceSimplex s.val) (hx' : x.val ∈ faceSimplex t.val) :
    ∃ v, ∃ hvs : v ∈ s.val, v ∈ t.val ∧ x = point (faceVertex s.property hvs) := by
  let r := s.val ∩ t.val
  have hr : x.val ∈ faceSimplex r := by
    refine ⟨hx.1, hx.2.1, fun v hv => ?_⟩
    by_cases hvs : v ∈ s.val
    · exact hx'.2.2 v (fun hvt => hv (Finset.mem_inter.mpr ⟨hvs, hvt⟩))
    · exact hx.2.2 v hvs
  have hcard : r.card = 1 := by
    have hpos : r.card ≠ 0 := by
      intro h
      have hm := sum_eq_one_on hr
      rw [Finset.card_eq_zero.mp h, Finset.sum_empty] at hm
      exact zero_ne_one hm
    by_contra h
    have hge : 2 ≤ r.card := by omega
    have hrs := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hs.trans hge)
    have hrt := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (ht.trans hge)
    exact hne (Subtype.ext (hrs.symm.trans hrt))
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hmem : v ∈ r := hv ▸ Finset.mem_singleton_self v
  obtain ⟨hvs, hvt⟩ := Finset.mem_inter.mp hmem
  refine ⟨v, hvs, hvt, eq_vertex_of_mem_singleton ?_⟩
  change x.val ∈ faceSimplex {v}
  simpa only [hv] using hr

private def cylinderFace (s : Face M) : Set (I × Space M) :=
  {z | z.2.val ∈ faceSimplex s.val}

private theorem isClosed_cylinderFace (s : Face M) : IsClosed (cylinderFace s) := by
  have hsimplex : IsClosed (faceSimplex s.val) := by
    rw [FiniteConeCollapse.faceSimplex_eq_convexHull]
    exact ((s.val.finite_toSet.image _).isCompact_convexHull ℝ).isClosed
  exact hsimplex.preimage (continuous_subtype_val.comp continuous_snd)

/-- Every map from the realization of a finite simplicial complex whose faces
have at most two vertices is homotopic to the constant map at any prescribed
point of a simply connected target. The realization may be disconnected or empty. -/
theorem homotopic_const [SimplyConnectedSpace Y] (M : PreAbstractSimplicialComplex V)
    (hcard : ∀ s : Finset V, s ∈ M → s.card ≤ 2) (f : C(Space M, Y)) (y : Y) :
    f.Homotopic (ContinuousMap.const (Space M) y) := by
  classical
  let p (v : Vertex M) : Path (f (point v)) y := PathConnectedSpace.somePath _ _
  let piece (s : Face M) : FaceHomotopy f y p s.property :=
    (faceHomotopy_nonempty f y p s.property (hcard s.val s.property)).some
  have cover : ⋃ s : Face M, cylinderFace s = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨s, hs, hx⟩ := (realization_mem_iff M _).mp z.2.property
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩
  have agree (s t : Face M) (z : I × Space M) (hs : z ∈ cylinderFace s)
      (ht : z ∈ cylinderFace t) : (piece s).map z = (piece t).map z := by
    by_cases he : s = t
    · subst t
      rfl
    · obtain ⟨v, hvs, hvt, hx⟩ :=
        exists_common_vertex_of_ne s t (hcard s.val s.property) (hcard t.val t.property) he hs ht
      have hvertex : faceVertex s.property hvs = faceVertex t.property hvt := Subtype.ext rfl
      have hx' : z.2 = point (faceVertex t.property hvt) :=
        hx.trans (congrArg point hvertex)
      calc
        (piece s).map z = p (faceVertex s.property hvs) (secondTime z.1) := by
          change (piece s).map (z.1, z.2) = _
          rw [hx]
          exact (piece s).at_vertex v hvs z.1
        _ = (piece t).map z := by
          change _ = (piece t).map (z.1, z.2)
          rw [hvertex, hx']
          exact ((piece t).at_vertex v hvt z.1).symm
  let H := Set.liftCover cylinderFace (fun s z => (piece s).map z.val) agree cover
  have on_face (s : Face M) {z : I × Space M} (hz : z ∈ cylinderFace s) :
      H z = (piece s).map z :=
    Set.liftCover_of_mem hz
  refine ⟨{
    toFun := H
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · refine (locallyFinite_of_finite cylinderFace).continuous cover isClosed_cylinderFace ?_
    intro s
    exact (piece s).map.continuous.continuousOn.congr (fun _ hz => on_face s hz)
  · intro x
    obtain ⟨s, hs, hx⟩ := (realization_mem_iff M _).mp x.property
    exact (on_face ⟨s, hs⟩ (z := (0, x)) hx).trans ((piece ⟨s, hs⟩).at_zero x hx)
  · intro x
    obtain ⟨s, hs, hx⟩ := (realization_mem_iff M _).mp x.property
    exact (on_face ⟨s, hs⟩ (z := (1, x)) hx).trans ((piece ⟨s, hs⟩).at_one x hx)

end
end D5.S3.Topology.GraphRealization.SimplyConnected
