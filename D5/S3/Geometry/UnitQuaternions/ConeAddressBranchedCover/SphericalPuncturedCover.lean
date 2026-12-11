/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The punctured spherical development is a connected cover of the punctured bottle. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalActualSurfaceAtlas
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open CellGluing Set Topology

abbrev PuncturedBottle := ↥regularBase

abbrev PuncturedFrameSpace := ↥(baseOctantProjection ⁻¹' regularBase)

abbrev regularProjection : PuncturedFrameSpace → PuncturedBottle :=
  regularBase.restrictPreimage baseOctantProjection

/-- Restrict the projection to the punctured bottle and the complement of its vertex fibers. -/
theorem regularProjection_cover : IsCoveringMap regularProjection :=
  spherical_development_bottle_regular_cover.1.isCoveringMap_restrictPreimage

section PuncturedSurface

private theorem plane_rank : 1 < Module.rank ℝ EuclideanPlane := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanPlane M]

private theorem punctured_local_ball {K : Set M} (finite : K.Finite)
    {O : Set M} (openO : IsOpen O) {x : M} (inO : x ∈ O) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ IsPathConnected (U \ K) := by
  let chart := _root_.chartAt EuclideanPlane x
  have xChart : x ∈ chart.source := mem_chart_source _ _
  have openImage : IsOpen (chart '' (chart.source ∩ O)) :=
    chart.isOpen_image_source_inter openO
  obtain ⟨r, rPositive, within⟩ :=
    Metric.mem_nhds_iff.1 (openImage.mem_nhds ⟨x,⟨xChart,inO⟩,rfl⟩)
  let ball := Metric.ball (chart x) r
  have inTarget : ball ⊆ chart.target :=
    within.trans fun _ ⟨y,hy,eq⟩ => eq ▸ chart.map_source hy.1
  let coordinates : OpenPartialHomeomorph EuclideanPlane EuclideanPlane := OpenPartialHomeomorph.univBall (chart x) r
  have allSource : ∀ y, y ∈ coordinates.source := fun y => by
    rw [show coordinates.source = univ from OpenPartialHomeomorph.univBall_source _ _]
    trivial
  have toBall : ∀ y, coordinates y ∈ ball := by
    intro y
    have hy := coordinates.map_source (allSource y)
    rwa [show coordinates.target = ball from OpenPartialHomeomorph.univBall_target _ rPositive] at hy
  let U := chart.symm '' ball
  let F : EuclideanPlane → M := chart.symm ∘ coordinates
  have openU : IsOpen U := chart.isOpen_image_symm_of_subset_target Metric.isOpen_ball inTarget
  have rangeF : range F = U := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨coordinates z,toBall z,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have hz' : z ∈ coordinates.target := by
        rwa [show coordinates.target = ball from OpenPartialHomeomorph.univBall_target _ rPositive]
      refine ⟨coordinates.symm z,?_⟩
      change chart.symm (coordinates (coordinates.symm z)) = chart.symm z
      rw [coordinates.right_inv hz']
  have injective : Function.Injective F := by
    intro y z eq
    apply coordinates.injOn (allSource y) (allSource z)
    apply chart.symm.injOn (inTarget (toBall y)) (inTarget (toBall z))
    exact eq
  have continuousF : Continuous F := chart.continuousOn_symm.comp_continuous
    (OpenPartialHomeomorph.continuous_univBall _ _) (fun y => inTarget (toBall y))
  have image : F '' (F ⁻¹' K)ᶜ = U \ K := by
    rw [← rangeF]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,rfl⟩,hz⟩
    · rintro ⟨⟨z,rfl⟩,hz⟩
      exact ⟨z,hz,rfl⟩
  have pc : IsPathConnected (U \ K) := by
    rw [← image]
    exact ((finite.preimage injective.injOn).countable.isPathConnected_compl_of_one_lt_rank
      plane_rank).image continuousF
  refine ⟨U,openU,⟨chart x,Metric.mem_ball_self rPositive,chart.left_inv xChart⟩,?_,pc⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨y,hy,eq⟩ := within hz
  simpa only [← eq,chart.left_inv hy.1] using hy.2

private theorem plane_surface_punctures_connected [ConnectedSpace M]
    {K : Set M} (finite : K.Finite) : IsConnected Kᶜ := by
  have dense : Dense Kᶜ := by
    intro x
    apply mem_closure_iff.2
    intro O openO inO
    obtain ⟨U,_,_,sub,pc⟩ := punctured_local_ball finite openO inO
    obtain ⟨y,hy,hK⟩ := pc.nonempty
    exact ⟨y, sub hy, hK⟩
  refine ⟨dense.nonempty,?_⟩
  intro A B openA openB cover meetsA meetsB
  by_contra! missing
  let a := Kᶜ ∩ A
  let b := Kᶜ ∩ B
  have disjoint : Disjoint (closure a) (closure b) := by
    rw [Set.disjoint_left]
    intro x ha hb
    obtain ⟨U,openU,inU,_,pc⟩ :=
      punctured_local_ball finite isOpen_univ (mem_univ x)
    obtain ⟨y,hyU,hyK,hyA⟩ := mem_closure_iff.mp ha U openU inU
    obtain ⟨z,hzU,hzK,hzB⟩ := mem_closure_iff.mp hb U openU inU
    obtain ⟨w,hw,hwA,hwB⟩ :=
      pc.isConnected.2 A B openA openB (fun _ h => cover h.2)
        ⟨y,⟨hyU,hyK⟩,hyA⟩ ⟨z,⟨hzU,hzK⟩,hzB⟩
    exact Set.notMem_empty w (missing ▸ ⟨hw.2,hwA,hwB⟩)
  have union : a ∪ b = Kᶜ := by
    refine subset_antisymm (union_subset inter_subset_left inter_subset_left) ?_
    intro x hx
    exact (cover hx).elim (fun h => Or.inl ⟨hx,h⟩) (fun h => Or.inr ⟨hx,h⟩)
  have all : univ ⊆ closure a ∪ closure b := by
    rw [← closure_union,union,dense.closure_eq]
  have alternative :=
    (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
      isPreconnected_univ _ _ isClosed_closure isClosed_closure all disjoint
  obtain ⟨y,hy⟩ := meetsA
  obtain ⟨z,hz⟩ := meetsB
  exact alternative.elim
    (fun h => Set.disjoint_left.1 disjoint (h (mem_univ z)) (subset_closure hz))
    (fun h => Set.disjoint_left.1 disjoint (subset_closure hy) (h (mem_univ y)))

private theorem plane_surface_punctures_path_connected [T2Space M] [ConnectedSpace M]
    {K : Set M} (finite : K.Finite) : PathConnectedSpace ↥Kᶜ := by
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace EuclideanPlane M
  let _ : LocallyPathConnectedSpace ↥Kᶜ :=
    finite.isClosed.isOpen_compl.locallyPathConnectedSpace
  let _ : ConnectedSpace ↥Kᶜ := isConnected_iff_connectedSpace.mp
    (plane_surface_punctures_connected finite)
  exact PathConnectedSpace.of_locallyPathConnectedSpace

end PuncturedSurface

private theorem removed_frame_points_finite :
    (baseOctantProjection ⁻¹' baseCornerImages).Finite := by
  have subset : baseOctantProjection ⁻¹' baseCornerImages ⊆
      ⋃ w : Corner × Bool, completedDevelopment ⁻¹' {signedUnit w.1 w.2} := by
    intro y hy
    obtain ⟨⟨f,j⟩,projection⟩ := hy
    obtain ⟨a,raw,rfl⟩ := base_can_choose_raw_representative (f,cornerUnit j) y projection.symm
    have point : a.2 = cornerUnit j := congrArg Prod.snd raw
    refine mem_iUnion.2 ⟨(a.1.val.2.1 j,a.1.val.2.2 j),?_⟩
    change inSphere a.1 a.2 = _
    rw [point]
    exact developed_corner_value a.1 j
  refine (finite_iUnion fun w => ?_).subset subset
  obtain ⟨equiv⟩ := spherical_axis_degree w.1 w.2
  exact finite_coe_iff.1 (Finite.of_injective equiv equiv.injective)

/-- Removing the points over the bottle vertices preserves path connectedness. -/
theorem punctured_frame_space_path_connected : PathConnectedSpace PuncturedFrameSpace := by
  obtain ⟨_,hausdorff,connected,_,⟨atlas⟩⟩ := actual_completed_development_is_closed_surface
  exact plane_surface_punctures_path_connected removed_frame_points_finite

private theorem punctured_bottle_locally_path_connected : LocallyPathConnectedSpace PuncturedBottle := by
  obtain ⟨_,hausdorff,_,_,⟨atlas⟩⟩ := actual_completed_development_is_closed_surface
  let : LocallyPathConnectedSpace CompletedFrameSpace :=
    ChartedSpace.locallyPathConnectedSpace EuclideanPlane CompletedFrameSpace
  let : LocallyPathConnectedSpace PuncturedFrameSpace :=
    removed_frame_points_finite.isClosed.isOpen_compl.locallyPathConnectedSpace
  apply (regularProjection_cover.isQuotientMap ?_).locallyPathConnectedSpace
  intro b
  obtain ⟨equiv⟩ := spherical_development_bottle_regular_cover.2 b.val b.property
  let z := equiv.symm 0
  have hz : baseOctantProjection z.val ∈ regularBase := by
    rw [z.property]
    exact b.property
  exact ⟨⟨z.val,hz⟩,Subtype.ext z.property⟩

/-- Every covering of the punctured bottle inherits local path connectedness from its
base, since an open neighborhood in the covering is homeomorphic to an open base chart. -/
theorem cover_of_punctured_bottle_locally_path_connected {A : Type*} [TopologicalSpace A]
    {p : A → PuncturedBottle} (cover : IsCoveringMap p) : LocallyPathConnectedSpace A := by
  let : LocallyPathConnectedSpace PuncturedBottle := punctured_bottle_locally_path_connected
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x u hu hxu
  obtain ⟨e,he,_⟩ := cover.isLocalHomeomorph x
  let : LocallyPathConnectedSpace ↥e.target := e.open_target.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace ↥e.source :=
    e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let x' : ↥e.source := ⟨x,he⟩
  let u' : Set ↥e.source := Subtype.val ⁻¹' u
  have xInU : x' ∈ u' := hxu
  obtain ⟨v, ⟨vOpen, xIn, vConn⟩, sub⟩ :=
    (isOpen_isPathConnected_basis x').mem_iff.mp ((hu.preimage continuous_subtype_val).mem_nhds xInU)
  have vImage := vConn.image (continuous_subtype_val : Continuous (Subtype.val : ↥e.source → A))
  have xImage : x ∈ Subtype.val '' v := ⟨x',xIn,rfl⟩
  refine Filter.mem_of_superset ((e.open_source.isOpenMap_subtype_val _ vOpen).mem_nhds xImage) ?_
  apply vImage.subset_pathComponentIn xImage
  rintro _ ⟨y,hy,rfl⟩
  exact sub hy

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
