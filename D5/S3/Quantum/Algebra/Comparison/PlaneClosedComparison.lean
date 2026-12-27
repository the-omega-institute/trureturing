/- GID: D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/Comparison/PlaneClosedComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complete connected comparisons of finite rank: when is the Lie algebra plane-closed? -/
import D5.S3.Quantum.AURICOmega.InvariantGramRepresentation
import D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups

/-!
# Comparison structures with plane-closed Lie algebra

A comparison structure is a set with a ternary transfer `[x, y, z]`, which behaves like `x y⁻¹ z` in
a group, and a symmetric reading `κ` that is invariant under both kinds of transfer, with
`κ (x, y) = 1` exactly for `x = y`. Fixing a base point turns the set into a group.

* `compact_connected_group`: if the reading is complete, chain-connected and the Gram kernel of a
  map into `ℝ^r`, this group is a compact connected Lie group in the topology of the reading, closed
  in the orthogonal group of some `ℝ^n` with `n ≤ r`.
* `comparison_planeClosed_iff`: under these hypotheses `X, Y, [X, Y]` always span a subalgebra of the
  Lie algebra exactly when the structure is commutative or the group is `SU(2)` or `SO(3)`.
* `central_involution_of_unique_reading`: a point `z ≠ o` determined by its reading with `o` is a
  central involution of the group at `o`, so that this group is not `SO(3)`.
* `su2_and_so3_occur`: the unit quaternions with the reading `(1 + ⟪x, y⟫) / 2` and the rotation
  group with the reading `(1 + tr (x y⁻¹)) / 4` satisfy the hypotheses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison

open Filter Topology Module Submodule
open scoped Quaternion InnerProductSpace Matrix
open D5.S3.Algebra.PlaneClosedLie.Classification
open D5.S3.Geometry.Rotations.UnitQuaternionQuotients
open D5.S3.Quantum.Analysis.LinearGroups.OneParameterGenerators
open D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups
open D5.S3.Quantum.AURICOmega.TernaryComparisonGroup
open D5.S3.Quantum.AURICOmega.TernaryComparisonIsomorphism
open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.ProjectiveQuaternionModel

attribute [local instance] LieRing.ofAssociativeRing

private theorem compact_unitQuat : CompactSpace (unitary ℍ[ℝ]) :=
  isCompact_iff_compactSpace.mp (by
    rw [D5.S3.Quantum.AURICOmega.QuaternionComparisonModel.coe_unitary_eq_sphere]
    exact isCompact_sphere 0 1)

variable {M : Type*}

/-- The topology of a reading: a set is open if with each of its points `x` it contains all points
whose reading with `x` is close enough to one. -/
@[instance_reducible] def readingTopology (C : TernaryComparison M) : TopologicalSpace M where
  IsOpen U := ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ y, 1 - ε < C.kappa x y → y ∈ U
  isOpen_univ := fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩
  isOpen_inter U V hU hV := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨ε, hε, h⟩ := hU x hx
    obtain ⟨δ, hδ, h'⟩ := hV x hx'
    exact ⟨min ε δ, lt_min hε hδ, fun y hy =>
      ⟨h y (by linarith [min_le_left ε δ]), h' y (by linarith [min_le_right ε δ])⟩⟩
  isOpen_sUnion S hS := by
    rintro x ⟨U, hU, hx⟩
    obtain ⟨ε, hε, h⟩ := hS U hU x hx
    exact ⟨ε, hε, fun y hy => ⟨U, hU, h y hy⟩⟩

/-- If `2 - 2 κ` is the square of a distance, the reading topology is the metric topology. -/
private theorem readingTopology_eq_metric [MetricSpace M] (C : TernaryComparison M)
    (hd : ∀ x y, dist x y ^ 2 = 2 - 2 * C.kappa x y) :
    readingTopology C = (inferInstance : TopologicalSpace M) := by
  refine TopologicalSpace.ext_iff.mpr fun U => ?_
  rw [Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hU⟩ := h x hx
    refine ⟨√(2 * ε), Real.sqrt_pos.mpr (by linarith), fun y hy => hU y ?_⟩
    have h1 := Real.sq_sqrt (show 0 ≤ 2 * ε by linarith)
    have h2 : dist x y < √(2 * ε) := by rwa [dist_comm]
    have h3 := pow_lt_pow_left₀ h2 dist_nonneg two_ne_zero
    rw [hd, h1] at h3
    linarith
  · intro h x hx
    obtain ⟨δ, hδ, hU⟩ := h x hx
    refine ⟨δ ^ 2 / 2, by positivity, fun y hy => hU ?_⟩
    rw [Metric.mem_ball, dist_comm]
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rw [hd]
    linarith

section Metric

variable [MetricSpace M] (C : TernaryComparison M)
  (hd : ∀ x y, dist x y ^ 2 = 2 - 2 * C.kappa x y)

include hd

private theorem dist_eq_of_kappa {x y u v : M} (h : C.kappa x y = C.kappa u v) :
    dist x y = dist u v :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [hd, hd, h])

private theorem topologicalGroup_groupAt (o : M) : @IsTopologicalGroup M _ (C.groupAt o) := by
  let : Group M := C.groupAt o
  have hinv : ∀ x y : M, C.kappa (C.tri o x o) (C.tri o y o) = C.kappa x y := by
    intro x y
    have h1 : C.tri x o (C.tri o x o) = o := by
      rw [← C.tri_assoc, C.tri_self_right, C.tri_self_left]
    have h2 : C.tri x o (C.tri o y o) = C.tri x y o := by
      rw [← C.tri_assoc, C.tri_self_right]
    have h3 := C.kappa_tri_right y x y o
    rw [C.tri_self_left] at h3
    rw [← C.kappa_tri_left x o, h1, h2, h3, C.kappa_symm]
  have hmul : Continuous fun p : M × M => C.tri p.1 o p.2 := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
    have h1 : dist (C.tri p.1 o p.2) (C.tri q.1 o p.2) = dist p.1 q.1 :=
      dist_eq_of_kappa C hd (C.kappa_tri_right _ _ _ _)
    have h2 : dist (C.tri q.1 o p.2) (C.tri q.1 o q.2) = dist p.2 q.2 :=
      dist_eq_of_kappa C hd (C.kappa_tri_left _ _ _ _)
    have h3 := dist_triangle (C.tri p.1 o p.2) (C.tri q.1 o p.2) (C.tri q.1 o q.2)
    have h4 : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
    have h5 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [h1, h2] at h3
    rw [NNReal.coe_ofNat]
    linarith
  exact { continuous_mul := hmul
          continuous_inv := (Isometry.of_dist_eq fun x y =>
            dist_eq_of_kappa C hd (hinv x y)).continuous }

private theorem completeSpace_of_reading (hC : ReadingComplete C) : CompleteSpace M := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  obtain ⟨a, ha⟩ := hC x (by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (√(2 * ε)) (Real.sqrt_pos.mpr (by linarith))
    refine ⟨N, fun m n hm hn => ?_⟩
    have h1 := Real.sq_sqrt (show 0 ≤ 2 * ε by linarith)
    have h3 := pow_lt_pow_left₀ (hN m hm n hn) dist_nonneg two_ne_zero
    rw [hd, h1] at h3
    linarith)
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := ha (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [hd]
  linarith [hN n hn]

private theorem preconnected_of_chain [CompactSpace M] (hconn : C.ChainConnected) :
    PreconnectedSpace M := by
  refine preconnectedSpace_of_forall_constant fun f hf x y => ?_
  have hg : Continuous fun x => if f x then (1 : ℝ) else 0 :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp hf
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) 1 one_pos
  have hstep : ∀ a b : M, 1 - δ ^ 2 / 2 < C.kappa a b → f a = f b := by
    intro a b hab
    have h1 : dist a b < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le (by rw [hd]; linarith)
    have h2 := h h1
    cases h3 : f a <;> cases h4 : f b <;> simp_all
  induction hconn (δ ^ 2 / 2) (by positivity) x y with
  | refl => rfl
  | tail _ hab ih => rw [ih, hstep _ _ hab]

end Metric

private theorem kappa_feature {r : ℕ} {C : TernaryComparison M}
    {φ : M → EuclideanSpace ℝ (Fin r)} (hφ : ∀ x y : M, C.kappa x y = ⟪φ x, φ y⟫_ℝ) (x y : M) :
    dist (φ x) (φ y) ^ 2 = 2 - 2 * C.kappa x y := by
  rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← hφ, ← hφ, ← hφ, C.kappa_self, C.kappa_self]
  ring

private theorem feature_injective {r : ℕ} {C : TernaryComparison M}
    {φ : M → EuclideanSpace ℝ (Fin r)} (hφ : ∀ x y : M, C.kappa x y = ⟪φ x, φ y⟫_ℝ) :
    Function.Injective φ := fun x y h => by
  rw [← C.kappa_eq_one_iff, hφ, h, ← hφ, C.kappa_self]

/-- **A reading-complete, chain-connected comparison structure of finite rank is a compact
connected Lie group at any base point.** In the topology of the reading, the group at `o` is a
compact connected topological group, and it is isomorphic, as a topological group, to a closed
subgroup of the orthogonal group of some `ℝ^n`, where `n` is at most the rank `r` of the reading. -/
theorem compact_connected_group (C : TernaryComparison M) (hC : ReadingComplete C)
    (hconn : C.ChainConnected) {r : ℕ} (hr : C.HasFeatureRank r) (o : M) :
    letI := readingTopology C
    letI := C.groupAt o
    IsTopologicalGroup M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      ∃ n ≤ r, ∃ ρ : M →* Matrix.orthogonalGroup (Fin n) ℝ, Topology.IsClosedEmbedding ρ := by
  obtain ⟨φ, hφ⟩ := hr
  let m : MetricSpace M := MetricSpace.induced φ (feature_injective hφ) inferInstance
  have hd : ∀ x y : M, dist x y ^ 2 = 2 - 2 * C.kappa x y := kappa_feature hφ
  have hiso : Isometry φ := Isometry.of_dist_eq fun x y => rfl
  rw [readingTopology_eq_metric C hd]
  let : Group M := C.groupAt o
  have hG : IsTopologicalGroup M := topologicalGroup_groupAt C hd o
  have hcomp : CompleteSpace M := completeSpace_of_reading C hd hC
  have hcpt : CompactSpace M := by
    have h1 := hiso.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (0 : _) 1)
    refine ⟨?_⟩
    convert h1
    refine (Set.eq_univ_of_forall fun x => ?_).symm
    have h2 : ‖φ x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, ← hφ, C.kappa_self]
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (φ x)]
  have hpre := preconnected_of_chain C hd hconn
  have hinv : ∀ g x y : M, ⟪φ (g * x), φ (g * y)⟫_ℝ = ⟪φ x, φ y⟫_ℝ := fun g x y => by
    rw [← hφ, ← hφ]
    exact C.kappa_tri_left g o x y
  obtain ⟨ρ, hρc, hρker⟩ :=
    D5.S3.Quantum.AURICOmega.InvariantGramRepresentation.exists_orthogonal_rep_ker_eq φ
      (fun x => hiso.continuous.comp (continuous_id.mul continuous_const)) hinv
  have hρi : Function.Injective ρ := (injective_iff_map_eq_one ρ).2 fun g hg => by
    have h := (hρker g).1 hg 1
    rw [mul_one] at h
    exact feature_injective hφ h
  exact ⟨hG, hcpt, { toPreconnectedSpace := hpre, toNonempty := ⟨o⟩ }, _,
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin, ρ,
    hρc.isClosedEmbedding hρi⟩

/-- A rotation with the given entries. -/
private def mkRotation (R : Matrix (Fin 3) (Fin 3) ℝ) (h : Rᵀ * R = 1) (hd : R.det = 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨R, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr h, hd⟩⟩

/-- Only the identity of the rotation group commutes with all rotations. -/
private theorem rotation_center {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : ∀ S, S * R * S⁻¹ = R) : R = 1 := by
  have hcomm : ∀ (S : Matrix (Fin 3) (Fin 3) ℝ), Sᵀ * S = 1 → S.det = 1 →
      S * (R : Matrix (Fin 3) (Fin 3) ℝ) = R * S := by
    intro S h1 h2
    exact congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp (h (mkRotation S h1 h2)))
  have h1 := hcomm !![1, 0, 0; 0, -1, 0; 0, 0, -1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])
  have h2 := hcomm !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])
  have h3 := hcomm !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])
  have hdet : (R : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := R.2.2
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q = R := ⟨_, rfl⟩
  rw [← hQ] at h1 h2 h3 hdet
  have a01 := congrFun (congrFun h1 0) 1
  have a02 := congrFun (congrFun h1 0) 2
  have a10 := congrFun (congrFun h1 1) 0
  have a20 := congrFun (congrFun h1 2) 0
  have a12 := congrFun (congrFun h2 1) 2
  have a21 := congrFun (congrFun h2 2) 1
  have b02 := congrFun (congrFun h3 0) 2
  have b10 := congrFun (congrFun h3 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    at a01 a02 a10 a20 a12 a21 b02 b10
  have q01 : Q 0 1 = 0 := by linarith
  have q02 : Q 0 2 = 0 := by linarith
  have q10 : Q 1 0 = 0 := by linarith
  have q20 : Q 2 0 = 0 := by linarith
  have q12 : Q 1 2 = 0 := by linarith
  have q21 : Q 2 1 = 0 := by linarith
  have q22 : Q 2 2 = Q 0 0 := by linarith
  have q11 : Q 1 1 = Q 0 0 := by linarith
  rw [Matrix.det_fin_three, q01, q02, q10, q20, q12, q21, q22, q11] at hdet
  have q00 : Q 0 0 = 1 := by nlinarith [sq_nonneg (Q 0 0 + 1), sq_nonneg (Q 0 0)]
  refine Subtype.ext ?_
  rw [← hQ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q00, q01, q02, q10, q11, q12, q20, q21, q22]

/-- **Comparison structures with plane-closed Lie algebra.** Let the reading of a reading-complete,
chain-connected comparison structure be the Gram kernel of a map into a finite-dimensional space. In
the Lie algebra of its group at `o`, computed in any faithful continuous representation `σ`, the
span of `X, Y, [X, Y]` is a subalgebra for all `X, Y` iff the structure is commutative, that is
`[x, y, z] = [z, y, x]` for all points, or its group is the group of unit quaternions, that is
`SU(2)`, or `SO(3)`. -/
theorem comparison_planeClosed_iff (C : TernaryComparison M) (hC : ReadingComplete C)
    (hconn : C.ChainConnected) {r : ℕ} (hr : C.HasFeatureRank r) (o : M)
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    letI := readingTopology C
    letI := C.groupAt o
    haveI := (compact_connected_group C hC hconn hr o).1
    haveI := (compact_connected_group C hC hconn hr o).2.1
    ∀ (σ : M →* Aˣ) (hσ : Continuous σ) (hσi : Function.Injective σ),
      PlaneClosed ℝ (generatorSubalgebra σ hσ hσi) ↔
        (∀ x y z : M, C.tri x y z = C.tri z y x) ∨ Nonempty (M ≃ₜ* unitary ℍ[ℝ]) ∨
          Nonempty (M ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  let := readingTopology C
  let := C.groupAt o
  obtain ⟨hG, hcpt, hcon, n, -, ρ, hρ⟩ := compact_connected_group C hC hconn hr o
  intro σ hσ hσi
  have hcomm : (∀ a b : M, a * b = b * a) ↔ ∀ x y z : M, C.tri x y z = C.tri z y x := by
    refine ⟨fun h x y z => by_contra fun hne => ?_, fun h a b => h a o b⟩
    obtain ⟨a, b, hab⟩ := (C.noncommutative_iff o).mp ⟨x, y, z, hne⟩
    exact hab (h a b)
  rw [← hcomm]
  exact (planeClosed_group_tfae ρ hρ.continuous hρ.injective σ hσ hσi).1.out 1 3

/-- **A point determined by its reading.** Let `z ≠ o` be the only point whose reading with `o` is
`κ (o, z)`. Then `z` is a central involution of the group at `o`. So this group is not isomorphic to
`SO(3)`, not even as an abstract group. Neither completeness nor connectedness nor finite rank is
assumed. -/
theorem central_involution_of_unique_reading (C : TernaryComparison M) {o z : M} (hz : z ≠ o)
    (h : ∀ y, C.kappa o y = C.kappa o z → y = z) :
    letI := C.groupAt o
    z * z = 1 ∧ (∀ g : M, g * z = z * g) ∧
      IsEmpty (M ≃* Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  let := C.groupAt o
  have hcentral : ∀ g : M, g * z * g⁻¹ = z := by
    intro g
    refine h _ ?_
    have h1 : C.kappa (o * g) (g * z * g⁻¹ * g) = C.kappa o (g * z * g⁻¹) :=
      C.kappa_tri_right _ _ o g
    have h2 : C.kappa (g * o) (g * z) = C.kappa o z := C.kappa_tri_left g o o z
    have h3 : o * g = g * o := (one_mul g).trans (mul_one g).symm
    rw [← h1, h3, inv_mul_cancel_right, h2]
  have hinv : z⁻¹ = z := by
    refine h _ ?_
    have h1 : C.kappa (z * o) (z * z⁻¹) = C.kappa o z⁻¹ := C.kappa_tri_left z o o z⁻¹
    have h2 : z * o = z := mul_one z
    have h3 : z * z⁻¹ = o := mul_inv_cancel z
    rw [← h1, h2, h3, C.kappa_symm]
  refine ⟨inv_eq_iff_mul_eq_one.mp hinv, fun g => mul_inv_eq_iff_eq_mul.mp (hcentral g),
    ⟨fun e => hz ?_⟩⟩
  have h1 : e z = 1 := rotation_center fun S => by
    obtain ⟨g, rfl⟩ := e.surjective S
    rw [← map_inv, ← map_mul, ← map_mul, hcentral]
  exact e.injective (h1.trans (map_one e).symm)

private theorem t2_of_metric (X : Type*) [MetricSpace X] : T2Space X := inferInstance

private theorem isOpen_image_of_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (f : X ≃ Y) (hf : Continuous f) {U : Set X} (hU : IsOpen U) :
    IsOpen (f '' U) :=
  hf.homeoOfEquivCompactToT2.isOpenMap U hU

/-- A compact topology in which the readings are continuous is the topology of the reading. -/
private theorem readingTopology_eq_of_compact [t : TopologicalSpace M] [CompactSpace M]
    (C : TernaryComparison M) (hk : ∀ x, Continuous (C.kappa x))
    (hr : ∃ r, C.HasFeatureRank r) : readingTopology C = t := by
  obtain ⟨r, φ, hφ⟩ := hr
  have h2 : @T2Space M (readingTopology C) := by
    let m : MetricSpace M := MetricSpace.induced φ (feature_injective hφ) inferInstance
    have h1 := @readingTopology_eq_metric M m C (kappa_feature hφ)
    rw [h1]
    exact @t2_of_metric M m
  have hle : t ≤ readingTopology C := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ε, hε, h⟩ := hU x hx
    exact Filter.mem_of_superset ((hk x).continuousAt.eventually
      (lt_mem_nhds (show 1 - ε < C.kappa x x by rw [C.kappa_self]; linarith))) h
  refine le_antisymm (fun U hU => ?_) hle
  have h3 := @isOpen_image_of_compact M M t (readingTopology C) _ h2 (Equiv.refl M)
    (continuous_id_iff_le.mpr hle) U hU
  rwa [Equiv.coe_refl, Set.image_id] at h3

/-- If the transfer is `x y⁻¹ z` in a topological group with the topology of the reading, the group
at `o` is isomorphic to it by left translation. -/
private theorem groupAt_equiv {H K : Type*} [Group H] [t : TopologicalSpace H]
    [IsTopologicalGroup H] [Group K] [TopologicalSpace K] (C : TernaryComparison H)
    (htri : ∀ x y z, C.tri x y z = x * y⁻¹ * z) (ht : readingTopology C = t) (o : H)
    (e₀ : H ≃ₜ* K) (f : H → K) (hf : ∀ x, f x = e₀ (o⁻¹ * x)) :
    letI := readingTopology C
    letI := C.groupAt o
    ∃ e : H ≃ₜ* K, ∀ x, e x = f x := by
  rw [ht]
  obtain ⟨g, hg⟩ : ∃ g : K → H, ∀ k, g k = o * e₀.symm k := ⟨_, fun _ => rfl⟩
  have hl : Function.LeftInverse g f := fun x => by
    rw [hg, hf, ContinuousMulEquiv.symm_apply_apply, mul_inv_cancel_left]
  have hr : Function.RightInverse g f := fun k => by
    rw [hg, hf, inv_mul_cancel_left, ContinuousMulEquiv.apply_symm_apply]
  have hmul : ∀ x y, f (C.tri x o y) = f x * f y := fun x y => by
    rw [hf, hf, hf, htri, ← map_mul]
    congr 1
    group
  have hfc : Continuous f := by
    rw [funext hf]
    exact e₀.continuous_toFun.comp (continuous_const.mul continuous_id)
  have hgc : Continuous g := by
    rw [funext hg]
    exact continuous_const.mul e₀.continuous_invFun
  let : Group H := C.groupAt o
  exact ⟨{ toFun := f
           invFun := g
           left_inv := hl
           right_inv := hr
           map_mul' := hmul
           continuous_toFun := hfc
           continuous_invFun := hgc }, fun x => rfl⟩

private theorem quaternionModel_readingComplete : ReadingComplete quaternionModel := by
  intro x hx
  have : CompleteSpace (unitary ℍ[ℝ]) := isClosed_unitary.completeSpace_coe
  have hc : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := hx (ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h := hN m n hm hn
    rw [kappa_eq_one_sub_dist_sq] at h
    linarith
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (√(4 * ε)) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := Real.sq_sqrt (show 0 ≤ 4 * ε by linarith)
  have h3 := pow_lt_pow_left₀ (hN n hn) dist_nonneg two_ne_zero
  rw [h1] at h3
  rw [kappa_eq_one_sub_dist_sq]
  linarith

/-- **Both groups occur.** There is a structure satisfying all hypotheses in which every point has
exactly one point of reading zero, whose group at each base point is the group of unit quaternions
with the reading `(1 + ⟪x, y⟫) / 2`. There is another one in which every point has several points of
reading zero, whose group at each base point is `SO(3)` with the reading `(1 + tr (x y⁻¹)) / 4`. -/
theorem su2_and_so3_occur :
    (∃ (N : Type) (C : TernaryComparison N), ReadingComplete C ∧
      C.ChainConnected ∧ (∃ r, C.HasFeatureRank r) ∧ C.Noncommutative ∧
      (∀ x, ∃! y, C.kappa x y = 0) ∧ ∀ o : N,
        letI := readingTopology C
        letI := C.groupAt o
        ∃ e : N ≃ₜ* unitary ℍ[ℝ], ∀ x y : N,
          C.kappa x y = (1 + ⟪(e x : ℍ[ℝ]), (e y : ℍ[ℝ])⟫_ℝ) / 2) ∧
    (∃ (N : Type) (C : TernaryComparison N), ReadingComplete C ∧
      C.ChainConnected ∧ (∃ r, C.HasFeatureRank r) ∧ C.Noncommutative ∧
      (∀ x, ∃ y z, y ≠ z ∧ C.kappa x y = 0 ∧ C.kappa x z = 0) ∧ ∀ o : N,
        letI := readingTopology C
        letI := C.groupAt o
        ∃ e : N ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x y : N,
          C.kappa x y = (1 + Matrix.trace
            ((e x * (e y)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
              Matrix (Fin 3) (Fin 3) ℝ)) / 4) := by
  have := compact_unitQuat
  constructor
  · refine ⟨unitary ℍ[ℝ], quaternionModel, quaternionModel_readingComplete,
      quaternionModel_chainConnected, ⟨5, quaternionModel_hasFeatureRank_five⟩,
      quaternionModel_noncommutative, fun x => ?_, fun o => ?_⟩
    · have h : ∀ y, quaternionModel.kappa x y = 0 ↔ y = -x := by
        intro y
        have h1 : quaternionModel.kappa x (-y) = 1 - quaternionModel.kappa x y := by
          change (1 + ⟪(x : ℍ[ℝ]), ((-y : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 =
            1 - (1 + ⟪(x : ℍ[ℝ]), (y : ℍ[ℝ])⟫_ℝ) / 2
          rw [Unitary.coe_neg, inner_neg_right]
          ring
        constructor
        · intro h0
          rw [h0, sub_zero, quaternionModel.kappa_eq_one_iff] at h1
          rw [h1, neg_neg]
        · rintro rfl
          rw [neg_neg, quaternionModel.kappa_self] at h1
          linarith
      exact ⟨-x, (h _).mpr rfl, fun y hy => (h y).mp hy⟩
    · have ht := readingTopology_eq_of_compact quaternionModel
        (fun x => continuous_kappa_quaternionModel.comp (continuous_const.prodMk continuous_id))
        ⟨5, quaternionModel_hasFeatureRank_five⟩
      obtain ⟨e, he⟩ := groupAt_equiv quaternionModel (fun _ _ _ => rfl) ht o
        (ContinuousMulEquiv.refl _) (fun x => o⁻¹ * x) (fun _ => rfl)
      refine ⟨e, fun x y => ?_⟩
      rw [he, he]
      have h := quaternionModel.kappa_tri_left 1 o x y
      change quaternionModel.kappa (1 * o⁻¹ * x) (1 * o⁻¹ * y) = _ at h
      rw [one_mul] at h
      exact h.symm
  · obtain ⟨hnc, hconn, -, hC, hr, hz⟩ := projectiveModel_featureRank_ten
    have hr' : ∃ r, projectiveModel.HasFeatureRank r := ⟨10, (hr 10).mpr le_rfl⟩
    refine ⟨ProjectiveQuaternion, projectiveModel, hC, hconn, hr', hnc, hz, fun o => ?_⟩
    obtain ⟨e₀, -, he₀⟩ := exists_rotation_equiv
    have ht := readingTopology_eq_of_compact projectiveModel (fun x => by
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
      refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
      change Continuous fun q : unitary ℍ[ℝ] => ⟪(p : ℍ[ℝ]), (q : ℍ[ℝ])⟫_ℝ ^ 2
      fun_prop) hr'
    obtain ⟨e, he⟩ := groupAt_equiv projectiveModel (fun _ _ _ => rfl) ht o e₀
      (fun x => e₀ (o⁻¹ * x)) (fun _ => rfl)
    refine ⟨e, fun x y => ?_⟩
    rw [he, he, ← he₀]
    have h := projectiveModel.kappa_tri_left 1 o x y
    change projectiveModel.kappa (1 * o⁻¹ * x) (1 * o⁻¹ * y) = _ at h
    rw [one_mul] at h
    exact h.symm

end D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison
