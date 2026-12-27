/- GID: D5/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Connected orthogonal groups with plane-closed Lie algebra: commutative, SU(2), SO(3). -/
import D5.S3.Geometry.Rotations.UnitQuaternionQuotients
import D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence
import D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover

/-!
# Connected orthogonal groups with plane-closed Lie algebra

`planeClosed_group_tfae`: for a connected locally compact group with a faithful continuous
orthogonal representation the following are equivalent. The span of `X, Y, [X, Y]` is a subalgebra
of the Lie algebra for all `X, Y`; the Lie algebra is abelian or `su(2)`; the group is commutative,
or the group of unit quaternions, that is `SU(2)`, or `SO(3)`. The Lie algebra is `su(2)` exactly
for the last two groups.

Every compact connected Lie group has such a representation, but the group need not be compact: the
real line has one as well. The Lie algebra may be computed in any faithful continuous representation
by units of a Banach algebra.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups

open Filter Topology Module Submodule
open scoped Quaternion InnerProductSpace Matrix
open D5.S3.Algebra.PlaneClosedLie.Classification
open D5.S3.Algebra.PlaneClosedLie.CompactForm
open D5.S3.Geometry.Rotations.UnitQuaternionQuotients
open D5.S3.Quantum.Analysis.LinearGroups.ExponentialChart
open D5.S3.Quantum.Analysis.LinearGroups.OneParameterGenerators
open D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence
open D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover

attribute [local instance] LieRing.ofAssociativeRing

variable {G : Type*} [TopologicalSpace G] [Group G]

private theorem planeClosed_congr {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L']
    [LieAlgebra ℝ L'] (e : L ≃ₗ⁅ℝ⁆ L') (h : PlaneClosed ℝ L) : PlaneClosed ℝ L' := by
  have h0 : PlaneClosed ℝ L ↔ ∀ X Y : L, ⁅X, ⁅X, Y⁆⁆ ∈ Submodule.span ℝ {X, Y, ⁅X, Y⁆} :=
    planeClosed_tfae.1.out 1 2
  have h0' : PlaneClosed ℝ L' ↔ ∀ X Y : L', ⁅X, ⁅X, Y⁆⁆ ∈ Submodule.span ℝ {X, Y, ⁅X, Y⁆} :=
    planeClosed_tfae.1.out 1 2
  refine h0'.mpr fun X Y => ?_
  have h1 := Submodule.mem_map_of_mem (f := (e : L →ₗ[ℝ] L')) (h0.mp h (e.symm X) (e.symm Y))
  rw [Submodule.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h1
  have h2 : e ⁅e.symm X, e.symm Y⁆ = ⁅X, Y⁆ := by
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]
  have h3 : e ⁅e.symm X, ⁅e.symm X, e.symm Y⁆⁆ = ⁅X, ⁅X, Y⁆⁆ := by
    rw [LieEquiv.map_lie, h2, LieEquiv.apply_symm_apply]
  have h4 : e ⁅e.symm X, ⁅e.symm X, e.symm Y⁆⁆ ∈
      Submodule.span ℝ {X, Y, e ⁅e.symm X, e.symm Y⁆} := by simpa using h1
  rwa [h2, h3] at h4

/-- A Lie subalgebra on which three linear coordinates vanish only at `0` is plane-closed. -/
private theorem planeClosed_of_coordinates {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    (S : LieSubalgebra ℝ A) (φ : A →ₗ[ℝ] (Fin 3 → ℝ)) (h : ∀ X ∈ S, φ X = 0 → X = 0) :
    PlaneClosed ℝ S := by
  let f : S →ₗ[ℝ] (Fin 3 → ℝ) := φ.comp S.toSubmodule.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun X hX => Subtype.ext (h X X.2 hX)
  have : FiniteDimensional ℝ S := FiniteDimensional.of_injective f hf
  have hr : finrank ℝ S ≤ 3 := by simpa using LinearMap.finrank_le_finrank_of_injective hf
  have h3 : PlaneClosed ℝ S ↔ ∀ X Y : S, Module.rank ℝ (LieSubalgebra.lieSpan ℝ S {X, Y}) ≤ 3 :=
    planeClosed_tfae.1.out 1 3
  refine h3.mpr fun X Y =>
    (Submodule.rank_le (LieSubalgebra.lieSpan ℝ S {X, Y}).toSubmodule).trans ?_
  rw [← finrank_eq_rank]
  exact_mod_cast hr

private theorem star_generator {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [StarRing A] [StarModule ℝ A] (ρ : G →* Aˣ)
    (hρ : ∀ g, star ((ρ g : Aˣ) : A) * ((ρ g : Aˣ) : A) = 1) {X : A}
    (hX : IsOneParameterGenerator ρ X) : star X = -X := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let s : A →ₗ[ℝ] A :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x => by
        rw [star_smul, star_trivial]
        rfl }
  have : ContinuousStar A := ⟨s.continuous_of_finiteDimensional⟩
  obtain ⟨γ, -, hγ⟩ := hX
  have h1 : ∀ t : ℝ, NormedSpace.exp (t • star X) * NormedSpace.exp (t • X) = 1 := by
    intro t
    have h := hρ (γ t)
    rw [hγ t, NormedSpace.star_exp, star_smul, star_trivial] at h
    exact h
  have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (star X) 0).mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0)
  have hd0 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • star X) * NormedSpace.exp (t • X))
      0 0 := by
    simp only [h1]
    exact hasDerivAt_const 0 1
  have h := hd.unique hd0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- In a commutative group the one-parameter generators commute. -/
private theorem lie_eq_zero_of_commutative {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (ρ : G →* Aˣ) (hcomm : ∀ a b : G, a * b = b * a) {X Y : A}
    (hX : IsOneParameterGenerator ρ X) (hY : IsOneParameterGenerator ρ Y) : ⁅X, Y⁆ = 0 := by
  obtain ⟨γ, -, hγ⟩ := hX
  obtain ⟨δ, -, hδ⟩ := hY
  have h1 : ∀ s t : ℝ, NormedSpace.exp (s • X) * NormedSpace.exp (t • Y) =
      NormedSpace.exp (t • Y) * NormedSpace.exp (s • X) := fun s t => by
    rw [← hγ, ← hδ, ← Units.val_mul, ← map_mul, hcomm, map_mul, Units.val_mul]
  have h2 : ∀ t : ℝ, X * NormedSpace.exp (t • Y) = NormedSpace.exp (t • Y) * X := fun t => by
    have hX0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have h3 := hX0.mul_const (NormedSpace.exp (t • Y))
    simp only [h1] at h3
    simpa using h3.unique (hX0.const_mul (NormedSpace.exp (t • Y)))
  have hY0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
  have h4 := hY0.const_mul X
  simp only [h2] at h4
  rw [Ring.lie_def, sub_eq_zero]
  simpa using h4.unique (hY0.mul_const X)

private theorem continuous_toUnits {A : Type*} [Monoid A] [StarMul A] [TopologicalSpace A]
    [ContinuousStar A] : Continuous (Unitary.toUnits : unitary A →* Aˣ) :=
  Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.star⟩

/-- The Lie algebra of a locally compact group embedded in the unit quaternions is plane-closed. -/
private theorem planeClosed_unitQuat [IsTopologicalGroup G] [LocallyCompactSpace G]
    (f : G →* unitary ℍ[ℝ]) (hf : Continuous f) (hfi : Function.Injective f) :
    PlaneClosed ℝ (generatorSubalgebra ((Unitary.toUnits : unitary ℍ[ℝ] →* ℍ[ℝ]ˣ).comp f)
      (continuous_toUnits.comp hf) (Unitary.toUnits_injective.comp hfi)) := by
  refine planeClosed_of_coordinates _
    { toFun := fun w => ![w.imI, w.imJ, w.imK]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c w => by ext i; fin_cases i <;> simp } fun X hX h => ?_
  have : StarModule ℝ ℍ[ℝ] := ⟨fun r x => by rw [Quaternion.star_smul, star_trivial r]⟩
  have h1 := star_generator _ (fun g => Unitary.star_mul_self_of_mem (f g).2) hX
  have h2 := congrArg QuaternionAlgebra.re h1
  have hI : X.imI = 0 := congrFun h 0
  have hJ : X.imJ = 0 := congrFun h 1
  have hK : X.imK = 0 := congrFun h 2
  have hr : X.re = 0 := by
    simp at h2
    linarith
  exact Quaternion.ext _ _ hr hI hJ hK

section Matrices

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The inclusion of the rotation group into the invertible matrices. -/
private noncomputable def rotationUnits :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ where
  toFun R := Unitary.toUnits (⟨R, R.2.1⟩ : Matrix.orthogonalGroup (Fin 3) ℝ)
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

private theorem continuous_rotationUnits : Continuous rotationUnits :=
  Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.star⟩

private theorem rotationUnits_injective : Function.Injective rotationUnits := fun _ _ h =>
  Subtype.ext (congrArg Units.val h)

/-- The Lie algebra of a locally compact group embedded in `SO(3)` is plane-closed. -/
private theorem planeClosed_rotation [IsTopologicalGroup G] [LocallyCompactSpace G]
    (f : G →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hf : Continuous f)
    (hfi : Function.Injective f) :
    PlaneClosed ℝ (generatorSubalgebra (rotationUnits.comp f) (continuous_rotationUnits.comp hf)
      (rotationUnits_injective.comp hfi)) := by
  refine planeClosed_of_coordinates _
    { toFun := fun X : Matrix (Fin 3) (Fin 3) ℝ => ![X 0 1, X 0 2, X 1 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c w => by ext i; fin_cases i <;> simp } fun X hX h => ?_
  have h1 := star_generator _ (fun g => (f g).2.1.1) hX
  have h2 : ∀ i j, X j i = -X i j := fun i j => by
    have := congrFun (congrFun h1 i) j
    simpa [Matrix.star_apply] using this
  have h01 : X 0 1 = 0 := congrFun h 0
  have h02 : X 0 2 = 0 := congrFun h 1
  have h12 : X 1 2 = 0 := congrFun h 2
  ext i j
  have hd : ∀ i, X i i = 0 := fun i => by linarith [h2 i i]
  fin_cases i <;> fin_cases j <;> simp [hd, h01, h02, h12, h2 0 1, h2 0 2, h2 1 2]

variable {n : ℕ} [IsTopologicalGroup G]

/-- A continuous orthogonal representation, as a representation by invertible matrices. -/
private noncomputable def orthogonalUnits (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) :
    G →* (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  Unitary.toUnits.comp ρ

omit [IsTopologicalGroup G] in
private theorem continuous_orthogonalUnits {ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ}
    (hc : Continuous ρ) : Continuous (orthogonalUnits ρ) :=
  Units.continuous_iff.mpr ⟨continuous_subtype_val.comp hc, (continuous_subtype_val.comp hc).star⟩

omit [IsTopologicalGroup G] [TopologicalSpace G] in
private theorem orthogonalUnits_injective {ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ}
    (hi : Function.Injective ρ) : Function.Injective (orthogonalUnits ρ) :=
  Unitary.toUnits_injective.comp hi

/-- If the one-parameter generators commute, a preconnected group is commutative. -/
private theorem commutative_of_generators {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [LocallyCompactSpace G] [PreconnectedSpace G] (ρ : G →* Aˣ)
    (hc : Continuous ρ) (hi : Function.Injective ρ)
    (hab : ∀ X Y : generatorSubalgebra ρ hc hi, ⁅X, Y⁆ = 0) (a b : G) : a * b = b * a := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨ε, -, hρε, U, -, hU0, hU⟩ := exists_exp_chart ρ hc hi
  have hε0 : ε 0 = 1 := hi (Units.ext (by
    rw [hρε, ZeroMemClass.coe_zero, NormedSpace.exp_zero, map_one, Units.val_one]))
  have hcomm : ∀ X Y : generatorSubalgebra ρ hc hi, Commute (ε X) (ε Y) := by
    intro X Y
    have hXY : Commute (X : A) (Y : A) := by
      have h := congrArg Subtype.val (hab X Y)
      exact sub_eq_zero.1 h
    refine hi (Units.ext ?_)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hρε, hρε,
      ← NormedSpace.exp_add_of_commute hXY, ← NormedSpace.exp_add_of_commute hXY.symm, add_comm]
  have hSo : IsOpen (ε '' U) := by
    rw [← Set.range_domRestrict]
    exact hU.isOpen_range
  set H := Subgroup.closure (ε '' U)
  have hHo : IsOpen (H : Set G) :=
    H.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (hSo.mem_nhds ⟨0, hU0, hε0⟩)
      Subgroup.subset_closure)
  have hH : (H : Set G) = Set.univ :=
    IsClopen.eq_univ ⟨H.isClosed_of_isOpen hHo, hHo⟩ ⟨1, H.one_mem⟩
  have hpair : (ε '' U).Pairwise Commute := by
    rintro _ ⟨X, -, rfl⟩ _ ⟨Y, -, rfl⟩ -
    exact hcomm X Y
  have hle := Subgroup.closure_le_centralizer_centralizer (ε '' U)
  have hmem : ∀ a : G, a ∈ H := fun a => by
    rw [← SetLike.mem_coe, hH]
    trivial
  exact Set.centralizer_centralizer_comm_of_comm hpair a (hle (hmem a)) b (hle (hmem b))

/-- The form `-tr (X Y)` on the Lie algebra of an orthogonal representation. -/
private noncomputable def traceForm {n : ℕ} (S : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => -Matrix.trace
      ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)))
    (fun X X' Y => by
      rw [AddMemClass.coe_add, add_mul, Matrix.trace_add, neg_add])
    (fun c X Y => by
      rw [SetLike.val_smul, smul_mul_assoc, Matrix.trace_smul, smul_neg])
    (fun X Y Y' => by
      rw [AddMemClass.coe_add, mul_add, Matrix.trace_add, neg_add])
    (fun c X Y => by
      rw [SetLike.val_smul, mul_smul_comm, Matrix.trace_smul, smul_neg])

/-- `i` and `j` do not commute. -/
private theorem unitQuat_not_commutative : ¬ ∀ p q : unitary ℍ[ℝ], p * q = q * p := by
  intro h
  have hi : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
    rw [Unitary.mem_iff]
    constructor <;> ext <;> simp
  have hj : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
    rw [Unitary.mem_iff]
    constructor <;> ext <;> simp
  have h1 := congrArg (fun p : unitary ℍ[ℝ] => (p : ℍ[ℝ]).imK) (h ⟨_, hi⟩ ⟨_, hj⟩)
  norm_num [Quaternion.imK_mul] at h1

/-- A half turn about one axis and a turn that permutes the axes do not commute. -/
private theorem rotation_not_commutative :
    ¬ ∀ P Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ, P * Q = Q * P := by
  intro h
  have hP : !![(1 : ℝ), 0, 0; 0, -1, 0; 0, 0, -1] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, by simp [Matrix.det_fin_three]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hQ : !![(0 : ℝ), 0, 1; 1, 0, 0; 0, 1, 0] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, by simp [Matrix.det_fin_three]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have h1 := congrFun (congrFun (congrArg Subtype.val (h ⟨_, hP⟩ ⟨_, hQ⟩)) 0) 2
  norm_num [Matrix.mul_apply, Fin.sum_univ_three] at h1

/-- **Connected orthogonal groups with plane-closed Lie algebra.** Let `G` be a connected locally
compact group with a faithful continuous orthogonal representation, for example a compact connected
Lie group, and compute its Lie algebra in any faithful continuous homomorphism `σ` into the units of
a real Banach algebra. The following are equivalent: the span of `X, Y, [X, Y]` is a subalgebra for
all `X, Y`; the Lie algebra is abelian or `su(2)`; the group is commutative, or the group of unit
quaternions, or `SO(3)`. The Lie algebra is `su(2)` exactly for the last two groups. -/
theorem planeClosed_group_tfae [LocallyCompactSpace G] [PreconnectedSpace G]
    (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hc : Continuous ρ) (hi : Function.Injective ρ)
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (σ : G →* Aˣ)
    (hσ : Continuous σ) (hσi : Function.Injective σ) :
    [PlaneClosed ℝ (generatorSubalgebra σ hσ hσi),
      (∀ X ∈ generatorSubalgebra σ hσ hσi, ∀ Y ∈ generatorSubalgebra σ hσ hσi, ⁅X, Y⁆ = 0) ∨
        Nonempty (generatorSubalgebra σ hσ hσi ≃ₗ⁅ℝ⁆ su2),
      (∀ a b : G, a * b = b * a) ∨ Nonempty (G ≃ₜ* unitary ℍ[ℝ]) ∨
        Nonempty (G ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ)].TFAE ∧
    (Nonempty (generatorSubalgebra σ hσ hσi ≃ₗ⁅ℝ⁆ su2) ↔ Nonempty (G ≃ₜ* unitary ℍ[ℝ]) ∨
      Nonempty (G ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ)) := by
  have hc' := continuous_orthogonalUnits hc
  have hi' := orthogonalUnits_injective hi
  obtain ⟨e, -, -⟩ :=
    existsUnique_generatorSubalgebra_equiv σ hσ hσi (orthogonalUnits ρ) hc' hi'
  -- plane-closed implies abelian or `su(2)`
  have h12 : PlaneClosed ℝ (generatorSubalgebra σ hσ hσi) →
      (∀ X Y : generatorSubalgebra (orthogonalUnits ρ) hc' hi', ⁅X, Y⁆ = 0) ∨
        Nonempty (generatorSubalgebra σ hσ hσi ≃ₗ⁅ℝ⁆ su2) := by
    intro h
    have h1 := planeClosed_congr e h
    have hstar : ∀ X : generatorSubalgebra (orthogonalUnits ρ) hc' hi',
        (X : Matrix (Fin n) (Fin n) ℝ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℝ) := fun X =>
      star_generator (orthogonalUnits ρ) (fun g => (ρ g).2.1) X.2
    have hpos : ∀ X : generatorSubalgebra (orthogonalUnits ρ) hc' hi', X ≠ 0 →
        0 < traceForm _ X X := by
      intro X hX
      have h2 : traceForm _ X X =
          Matrix.trace ((X : Matrix (Fin n) (Fin n) ℝ)ᴴ * (X : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [hstar, neg_mul, Matrix.trace_neg]
        rfl
      rw [h2]
      refine lt_of_le_of_ne ?_ fun h3 => hX (Subtype.ext
        (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h3.symm))
      rw [Matrix.trace]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg _
    have hinv : ∀ X Y Z : generatorSubalgebra (orthogonalUnits ρ) hc' hi',
        traceForm _ ⁅X, Y⁆ Z = -traceForm _ Y ⁅X, Z⁆ := by
      intro X Y Z
      have key : ∀ x y z : Matrix (Fin n) (Fin n) ℝ, -Matrix.trace ((x * y - y * x) * z) =
          - -Matrix.trace (y * (x * z - z * x)) := by
        intro x y z
        rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc,
          Matrix.trace_mul_cycle y z x]
        ring
      exact key X Y Z
    exact ((planeClosed_iff_of_posDef (traceForm _) hpos hinv).mp h1).imp_right
      fun ⟨e'⟩ => ⟨e.trans e'⟩
  -- the Lie algebra `su(2)` determines the group up to a sign
  have h23 : Nonempty (generatorSubalgebra σ hσ hσi ≃ₗ⁅ℝ⁆ su2) →
      Nonempty (G ≃ₜ* unitary ℍ[ℝ]) ∨
        Nonempty (G ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
    rintro ⟨e'⟩
    have : T2Space G := T2Space.of_injective_continuous hi hc
    obtain ⟨F, hF, hFs, hFk, -⟩ :=
      exists_cover_of_generatorSubalgebra_su2 (orthogonalUnits ρ) hc' hi' ⟨e.symm.trans e'⟩
    exact (equiv_of_kernel_in_sign F hF hFs hFk).imp (fun ⟨f, _⟩ => ⟨f⟩) fun ⟨f, _⟩ => ⟨f⟩
  have h31 : Nonempty (G ≃ₜ* unitary ℍ[ℝ]) ∨
      Nonempty (G ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ) →
        PlaneClosed ℝ (generatorSubalgebra σ hσ hσi) := by
    rintro (h | h)
    · obtain ⟨f⟩ := h
      obtain ⟨e, -, -⟩ := existsUnique_generatorSubalgebra_equiv
        ((Unitary.toUnits : unitary ℍ[ℝ] →* ℍ[ℝ]ˣ).comp f.toMulEquiv.toMonoidHom)
        (continuous_toUnits.comp f.continuous_toFun)
        (Unitary.toUnits_injective.comp f.toMulEquiv.injective) σ hσ hσi
      exact planeClosed_congr e (planeClosed_unitQuat f.toMulEquiv.toMonoidHom f.continuous_toFun
        f.toMulEquiv.injective)
    · obtain ⟨f⟩ := h
      obtain ⟨e, -, -⟩ := existsUnique_generatorSubalgebra_equiv
        (rotationUnits.comp f.toMulEquiv.toMonoidHom)
        (continuous_rotationUnits.comp f.continuous_toFun)
        (rotationUnits_injective.comp f.toMulEquiv.injective) σ hσ hσi
      exact planeClosed_congr e (planeClosed_rotation f.toMulEquiv.toMonoidHom f.continuous_toFun
        f.toMulEquiv.injective)
  have hab : (∀ X Y : generatorSubalgebra (orthogonalUnits ρ) hc' hi', ⁅X, Y⁆ = 0) →
      ∀ a b : G, a * b = b * a := fun h a b => commutative_of_generators _ hc' hi' h a b
  constructor
  · tfae_have 1 → 3 := fun h => (h12 h).imp hab h23
    tfae_have 3 → 2 := by
      rintro (h | h)
      · exact Or.inl fun X hX Y hY => lie_eq_zero_of_commutative σ h hX hY
      · refine (h12 (h31 h)).imp_left fun h1 => ?_
        intro X hX Y hY
        exact lie_eq_zero_of_commutative σ (hab h1) hX hY
    tfae_have 2 → 1 := by
      rintro (h | h)
      · have h2 : PlaneClosed ℝ (generatorSubalgebra σ hσ hσi) ↔
            ∀ X Y : generatorSubalgebra σ hσ hσi, ⁅X, ⁅X, Y⁆⁆ ∈ span ℝ {X, Y, ⁅X, Y⁆} :=
          planeClosed_tfae.1.out 1 2
        refine h2.mpr fun X Y => ?_
        have h3 : ⁅X, ⁅X, Y⁆⁆ = 0 := Subtype.ext (h X X.2 _ ⁅X, Y⁆.2)
        rw [h3]
        exact zero_mem _
      · exact h31 (h23 h)
    tfae_finish
  · refine ⟨h23, fun h => (h12 (h31 h)).resolve_left fun h1 => ?_⟩
    rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · refine unitQuat_not_commutative fun p q => f.symm.injective ?_
      rw [map_mul, map_mul]
      exact hab h1 _ _
    · refine rotation_not_commutative fun p q => f.symm.injective ?_
      rw [map_mul, map_mul]
      exact hab h1 _ _

end Matrices

end D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups
