import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison
import Reg.Support.DependentFamily
import D5.S3.Quantum.AURICOmega.FiniteRankDimensionBound
import D5.S3.Quantum.AURICOmega.RayKernelFibreExtremum
import D5.S3.Quantum.AURICOmega.TernaryComparisonCompletion

/-! Source-bound audits of the theorems on comparison structures with plane-closed Lie algebra. The
models are the two structures of `su2_and_so3_occur` and the circle of the unit quaternions
`a + b i`, carried to an arbitrary universe. -/

namespace Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison

open _root_.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Algebra.PlaneClosedLie.Classification
open _root_.D5.S3.Quantum.Analysis.LinearGroups.OneParameterGenerators
open _root_.D5.S3.Quantum.AURICOmega.TernaryComparisonGroup
open _root_.D5.S3.Quantum.AURICOmega.TernaryComparisonIsomorphism
open _root_.D5.S3.Quantum.AURICOmega.TernaryComparisonCompletion
open _root_.D5.S3.Quantum.AURICOmega.FiniteRankDimensionBound
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.Quantum.AURICOmega.RayKernelFibreExtremum
open _root_.D5.S3.Quantum.AURICOmega.UnitQuaternionClosedSubgroup
open scoped Quaternion InnerProductSpace Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section
universe u v

attribute [local instance] LieRing.ofAssociativeRing

/-! ## Comparison structures in an arbitrary universe -/

/-- A comparison structure on the copy of its carrier in an arbitrary universe. -/
def lift {N : Type} (C : TernaryComparison N) : TernaryComparison (ULift.{u} N) where
  tri x y z := ⟨C.tri x.down y.down z.down⟩
  kappa x y := C.kappa x.down y.down
  tri_self_left x z := congrArg ULift.up (C.tri_self_left x.down z.down)
  tri_self_right x z := congrArg ULift.up (C.tri_self_right x.down z.down)
  tri_assoc x y z u v := congrArg ULift.up (C.tri_assoc x.down y.down z.down u.down v.down)
  kappa_symm x y := C.kappa_symm x.down y.down
  kappa_eq_one_iff x y := (C.kappa_eq_one_iff x.down y.down).trans ULift.ext_iff.symm
  kappa_nonneg x y := C.kappa_nonneg x.down y.down
  kappa_tri_right x y u v := C.kappa_tri_right x.down y.down u.down v.down
  kappa_tri_left u v x y := C.kappa_tri_left u.down v.down x.down y.down
  kappa_gram_nonneg n x c := C.kappa_gram_nonneg n (fun i => (x i).down) c

section Lift

variable {N : Type} {C : TernaryComparison N}

theorem lift_complete (h : ReadingComplete C) : ReadingComplete (lift.{u} C) := fun x hx => by
  obtain ⟨a, ha⟩ := h (fun n => (x n).down) hx
  exact ⟨⟨a⟩, ha⟩

theorem lift_chain (h : C.ChainConnected) : (lift.{u} C).ChainConnected := fun ε hε x y =>
  (h ε hε x.down y.down).lift ULift.up fun _ _ h => h

theorem lift_rank {r : ℕ} (h : C.HasFeatureRank r) : (lift.{u} C).HasFeatureRank r := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun x => φ x.down, fun x y => hφ x.down y.down⟩

theorem lift_noncommutative (h : C.Noncommutative) : (lift.{u} C).Noncommutative := by
  obtain ⟨x, y, z, h⟩ := h
  exact ⟨⟨x⟩, ⟨y⟩, ⟨z⟩, fun h' => h (congrArg ULift.down h')⟩

/-- The group of the copy is isomorphic to the group of the structure. -/
def liftEquiv (C : TernaryComparison N) (o : N) :
    letI := readingTopology (lift.{u} C)
    letI := (lift.{u} C).groupAt ⟨o⟩
    letI := readingTopology C
    letI := C.groupAt o
    ULift.{u} N ≃ₜ* N :=
  letI := readingTopology (lift.{u} C)
  letI := (lift.{u} C).groupAt ⟨o⟩
  letI := readingTopology C
  letI := C.groupAt o
  { toFun := ULift.down
    invFun := ULift.up
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := by
      refine continuous_def.mpr fun U hU x hx => ?_
      obtain ⟨ε, hε, h⟩ := hU x.down hx
      exact ⟨ε, hε, fun y hy => h y.down hy⟩
    continuous_invFun := by
      refine continuous_def.mpr fun U hU x hx => ?_
      obtain ⟨ε, hε, h⟩ := hU ⟨x⟩ hx
      exact ⟨ε, hε, fun y hy => h ⟨y⟩ hy⟩ }

end Lift

/-! ## The circle -/

/-- The unit quaternions `a + b i` are the points `cos t + sin t i`. -/
theorem circle_connected : PreconnectedSpace phaseCircle := by
  let f : ℝ → phaseCircle := fun t => ⟨⟨⟨Real.cos t, Real.sin t, 0, 0⟩,
    mem_unitary_of_normSq (by rw [Quaternion.normSq_def']; simp)⟩, rfl, rfl⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h1 : (fun t : ℝ => (⟨Real.cos t, Real.sin t, 0, 0⟩ : ℍ[ℝ])) =
        fun t => Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
      ext t <;> simp
    rw [h1]
    fun_prop
  refine ⟨?_⟩
  suffices hs : Function.Surjective f by
    rw [← hs.range_eq]
    exact isPreconnected_range hf
  rintro ⟨u, h1, h2⟩
  have h3 := sq_add_sq_coe_unitary u
  rw [h1, h2] at h3
  have h4 : ‖(⟨(u : ℍ[ℝ]).re, (u : ℍ[ℝ]).imI⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linarith
  obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff _).mp h4
  refine ⟨t, Subtype.ext (Subtype.ext ?_)⟩
  have h5 := congrArg Complex.re ht
  have h6 := congrArg Complex.im ht
  rw [Complex.exp_ofReal_mul_I_re] at h5
  rw [Complex.exp_ofReal_mul_I_im] at h6
  ext
  · exact h5
  · exact h6
  · exact h1.symm
  · exact h2.symm

/-- The circle of the unit quaternions `a + b i` in an arbitrary universe. -/
def Circ : Type u := ULift.{u} phaseCircle

/-- The comparison structure on the circle. -/
def circle : TernaryComparison Circ.{u} := lift (subgroupModel phaseCircle)

theorem circle_complete : ReadingComplete circle.{u} :=
  lift_complete ((subgroupModel_readingComplete_iff phaseCircle).mpr (by
    have h1 : Continuous fun q : unitary ℍ[ℝ] => (q : ℍ[ℝ]).imJ :=
      Quaternion.continuous_imJ.comp continuous_subtype_val
    have h2 : Continuous fun q : unitary ℍ[ℝ] => (q : ℍ[ℝ]).imK :=
      Quaternion.continuous_imK.comp continuous_subtype_val
    exact (isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)))

theorem circle_chain : circle.{u}.ChainConnected :=
  have := circle_connected
  lift_chain (chainConnected_of_connected _ fun _ => (continuous_kappa_quaternionModel.comp
    (continuous_const.prodMk continuous_subtype_val)).continuousAt)

theorem circle_rank : circle.{u}.HasFeatureRank 5 := by
  obtain ⟨φ, hφ⟩ := quaternionModel_hasFeatureRank_five
  exact ⟨fun x => φ x.down, fun x y => hφ x.down y.down⟩

theorem phase_comm (a b : phaseCircle) : a * b = b * a := by
  obtain ⟨a, h1, h2⟩ := a
  obtain ⟨b, h3, h4⟩ := b
  refine Subtype.ext (Subtype.ext ?_)
  change (a : ℍ[ℝ]) * (b : ℍ[ℝ]) = (b : ℍ[ℝ]) * (a : ℍ[ℝ])
  ext <;> simp [h1, h2, h3, h4] <;> ring

theorem circle_comm (x y z : Circ.{u}) : circle.tri x y z = circle.tri z y x := by
  refine congrArg ULift.up ?_
  change x.down * y.down⁻¹ * z.down = z.down * y.down⁻¹ * x.down
  rw [phase_comm x.down, mul_assoc, phase_comm x.down, ← mul_assoc, phase_comm y.down⁻¹]

/-- The unit quaternion `1` as a point of the circle. -/
def circleOne : Circ.{u} := ULift.up 1

/-- The unit quaternion `i` as a point of the circle. -/
def circleI : Circ.{u} := ULift.up ⟨unitI, rfl, rfl⟩

theorem circleI_ne : circleI.{u} ≠ circleOne := fun h => zero_ne_one (α := ℝ)
  (congrArg (fun q : ULift.{u} phaseCircle => ((q.down : unitary ℍ[ℝ]) : ℍ[ℝ]).re) h)

/-! ## Noncommuting elements and faithful representations -/

/-- A group isomorphic to the group of a noncommutative structure is not commutative. -/
theorem exists_not_comm {N : Type} {D : TernaryComparison N} (hD : D.Noncommutative) {G : Type*}
    [Group G] (o : N) (e : letI := D.groupAt o; N ≃* G) : ∃ a b : G, a * b ≠ b * a := by
  let := D.groupAt o
  obtain ⟨x, y, hxy⟩ := (D.noncommutative_iff o).mp hD
  refine ⟨e x, e y, fun h => hxy (e.injective ?_)⟩
  change e (x * y) = e (y * x)
  rw [map_mul, map_mul, h]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The group of a structure has a faithful continuous representation in a matrix algebra of any
universe. -/
theorem exists_units {M : Type u} (C : TernaryComparison M) (hC : ReadingComplete C)
    (hconn : C.ChainConnected) {k : ℕ} (hr : C.HasFeatureRank k) (o : M) :
    letI := readingTopology C
    letI := C.groupAt o
    ∃ (n : ℕ) (σ : M →* (ULift.{v} (Matrix (Fin n) (Fin n) ℝ))ˣ),
      Continuous σ ∧ Function.Injective σ := by
  let := readingTopology C
  let := C.groupAt o
  obtain ⟨-, -, -, n, -, ρ, hρ⟩ := compact_connected_group C hC hconn hr o
  refine ⟨n, (Units.map ((ULift.ringEquiv.{0, v} (R := Matrix (Fin n) (Fin n) ℝ)).symm :
    Matrix (Fin n) (Fin n) ℝ →* ULift.{v} (Matrix (Fin n) (Fin n) ℝ))).comp
      ((Unitary.toUnits (R := Matrix (Fin n) (Fin n) ℝ)).comp ρ),
      Units.continuous_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact continuous_uliftUp.comp (continuous_subtype_val.comp hρ.continuous)
  · exact continuous_uliftUp.comp
      (continuous_star.comp (continuous_subtype_val.comp hρ.continuous))
  · intro x y h
    exact hρ.injective (Subtype.ext (congrArg
      (fun z : (ULift.{v} (Matrix (Fin n) (Fin n) ℝ))ˣ =>
        (z : ULift.{v} (Matrix (Fin n) (Fin n) ℝ)).down) h))

/-! ## `compact_connected_group`: the faithful orthogonal representation -/
namespace Representation

set_option linter.checkUnivs false in
/-- The underlying function of a homomorphism `ρ` into an orthogonal group. -/
abbrev signature : Signature where
  Params := Σ M : Type u, Σ _ : TernaryComparison M, Σ _ : M, ℕ
  State p := letI := p.2.1.groupAt p.2.2.1; p.1 →* Matrix.orthogonalGroup (Fin p.2.2.2) ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → Matrix.orthogonalGroup (Fin p.2.2.2) ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p ρ => letI := p.2.1.groupAt p.2.2.1; ⇑ρ)
    (fun e => nomatch e)

/-- The constant function `1`. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => 1)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `compact_connected_group` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {M : Type u} (C : TernaryComparison M) (_ : ReadingComplete C) (_ : C.ChainConnected)
    {k : ℕ} (_ : C.HasFeatureRank k) (o : M),
    letI := readingTopology C
    letI := C.groupAt o
    IsTopologicalGroup M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      ∃ n ≤ k, ∃ ρ : M →* Matrix.orthogonalGroup (Fin n) ℝ,
        Topology.IsClosedEmbedding (r.readout () ⟨M, C, o, n⟩ ρ)

/-- A constant map is an embedding only of a point. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨⟨N, C, hC, hconn, ⟨k, hr⟩, ⟨x, y, z, hne⟩, -⟩, -⟩ := su2_and_so3_occur
  obtain ⟨-, -, -, n, -, ρ, hρ⟩ := h (lift.{u} C) (lift_complete hC) (lift_chain hconn) (lift_rank hr) ⟨x⟩
  let := readingTopology (lift.{u} C)
  have h1 : Topology.IsClosedEmbedding
      (fun _ : ULift.{u} N => (1 : Matrix.orthogonalGroup (Fin n) ℝ)) := hρ
  have h2 : (⟨C.tri x y z⟩ : ULift.{u} N) = ⟨C.tri z y x⟩ := h1.injective rfl
  exact hne (congrArg ULift.down h2)

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  obtain ⟨⟨N, C, hC, hconn, ⟨k, hr⟩, ⟨x, y, z, hne⟩, -⟩, -⟩ := su2_and_so3_occur
  obtain ⟨-, -, -, n, -, ρ, hρ⟩ :=
    compact_connected_group (lift.{u} C) (lift_complete hC) (lift_chain hconn) (lift_rank hr) ⟨x⟩
  let := (lift.{u} C).groupAt ⟨x⟩
  refine ⟨⟨ULift.{u} N, lift C, ⟨x⟩, n⟩, ρ, 1, fun h => hne ?_⟩
  let := readingTopology (lift.{u} C)
  have h0 : ∀ a : ULift.{u} N, ρ a = 1 := fun a => congrFun h a
  have h1 : (⟨C.tri x y z⟩ : ULift.{u} N) = ⟨C.tri z y x⟩ := hρ.injective ((h0 _).trans (h0 _).symm)
  exact congrArg ULift.down h1

def source_registration :
    Registration arena.{u} (type_of% @compact_connected_group.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compact_connected_group.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Representation

def compact_connected_group_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@compact_connected_group.{u}) (Realization Representation.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison.compact_connected_group_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison.Representation.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Representation.arena.{u}⟩
  objectArena := .source ⟨Representation.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Representation.arena.{u} ⟨Representation.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Representation.signature.{u}
    (fun _ p ρ => letI := p.2.1.groupAt p.2.2.1; ⇑ρ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg",
        "body", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }
/-! ## `comparison_planeClosed_iff`: the transfer in the commutative alternative -/
namespace Commutative

set_option linter.checkUnivs false in
/-- The transfer `[x, y, z]` as a function of `z`. -/
abbrev signature : Signature where
  Params := Σ M : Type u, Σ _ : TernaryComparison M, Σ _ : M, M
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p z => p.2.1.tri p.2.2.1 p.2.2.2 z)
    (fun e => nomatch e)

/-- The last point in place of the transfer. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ _ z => z)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `comparison_planeClosed_iff` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {M : Type u} (C : TernaryComparison M) (hC : ReadingComplete C) (hconn : C.ChainConnected)
    {k : ℕ} (hr : C.HasFeatureRank k) (o : M) {A : Type v} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A],
    letI := readingTopology C
    letI := C.groupAt o
    haveI := (compact_connected_group C hC hconn hr o).1
    haveI := (compact_connected_group C hC hconn hr o).2.1
    ∀ (σ : M →* Aˣ) (hσ : Continuous σ) (hσi : Function.Injective σ),
      PlaneClosed ℝ (generatorSubalgebra σ hσ hσi) ↔
        (∀ x y z : M, r.readout () ⟨M, C, x, y⟩ z = C.tri z y x) ∨
          Nonempty (M ≃ₜ* unitary ℍ[ℝ]) ∨
          Nonempty (M ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- The identity `z = [z, y, x]` for all points would leave only one point. The circle is a
commutative structure with more than one point. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  let := readingTopology circle.{u}
  let := circle.{u}.groupAt circleOne
  have hab : ∀ a b : Circ.{u}, a * b = b * a := fun a b => circle_comm a circleOne b
  obtain ⟨n, σ, hσ, hσi⟩ :=
    exists_units.{u, v} circle.{u} circle_complete circle_chain circle_rank circleOne
  have h1 := (comparison_planeClosed_iff circle.{u} circle_complete circle_chain circle_rank circleOne
    σ hσ hσi).mpr (Or.inl circle_comm)
  obtain ⟨⟨N, D, -, -, -, hD, -, hN⟩, N', D', -, -, -, hD', -, hN'⟩ := su2_and_so3_occur
  rcases (h circle.{u} circle_complete circle_chain circle_rank circleOne σ hσ hσi).mp h1 with
    h2 | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have h5 : circleOne.{u} = circle.tri circleOne circleOne circleI := h2 circleI circleOne circleOne
    rw [circle.tri_self_left] at h5
    exact circleI_ne h5.symm
  · obtain ⟨o, -⟩ := id hD
    let := readingTopology D
    let := D.groupAt o
    obtain ⟨f, -⟩ := hN o
    obtain ⟨a, b, hne⟩ := exists_not_comm hD o f.toMulEquiv
    exact hne (e.symm.injective (by rw [map_mul, map_mul, hab]))
  · obtain ⟨o, -⟩ := id hD'
    let := readingTopology D'
    let := D'.groupAt o
    obtain ⟨f, -⟩ := hN' o
    obtain ⟨a, b, hne⟩ := exists_not_comm hD' o f.toMulEquiv
    exact hne (e.symm.injective (by rw [map_mul, map_mul, hab]))

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  refine ⟨⟨Circ.{u}, circle, circleOne, circleOne⟩, circleI, circleOne.{u}, ?_⟩
  change circle.tri circleOne circleOne circleI ≠ circle.tri circleOne circleOne circleOne
  rw [circle.tri_self_left, circle.tri_self_left]
  exact circleI_ne

def source_registration :
    Registration arena.{u, v} (type_of% @comparison_planeClosed_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@comparison_planeClosed_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Commutative

def comparison_planeClosed_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@comparison_planeClosed_iff.{u, v}) (Realization Commutative.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison.comparison_planeClosed_iff_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison.Commutative.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Commutative.arena.{u, v}⟩
  objectArena := .source ⟨Commutative.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Commutative.arena.{u, v} ⟨Commutative.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Commutative.signature.{u}
    (fun _ p z => p.2.1.tri p.2.2.1 p.2.2.2 z)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison
    definition := none
    coordinates := #[0, 1, 14, 15]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "fn", "arg", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }
/-! ## `central_involution_of_unique_reading`: the reading in the uniqueness condition -/
namespace Unique

set_option linter.checkUnivs false in
/-- The reading `κ(o, y)` as a function of `y`. -/
abbrev signature : Signature where
  Params := Σ M : Type u, Σ _ : TernaryComparison M, M
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p y => p.2.1.kappa p.2.2 y)
    (fun e => nomatch e)

/-- The constant value `-1`, which is not a reading. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => -1)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `central_involution_of_unique_reading` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {M : Type u} (C : TernaryComparison M) {o z : M} (_ : z ≠ o)
    (_ : ∀ y, r.readout () ⟨M, C, o⟩ y = C.kappa o z → y = z),
    letI := C.groupAt o
    z * z = 1 ∧ (∀ g : M, g * z = z * g) ∧
      IsEmpty (M ≃* Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- With the constant value `-1` the condition holds for every point; the rotation group is a
comparison structure. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨-, N, C, -, -, -, ⟨o, -⟩, hz, he⟩ := su2_and_so3_occur
  obtain ⟨y, -, -, hy, -⟩ := hz o
  obtain ⟨e, -⟩ := he o
  have hne : (⟨y⟩ : ULift.{u} N) ≠ ⟨o⟩ := fun h1 => by
    have h2 : y = o := congrArg ULift.down h1
    rw [h2, (C.kappa_eq_one_iff o o).mpr rfl] at hy
    exact one_ne_zero hy
  have h2 := (h (lift.{u} C) hne fun a ha => by
    have h3 := (lift.{u} C).kappa_nonneg ⟨o⟩ ⟨y⟩
    rw [← ha] at h3
    exact absurd (show (0 : ℝ) ≤ -1 from h3) (by norm_num)).2.2
  let := readingTopology (lift.{u} C)
  let := (lift.{u} C).groupAt ⟨o⟩
  let := readingTopology C
  let := C.groupAt o
  exact h2.false ((liftEquiv C o).trans e).toMulEquiv

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  obtain ⟨-, N, C, -, -, -, ⟨o, -⟩, hz, -⟩ := su2_and_so3_occur
  obtain ⟨y, -, -, hy, -⟩ := hz o
  refine ⟨⟨ULift.{u} N, lift C, ⟨o⟩⟩, (⟨y⟩ : ULift.{u} N), (⟨o⟩ : ULift.{u} N), ?_⟩
  change C.kappa o y ≠ C.kappa o o
  rw [hy, (C.kappa_eq_one_iff o o).mpr rfl]
  exact zero_ne_one

def source_registration :
    Registration arena.{u} (type_of% @central_involution_of_unique_reading.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@central_involution_of_unique_reading.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Unique

def central_involution_of_unique_reading_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@central_involution_of_unique_reading.{u}) (Realization Unique.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison.central_involution_of_unique_reading_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison.Unique.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Unique.arena.{u}⟩
  objectArena := .source ⟨Unique.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Unique.arena.{u} ⟨Unique.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Unique.signature.{u}
    (fun _ p y => p.2.1.kappa p.2.2 y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "domain", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }
/-! ## `su2_and_so3_occur`: the reading in the condition on opposite points -/
namespace Reading

set_option linter.checkUnivs false in
/-- The reading `κ(x, y)` as a function of `y`. -/
abbrev signature : Signature where
  Params := Σ N : Type, Σ _ : TernaryComparison N, N
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p y => p.2.1.kappa p.2.2 y)
    (fun e => nomatch e)

/-- The constant value `0`. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `su2_and_so3_occur` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature
  Law r := (∃ (N : Type) (C : TernaryComparison N), ReadingComplete C ∧
      C.ChainConnected ∧ (∃ r, C.HasFeatureRank r) ∧ C.Noncommutative ∧
      (∀ x, ∃! y, r.readout () ⟨N, C, x⟩ y = 0) ∧ ∀ o : N,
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
              Matrix (Fin 3) (Fin 3) ℝ)) / 4)

/-- If the reading vanished everywhere, a unique point of reading zero would force the space to be
one point. -/
theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨⟨N, C, -, -, -, ⟨x, y, z, hne⟩, hu, -⟩, -⟩
  exact hne ((hu x).unique rfl rfl)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨-, N, C, -, -, -, ⟨o, -⟩, hz, -⟩ := su2_and_so3_occur
  obtain ⟨y, -, -, hy, -⟩ := hz o
  refine ⟨⟨N, C, o⟩, y, o, ?_⟩
  change C.kappa o y ≠ C.kappa o o
  rw [hy, (C.kappa_eq_one_iff o o).mpr rfl]
  exact zero_ne_one

def source_registration :
    Registration arena (type_of% @su2_and_so3_occur) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@su2_and_so3_occur, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Reading

def su2_and_so3_occur_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@su2_and_so3_occur) (Realization Reading.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison.su2_and_so3_occur_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison.Reading.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Reading.arena⟩
  objectArena := .source ⟨Reading.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Reading.arena ⟨Reading.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Reading.signature
    (fun _ p y => p.2.1.kappa p.2.2 y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg",
        "body", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison
