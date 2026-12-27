import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover
import Reg.Support.DependentFamily
import D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison

/-! Source-bound audit of the theorem on connected groups with Lie algebra `su(2)`. The model is
the group of unit quaternions in arbitrary universes. -/

namespace Reg.D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover

open _root_.D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Algebra.PlaneClosedLie.CompactForm
open _root_.D5.S3.Quantum.Analysis.LinearGroups.OneParameterGenerators
open _root_.D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups
open _root_.D5.S3.Quantum.Algebra.Comparison.PlaneClosedComparison
open _root_.D5.S3.Quantum.AURICOmega.TernaryComparisonGroup
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open scoped Quaternion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section
universe u v

attribute [local instance] LieRing.ofAssociativeRing

/-! ## The unit quaternions in arbitrary universes -/

/-- The group of unit quaternions in an arbitrary universe. -/
abbrev Sphere : Type u := ULift.{u} (unitary ℍ[ℝ])

/-- The algebra of quaternions in an arbitrary universe. -/
abbrev Quat : Type v := ULift.{v} ℍ[ℝ]

/-- The unit quaternions form a compact space. -/
theorem compact_unitQuat : CompactSpace (unitary ℍ[ℝ]) :=
  isCompact_iff_compactSpace.mp (by
    rw [coe_unitary_eq_sphere]
    exact isCompact_sphere 0 1)

/-- The copy of the unit quaternions is the group of unit quaternions. -/
def sphereEquiv : Sphere.{u} ≃ₜ* unitary ℍ[ℝ] :=
  { MulEquiv.ulift with
    continuous_toFun := continuous_uliftDown
    continuous_invFun := continuous_uliftUp }

instance compact_sphere : CompactSpace Sphere.{u} :=
  have := compact_unitQuat
  sphereEquiv.{u}.toHomeomorph.symm.compactSpace

instance connected_sphere : ConnectedSpace Sphere.{u} :=
  have := pathConnectedSpace_unitary
  sphereEquiv.{u}.symm.surjective.connectedSpace sphereEquiv.{u}.symm.continuous

/-- The inclusion of the unit quaternions into the units of the quaternions. -/
def sphereUnits : Sphere.{u} →* Quat.{v}ˣ :=
  (Units.map ((ULift.ringEquiv.{0, v} (R := ℍ[ℝ])).symm : ℍ[ℝ] →* Quat.{v})).comp
    (Unitary.toUnits.comp sphereEquiv.{u}.toMulEquiv.toMonoidHom)

theorem sphereUnits_continuous : Continuous sphereUnits.{u, v} := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)
  · exact continuous_uliftUp.comp (continuous_star.comp
      (continuous_subtype_val.comp continuous_uliftDown))

theorem sphereUnits_injective : Function.Injective sphereUnits.{u, v} := fun _ _ h =>
  ULift.down_injective (Subtype.ext (congrArg (fun z : Quat.{v}ˣ => (z : Quat.{v}).down) h))

/-- The unit quaternions have a faithful continuous orthogonal representation. -/
theorem exists_orthogonal_rep : ∃ (n : ℕ) (ρ : unitary ℍ[ℝ] →* Matrix.orthogonalGroup (Fin n) ℝ),
    Continuous ρ ∧ Function.Injective ρ := by
  obtain ⟨⟨N, C, hC, hconn, ⟨r, hr⟩, hnc, -, he⟩, -⟩ := su2_and_so3_occur
  obtain ⟨o, -⟩ := hnc
  let := readingTopology C
  let := C.groupAt o
  obtain ⟨e, -⟩ := he o
  obtain ⟨-, -, -, n, -, ρ, hρ⟩ := compact_connected_group C hC hconn hr o
  exact ⟨n, ρ.comp e.symm.toMulEquiv.toMonoidHom, hρ.continuous.comp e.symm.continuous,
    hρ.injective.comp e.symm.injective⟩

/-- The Lie algebra of the unit quaternions is `su(2)`. -/
theorem sphere_su2 : Nonempty (generatorSubalgebra sphereUnits.{u, v} sphereUnits_continuous
    sphereUnits_injective ≃ₗ⁅ℝ⁆ su2) := by
  obtain ⟨n, ρ, hc, hi⟩ := exists_orthogonal_rep
  exact (planeClosed_group_tfae (ρ.comp sphereEquiv.{u}.toMulEquiv.toMonoidHom)
    (hc.comp sphereEquiv.{u}.continuous) (hi.comp sphereEquiv.{u}.injective) sphereUnits.{u, v}
    sphereUnits_continuous sphereUnits_injective).2.mpr (Or.inl ⟨sphereEquiv⟩)

/-- The unit quaternion `i` is neither `1` nor `-1`. -/
theorem unitI_ne : ¬ (unitI = 1 ∨ unitI = -1) := by
  rintro (h | h)
  · exact one_ne_zero (congrArg (fun q : unitary ℍ[ℝ] => (q : ℍ[ℝ]).imI) h)
  · exact one_ne_zero ((congrArg (fun q : unitary ℍ[ℝ] => (q : ℍ[ℝ]).imI) h).trans neg_zero)

/-! ## `exists_cover_of_generatorSubalgebra_su2`: the covering homomorphism -/
namespace Cover

set_option linter.checkUnivs false in
/-- The value `F p` of the homomorphism as a function of the unit quaternion `p`. -/
abbrev signature : Signature where
  Params := Σ G : Type u, Σ _ : Group G, unitary ℍ[ℝ] →* G
  State _ := unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p x => letI := p.2.1; p.2.2 x)
    (fun e => nomatch e)

/-- The constant value `1`. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; 1)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `exists_cover_of_generatorSubalgebra_su2` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {G : Type u} [TopologicalSpace G] [iG : Group G] [IsTopologicalGroup G] {A : Type v}
    [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [LocallyCompactSpace G]
    [PreconnectedSpace G] (ρ : G →* Aˣ) (hc : Continuous ρ) (hi : Function.Injective ρ)
    (_ : Nonempty (generatorSubalgebra ρ hc hi ≃ₗ⁅ℝ⁆ su2)),
    ∃ F : unitary ℍ[ℝ] →* G, Continuous F ∧ Function.Surjective F ∧
      (∀ p, r.readout () ⟨G, iG, F⟩ p = 1 → p = 1 ∨ p = -1) ∧
      ∃ β : ℍ[ℝ] →ₗ[ℝ] A, Set.BijOn β {w | w.re = 0} (generatorSubalgebra ρ hc hi) ∧
        ∀ (p : unitary ℍ[ℝ]) (w : ℍ[ℝ]), ((ρ (F p) : Aˣ) : A) * β w =
          β ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])) * ((ρ (F p) : Aˣ) : A)

/-- The constant value would allow only two unit quaternions. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨F, -, -, hF, -⟩ := h sphereUnits.{u, v} sphereUnits_continuous sphereUnits_injective sphere_su2
  exact unitI_ne (hF unitI rfl)

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  refine ⟨⟨Sphere.{u}, inferInstance, sphereEquiv.{u}.symm.toMulEquiv.toMonoidHom⟩, unitI, 1, ?_⟩
  intro h
  exact unitI_ne (Or.inl (congrArg ULift.down h))

def source_registration :
    Registration arena.{u, v} (type_of% @exists_cover_of_generatorSubalgebra_su2.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_cover_of_generatorSubalgebra_su2.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Cover

def exists_cover_of_generatorSubalgebra_su2_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_cover_of_generatorSubalgebra_su2.{u, v}) (Realization Cover.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover.exists_cover_of_generatorSubalgebra_su2_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover.Cover.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Cover.arena.{u, v}⟩
  objectArena := .source ⟨Cover.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Cover.arena.{u, v} ⟨Cover.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Cover.signature.{u}
    (fun _ p x => letI := p.2.1; p.2.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover
    definition := none
    coordinates := #[0, 14]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg",
        "body", "domain", "fn", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover
