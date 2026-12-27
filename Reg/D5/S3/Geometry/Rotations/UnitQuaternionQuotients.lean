import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Rotations.UnitQuaternionQuotients
import Reg.Support.DependentFamily

/-! Source-bound audits of the theorems on the rotation group as a quotient of the unit
quaternions. -/

namespace Reg.D5.S3.Geometry.Rotations.UnitQuaternionQuotients

open _root_.D5.S3.Geometry.Rotations.UnitQuaternionQuotients
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveQuaternionModel
open scoped Quaternion Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section
universe u

/-! ## Two different classes of unit quaternions -/

/-- Some class of unit quaternions has reading zero with the class of `1`. -/
theorem exists_reading_zero : ∃ a : ProjectiveQuaternion, projectiveModel.kappa 1 a = 0 := by
  obtain ⟨-, -, -, -, -, h⟩ := projectiveModel_featureRank_ten
  obtain ⟨a, -, -, ha, -⟩ := h 1
  exact ⟨a, ha⟩

/-- The rotation group has two different elements. -/
theorem exists_rotation_ne :
    ∃ R R' : Matrix.specialOrthogonalGroup (Fin 3) ℝ, R ≠ R' := by
  obtain ⟨e, -⟩ := exists_rotation_equiv
  obtain ⟨a, ha⟩ := exists_reading_zero
  refine ⟨e 1, e a, fun h => ?_⟩
  rw [← e.injective h, projectiveModel.kappa_self] at ha
  exact one_ne_zero ha

/-- The unit quaternions `1` and `-1` are different. -/
theorem one_ne_neg_one : (1 : unitary ℍ[ℝ]) ≠ -1 := by
  intro h
  have h1 := congrArg (fun q : unitary ℍ[ℝ] => (q : ℍ[ℝ]).re) h
  simp only [Unitary.coe_neg, OneMemClass.coe_one, Quaternion.re_neg, Quaternion.re_one] at h1
  norm_num at h1

/-! ## `exists_rotation_equiv`: the reading of two classes -/
namespace Reading

set_option linter.checkUnivs false in
/-- The reading `⟪x, y⟫ ^ 2` of the classes `x, y` as a function of `y`. -/
abbrev signature : Signature where
  Params := ProjectiveQuaternion
  State _ := ProjectiveQuaternion
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ x y => projectiveModel.kappa x y)
    (fun e => nomatch e)

/-- The zero reading. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `exists_rotation_equiv` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∃ e : ProjectiveQuaternion ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    (∀ (p : unitary ℍ[ℝ]) (w : ℍ[ℝ]),
      (e (QuotientGroup.mk p) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![w.imI, w.imJ, w.imK] =
        ![((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imI, ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imJ,
          ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imK]) ∧
    ∀ x y : ProjectiveQuaternion, r.readout () x y =
      (1 + Matrix.trace ((e x * (e y)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)) / 4

/-- The identity rotation has trace three, so equal classes cannot have the reading zero. -/
theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨e, -, h⟩
  have h1 : (0 : ℝ) = (1 + Matrix.trace ((e 1 * (e 1)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)) / 4 := h 1 1
  rw [mul_inv_cancel, OneMemClass.coe_one, Matrix.trace_one, Fintype.card_fin] at h1
  norm_num at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨a, ha⟩ := exists_reading_zero
  refine ⟨1, 1, a, ?_⟩
  change projectiveModel.kappa 1 1 ≠ projectiveModel.kappa 1 a
  rw [ha, projectiveModel.kappa_self]
  exact one_ne_zero

def source_registration :
    Registration arena (type_of% @exists_rotation_equiv) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_rotation_equiv, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Reading

def exists_rotation_equiv_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_rotation_equiv) (Realization Reading.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Rotations.UnitQuaternionQuotients.exists_rotation_equiv_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.UnitQuaternionQuotients.Reading.source_registration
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
    (fun _ x y => projectiveModel.kappa x y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.UnitQuaternionQuotients
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `equiv_of_kernel_in_sign`: the element of the kernel -/
namespace Kernel

set_option linter.checkUnivs false in
/-- The unit quaternion `p` in the statement `p = 1 ∨ p = -1` on the kernel. -/
abbrev signature : Signature where
  Params := Unit
  State _ := unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ p => p)
    (fun e => nomatch e)

/-- The constant value `1`. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `equiv_of_kernel_in_sign` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∀ {K : Type u} [Group K] [TopologicalSpace K] [T2Space K] (F : unitary ℍ[ℝ] →* K)
    (_ : Continuous F) (_ : Function.Surjective F)
    (_ : ∀ p, F p = 1 → r.readout () () p = 1 ∨ p = -1),
    (∃ e : K ≃ₜ* unitary ℍ[ℝ], ∀ p, e (F p) = p) ∨
      ∃ e : K ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ (p : unitary ℍ[ℝ]) (w : ℍ[ℝ]),
        (e (F p) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![w.imI, w.imJ, w.imK] =
          ![((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imI, ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imJ,
            ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imK]

/-- With the constant value every kernel is allowed, and the trivial group is neither of the two
groups. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  rcases h (K := PUnit) (1 : unitary ℍ[ℝ] →* PUnit) continuous_const (fun _ => ⟨1, rfl⟩)
    (fun _ _ => Or.inl rfl) with ⟨e, -⟩ | ⟨e, -⟩
  · exact one_ne_neg_one (e.symm.injective (Subsingleton.elim _ _))
  · obtain ⟨R, R', hR⟩ := exists_rotation_ne
    exact hR (e.symm.injective (Subsingleton.elim _ _))

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, -1, one_ne_neg_one⟩

def source_registration :
    Registration arena.{u} (type_of% @equiv_of_kernel_in_sign.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equiv_of_kernel_in_sign.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Kernel

def equiv_of_kernel_in_sign_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@equiv_of_kernel_in_sign.{u}) (Realization Kernel.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Rotations.UnitQuaternionQuotients.equiv_of_kernel_in_sign_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.UnitQuaternionQuotients.Kernel.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Kernel.arena.{u}⟩
  objectArena := .source ⟨Kernel.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Kernel.arena.{u} ⟨Kernel.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Kernel.signature
    (fun _ _ p => p)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.UnitQuaternionQuotients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Geometry.Rotations.UnitQuaternionQuotients
