import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier
import Reg.Support.DependentFamily

/-! Source-bound audits of the rotations of the quaternions and of the carrier of two cells.

The audited observations are the determinant of a linear isometry of the quaternions, as a function
of the isometry, in the descriptions of the isometries of determinant one and of determinant minus
one, and the joint reading of two configurations with parameter `1`, as a function of
the second configuration. Each rejected law replaces the observation by the constant zero. The
identity is a two-sided translation and its determinant is not zero. The reflection in the
orthogonal complement of `1`, which is `v ↦ -star v`, is a translation of the conjugate and its
determinant is not zero. The class of `(1, 1)` goes to
the identity matrix under every group isomorphism, and the trace formula gives it the reading one
against itself, not zero. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier

open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier
open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-- The reflection in the orthogonal complement of `1` has determinant minus one. -/
private theorem det_reflection_one :
    LinearMap.det ((ℝ ∙ (1 : ℍ[ℝ]))ᗮ.reflection.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = -1 := by
  have h := Submodule.det_reflection (𝕜 := ℝ) (K := (ℝ ∙ (1 : ℍ[ℝ]))ᗮ)
  rwa [Submodule.orthogonal_orthogonal, finrank_span_singleton one_ne_zero, pow_one] at h

/-! The determinant of a linear isometry of the quaternions, as a function of the isometry. -/
namespace Determinant

abbrev signature : Signature where
  Params := Unit
  State _ := ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature
    (fun _ _ A => LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], r.readout () () A = 1 ↔
    ∃ p q : unitary ℍ[ℝ], ∀ v : ℍ[ℝ], A v = p * v * ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ])

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) = 1 := (h (.refl ℝ ℍ[ℝ])).2 ⟨1, 1, fun v => by simp⟩
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), .refl ℝ ℍ[ℝ], (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.reflection, ?_⟩
  have h1 : LinearMap.det
      ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = 1 := LinearMap.det_id
  intro h
  have h3 : (1 : ℝ) = -1 := h1.symm.trans (h.trans det_reflection_one)
  norm_num at h3

def source_registration :
    Registration arena (type_of% @det_eq_one_iff_exists_mul_mul_inv) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_eq_one_iff_exists_mul_mul_inv, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Determinant

def det_eq_one_iff_exists_mul_mul_inv_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@det_eq_one_iff_exists_mul_mul_inv)
      (Realization Determinant.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier.det_eq_one_iff_exists_mul_mul_inv_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier.Determinant.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Determinant.arena⟩
  objectArena := .source ⟨Determinant.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Determinant.arena ⟨Determinant.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Determinant.signature
    (fun _ _ A => LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The same determinant, in the description of the isometries of determinant minus one. -/
namespace NegativeDeterminant

abbrev signature : Signature where
  Params := Unit
  State _ := ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature
    (fun _ _ A => LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], r.readout () () A = -1 ↔
    ∃ p q : unitary ℍ[ℝ], ∀ v : ℍ[ℝ], A v = p * star v * ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ])

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) = -1 := (h (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.reflection).2
    ((det_eq_neg_one_iff_exists_mul_star_mul_inv _).1 det_reflection_one)
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact Determinant.dependence ()

def source_registration :
    Registration arena (type_of% @det_eq_neg_one_iff_exists_mul_star_mul_inv) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_eq_neg_one_iff_exists_mul_star_mul_inv, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end NegativeDeterminant

def det_eq_neg_one_iff_exists_mul_star_mul_inv_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@det_eq_neg_one_iff_exists_mul_star_mul_inv)
      (Realization NegativeDeterminant.signature) Unit Unit := {
  unitName := Lean.Name.str `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier
    "det_eq_neg_one_iff_exists_mul_star_mul_inv_unit"
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier.NegativeDeterminant.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨NegativeDeterminant.arena⟩
  objectArena := .source ⟨NegativeDeterminant.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source NegativeDeterminant.arena ⟨NegativeDeterminant.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize NegativeDeterminant.signature
    (fun _ _ A => LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The joint reading with parameter `1`, as a function of the second configuration. -/
namespace Reading

abbrev signature : Signature where
  Params := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  State _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature
    (fun _ x y => reading 1 x y) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∃ e : readingOneCon.Quotient ≃* Matrix.specialOrthogonalGroup (Fin 4) ℝ,
    (∀ (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) (v : ℍ[ℝ]),
      (e (x : readingOneCon.Quotient) : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ
          Quaternion.equivTuple ℝ v =
        Quaternion.equivTuple ℝ (x.1 * v * ((x.2⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]))) ∧
    ∀ x y : unitary ℍ[ℝ] × unitary ℍ[ℝ],
      r.readout () x y =
        (1 + ((e (x : readingOneCon.Quotient) : Matrix (Fin 4) (Fin 4) ℝ)ᵀ *
          (e (y : readingOneCon.Quotient) : Matrix (Fin 4) (Fin 4) ℝ)).trace / 4) / 2

theorem rejected : ¬ arena.Law constant := by
  rintro ⟨e, -, h⟩
  have h0 := h 1 1
  rw [Con.coe_one, map_one] at h0
  norm_num [constant, realize, Matrix.trace_one] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, 1, (-1, 1), ?_⟩
  have h0 : reading 1 1 (-1, 1) = 0 := reading_neg_fst 1 1
  change reading 1 1 1 ≠ reading 1 1 (-1, 1)
  rw [reading_self, h0]
  exact one_ne_zero

def source_registration :
    Registration arena (type_of% @exists_mulEquiv_specialOrthogonalGroup) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_mulEquiv_specialOrthogonalGroup, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Reading

def exists_mulEquiv_specialOrthogonalGroup_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_mulEquiv_specialOrthogonalGroup)
      (Realization Reading.signature) Unit Unit := {
  unitName :=
  `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier.exists_mulEquiv_specialOrthogonalGroup_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier.Reading.source_registration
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
    (fun _ x y => reading 1 x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier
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

end

end Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier
