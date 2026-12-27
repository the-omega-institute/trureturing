import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw
import Reg.Support.DependentFamily

/-! Source-bound audits of the theorems on the second-order law on the three-sphere. -/

namespace Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw

open _root_.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Orthogonality.EquivariantTuples
open Module Submodule Real
open scoped Quaternion RealInnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-! ## Triples on which the law is not mirror symmetric -/

/-- An independent unit triple, and an isometry of the quaternions with determinant `-1`. -/
theorem exists_triple : ∃ xm x₀ y : ℍ[ℝ], ‖xm‖ = 1 ∧ ‖x₀‖ = 1 ∧ ‖y‖ = 1 ∧
    LinearIndependent ℝ ![xm, x₀, y] ∧ ∃ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], isoDet Q = -1 := by
  obtain ⟨xm, x₀, y, hm, h0, hy, hind, Q, hQ, -⟩ :=
    (exists_mirror_symmetric_triple_iff 0).2 (Or.inl rfl)
  exact ⟨xm, x₀, y, hm, h0, hy, hind, Q, hQ⟩

/-- The largest value of `η` for which the law is chiral at every independent triple. -/
def threshold : ℝ := (π ^ 2)⁻¹

theorem threshold_ne_zero : threshold ≠ 0 := inv_ne_zero (pow_ne_zero 2 pi_ne_zero)

theorem threshold_mul : |threshold| * π ^ 2 = 1 := by
  rw [threshold, abs_of_nonneg (by positivity), inv_mul_cancel₀ (pow_ne_zero 2 pi_ne_zero)]

theorem chiral {xm x₀ y : ℍ[ℝ]} (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    (hind : LinearIndependent ℝ ![xm, x₀, y]) (Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (hQ : isoDet Q = -1) :
    law threshold (Q xm) (Q x₀) (Q y) ≠ Q (law threshold xm x₀ y) := fun h => by
  rcases (exists_mirror_symmetric_triple_iff threshold).1
    ⟨xm, x₀, y, hm, h0, hy, hind, Q, hQ, h⟩ with h | h
  · exact threshold_ne_zero h
  · exact (threshold_mul ▸ h).false

/-- The length of the tangent vector is then not zero. -/
theorem chiral_kick {xm x₀ y : ℍ[ℝ]} (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    (hind : LinearIndependent ℝ ![xm, x₀, y]) : ‖kick threshold xm x₀ y‖ ≠ 0 := by
  intro h1
  have h : (∃ k : ℤ, ‖kick threshold xm x₀ y‖ = k * π) →
      ∃ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], isoDet Q = -1 ∧
        law threshold (Q xm) (Q x₀) (Q y) = Q (law threshold xm x₀ y) :=
    ((law_mirror_symmetric_tfae threshold hm h0 hy hind).out 5 2).mp
  obtain ⟨Q, hQ, h2⟩ := h ⟨0, by rw [h1]; simp⟩
  exact chiral hm h0 hy hind Q hQ h2

/-! ## `law_isometry`: the image of the reversed law -/
namespace Reversed

set_option linter.checkUnivs false in
/-- The value `Q (F⁻(x₋, x₀, y))` of the reversed law as a function of the isometry `Q`. -/
abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℍ[ℝ], Σ _ : ℍ[ℝ], ℍ[ℝ]
  State _ := ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p Q => Q (reversedLaw p.1 p.2.1 p.2.2.1 p.2.2.2))
    (fun e => nomatch e)

/-- The law in place of the reversed law. -/
def rejected : Realization signature :=
  realize signature (fun _ p Q => Q (law p.1 p.2.1 p.2.2.1 p.2.2.2))
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `law_isometry` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∀ (η : ℝ) (xm x₀ y : ℍ[ℝ]) (Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
    (isoDet Q = 1 → law η (Q xm) (Q x₀) (Q y) = Q (law η xm x₀ y)) ∧
    (isoDet Q = -1 → law η (Q xm) (Q x₀) (Q y) = r.readout () ⟨η, xm, x₀, y⟩ Q)

/-- For a small `η ≠ 0` the law does not commute with isometries of determinant `-1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨xm, x₀, y, hm, h0, hy, hind, Q, hQ⟩ := exists_triple
  exact chiral hm h0 hy hind Q hQ ((h threshold xm x₀ y Q).2 hQ)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, 1, 1, 1⟩, LinearIsometryEquiv.refl ℝ _, LinearIsometryEquiv.neg ℝ, ?_⟩
  change reversedLaw 0 1 1 1 ≠ -reversedLaw 0 1 1 1
  have h1 : reversedLaw 0 1 1 1 = 1 := by simp [reversedLaw, kick, transfer, sphereExp]
  rw [h1]
  intro h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.re) h
  norm_num at h2

def source_registration :
    Registration arena (type_of% @law_isometry) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@law_isometry, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Reversed

def law_isometry_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@law_isometry) (Realization Reversed.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw.law_isometry_unit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw.Reversed.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Reversed.arena⟩
  objectArena := .source ⟨Reversed.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Reversed.arena ⟨Reversed.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Reversed.signature
    (fun _ p Q => Q (reversedLaw p.1 p.2.1 p.2.2.1 p.2.2.2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `law_coefficients`: the length of the tangent vector -/
namespace Length

set_option linter.checkUnivs false in
/-- The formula for `‖Ω‖` as a function of the inner product `e = ⟪x₋, y⟫`. -/
abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p e =>
    |p.1| * arccos p.2.1 ^ 2 * (arccos p.2.2 / sin (arccos p.2.2)) *
      (√(1 - p.2.1 ^ 2 - p.2.2 ^ 2 - e ^ 2 + 2 * p.2.1 * p.2.2 * e) / sin (arccos p.2.1)))
    (fun e => nomatch e)

/-- The zero function. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `law_coefficients` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∀ {xm x₀ y : ℍ[ℝ]} (η : ℝ) (_ : ‖xm‖ = 1) (_ : ‖x₀‖ = 1) (_ : ‖y‖ = 1)
    (_ : LinearIndependent ℝ ![xm, x₀, y]) {a b e δ : ℝ} (_ : ⟪xm, x₀⟫ = a)
    (_ : ⟪x₀, y⟫ = b) (_ : ⟪xm, y⟫ = e) (_ : normalCoefficient η xm x₀ y = δ),
    law η xm x₀ y =
      (-cos ‖kick η xm x₀ y‖ + a * (a * b - e) * δ / (1 - a ^ 2)) • xm +
      (2 * a * cos ‖kick η xm x₀ y‖ + a * (a * e - b) * δ / (1 - a ^ 2)) • x₀ +
      (a * δ) • y + δ • cross quaternionBasis ![xm, x₀, y] ∧
    reversedLaw η xm x₀ y =
      (-cos ‖kick η xm x₀ y‖ + a * (a * b - e) * δ / (1 - a ^ 2)) • xm +
      (2 * a * cos ‖kick η xm x₀ y‖ + a * (a * e - b) * δ / (1 - a ^ 2)) • x₀ +
      (a * δ) • y + (-δ) • cross quaternionBasis ![xm, x₀, y] ∧
    ‖kick η xm x₀ y‖ = r.readout () ⟨η, a, b⟩ e

/-- The tangent vector is not always zero. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨xm, x₀, y, hm, h0, hy, hind, -⟩ := exists_triple
  exact chiral_kick hm h0 hy hind (h threshold hm h0 hy hind rfl rfl rfl rfl).2.2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, 0, 0⟩, 0, 1, ?_⟩
  change |(1 : ℝ)| * arccos 0 ^ 2 * (arccos 0 / sin (arccos 0)) *
      (√(1 - 0 ^ 2 - 0 ^ 2 - 0 ^ 2 + 2 * 0 * 0 * 0) / sin (arccos 0)) ≠
    |(1 : ℝ)| * arccos 0 ^ 2 * (arccos 0 / sin (arccos 0)) *
      (√(1 - 0 ^ 2 - 0 ^ 2 - 1 ^ 2 + 2 * 0 * 0 * 1) / sin (arccos 0))
  simp [arccos_zero, pi_ne_zero]

def source_registration :
    Registration arena (type_of% @law_coefficients) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@law_coefficients, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Length

def law_coefficients_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@law_coefficients) (Realization Length.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw.law_coefficients_unit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw.Length.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Length.arena⟩
  objectArena := .source ⟨Length.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Length.arena ⟨Length.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Length.signature
    (fun _ p e =>
    |p.1| * arccos p.2.1 ^ 2 * (arccos p.2.2 / sin (arccos p.2.2)) *
      (√(1 - p.2.1 ^ 2 - p.2.2 ^ 2 - e ^ 2 + 2 * p.2.1 * p.2.2 * e) / sin (arccos p.2.1)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw
    definition := none
    coordinates := #[3, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `law_mirror_symmetric_tfae`: the length in the resonance condition -/
namespace Resonance

set_option linter.checkUnivs false in
/-- The length `‖Ω‖` of the tangent vector as a function of `η`. -/
abbrev signature : Signature where
  Params := Σ _ : ℍ[ℝ], Σ _ : ℍ[ℝ], ℍ[ℝ]
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p η => ‖kick η p.1 p.2.1 p.2.2‖)
    (fun e => nomatch e)

/-- The zero function. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `law_mirror_symmetric_tfae` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∀ {xm x₀ y : ℍ[ℝ]} (η : ℝ) (_ : ‖xm‖ = 1) (_ : ‖x₀‖ = 1) (_ : ‖y‖ = 1)
    (_ : LinearIndependent ℝ ![xm, x₀, y]),
    [∀ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], law η (Q xm) (Q x₀) (Q y) = Q (law η xm x₀ y),
      ∃ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], isoDet Q = -1 ∧ law η (Q xm) (Q x₀) (Q y) = Q (law η xm x₀ y),
      law η xm x₀ y ∈ span ℝ {xm, x₀, y},
      law η xm x₀ y = reversedLaw η xm x₀ y,
      ∃ k : ℤ, r.readout () ⟨xm, x₀, y⟩ η = k * π].TFAE

/-- With the zero function the law would commute with some isometry of determinant `-1` at every
triple. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨xm, x₀, y, hm, h0, hy, hind, -⟩ := exists_triple
  have h1 : (∃ k : ℤ, (0 : ℝ) = k * π) → ∃ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], isoDet Q = -1 ∧
      law threshold (Q xm) (Q x₀) (Q y) = Q (law threshold xm x₀ y) :=
    ((h threshold hm h0 hy hind).out 5 2).mp
  obtain ⟨Q, hQ, h2⟩ := h1 ⟨0, by simp⟩
  exact chiral hm h0 hy hind Q hQ h2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨xm, x₀, y, hm, h0, hy, hind, -⟩ := exists_triple
  refine ⟨⟨xm, x₀, y⟩, threshold, 0, ?_⟩
  change ‖kick threshold xm x₀ y‖ ≠ ‖kick 0 xm x₀ y‖
  have h1 : kick 0 xm x₀ y = 0 := by simp [kick]
  rw [h1, norm_zero]
  exact chiral_kick hm h0 hy hind

def source_registration :
    Registration arena (type_of% @law_mirror_symmetric_tfae) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@law_mirror_symmetric_tfae, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Resonance

def law_mirror_symmetric_tfae_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@law_mirror_symmetric_tfae) (Realization Resonance.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw.law_mirror_symmetric_tfae_unit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw.Resonance.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Resonance.arena⟩
  objectArena := .source ⟨Resonance.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Resonance.arena ⟨Resonance.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Resonance.signature
    (fun _ p η => ‖kick η p.1 p.2.1 p.2.2‖)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "arg", "arg", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `exists_mirror_symmetric_triple_iff`: the size of the parameter -/
namespace Threshold

set_option linter.checkUnivs false in
/-- The size `|η| π²` as a function of `η`. -/
abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ η => |η| * π ^ 2)
    (fun e => nomatch e)

/-- The zero function. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `exists_mirror_symmetric_triple_iff` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∀ η : ℝ,
    (∃ xm x₀ y : ℍ[ℝ], ‖xm‖ = 1 ∧ ‖x₀‖ = 1 ∧ ‖y‖ = 1 ∧ LinearIndependent ℝ ![xm, x₀, y] ∧
      ∃ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], isoDet Q = -1 ∧ law η (Q xm) (Q x₀) (Q y) = Q (law η xm x₀ y)) ↔
    η = 0 ∨ 1 < r.readout () () η

/-- With the zero function only `η = 0` would allow a mirror symmetric triple; `η = 1` does. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : (1 : ℝ) < |1| * π ^ 2 := by
    rw [abs_one, one_mul]
    nlinarith [Real.pi_gt_three]
  rcases (h 1).1 ((exists_mirror_symmetric_triple_iff 1).2 (Or.inr h1)) with h2 | h2
  · exact one_ne_zero h2
  · exact absurd (show (1 : ℝ) < 0 from h2) (by norm_num)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 1, 0, ?_⟩
  change |(1 : ℝ)| * π ^ 2 ≠ |(0 : ℝ)| * π ^ 2
  simp [pi_ne_zero]

def source_registration :
    Registration arena (type_of% @exists_mirror_symmetric_triple_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_mirror_symmetric_triple_iff, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Threshold

def exists_mirror_symmetric_triple_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_mirror_symmetric_triple_iff) (Realization Threshold.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw.exists_mirror_symmetric_triple_iff_unit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw.Threshold.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Threshold.arena⟩
  objectArena := .source ⟨Threshold.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Threshold.arena ⟨Threshold.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Threshold.signature
    (fun _ _ η => |η| * π ^ 2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw
