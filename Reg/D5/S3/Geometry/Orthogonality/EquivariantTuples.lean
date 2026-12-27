import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Orthogonality.EquivariantTuples
import Reg.Support.DependentFamily
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Source-bound audits of the theorems on rotation-equivariant maps of tuples.
The models are the empty tuple in the line, whose normal is a unit vector, and one vector in a
three-dimensional space. -/

namespace Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples

open _root_.D5.S3.Geometry.Orthogonality.EquivariantTuples
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Module Submodule Matrix
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section
universe u v

/-! ## Model spaces and some facts about the normal -/

/-- The Euclidean space of dimension `n` in universe `u`. -/
abbrev Sp (n : ℕ) : Type u := EuclideanSpace ℝ (ULift.{u} (Fin n))

/-- Its standard orthonormal basis, indexed by `Fin n`. -/
def std (n : ℕ) : OrthonormalBasis (Fin n) ℝ (Sp.{u} n) :=
  (EuclideanSpace.basisFun (ULift.{u} (Fin n)) ℝ).reindex Equiv.ulift

/-- The empty tuple in the line. -/
abbrev noArgs : Fin 0 → Sp.{u} 1 := fun i => i.elim0

theorem noArgs_independent : LinearIndependent ℝ noArgs.{u} := linearIndependent_empty_type

/-- The normal of the empty tuple in the line is not zero. -/
theorem normal_ne_zero : cross (std.{u} 1) noArgs ≠ 0 :=
  (cross_characterization (std.{u} 1) noArgs).2.2.1.mpr noArgs_independent

theorem isoDet_neg (n : ℕ) :
    isoDet (LinearIsometryEquiv.neg ℝ : Sp.{u} n ≃ₗᵢ[ℝ] Sp.{u} n) = (-1) ^ n := by
  have h : ((LinearIsometryEquiv.neg ℝ : Sp.{u} n ≃ₗᵢ[ℝ] Sp.{u} n).toLinearEquiv :
      Sp.{u} n →ₗ[ℝ] Sp.{u} n) = (-1 : ℝ) • LinearMap.id := by
    ext1 x
    simp
  rw [isoDet, h, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_eq_card_basis (std.{u} n).toBasis, Fintype.card_fin]

theorem ne_neg {n : ℕ} {x : Sp.{u} n} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have h1 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  exact hx ((smul_eq_zero.mp h1).resolve_left two_ne_zero)

/-- Rotation equivariance of the normal. -/
theorem cross_rotation {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (x : Fin m → E) (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : isoDet Q = 1) : cross b (Q ∘ x) = Q (cross b x) := by
  rw [(cross_characterization b x).2.2.2 Q, hQ, one_smul]

/-! ## `cross_characterization`: the determinant that defines the normal -/
namespace Normal

set_option linter.checkUnivs false in
/-- The number `det (x₁, …, x_m, v)` as a function of the last argument `v`. -/
abbrev signature : Signature where
  Params := Σ E : Type u, Σ _ : NormedAddCommGroup E, Σ _ : InnerProductSpace ℝ E, Σ m : ℕ,
    Σ _ : OrthonormalBasis (Fin (m + 1)) ℝ E, (Fin m → E)
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p v => letI := p.2.1; letI := p.2.2.1;
    p.2.2.2.2.1.toBasis.det (Fin.snoc p.2.2.2.2.2 v))
    (fun e => nomatch e)

/-- The zero function. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `cross_characterization` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} [iN : NormedAddCommGroup E] [iI : InnerProductSpace ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (x : Fin m → E),
    (∀ v : E, ⟪cross b x, v⟫ = r.readout () ⟨E, iN, iI, m, b, x⟩ v) ∧
    ‖cross b x‖ ^ 2 = (gram ℝ x).det ∧
    (cross b x ≠ 0 ↔ LinearIndependent ℝ x) ∧
    ∀ Q : E ≃ₗᵢ[ℝ] E, cross b (Q ∘ x) = isoDet Q • Q (cross b x)

/-- With the zero function the normal is orthogonal to everything, hence zero; but the normal of the
empty tuple in the line is not zero. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (h (std.{u} 1) noArgs).1 (cross (std.{u} 1) noArgs)
  exact normal_ne_zero.{u} (inner_self_eq_zero.mp h1)

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  have hc := (cross_characterization (std.{u} 1) noArgs).1
  refine ⟨⟨Sp.{u} 1, inferInstance, inferInstance, 0, std.{u} 1, noArgs⟩,
    cross (std.{u} 1) noArgs, 0, ?_⟩
  change (std.{u} 1).toBasis.det (Fin.snoc noArgs (cross (std.{u} 1) noArgs)) ≠
    (std.{u} 1).toBasis.det (Fin.snoc noArgs 0)
  rw [← hc, ← hc, inner_zero_right]
  exact fun h => normal_ne_zero.{u} (inner_self_eq_zero.mp h)

def source_registration :
    Registration arena.{u} (type_of% @cross_characterization.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cross_characterization.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Normal

def cross_characterization_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cross_characterization.{u}) (Realization Normal.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.cross_characterization_unit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.Normal.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Normal.arena.{u}⟩
  objectArena := .source ⟨Normal.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Normal.arena.{u} ⟨Normal.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Normal.signature.{u}
    (fun _ p v => letI := p.2.1; letI := p.2.2.1;
    p.2.2.2.2.1.toBasis.det (Fin.snoc p.2.2.2.2.2 v))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.EquivariantTuples
    definition := none
    coordinates := #[0, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `exists_unique_coefficients`: the formula for the length -/
namespace Pythagoras

set_option linter.checkUnivs false in
/-- The length formula `cᵀ Γ c + δ² det Γ` as a function of the coefficient `δ` of the normal. -/
abbrev signature : Signature where
  Params := Σ E : Type u, Σ _ : NormedAddCommGroup E, Σ _ : InnerProductSpace ℝ E, Σ m : ℕ,
    Σ _ : Fin m → E, (Fin m → ℝ)
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p δ => letI := p.2.1; letI := p.2.2.1;
    p.2.2.2.2.2 ⬝ᵥ gram ℝ p.2.2.2.2.1 *ᵥ p.2.2.2.2.2 + δ ^ 2 * (gram ℝ p.2.2.2.2.1).det)
    (fun e => nomatch e)

/-- The zero function. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `exists_unique_coefficients` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} [iN : NormedAddCommGroup E] [iI : InnerProductSpace ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) {x : Fin m → E} (_ : LinearIndependent ℝ x) (v : E),
    ∃ (c : Fin m → ℝ) (δ : ℝ), v = ∑ i, c i • x i + δ • cross b x ∧
      ‖v‖ ^ 2 = r.readout () ⟨E, iN, iI, m, x, c⟩ δ ∧
      ∀ (c' : Fin m → ℝ) (δ' : ℝ), v = ∑ i, c' i • x i + δ' • cross b x → c' = c ∧ δ' = δ

/-- With the zero function every vector has length zero. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨c, δ, -, h1, -⟩ := h (std.{u} 1) noArgs_independent.{u} (cross (std.{u} 1) noArgs)
  refine normal_ne_zero.{u} (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ?_))
  exact h1

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  refine ⟨⟨Sp.{u} 1, inferInstance, inferInstance, 0, noArgs, fun i => i.elim0⟩, 0, 1, ?_⟩
  change _ + (0 : ℝ) ^ 2 * (gram ℝ noArgs.{u}).det ≠ _ + (1 : ℝ) ^ 2 * (gram ℝ noArgs.{u}).det
  rw [det_isEmpty]
  norm_num

def source_registration :
    Registration arena.{u} (type_of% @exists_unique_coefficients.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_unique_coefficients.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Pythagoras

def exists_unique_coefficients_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_unique_coefficients.{u}) (Realization Pythagoras.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.exists_unique_coefficients_unit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.Pythagoras.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Pythagoras.arena.{u}⟩
  objectArena := .source ⟨Pythagoras.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Pythagoras.arena.{u} ⟨Pythagoras.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Pythagoras.signature.{u}
    (fun _ p δ => letI := p.2.1; letI := p.2.2.1;
    p.2.2.2.2.2 ⬝ᵥ gram ℝ p.2.2.2.2.1 *ᵥ p.2.2.2.2.2 + δ ^ 2 * (gram ℝ p.2.2.2.2.1).det)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.EquivariantTuples
    definition := none
    coordinates := #[0, 3, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `rotation_equivariant_iff`: the map given by coefficients -/
namespace Expansion

set_option linter.checkUnivs false in
/-- The value `∑ cᵢ(Γ) xᵢ + δ(Γ) *(x₁ ∧ ⋯ ∧ x_m)`, with `Γ` the Gram matrix, as a function of the
tuple. -/
abbrev signature : Signature where
  Params := Σ E : Type u, Σ _ : NormedAddCommGroup E, Σ _ : InnerProductSpace ℝ E, Σ m : ℕ,
    Σ _ : OrthonormalBasis (Fin (m + 1)) ℝ E, Σ _ : Matrix (Fin m) (Fin m) ℝ → Fin m → ℝ,
    (Matrix (Fin m) (Fin m) ℝ → ℝ)
  State p := Fin p.2.2.2.1 → p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p x => letI := p.2.1; letI := p.2.2.1;
    ∑ i, p.2.2.2.2.2.1 (gram ℝ x) i • x i + p.2.2.2.2.2.2 (gram ℝ x) • cross p.2.2.2.2.1 x)
    (fun e => nomatch e)

/-- The zero map. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `rotation_equivariant_iff` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} [iN : NormedAddCommGroup E] [iI : InnerProductSpace ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) {𝒳 : Set (Fin m → E)}
    (_ : ∀ x ∈ 𝒳, LinearIndependent ℝ x) (G : (Fin m → E) → E),
    (∀ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = 1 → ∀ x ∈ 𝒳, Q ∘ x ∈ 𝒳 → G (Q ∘ x) = Q (G x)) ↔
    ∃ (c : Matrix (Fin m) (Fin m) ℝ → Fin m → ℝ) (δ : Matrix (Fin m) (Fin m) ℝ → ℝ),
      ∀ x ∈ 𝒳, G x = r.readout () ⟨E, iN, iI, m, b, c, δ⟩ x

/-- With the zero map the only equivariant map would be zero; the normal is equivariant. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨c, δ, h1⟩ := (h (std.{u} 1) (𝒳 := {noArgs}) (fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]; exact noArgs_independent) (cross (std.{u} 1))).mp
    (fun Q hQ x _ _ => cross_rotation _ _ Q hQ)
  exact normal_ne_zero.{u} (h1 noArgs rfl)

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  have he : (std.{u} 2) 0 ≠ 0 := (std.{u} 2).orthonormal.ne_zero 0
  refine ⟨⟨Sp.{u} 2, inferInstance, inferInstance, 1, std.{u} 2, fun _ _ => 1, fun _ => 0⟩,
    fun _ => std.{u} 2 0, fun _ => 0, ?_⟩
  change ∑ i : Fin 1, (1 : ℝ) • std.{u} 2 0 + (0 : ℝ) • cross (std.{u} 2) _ ≠
    ∑ i : Fin 1, (1 : ℝ) • (0 : Sp.{u} 2) + (0 : ℝ) • cross (std.{u} 2) _
  simpa using he

def source_registration :
    Registration arena.{u} (type_of% @rotation_equivariant_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rotation_equivariant_iff.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Expansion

def rotation_equivariant_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rotation_equivariant_iff.{u}) (Realization Expansion.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.rotation_equivariant_iff_unit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.Expansion.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Expansion.arena.{u}⟩
  objectArena := .source ⟨Expansion.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Expansion.arena.{u} ⟨Expansion.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Expansion.signature.{u}
    (fun _ p x => letI := p.2.1; letI := p.2.2.1;
    ∑ i, p.2.2.2.2.2.1 (gram ℝ x) i • x i + p.2.2.2.2.2.2 (gram ℝ x) • cross p.2.2.2.2.1 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.EquivariantTuples
    definition := none
    coordinates := #[0, 3, 4, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "body", "arg", "body", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `isometry_equivariant_tfae`: the determinant factor -/
namespace Reflected

set_option linter.checkUnivs false in
/-- The value `∑ cᵢ xᵢ + (det Q) δ *(x₁ ∧ ⋯ ∧ x_m)` as a function of the isometry `Q`. -/
abbrev signature : Signature where
  Params := Σ E : Type u, Σ _ : NormedAddCommGroup E, Σ _ : InnerProductSpace ℝ E, Σ m : ℕ,
    Σ _ : OrthonormalBasis (Fin (m + 1)) ℝ E, Σ _ : Fin m → E, Σ _ : Fin m → ℝ, ℝ
  State p := letI := p.2.1; letI := p.2.2.1; p.1 ≃ₗᵢ[ℝ] p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p Q => letI := p.2.1; letI := p.2.2.1;
    ∑ i, p.2.2.2.2.2.2.1 i • p.2.2.2.2.2.1 i +
      (isoDet Q * p.2.2.2.2.2.2.2) • cross p.2.2.2.2.1 p.2.2.2.2.2.1)
    (fun e => nomatch e)

/-- The value without the factor `det Q`. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; letI := p.2.2.1;
    ∑ i, p.2.2.2.2.2.2.1 i • p.2.2.2.2.2.1 i +
      p.2.2.2.2.2.2.2 • cross p.2.2.2.2.1 p.2.2.2.2.2.1)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `isometry_equivariant_tfae` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} [iN : NormedAddCommGroup E] [iI : InnerProductSpace ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) {x : Fin m → E} (_ : LinearIndependent ℝ x)
    {G : (Fin m → E) → E} (_ : ∀ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = 1 → G (Q ∘ x) = Q (G x))
    {c : Fin m → ℝ} {δ : ℝ} (_ : G x = ∑ i, c i • x i + δ • cross b x),
    (∀ Q : E ≃ₗᵢ[ℝ] E, G (Q ∘ x) = Q (r.readout () ⟨E, iN, iI, m, b, x, c, δ⟩ Q)) ∧
    [∀ Q : E ≃ₗᵢ[ℝ] E, G (Q ∘ x) = Q (G x),
      ∃ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = -1 ∧ G (Q ∘ x) = Q (G x),
      δ = 0,
      G x ∈ span ℝ (Set.range x)].TFAE

/-- The normal of the empty tuple in the line changes sign under the reflection `v ↦ -v`; without the
determinant factor it could not. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (h (std.{u} 1) noArgs_independent.{u} (G := cross (std.{u} 1))
    (fun Q hQ => cross_rotation _ _ Q hQ) (c := fun i => i.elim0) (δ := 1) (by simp)).1
    (LinearIsometryEquiv.neg ℝ)
  rw [(cross_characterization (std.{u} 1) noArgs).2.2.2, isoDet_neg] at h1
  have h2 : (-1 : ℝ) ^ 1 • -cross (std.{u} 1) noArgs =
      -(∑ i : Fin 0, (i.elim0 : ℝ) • noArgs i + (1 : ℝ) • cross (std.{u} 1) noArgs) := h1
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add, one_smul, pow_one, neg_smul, one_smul,
    neg_neg] at h2
  exact ne_neg normal_ne_zero.{u} h2

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  refine ⟨⟨Sp.{u} 1, inferInstance, inferInstance, 0, std.{u} 1, noArgs, fun i => i.elim0, 1⟩,
    LinearIsometryEquiv.refl ℝ _, LinearIsometryEquiv.neg ℝ, ?_⟩
  change ∑ i : Fin 0, (i.elim0 : ℝ) • noArgs i +
      (isoDet (LinearIsometryEquiv.refl ℝ (Sp.{u} 1)) * 1) • cross (std.{u} 1) noArgs ≠
    ∑ i : Fin 0, (i.elim0 : ℝ) • noArgs i +
      (isoDet (LinearIsometryEquiv.neg ℝ : Sp.{u} 1 ≃ₗᵢ[ℝ] Sp.{u} 1) * 1) •
        cross (std.{u} 1) noArgs
  have h1 : isoDet (LinearIsometryEquiv.refl ℝ (Sp.{u} 1)) = 1 := LinearMap.det_id
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add, zero_add, isoDet_neg, h1, mul_one, mul_one,
    pow_one, one_smul, neg_smul, one_smul]
  exact ne_neg normal_ne_zero.{u}

def source_registration :
    Registration arena.{u} (type_of% @isometry_equivariant_tfae.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isometry_equivariant_tfae.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Reflected

def isometry_equivariant_tfae_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isometry_equivariant_tfae.{u}) (Realization Reflected.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.isometry_equivariant_tfae_unit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.Reflected.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Reflected.arena.{u}⟩
  objectArena := .source ⟨Reflected.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Reflected.arena.{u} ⟨Reflected.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Reflected.signature.{u}
    (fun _ p Q => letI := p.2.1; letI := p.2.2.1;
    ∑ i, p.2.2.2.2.2.2.1 i • p.2.2.2.2.2.1 i +
      (isoDet Q * p.2.2.2.2.2.2.2) • cross p.2.2.2.2.1 p.2.2.2.2.2.1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.EquivariantTuples
    definition := none
    coordinates := #[0, 3, 4, 5, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `isometry_equivariant_of_finrank_span`: the image of the value -/
namespace Image

set_option linter.checkUnivs false in
/-- The vector `Q (G x)` as a function of the isometry `Q`. -/
abbrev signature : Signature where
  Params := Σ E : Type u, Σ _ : NormedAddCommGroup E, Σ _ : InnerProductSpace ℝ E, Σ ι : Type v,
    Σ _ : ι → E, ((ι → E) → E)
  State p := letI := p.2.1; letI := p.2.2.1; p.1 ≃ₗᵢ[ℝ] p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature (fun _ p Q => letI := p.2.1; letI := p.2.2.1; Q (p.2.2.2.2.2 p.2.2.2.2.1))
    (fun e => nomatch e)

/-- The vector `G x` without the isometry. -/
def rejected : Realization signature.{u, v} :=
  realize signature (fun _ p _ => p.2.2.2.2.2 p.2.2.2.2.1)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `isometry_equivariant_of_finrank_span` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {E : Type u} [iN : NormedAddCommGroup E] [iI : InnerProductSpace ℝ E] {ι : Type v}
    {x : ι → E} (_ : finrank ℝ (span ℝ (Set.range x)) + 2 ≤ finrank ℝ E) {G : (ι → E) → E}
    (_ : ∀ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = 1 → G (Q ∘ x) = Q (G x)),
    G x ∈ span ℝ (Set.range x) ∧
      ∀ Q : E ≃ₗᵢ[ℝ] E, G (Q ∘ x) = r.readout () ⟨E, iN, iI, ι, x, G⟩ Q

/-- Evaluation at one vector of a three-dimensional space is equivariant and not constant. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have he : (std.{u} 3) 0 ≠ 0 := (std.{u} 3).orthonormal.ne_zero 0
  have hd : finrank ℝ (span ℝ (Set.range fun _ : PUnit.{v + 1} => (std.{u} 3) 0)) + 2 ≤
      finrank ℝ (Sp.{u} 3) := by
    rw [Set.range_const, finrank_span_singleton he, finrank_eq_card_basis (std.{u} 3).toBasis,
      Fintype.card_fin]
  have h1 := (h (ι := PUnit.{v + 1}) (x := fun _ => (std.{u} 3) 0) hd
    (G := fun y => y PUnit.unit) (fun Q _ => rfl)).2 (LinearIsometryEquiv.neg ℝ)
  have h2 : -(std.{u} 3) 0 = (std.{u} 3) 0 := h1
  exact ne_neg he h2.symm

theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro i
  cases i
  have he : (std.{u} 3) 0 ≠ 0 := (std.{u} 3).orthonormal.ne_zero 0
  refine ⟨⟨Sp.{u} 3, inferInstance, inferInstance, PUnit.{v + 1}, fun _ => (std.{u} 3) 0,
    fun y => y PUnit.unit⟩, LinearIsometryEquiv.refl ℝ _, LinearIsometryEquiv.neg ℝ, ?_⟩
  change (std.{u} 3) 0 ≠ -(std.{u} 3) 0
  exact ne_neg he

def source_registration :
    Registration arena.{u, v} (type_of% @isometry_equivariant_of_finrank_span.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isometry_equivariant_of_finrank_span.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Image

def isometry_equivariant_of_finrank_span_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isometry_equivariant_of_finrank_span.{u, v}) (Realization Image.signature.{u, v}) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.isometry_equivariant_of_finrank_span_unit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples.Image.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Image.arena.{u, v}⟩
  objectArena := .source ⟨Image.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Image.arena.{u, v} ⟨Image.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Image.signature.{u, v}
    (fun _ p Q => letI := p.2.1; letI := p.2.2.1; Q (p.2.2.2.2.2 p.2.2.2.2.1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.EquivariantTuples
    definition := none
    coordinates := #[0, 3, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Geometry.Orthogonality.EquivariantTuples
