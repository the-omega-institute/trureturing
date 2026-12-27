import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Algebra.PlaneClosedLie.QuadraticDirection
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift

/-! Source-bound audits of the theorems on one quadratic direction in a Lie algebra. -/

namespace Reg.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection

open _root_.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Module Submodule

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section
universe u v

/-! ## A four-dimensional nilpotent Lie algebra

On `ℚ⁴` the bracket `⁅x, y⁆ = (0, 0, x₀ y₁ - y₀ x₁, x₀ y₂ - y₀ x₂)` gives `⁅e₀, e₁⁆ = e₂` and
`⁅e₀, e₂⁆ = e₃`, and `e₃` is central. Scalars and carrier are lifted to arbitrary universes. -/

/-- Rational scalars in universe `u`. -/
abbrev Q := ULift.{u} ℚ

theorem Q_two_ne : (2 : Q.{u}) ≠ 0 := by
  intro h
  have h1 := congrArg ULift.down h
  norm_num at h1

theorem Q_three_ne : (3 : Q.{u}) ≠ 0 := by
  intro h
  have h1 := congrArg ULift.down h
  norm_num at h1

/-- The carrier `ℚ⁴` in universe `v`. -/
abbrev Four := ULift.{v} (Fin 4 → ℚ)

instance fourLieRing : LieRing Four.{v} where
  bracket x y := ⟨![0, 0, x.down 0 * y.down 1 - y.down 0 * x.down 1,
    x.down 0 * y.down 2 - y.down 0 * x.down 2]⟩
  add_lie x y z := by
    ext1; funext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by
    ext1; funext i; fin_cases i <;> simp <;> ring
  lie_self x := by
    ext1; funext i; fin_cases i <;> simp
  leibniz_lie x y z := by
    ext1; funext i; fin_cases i <;> simp
    ring

theorem four_bracket (x y : Four.{v}) :
    (⁅x, y⁆ : Four.{v}) = ⟨![0, 0, x.down 0 * y.down 1 - y.down 0 * x.down 1,
      x.down 0 * y.down 2 - y.down 0 * x.down 2]⟩ := rfl

instance fourLieAlgebra : LieAlgebra Q.{u} Four.{v} where
  lie_smul c x y := by
    ext1; funext i; fin_cases i <;> simp [four_bracket, ULift.smul_def] <;> ring

/-- The vector `e₀`. -/
def e₀ : Four.{v} := ⟨![1, 0, 0, 0]⟩

/-- The vector `e₁`. -/
def e₁ : Four.{v} := ⟨![0, 1, 0, 0]⟩

/-- The central vector `e₃`. -/
def e₃ : Four.{v} := ⟨![0, 0, 0, 1]⟩

theorem lie_lie_e₀ : ⁅e₀, ⁅e₀, e₁⁆⁆ = e₃.{v} := by
  ext1; funext i; fin_cases i <;> simp [four_bracket, e₀, e₁, e₃]

theorem e₃_lie (x : Four.{v}) : ⁅e₃, x⁆ = 0 := by
  ext1; funext i; fin_cases i <;> simp [four_bracket, e₃]

theorem lie_e₃ (x : Four.{v}) : ⁅x, e₃⁆ = 0 := by
  rw [← lie_skew, e₃_lie, neg_zero]

theorem e₃_ne_zero : e₃.{v} ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : Four.{v} => z.down 3) h
  simp [e₃] at h1

/-- The coordinate `x₃` as a linear form over the lifted rationals. -/
def last : Four.{v} →ₗ[Q.{u}] Q.{u} where
  toFun x := ⟨x.down 3⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `⁅e₀, ⁅e₀, e₁⁆⁆` is not in the span of `e₀, e₁, ⁅e₀, e₁⁆`. -/
theorem lie_lie_not_mem :
    ⁅e₀.{v}, ⁅e₀.{v}, e₁.{v}⁆⁆ ∉ span Q.{u} {e₀.{v}, e₁.{v}, ⁅e₀.{v}, e₁.{v}⁆} := by
  intro h
  have h1 : span Q.{u} {e₀.{v}, e₁.{v}, ⁅e₀.{v}, e₁.{v}⁆} ≤ LinearMap.ker last.{u, v} := by
    rw [span_le]
    rintro z (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, LinearMap.mem_ker] <;>
      simp [last, e₀, e₁, four_bracket]
    all_goals rfl
  have h2 := LinearMap.mem_ker.mp (h1 h)
  rw [lie_lie_e₀] at h2
  have h3 := congrArg ULift.down h2
  simp [last, e₃] at h3

/-! ## `quadratic_mod_self_iff`: the square of the adjoint map -/
namespace Square

set_option linter.checkUnivs false in
/-- The double bracket `⁅X, ⁅X, Y⁆⁆` as a function of `Y`. -/
abbrev signature : Signature where
  Params := Σ L : Type v, Σ _ : LieRing L, L
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{v} :=
  realize signature (fun _ p Y => letI := p.2.1; ⁅p.2.2, ⁅p.2.2, Y⁆⁆)
    (fun e => nomatch e)

/-- The zero map. -/
def rejected : Realization signature.{v} :=
  realize signature (fun _ p _ => letI := p.2.1; 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `quadratic_mod_self_iff` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{v}
  Law r := ∀ {K : Type u} {L : Type v} [Field K] [iL : LieRing L] [LieAlgebra K L] {X : L},
    (∀ Y, ⁅X, ⁅X, Y⁆⁆ ∈ span K {X, Y, ⁅X, Y⁆}) ↔
      ∃ p q : K, ∀ Y, ∃ r' : K, r.readout () ⟨L, iL, X⟩ Y = p • ⁅X, Y⁆ + q • Y + r' • X

/-- With the zero map the right side holds with `p = q = 0` for every `X`; the left side fails for
`X = e₀`. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  refine lie_lie_not_mem.{u, v} ((h (K := Q.{u}) (X := e₀.{v})).mpr ⟨0, 0, fun Y => ⟨0, ?_⟩⟩ e₁)
  change (0 : Four.{v}) = _
  rw [zero_smul, zero_smul, zero_smul, add_zero, add_zero]

theorem dependence : ObservationalDependence signature.{v} actual := by
  intro i
  cases i
  refine ⟨⟨Four.{v}, inferInstance, e₀⟩, e₁, 0, ?_⟩
  change ⁅e₀.{v}, ⁅e₀.{v}, e₁⁆⁆ ≠ ⁅e₀.{v}, ⁅e₀.{v}, 0⁆⁆
  rw [lie_lie_e₀, lie_zero, lie_zero]
  exact e₃_ne_zero

def source_registration :
    Registration arena.{u, v} (type_of% @quadratic_mod_self_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_mod_self_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Square

def quadratic_mod_self_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@quadratic_mod_self_iff.{u, v}) (Realization Square.signature.{v}) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection.quadratic_mod_self_iff_unit
  realizationName := `Reg.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection.Square.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Square.arena.{u, v}⟩
  objectArena := .source ⟨Square.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Square.arena.{u, v} ⟨Square.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Square.signature.{v}
    (fun _ p Y => letI := p.2.1; ⁅p.2.2, ⁅p.2.2, Y⁆⁆)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.PlaneClosedLie.QuadraticDirection
    definition := none
    coordinates := #[1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg",
        "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `shapes_of_one_direction`: the quadratic relation -/
namespace Relation

set_option linter.checkUnivs false in
/-- The double bracket `⁅X, ⁅X, Y⁆⁆` as a function of `Y`. -/
abbrev signature : Signature where
  Params := Σ L : Type v, Σ _ : LieRing L, L
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{v} :=
  realize signature (fun _ p Y => letI := p.2.1; ⁅p.2.2, ⁅p.2.2, Y⁆⁆)
    (fun e => nomatch e)

/-- The identity map. -/
def rejected : Realization signature.{v} :=
  realize signature (fun _ _ Y => Y)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `shapes_of_one_direction` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{v}
  Law r := ∀ {K : Type u} {L : Type v} [Field K] [iL : LieRing L] [LieAlgebra K L] (_ : (3 : K) ≠ 0)
    {X : L} {p q : K} (_ : X ≠ 0) (_ : q ≠ 0)
    (_ : ∀ Y, ∃ r' : K, r.readout () ⟨L, iL, X⟩ Y = p • ⁅X, Y⁆ + q • Y + r' • X),
    (∃ V : Submodule K L, IsQuadraticExtension X V p q) ∨
    (p ≠ 0 ∧ 9 * q = -2 * p ^ 2 ∧ ∃ V Z : Submodule K L, IsGradedExtension ((3 / p) • X) V Z) ∨
    (p = 0 ∧ ∃ (b : Basis (Fin 3) K L) (ω : K), ω ≠ 0 ∧ b 2 = ω • X ∧
      ⁅b 0, b 1⁆ = b 2 ∧ ⁅b 1, b 2⁆ = -(ω * q) • b 0 ∧ ⁅b 2, b 0⁆ = ω • b 1) ∨
    ((2 : K) = 0 ∧ ∃ (b : Basis (Fin 3) K L) (a : K), a ≠ 0 ∧ b 2 = X ∧
      ⁅b 0, b 1⁆ = b 2 ∧ ⁅b 2, b 0⁆ = a • b 0 ∧ ⁅b 2, b 1⁆ = a • b 1)

/-- With the identity map the relation holds for the central vector `e₃` with `p = 0`, `q = 1`, but
no shape in characteristic zero has a central vector `X`. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  rcases h (K := Q.{u}) (X := e₃.{v}) (p := 0) (q := 1) Q_three_ne e₃_ne_zero
    one_ne_zero (fun Y => ⟨0, by
      change Y = _
      rw [zero_smul, one_smul, zero_smul, zero_add, add_zero]⟩) with ⟨V, hV⟩ | ⟨h1, -⟩ | h1 | ⟨h1, -⟩
  · have hV0 : ∀ v ∈ V, v = 0 := fun v hv => by
      have h1 := hV.quadratic v hv
      rw [e₃_lie, zero_smul, one_smul, zero_add] at h1
      exact h1.symm
    have h2 : e₀.{v} ∈ (Q.{u} ∙ e₃.{v}) ⊔ V := by
      rw [hV.isCompl.sup_eq_top]
      exact mem_top
    obtain ⟨y, hy, z, hz, h3⟩ := mem_sup.mp h2
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hy
    rw [hV0 z hz, add_zero] at h3
    have h4 := congrArg (fun z : Four.{v} => z.down 0) h3
    simp [e₀, e₃, ULift.smul_def] at h4
  · exact h1 rfl
  · obtain ⟨-, b, ω, hω, h2, -, h3, -⟩ := h1
    rw [h2, lie_smul, lie_e₃, smul_zero, mul_one, eq_comm] at h3
    exact b.ne_zero 0 ((smul_eq_zero.mp h3).resolve_left (neg_ne_zero.mpr hω))
  · exact Q_two_ne h1

theorem dependence : ObservationalDependence signature.{v} actual := by
  intro i
  cases i
  refine ⟨⟨Four.{v}, inferInstance, e₀⟩, e₁, 0, ?_⟩
  change ⁅e₀.{v}, ⁅e₀.{v}, e₁⁆⁆ ≠ ⁅e₀.{v}, ⁅e₀.{v}, 0⁆⁆
  rw [lie_lie_e₀, lie_zero, lie_zero]
  exact e₃_ne_zero

def source_registration :
    Registration arena.{u, v} (type_of% @shapes_of_one_direction.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shapes_of_one_direction.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Relation

def shapes_of_one_direction_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shapes_of_one_direction.{u, v}) (Realization Relation.signature.{v}) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection.shapes_of_one_direction_unit
  realizationName := `Reg.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection.Relation.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Relation.arena.{u, v}⟩
  objectArena := .source ⟨Relation.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Relation.arena.{u, v} ⟨Relation.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Relation.signature.{v}
    (fun _ p Y => letI := p.2.1; ⁅p.2.2, ⁅p.2.2, Y⁆⁆)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.PlaneClosedLie.QuadraticDirection
    definition := none
    coordinates := #[1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "body", "arg", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection
