import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Algebra.PlaneClosedLie.Classification
import Reg.Support.DependentFamily
import Reg.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection

/-! Source-bound audits of the classification of plane-closed Lie algebras. The models are the
four-dimensional nilpotent algebra and the line with its product form. -/

namespace Reg.D5.S3.Algebra.PlaneClosedLie.Classification

open _root_.D5.S3.Algebra.PlaneClosedLie.Classification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection
open _root_.Reg.D5.S3.Algebra.PlaneClosedLie.QuadraticDirection (Q Q_two_ne Q_three_ne Four e₀ e₁
  lie_lie_e₀ e₃_ne_zero lie_lie_not_mem)
open Module Submodule

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section
universe u v

/-- The four-dimensional nilpotent model has an element pair whose three vectors span no
subalgebra. -/
theorem four_not_planeClosed : ¬ PlaneClosed Q.{u} Four.{v} := by
  have h : PlaneClosed Q.{u} Four.{v} ↔
      ∀ X Y : Four.{v}, ⁅X, ⁅X, Y⁆⁆ ∈ span Q.{u} {X, Y, ⁅X, Y⁆} := planeClosed_tfae.1.out 1 2
  exact fun h1 => lie_lie_not_mem.{u, v} (h.mp h1 e₀ e₁)

/-! ## `planeClosed_tfae`: the double bracket -/
namespace DoubleBracket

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
/-- The statement of `planeClosed_tfae` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{v}
  Law r := ∀ {K : Type u} {L : Type v} [Field K] [iL : LieRing L] [LieAlgebra K L],
    [PlaneClosed K L,
      ∀ X Y : L, r.readout () ⟨L, iL, X⟩ Y ∈ span K {X, Y, ⁅X, Y⁆},
      ∀ X Y : L, Module.rank K (LieSubalgebra.lieSpan K L {X, Y}) ≤ 3].TFAE ∧
    ((3 : K) ≠ 0 → (PlaneClosed K L ↔ ∀ U : Submodule K L, ∃ S : LieSubalgebra K L,
      S.toSubmodule = U ⊔ span K {Z | ∃ X ∈ U, ∃ Y ∈ U, ⁅X, Y⁆ = Z}))

/-- With the zero map the second condition holds in every Lie algebra; the four-dimensional nilpotent
algebra is not plane-closed. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 : (∀ X Y : Four.{v}, (0 : Four.{v}) ∈ span Q.{u} {X, Y, ⁅X, Y⁆}) →
      PlaneClosed Q.{u} Four.{v} := ((h (K := Q.{u}) (L := Four.{v})).1.out 2 1).mp
  exact four_not_planeClosed.{u, v} (h1 fun X Y => zero_mem _)

theorem dependence : ObservationalDependence signature.{v} actual := by
  intro i
  cases i
  refine ⟨⟨Four.{v}, inferInstance, e₀⟩, e₁, 0, ?_⟩
  change ⁅e₀.{v}, ⁅e₀.{v}, e₁⁆⁆ ≠ ⁅e₀.{v}, ⁅e₀.{v}, 0⁆⁆
  rw [lie_lie_e₀, lie_zero, lie_zero]
  exact e₃_ne_zero

def source_registration :
    Registration arena.{u, v} (type_of% @planeClosed_tfae.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@planeClosed_tfae.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end DoubleBracket

def planeClosed_tfae_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@planeClosed_tfae.{u, v}) (Realization DoubleBracket.signature.{v}) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.PlaneClosedLie.Classification.planeClosed_tfae_unit
  realizationName := `Reg.D5.S3.Algebra.PlaneClosedLie.Classification.DoubleBracket.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨DoubleBracket.arena.{u, v}⟩
  objectArena := .source ⟨DoubleBracket.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source DoubleBracket.arena.{u, v} ⟨DoubleBracket.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DoubleBracket.signature.{v}
    (fun _ p Y => letI := p.2.1; ⁅p.2.2, ⁅p.2.2, Y⁆⁆)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.PlaneClosedLie.Classification
    definition := none
    coordinates := #[1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "fn", "arg",
        "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `planeClosed_iff_classification`: the first alternative -/
namespace TwoStep

set_option linter.checkUnivs false in
/-- The triple bracket `⁅X, ⁅Y, Z⁆⁆` as a function of `Z`. -/
abbrev signature : Signature where
  Params := Σ L : Type v, Σ _ : LieRing L, Σ _ : L, L
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{v} :=
  realize signature (fun _ p Z => letI := p.2.1; ⁅p.2.2.1, ⁅p.2.2.2, Z⁆⁆)
    (fun e => nomatch e)

/-- The zero map. -/
def rejected : Realization signature.{v} :=
  realize signature (fun _ p _ => letI := p.2.1; 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `planeClosed_iff_classification` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{v}
  Law r := ∀ {K : Type u} {L : Type v} [Field K] [iL : LieRing L] [LieAlgebra K L] (_ : (3 : K) ≠ 0),
    PlaneClosed K L ↔
      (∀ X Y Z : L, r.readout () ⟨L, iL, X, Y⟩ Z = 0) ∨
      (∃ (t : L) (V : Submodule K L) (p q : K), IsQuadraticExtension t V p q) ∨
      (∃ (t : L) (V Z : Submodule K L), IsGradedExtension t V Z) ∨
      (∃ α β : K, IsThreeDimensionalSimple K L α β)

/-- With the zero map every Lie algebra would be plane-closed. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  exact four_not_planeClosed.{u, v}
    ((h (K := Q.{u}) (L := Four.{v}) Q_three_ne).mpr (Or.inl fun _ _ _ => rfl))

theorem dependence : ObservationalDependence signature.{v} actual := by
  intro i
  cases i
  refine ⟨⟨Four.{v}, inferInstance, e₀, e₀⟩, e₁, 0, ?_⟩
  change ⁅e₀.{v}, ⁅e₀.{v}, e₁⁆⁆ ≠ ⁅e₀.{v}, ⁅e₀.{v}, 0⁆⁆
  rw [lie_lie_e₀, lie_zero, lie_zero]
  exact e₃_ne_zero

def source_registration :
    Registration arena.{u, v} (type_of% @planeClosed_iff_classification.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@planeClosed_iff_classification.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end TwoStep

def planeClosed_iff_classification_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@planeClosed_iff_classification.{u, v}) (Realization TwoStep.signature.{v}) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.PlaneClosedLie.Classification.planeClosed_iff_classification_unit
  realizationName := `Reg.D5.S3.Algebra.PlaneClosedLie.Classification.TwoStep.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨TwoStep.arena.{u, v}⟩
  objectArena := .source ⟨TwoStep.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source TwoStep.arena.{u, v} ⟨TwoStep.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize TwoStep.signature.{v}
    (fun _ p Z => letI := p.2.1; ⁅p.2.2.1, ⁅p.2.2.2, Z⁆⁆)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.PlaneClosedLie.Classification
    definition := none
    coordinates := #[1, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## The one-dimensional algebra with its product form -/

/-- The rational line in universe `v`. -/
abbrev Line := ULift.{v} ℚ

/-- The zero bracket on the line. -/
instance lineLieRing : LieRing Line.{v} where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

theorem line_bracket (x y : Line.{v}) : ⁅x, y⁆ = 0 := rfl

instance lineLieAlgebra : LieAlgebra Q.{u} Line.{v} where
  lie_smul c _ _ := (smul_zero c).symm

/-- The form `B(x, y) = x y` on the line. -/
def lineForm : Line.{v} →ₗ[Q.{u}] Line.{v} →ₗ[Q.{u}] Q.{u} :=
  LinearMap.mk₂ Q.{u} (fun x y => ⟨x.down * y.down⟩)
    (fun _ _ _ => ULift.ext (add_mul _ _ _)) (fun _ _ _ => ULift.ext (mul_assoc _ _ _))
    (fun _ _ _ => ULift.ext (mul_add _ _ _))
    (fun _ _ _ => ULift.ext (mul_left_comm _ _ _))

theorem lineForm_nondegenerate (x : Line.{v}) (h : ∀ y, lineForm.{u, v} x y = 0) : x = 0 := by
  have h1 : x.down * 1 = 0 := congrArg (fun q : Q.{u} => q.down) (h ⟨1⟩)
  exact ULift.ext ((mul_one x.down).symm.trans h1)

theorem lineForm_invariant (x y z : Line.{v}) :
    lineForm.{u, v} ⁅x, y⁆ z = -lineForm.{u, v} y ⁅x, z⁆ := by
  rw [line_bracket, line_bracket, map_zero, map_zero, LinearMap.zero_apply, neg_zero]

theorem line_planeClosed : PlaneClosed Q.{u} Line.{v} := by
  have h : PlaneClosed Q.{u} Line.{v} ↔
      ∀ X Y : Line.{v}, ⁅X, ⁅X, Y⁆⁆ ∈ span Q.{u} {X, Y, ⁅X, Y⁆} := planeClosed_tfae.1.out 1 2
  exact h.mpr fun X Y => by
    rw [line_bracket]
    exact zero_mem _

/-! ## `planeClosed_iff_of_invariantForm`: the first alternative -/
namespace Form

set_option linter.checkUnivs false in
/-- The triple bracket `⁅X, ⁅Y, Z⁆⁆` as a function of `Z`. -/
abbrev signature : Signature where
  Params := Σ L : Type v, Σ _ : LieRing L, Σ _ : L, L
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{v} :=
  realize signature (fun _ p Z => letI := p.2.1; ⁅p.2.2.1, ⁅p.2.2.2, Z⁆⁆)
    (fun e => nomatch e)

/-- The identity map. -/
def rejected : Realization signature.{v} :=
  realize signature (fun _ _ Z => Z)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `planeClosed_iff_of_invariantForm` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{v}
  Law r := ∀ {K : Type u} {L : Type v} [Field K] [iL : LieRing L] [LieAlgebra K L] (_ : (2 : K) ≠ 0)
    (_ : (3 : K) ≠ 0) (B : L →ₗ[K] L →ₗ[K] K) (_ : ∀ x, (∀ y, B x y = 0) → x = 0)
    (_ : ∀ x y z : L, B ⁅x, y⁆ z = -B y ⁅x, z⁆),
    PlaneClosed K L ↔
      (∀ X Y Z : L, r.readout () ⟨L, iL, X, Y⟩ Z = 0) ∨
        ∃ α β : K, IsThreeDimensionalSimple K L α β

/-- With the identity map the line, which is plane-closed and carries a nondegenerate invariant form,
would have to be zero or three-dimensional. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  rcases (h (K := Q.{u}) (L := Line.{v}) Q_two_ne Q_three_ne lineForm.{u, v} lineForm_nondegenerate
    lineForm_invariant).mp line_planeClosed with h1 | ⟨α, β, -, -, b, h01, -, -⟩
  · exact one_ne_zero (h1 0 0 (1 : Line.{v}))
  · exact b.ne_zero 2 (h01.symm.trans (line_bracket _ _))

theorem dependence : ObservationalDependence signature.{v} actual := by
  intro i
  cases i
  refine ⟨⟨Four.{v}, inferInstance, e₀, e₀⟩, e₁, 0, ?_⟩
  change ⁅e₀.{v}, ⁅e₀.{v}, e₁⁆⁆ ≠ ⁅e₀.{v}, ⁅e₀.{v}, 0⁆⁆
  rw [lie_lie_e₀, lie_zero, lie_zero]
  exact e₃_ne_zero

def source_registration :
    Registration arena.{u, v} (type_of% @planeClosed_iff_of_invariantForm.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@planeClosed_iff_of_invariantForm.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Form

def planeClosed_iff_of_invariantForm_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@planeClosed_iff_of_invariantForm.{u, v}) (Realization Form.signature.{v}) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.PlaneClosedLie.Classification.planeClosed_iff_of_invariantForm_unit
  realizationName := `Reg.D5.S3.Algebra.PlaneClosedLie.Classification.Form.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Form.arena.{u, v}⟩
  objectArena := .source ⟨Form.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Form.arena.{u, v} ⟨Form.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Form.signature.{v}
    (fun _ p Z => letI := p.2.1; ⁅p.2.2.1, ⁅p.2.2.2, Z⁆⁆)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.PlaneClosedLie.Classification
    definition := none
    coordinates := #[1, 10, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Algebra.PlaneClosedLie.Classification
