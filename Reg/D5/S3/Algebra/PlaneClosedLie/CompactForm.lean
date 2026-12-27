import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Algebra.PlaneClosedLie.CompactForm
import Reg.Support.DependentFamily
import Reg.D5.S3.Quantum.Algebra.InvariantMetric.LowDimensionInvariantMetric

/-! Source-bound audits of the theorems on real Lie algebras with an invariant inner product. The
models are the cross product on `ℝ³`, a split algebra of dimension three, and the direct sum of the
cross product with a line. -/

namespace Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm

open _root_.D5.S3.Algebra.PlaneClosedLie.CompactForm
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Algebra.PlaneClosedLie.Classification
open _root_.Reg.D5.S3.Quantum.Algebra.InvariantMetric.LowDimensionInvariantMetric (Cross3 cross_bracket
  cross_finrank)
open Module Submodule Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section
universe u

/-! ## The cross product on `ℝ³` is `su(2)` -/

/-- The standard basis of `ℝ³`. -/
def crossBasis : Basis (Fin 3) ℝ Cross3.{u} :=
  (Pi.basisFun ℝ (Fin 3)).map ULift.moduleEquiv.symm

theorem crossBasis_apply (i : Fin 3) : crossBasis.{u} i = ⟨Pi.single i 1⟩ := by
  ext1
  simp [crossBasis]

theorem cross_su2 : Nonempty (Cross3.{u} ≃ₗ⁅ℝ⁆ su2) := by
  refine threeDimensionalSimple_real.1.mpr ⟨one_ne_zero, one_ne_zero, crossBasis, ?_, ?_, ?_⟩ <;>
  · simp only [crossBasis_apply, one_smul, cross_bracket]
    ext1; funext i; fin_cases i <;> simp [cross_apply]

theorem cross_lie_ne : ⁅(⟨![1, 0, 0]⟩ : Cross3.{u}), (⟨![0, 1, 0]⟩ : Cross3.{u})⁆ ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : Cross3.{u} => z.down 2) h
  simp [cross_bracket, cross_apply] at h1

/-! ## A split three-dimensional algebra

On `ℝ³` the bracket `⁅x, y⁆ = (x₂ y₁ - x₁ y₂, x₂ y₀ - x₀ y₂, x₀ y₁ - x₁ y₀)` has the structure
constants `-1, 1`. -/

/-- The carrier `ℝ × ℝ × ℝ` in universe `u`. -/
abbrev Split := ULift.{u} (ℝ × ℝ × ℝ)

instance splitLieRing : LieRing Split.{u} where
  bracket x y := ⟨(x.down.2.2 * y.down.2.1 - x.down.2.1 * y.down.2.2,
    x.down.2.2 * y.down.1 - x.down.1 * y.down.2.2, x.down.1 * y.down.2.1 - x.down.2.1 * y.down.1)⟩
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  lie_self x := by ext <;> simp <;> ring
  leibniz_lie x y z := by ext <;> simp <;> ring

theorem split_bracket (x y : Split.{u}) : (⁅x, y⁆ : Split.{u}) =
    ⟨(x.down.2.2 * y.down.2.1 - x.down.2.1 * y.down.2.2,
      x.down.2.2 * y.down.1 - x.down.1 * y.down.2.2,
      x.down.1 * y.down.2.1 - x.down.2.1 * y.down.1)⟩ := rfl

instance splitLieAlgebra : LieAlgebra ℝ Split.{u} where
  lie_smul c x y := by ext <;> simp [split_bracket] <;> ring

/-- Coordinates of the split algebra. -/
def splitCoord : Split.{u} ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.down.1, x.down.2.1, x.down.2.2]
  invFun v := ⟨(v 0, v 1, v 2)⟩
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

theorem splitCoord_symm (v : Fin 3 → ℝ) : splitCoord.{u}.symm v = ⟨(v 0, v 1, v 2)⟩ := rfl

theorem split_simple : IsThreeDimensionalSimple ℝ Split.{u} (-1) 1 := by
  refine ⟨by norm_num, one_ne_zero, Basis.ofEquivFun splitCoord, ?_, ?_, ?_⟩ <;>
  · simp only [Basis.coe_ofEquivFun, splitCoord_symm, split_bracket]
    ext <;> simp

/-! ## The direct sum of the cross product and a line -/

/-- The carrier `ℝ⁴` in universe `u`. -/
abbrev Mix := ULift.{u} (Fin 4 → ℝ)

instance mixLieRing : LieRing Mix.{u} where
  bracket x y := ⟨![x.down 1 * y.down 2 - x.down 2 * y.down 1,
    x.down 2 * y.down 0 - x.down 0 * y.down 2, x.down 0 * y.down 1 - x.down 1 * y.down 0, 0]⟩
  add_lie x y z := by ext1; funext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext1; funext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext1; funext i; fin_cases i <;> simp <;> ring
  leibniz_lie x y z := by ext1; funext i; fin_cases i <;> simp <;> ring

theorem mix_bracket (x y : Mix.{u}) : (⁅x, y⁆ : Mix.{u}) =
    ⟨![x.down 1 * y.down 2 - x.down 2 * y.down 1, x.down 2 * y.down 0 - x.down 0 * y.down 2,
      x.down 0 * y.down 1 - x.down 1 * y.down 0, 0]⟩ := rfl

instance mixLieAlgebra : LieAlgebra ℝ Mix.{u} where
  lie_smul c x y := by ext1; funext i; fin_cases i <;> simp [mix_bracket] <;> ring

/-- The dot product on `ℝ⁴`. -/
def mixDot : Mix.{u} →ₗ[ℝ] Mix.{u} →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : Mix.{u} => x.down ⬝ᵥ y.down)
    (fun x y z => add_dotProduct x.down y.down z.down)
    (fun c x y => smul_dotProduct c x.down y.down)
    (fun x y z => dotProduct_add x.down y.down z.down)
    (fun c x y => dotProduct_smul c x.down y.down)

theorem mixDot_apply (x y : Mix.{u}) : mixDot x y =
    x.down 0 * y.down 0 + x.down 1 * y.down 1 + x.down 2 * y.down 2 + x.down 3 * y.down 3 := by
  simp [mixDot, dotProduct, Fin.sum_univ_four]

theorem mixDot_pos (x : Mix.{u}) (hx : x ≠ 0) : 0 < mixDot x x := by
  rw [mixDot_apply]
  by_contra h
  apply hx
  have h0 : x.down 0 = 0 := by
    nlinarith [sq_nonneg (x.down 0), sq_nonneg (x.down 1), sq_nonneg (x.down 2),
      sq_nonneg (x.down 3)]
  have h1 : x.down 1 = 0 := by
    nlinarith [sq_nonneg (x.down 0), sq_nonneg (x.down 1), sq_nonneg (x.down 2),
      sq_nonneg (x.down 3)]
  have h2 : x.down 2 = 0 := by
    nlinarith [sq_nonneg (x.down 0), sq_nonneg (x.down 1), sq_nonneg (x.down 2),
      sq_nonneg (x.down 3)]
  have h3 : x.down 3 = 0 := by
    nlinarith [sq_nonneg (x.down 0), sq_nonneg (x.down 1), sq_nonneg (x.down 2),
      sq_nonneg (x.down 3)]
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

theorem mixDot_invariant (x y z : Mix.{u}) : mixDot ⁅x, y⁆ z = -mixDot y ⁅x, z⁆ := by
  rw [mixDot_apply, mixDot_apply, mix_bracket, mix_bracket]
  simp
  ring

theorem mix_lie_ne : ⁅(⟨![1, 0, 0, 0]⟩ : Mix.{u}), (⟨![0, 1, 0, 0]⟩ : Mix.{u})⁆ ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : Mix.{u} => z.down 2) h
  simp [mix_bracket] at h1

/-- The four-dimensional algebra is not `su(2)`. -/
theorem mix_not_su2 : ¬ Nonempty (Mix.{u} ≃ₗ⁅ℝ⁆ su2) := by
  intro h
  obtain ⟨-, -, b, -⟩ := threeDimensionalSimple_real.1.mp h
  have h1 := finrank_eq_card_basis b
  rw [finrank_ulift, finrank_fin_fun, Fintype.card_fin] at h1
  omega

/-- The four-dimensional algebra is not plane-closed. -/
theorem mix_not_planeClosed : ¬ PlaneClosed ℝ Mix.{u} := fun h =>
  ((planeClosed_iff_of_posDef mixDot mixDot_pos mixDot_invariant).mp h).elim
    (fun h1 => mix_lie_ne (h1 _ _)) mix_not_su2

/-! ## `threeDimensionalSimple_real`: the first structure constant in the sign condition -/
namespace Sign

set_option linter.checkUnivs false in
/-- The real number `α`, read without change. -/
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
  realize signature (fun _ _ α => α)
    (fun e => nomatch e)

/-- The constant one. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `threeDimensionalSimple_real` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∀ {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤],
    (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) ↔ IsThreeDimensionalSimple ℝ 𝔤 1 1) ∧
    (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ↔
      IsThreeDimensionalSimple ℝ 𝔤 (-1) (-1)) ∧
    ∀ α β : ℝ, IsThreeDimensionalSimple ℝ 𝔤 α β →
      (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) ↔ 0 < r.readout () () α ∧ 0 < β) ∧
      (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ↔ ¬ (0 < α ∧ 0 < β))

/-- If the sign of `α` were not tested, the split algebra with constants `-1, 1` would be `su(2)`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (((h (𝔤 := Split.{u})).2.2 (-1) 1 split_simple).1).mpr ⟨one_pos, one_pos⟩
  have h2 := ((threeDimensionalSimple_real.2.2 (-1) 1 split_simple).1.mp h1).1
  norm_num at h2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 0, 1, zero_ne_one⟩

def source_registration :
    Registration arena.{u} (type_of% @threeDimensionalSimple_real.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@threeDimensionalSimple_real.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Sign

def threeDimensionalSimple_real_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@threeDimensionalSimple_real.{u}) (Realization Sign.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm.threeDimensionalSimple_real_unit
  realizationName := `Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm.Sign.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Sign.arena.{u}⟩
  objectArena := .source ⟨Sign.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Sign.arena.{u} ⟨Sign.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Sign.signature
    (fun _ _ α => α)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.PlaneClosedLie.CompactForm
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "body", "body", "fn", "arg", "arg",
        "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `strict_planeClosed_iff_su2`: the bracket in the independence condition -/
namespace Bracket

set_option linter.checkUnivs false in
/-- The bracket `⁅X, Y⁆` as a function of `Y`. -/
abbrev signature : Signature where
  Params := Σ 𝔤 : Type u, Σ _ : LieRing 𝔤, 𝔤
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p Y => letI := p.2.1; ⁅p.2.2, Y⁆)
    (fun e => nomatch e)

/-- The zero map. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `strict_planeClosed_iff_su2` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {𝔤 : Type u} [iL : LieRing 𝔤] [LieAlgebra ℝ 𝔤] (_ : 2 ≤ Module.rank ℝ 𝔤),
    (∀ X Y : 𝔤, LinearIndependent ℝ ![X, Y] →
      LinearIndependent ℝ ![X, Y, r.readout () ⟨𝔤, iL, X⟩ Y] ∧
      ∃ S : LieSubalgebra ℝ 𝔤, S.toSubmodule = span ℝ {X, Y, ⁅X, Y⁆}) ↔
    Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2)

/-- With the zero map the three vectors would never be independent, but the cross product algebra is
`su(2)`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hr : (2 : Cardinal) ≤ Module.rank ℝ Cross3.{u} := by
    rw [← finrank_eq_rank, cross_finrank]
    norm_num
  have hx : (⟨![1, 0, 0]⟩ : Cross3.{u}) ≠ 0 := fun h1 => cross_lie_ne.{u} (by rw [h1, zero_lie])
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < finrank ℝ Cross3.{u} by rw [cross_finrank]; norm_num) hx
  exact (((h hr).mpr cross_su2 _ y hy).1.ne_zero 2) rfl

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  refine ⟨⟨Cross3.{u}, inferInstance, ⟨![1, 0, 0]⟩⟩, ⟨![0, 1, 0]⟩, 0, ?_⟩
  change ⁅(⟨![1, 0, 0]⟩ : Cross3.{u}), (⟨![0, 1, 0]⟩ : Cross3.{u})⁆ ≠
    ⁅(⟨![1, 0, 0]⟩ : Cross3.{u}), (0 : Cross3.{u})⁆
  rw [lie_zero]
  exact cross_lie_ne

def source_registration :
    Registration arena.{u} (type_of% @strict_planeClosed_iff_su2.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@strict_planeClosed_iff_su2.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Bracket

def strict_planeClosed_iff_su2_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@strict_planeClosed_iff_su2.{u}) (Realization Bracket.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm.strict_planeClosed_iff_su2_unit
  realizationName := `Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm.Bracket.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Bracket.arena.{u}⟩
  objectArena := .source ⟨Bracket.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Bracket.arena.{u} ⟨Bracket.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Bracket.signature.{u}
    (fun _ p Y => letI := p.2.1; ⁅p.2.2, Y⁆)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.PlaneClosedLie.CompactForm
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg",
        "fn", "fn", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `su2_of_one_direction`: the double bracket -/
namespace Direction

set_option linter.checkUnivs false in
/-- The double bracket `⁅X, ⁅X, Y⁆⁆` as a function of `Y`. -/
abbrev signature : Signature where
  Params := Σ 𝔤 : Type u, Σ _ : LieRing 𝔤, 𝔤
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p Y => letI := p.2.1; ⁅p.2.2, ⁅p.2.2, Y⁆⁆)
    (fun e => nomatch e)

/-- The zero map. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `su2_of_one_direction` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {𝔤 : Type u} [iL : LieRing 𝔤] [LieAlgebra ℝ 𝔤] (B : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] ℝ)
    (_ : ∀ x, x ≠ 0 → 0 < B x x) (_ : ∀ x y z : 𝔤, B ⁅x, y⁆ z = -B y ⁅x, z⁆) {X : 𝔤}
    (_ : ∃ Y : 𝔤, ⁅X, Y⁆ ≠ 0)
    (_ : ∀ Y : 𝔤, r.readout () ⟨𝔤, iL, X⟩ Y ∈ span ℝ {X, Y, ⁅X, Y⁆}),
    Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2)

/-- With the zero map the condition on `X` holds in the four-dimensional algebra, which is not
`su(2)`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact mix_not_su2.{u} (h mixDot mixDot_pos mixDot_invariant
    ⟨(⟨![0, 1, 0, 0]⟩ : Mix.{u}), mix_lie_ne⟩ fun _ => zero_mem _)

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  refine ⟨⟨Cross3.{u}, inferInstance, ⟨![1, 0, 0]⟩⟩, ⟨![0, 1, 0]⟩, 0, ?_⟩
  change ⁅(⟨![1, 0, 0]⟩ : Cross3.{u}), ⁅(⟨![1, 0, 0]⟩ : Cross3.{u}), (⟨![0, 1, 0]⟩ : Cross3.{u})⁆⁆ ≠
    ⁅(⟨![1, 0, 0]⟩ : Cross3.{u}), ⁅(⟨![1, 0, 0]⟩ : Cross3.{u}), (0 : Cross3.{u})⁆⁆
  rw [lie_zero, lie_zero]
  intro h
  have h1 := congrArg (fun z : Cross3.{u} => z.down 1) h
  simp [cross_bracket, cross_apply] at h1

def source_registration :
    Registration arena.{u} (type_of% @su2_of_one_direction.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@su2_of_one_direction.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Direction

def su2_of_one_direction_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@su2_of_one_direction.{u}) (Realization Direction.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm.su2_of_one_direction_unit
  realizationName := `Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm.Direction.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Direction.arena.{u}⟩
  objectArena := .source ⟨Direction.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Direction.arena.{u} ⟨Direction.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Direction.signature.{u}
    (fun _ p Y => letI := p.2.1; ⁅p.2.2, ⁅p.2.2, Y⁆⁆)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.PlaneClosedLie.CompactForm
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "body",
        "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `planeClosed_iff_of_posDef`: the bracket in the abelian alternative -/
namespace Abelian

set_option linter.checkUnivs false in
/-- The bracket `⁅X, Y⁆` as a function of `Y`. -/
abbrev signature : Signature where
  Params := Σ 𝔤 : Type u, Σ _ : LieRing 𝔤, 𝔤
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p Y => letI := p.2.1; ⁅p.2.2, Y⁆)
    (fun e => nomatch e)

/-- The zero map. -/
def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `planeClosed_iff_of_posDef` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {𝔤 : Type u} [iL : LieRing 𝔤] [LieAlgebra ℝ 𝔤] (B : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] ℝ)
    (_ : ∀ x, x ≠ 0 → 0 < B x x) (_ : ∀ x y z : 𝔤, B ⁅x, y⁆ z = -B y ⁅x, z⁆),
    PlaneClosed ℝ 𝔤 ↔ (∀ X Y : 𝔤, r.readout () ⟨𝔤, iL, X⟩ Y = 0) ∨ Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2)

/-- With the zero map the four-dimensional algebra would be plane-closed. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact mix_not_planeClosed.{u}
    ((h mixDot mixDot_pos mixDot_invariant).mpr (Or.inl fun _ _ => rfl))

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  cases i
  refine ⟨⟨Cross3.{u}, inferInstance, ⟨![1, 0, 0]⟩⟩, ⟨![0, 1, 0]⟩, 0, ?_⟩
  change ⁅(⟨![1, 0, 0]⟩ : Cross3.{u}), (⟨![0, 1, 0]⟩ : Cross3.{u})⁆ ≠
    ⁅(⟨![1, 0, 0]⟩ : Cross3.{u}), (0 : Cross3.{u})⁆
  rw [lie_zero]
  exact cross_lie_ne

def source_registration :
    Registration arena.{u} (type_of% @planeClosed_iff_of_posDef.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@planeClosed_iff_of_posDef.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Abelian

def planeClosed_iff_of_posDef_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@planeClosed_iff_of_posDef.{u}) (Realization Abelian.signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm.planeClosed_iff_of_posDef_unit
  realizationName := `Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm.Abelian.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Abelian.arena.{u}⟩
  objectArena := .source ⟨Abelian.arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Abelian.arena.{u} ⟨Abelian.source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Abelian.signature.{u}
    (fun _ p Y => letI := p.2.1; ⁅p.2.2, Y⁆)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.PlaneClosedLie.CompactForm
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "body", "body",
        "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Algebra.PlaneClosedLie.CompactForm
