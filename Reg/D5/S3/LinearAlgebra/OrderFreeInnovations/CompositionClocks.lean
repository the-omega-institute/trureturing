import D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
import Reg.Support.UniverseSingleReadout

/-! Registration for the forms that permit composition. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks

open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v w

/-- The product of quaternions over the rational numbers, in coordinates. -/
private def euler : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3,
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2,
      x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1,
      x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0])
    (fun x x' y => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)
    (fun x y y' => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)

private theorem euler_self (x y : Fin 4 → ℚ) :
    euler x y ⬝ᵥ euler x y = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp only [dotProduct, Fin.sum_univ_four, euler, LinearMap.mk₂_apply, Matrix.cons_val]
  ring

/-- The same product in arbitrary universes. -/
private def product : ULift.{v} (Fin 4 → ℚ) →ₗ[ULift.{u} ℚ] ULift.{v} (Fin 4 → ℚ) →ₗ[ULift.{u} ℚ]
    ULift.{v} (Fin 4 → ℚ) :=
  LinearMap.mk₂ _ (fun x y => ULift.up (euler x.down y.down))
    (fun x x' y => ULift.ext (euler.map_add₂ x.down x'.down y.down))
    (fun c x y => ULift.ext (euler.map_smul₂ c.down x.down y.down))
    (fun x y y' => ULift.ext ((euler x.down).map_add y.down y'.down))
    (fun c x y => ULift.ext ((euler x.down).map_smul c.down y.down))

/-! ### Forms that permit composition -/

namespace Composition

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ A : Type w, Σ _ : Field K, Σ _ : AddCommGroup V,
    Σ _ : Module K V, Σ _ : LinearMap.BilinForm K V, Σ _ : AddCommGroup A, Σ _ : V, K → A)
    (fun p => List p.2.1) (fun ⟨_, _, A, _, _, _, _, _, _, _⟩ => A)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ ⟨K, V, A, x3, x4, x5, x6, x7, x8, x9⟩ L =>
      @clock K V A x3 x4 x5 x7 x6 x8 x9 L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ ⟨_, _, _, x3, _, _, _, _, _, x9⟩ _ => letI := x3; x9 1) (fun e => nomatch e)

/-- `χ` turns products of nonzero values of `x ↦ B x x` into sums. -/
private def Additive {K : Type u} {V : Type v} {A : Type w} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) [AddCommGroup A] (χ : K → A) : Prop :=
  ∀ x y : V, x ≠ 0 → y ≠ 0 → χ (B x x * B y y) = χ (B x x) + χ (B y y)

private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law r :=
    ∀ {K : Type u} {V : Type v} {A : Type w} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} [b : AddCommGroup A] (_ : (2 : K) ≠ 0)
      (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → B x x ≠ 0) (_ : 3 ≤ Module.finrank K V)
      (μ : V →ₗ[K] V →ₗ[K] V) (_ : ∀ x y, B (μ x y) (μ x y) = B x x * B y y) {o : V} (_ : o ≠ 0)
      (g : K → A),
      [∀ L L' : List V, Admissible K o L → L.Perm L' → clock B o g L = clock B o g L',
        ∀ x z : V, Admissible K o [x, z] → clock B o g [x, z] = clock B o g [z, x],
        ∃ χ : K → A, Additive B χ ∧
          ∀ a ∈ attained B o, g a = g 1 + χ a].TFAE ∧
      ∀ χ : K → A, Additive B χ →
        (∀ a ∈ attained B o, g a = g 1 + χ a) →
        (∀ L : List V, Admissible K o L →
          r.readout () ⟨K, V, A, f, a, m, B, b, o, g⟩ L = L.length • g 1 + χ (gramRatio B o L)) ∧
        ∀ χ' : K → A, Additive B χ' →
          (∀ a ∈ attained B o, g a = g 1 + χ' a) → ∀ x : V, x ≠ 0 → χ' (B x x) = χ (B x x)

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  have h1 := ((h (B := form.{u, v} ℚ 4) (two_ne_zero (α := ULift.{u} ℚ)) (form_symm ℚ 4)
    (form_ne ℚ 4) (by rw [finrank_form]; norm_num) product
    (fun x y => ULift.ext (euler_self x.down y.down)) (unit_ne ℚ 3)
    (fun _ => (1 : ULift.{w} ℤ))).2 (fun _ => 0) (fun _ _ _ _ => (add_zero 0).symm)
    (fun _ _ => (add_zero _).symm)).1 []
    (admissible_nil (form_symm.{u, v} ℚ 4) (form_ne ℚ 4) (unit_ne ℚ 3))
  change (1 : ULift.{w} ℤ) = _ at h1
  simp at h1

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), ULift.{w} ℤ, inferInstance, inferInstance,
    inferInstance,
    form ℚ 1, inferInstance, unit ℚ 0, fun _ => 1⟩, [], [unit ℚ 0], ?_⟩
  change clock (form.{u, v} ℚ 1) (unit ℚ 0) (fun _ => (1 : ULift.{w} ℤ)) [] ≠
    clock (form.{u, v} ℚ 1) (unit ℚ 0) (fun _ => (1 : ULift.{w} ℤ)) [unit ℚ 0]
  rw [clock_const, clock_const]
  simp

private abbrev statement : Prop := type_of% @composition_orderFree_tfae.{u, v, w}

def source : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@composition_orderFree_tfae.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@composition_orderFree_tfae.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks.composition_orderFree_tfae.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks.Composition.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v, w} (fun _ ⟨K, V, A, x3, x4, x5, x6, x7, x8, x9⟩ L =>
      @clock K V A x3 x4 x5 x7 x6 x8 x9 L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks
    definition := none
    coordinates := #[0, 1, 2, 6, 14, 16]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body", "arg", "body", "body",
          "body", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 20
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Composition

end Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks
