import D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Reg.Support.UniverseSingleReadout

/-! Registrations for the residual, the innovation and the Gram ratio.  The test space is the dot
product on `ℚⁿ`, lifted to arbitrary universes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct

open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v

/-- An ordered field stays an ordered field in a larger universe. -/
instance orderedLift (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] :
    IsStrictOrderedRing (ULift.{u} k) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

/-- The dot product on `kⁿ`, with scalars and vectors in arbitrary universes. -/
def form (k : Type) [Field k] (n : ℕ) :
    LinearMap.BilinForm (ULift.{u} k) (ULift.{v} (Fin n → k)) :=
  LinearMap.mk₂ _ (fun x y => ULift.up (x.down ⬝ᵥ y.down))
    (fun x x' y => ULift.ext (add_dotProduct x.down x'.down y.down))
    (fun c x y => ULift.ext (smul_dotProduct c.down x.down y.down))
    (fun x y y' => ULift.ext (dotProduct_add x.down y.down y'.down))
    (fun c x y => ULift.ext (dotProduct_smul c.down x.down y.down))

theorem form_apply (k : Type) [Field k] (n : ℕ) (x y : ULift.{v} (Fin n → k)) :
    form.{u, v} k n x y = ULift.up (x.down ⬝ᵥ y.down) := rfl

theorem form_symm (k : Type) [Field k] (n : ℕ) : (form.{u, v} k n).IsSymm :=
  ⟨fun x y => ULift.ext (dotProduct_comm x.down y.down)⟩

theorem form_pos (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] (n : ℕ)
    (x : ULift.{v} (Fin n → k)) (hx : x ≠ 0) : 0 < form.{u, v} k n x x := by
  change (0 : k) < x.down ⬝ᵥ x.down
  refine (Finset.sum_nonneg fun i _ => mul_self_nonneg (x.down i)).lt_of_ne' ?_
  exact fun h => hx (ULift.ext (dotProduct_self_eq_zero.1 h))

theorem form_ne (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] (n : ℕ)
    (x : ULift.{v} (Fin n → k)) (hx : x ≠ 0) : form.{u, v} k n x x ≠ 0 :=
  (form_pos k n x hx).ne'

/-- The first unit vector. -/
def unit (k : Type) [Field k] (n : ℕ) : ULift.{v} (Fin (n + 1) → k) := ULift.up (Pi.single 0 1)

theorem unit_ne (k : Type) [Field k] (n : ℕ) : unit.{v} k n ≠ 0 := fun h => by
  have := congrFun (congrArg ULift.down h) 0
  simp [unit] at this

/-- The coordinates of a vector. -/
def coordinates (k : Type) [Field k] (n : ℕ) :
    ULift.{v} (Fin n → k) ≃ₗ[ULift.{u} k] (Fin n → ULift.{u} k) where
  toFun x i := ULift.up (x.down i)
  invFun x := ULift.up fun i => (x i).down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_form (k : Type) [Field k] (n : ℕ) :
    Module.finrank (ULift.{u} k) (ULift.{v} (Fin n → k)) = n := by
  rw [(coordinates.{u, v} k n).finrank_eq, Module.finrank_fin_fun]

theorem rank_form (k : Type) [Field k] (n : ℕ) :
    (n : Cardinal) ≤ Module.rank (ULift.{u} k) (ULift.{v} (Fin n → k)) := by
  have : Module.Finite (ULift.{u} k) (ULift.{v} (Fin n → k)) :=
    Module.Finite.equiv (coordinates.{u, v} k n).symm
  rw [← Module.finrank_eq_rank, finrank_form]

/-- The dot product on `ℝⁿ` with real scalars and vectors in an arbitrary universe. -/
def realForm (n : ℕ) : LinearMap.BilinForm ℝ (ULift.{v} (Fin n → ℝ)) :=
  LinearMap.mk₂ _ (fun x y => x.down ⬝ᵥ y.down)
    (fun x x' y => add_dotProduct x.down x'.down y.down)
    (fun c x y => smul_dotProduct c x.down y.down)
    (fun x y y' => dotProduct_add x.down y.down y'.down)
    (fun c x y => dotProduct_smul c x.down y.down)

theorem realForm_symm (n : ℕ) : (realForm.{v} n).IsSymm :=
  ⟨fun x y => dotProduct_comm x.down y.down⟩

theorem realForm_pos (n : ℕ) (x : ULift.{v} (Fin n → ℝ)) (hx : x ≠ 0) :
    0 < realForm.{v} n x x :=
  form_pos.{0, v} ℝ n x hx

theorem rank_realForm (n : ℕ) : (n : Cardinal) ≤ Module.rank ℝ (ULift.{v} (Fin n → ℝ)) := by
  rw [← Module.finrank_eq_rank, (ULift.moduleEquiv (R := ℝ) (M := Fin n → ℝ)).finrank_eq,
    Module.finrank_fin_fun]

section values
variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V}

theorem residual_bot (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (x : V) :
    residual B ⊥ x = x :=
  ((isResidual_iff_eq_residual hs hB ⊥ x x).1 ⟨by simp, fun u hu => by
    rw [(Submodule.mem_bot K).1 hu, map_zero, LinearMap.zero_apply]⟩).symm

theorem innovation_bot (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {x : V} (hx : x ≠ 0) :
    innovation B ⊥ x = 1 :=
  ((innovation_values hs hB ⊥).2.1 x hx).2 fun u hu => by
    rw [(Submodule.mem_bot K).1 hu, map_zero, LinearMap.zero_apply]

theorem gramRatio_nil (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {o : V} (ho : o ≠ 0) :
    gramRatio B o [] = 1 := by
  rw [← (prod_innovations hs hB ho []).1]
  rfl

theorem admissible_nil (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {o : V} (ho : o ≠ 0) :
    Admissible K o [] :=
  (prod_innovations hs hB ho []).2.1.2 fun _ ht => absurd ht (List.not_mem_nil)

theorem gramRatio_seed (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {o : V} (ho : o ≠ 0) :
    gramRatio B o [o] = 0 := by
  rw [← (prod_innovations hs hB ho [o]).1]
  have h := ((innovation_values hs hB (Submodule.span K {o})).1 o).2
    (Submodule.mem_span_singleton_self o)
  simp [innovations, h]

end values

/-! ### The residual is the orthogonal component -/

namespace Residual

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V, Σ _ : Module K V,
    Σ _ : LinearMap.BilinForm K V, Submodule K V)
    (fun p => p.2.1) (fun p => p.2.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, V, x2, x3, x4, x5, x6⟩ x => @residual K V x2 x3 x4 x5 x6 x)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, _, x3, _, _, _⟩ _ => letI := x3; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {V : Type v} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → B x x ≠ 0)
      (U : Submodule K V) [FiniteDimensional K U] (x y : V),
      IsResidual B U x y ↔ y = r.readout () ⟨K, V, f, a, m, B, U⟩ x

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := h (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) ⊥ (unit ℚ 0) (unit ℚ 0)
  exact unit_ne ℚ 0 (h1.1 ((isResidual_iff_eq_residual (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) ⊥ _ _).2
    (residual_bot (form_symm ℚ 1) (form_ne ℚ 1) _).symm))

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), inferInstance, inferInstance, inferInstance,
      form ℚ 1, ⊥⟩, unit ℚ 0, 0, ?_⟩
  change residual (form.{u, v} ℚ 1) ⊥ (unit ℚ 0) ≠ residual (form.{u, v} ℚ 1) ⊥ 0
  rw [residual_bot (form_symm ℚ 1) (form_ne ℚ 1), residual_bot (form_symm ℚ 1) (form_ne ℚ 1)]
  exact unit_ne ℚ 0

private abbrev statement : Prop := type_of% @isResidual_iff_eq_residual.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isResidual_iff_eq_residual.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isResidual_iff_eq_residual.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.isResidual_iff_eq_residual.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.Residual.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨K, V, x2, x3, x4, x5,
    x6⟩ x => @residual K V x2 x3 x4 x5 x6 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
    definition := none
    coordinates := #[0, 1, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Residual

/-! ### The value of one innovation -/

namespace Values

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V, Σ _ : Module K V,
    Σ _ : LinearMap.BilinForm K V, Submodule K V)
    (fun p => p.2.1) (fun p => p.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, V, x2, x3, x4, x5, x6⟩ x => @innovation K V x2 x3 x4 x5 x6 x)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, x2, _, _, _, _⟩ _ => letI := x2; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {V : Type v} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → B x x ≠ 0)
      (U : Submodule K V) [FiniteDimensional K U],
      (∀ x, r.readout () ⟨K, V, f, a, m, B, U⟩ x = 0 ↔ x ∈ U) ∧
        (∀ x, x ≠ 0 → (innovation B U x = 1 ↔ ∀ u ∈ U, B u x = 0)) ∧
        ∀ u ∈ U, ∀ r, (∀ v ∈ U, B v r = 0) →
          innovation B U (u + r) = B r r / (B u u + B r r)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := ((h (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) ⊥).1 (unit ℚ 0)).1 rfl
  exact unit_ne ℚ 0 ((Submodule.mem_bot _).1 h1)

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), inferInstance, inferInstance, inferInstance,
      form ℚ 1, ⊥⟩, unit ℚ 0, 0, ?_⟩
  change innovation (form.{u, v} ℚ 1) ⊥ (unit ℚ 0) ≠ innovation (form.{u, v} ℚ 1) ⊥ 0
  rw [innovation_bot (form_symm ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0),
    ((innovation_values (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) ⊥).1 0).2 (zero_mem _)]
  exact one_ne_zero

private abbrev statement : Prop := type_of% @innovation_values.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@innovation_values.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@innovation_values.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.innovation_values.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.Values.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨K, V, x2, x3, x4, x5,
    x6⟩ x => @innovation K V x2 x3 x4 x5 x6 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
    definition := none
    coordinates := #[0, 1, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Values

/-! ### Enlarging the subspace by an orthogonal vector -/

namespace Exchange

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V, Σ _ : Module K V,
    Σ _ : LinearMap.BilinForm K V, Submodule K V)
    (fun p => p.2.1) (fun p => p.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, V, x2, x3, x4, x5, x6⟩ x => @innovation K V x2 x3 x4 x5 x6 x)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, x2, _, _, _, _⟩ _ => letI := x2; 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {V : Type v} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → B x x ≠ 0)
      (U : Submodule K V) [FiniteDimensional K U] {p : V} (_ : p ≠ 0) (_ : ∀ u ∈ U, B u p = 0)
      (x : V), innovation B (U ⊔ Submodule.span K {p}) x =
        r.readout () ⟨K, V, f, a, m, B, U⟩ x * innovation B (U ⊔ Submodule.span K {x}) p

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := h (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) ⊥ (unit_ne ℚ 0) (fun u hu => by
    rw [(Submodule.mem_bot _).1 hu, map_zero, LinearMap.zero_apply]) 0
  change _ = 1 * _ at h1
  rw [((innovation_values (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) _).1 0).2 (zero_mem _), one_mul,
    Submodule.span_zero_singleton, sup_bot_eq,
    innovation_bot (form_symm ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0)] at h1
  exact zero_ne_one h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), inferInstance, inferInstance, inferInstance,
      form ℚ 1, ⊥⟩, unit ℚ 0, 0, ?_⟩
  change innovation (form.{u, v} ℚ 1) ⊥ (unit ℚ 0) ≠ innovation (form.{u, v} ℚ 1) ⊥ 0
  rw [innovation_bot (form_symm ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0),
    ((innovation_values (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) ⊥).1 0).2 (zero_mem _)]
  exact one_ne_zero

private abbrev statement : Prop := type_of% @innovation_exchange.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@innovation_exchange.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@innovation_exchange.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.innovation_exchange.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.Exchange.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨K, V, x2, x3, x4, x5,
    x6⟩ x => @innovation K V x2 x3 x4 x5 x6 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
    definition := none
    coordinates := #[0, 1, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exchange

/-! ### The product of all innovations -/

namespace Product

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V, Σ _ : Module K V,
    Σ _ : LinearMap.BilinForm K V, V)
    (fun p => List p.2.1) (fun p => p.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, V, x2, x3, x4, x5, x6⟩ L => @gramRatio K V x2 x3 x4 x5 x6 L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, x2, _, _, _, _⟩ _ => letI := x2; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {V : Type v} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → B x x ≠ 0) {o : V} (_ : o ≠ 0)
      (L : List V),
      (innovations B (Submodule.span K {o}) L).prod = r.readout () ⟨K, V, f, a, m, B, o⟩ L ∧
        (Admissible K o L ↔ ∀ t ∈ innovations B (Submodule.span K {o}) L, t ≠ 0) ∧
        (Admissible K o L ↔ gramRatio B o L ≠ 0)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := (h (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0) []).1
  exact one_ne_zero h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), inferInstance, inferInstance, inferInstance,
      form ℚ 1, unit ℚ 0⟩, [], [unit ℚ 0], ?_⟩
  change gramRatio (form.{u, v} ℚ 1) (unit ℚ 0) [] ≠
    gramRatio (form.{u, v} ℚ 1) (unit ℚ 0) [unit ℚ 0]
  rw [gramRatio_nil (form_symm ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0),
    gramRatio_seed (form_symm ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0)]
  exact one_ne_zero

private abbrev statement : Prop := type_of% @prod_innovations.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prod_innovations.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prod_innovations.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.prod_innovations.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.Product.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨K, V, x2, x3, x4, x5,
    x6⟩ L => @gramRatio K V x2 x3 x4 x5 x6 L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
    definition := none
    coordinates := #[0, 1, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Product

/-! ### Innovations over an ordered field -/

namespace Range

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V, Σ _ : Module K V,
    Σ _ : LinearMap.BilinForm K V, V)
    (fun p => List p.2.1) (fun p => p.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, V, x2, x3, x4, x5, x6⟩ L => @gramRatio K V x2 x3 x4 x5 x6 L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, x2, _, _, _, _⟩ _ => letI := x2; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {V : Type v} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} [LinearOrder K] [IsStrictOrderedRing K]
      (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → 0 < B x x) {o : V} (_ : o ≠ 0) (L : List V),
      (∀ t ∈ innovations B (Submodule.span K {o}) L, t ∈ Set.Icc (0 : K) 1) ∧
        (0 < r.readout () ⟨K, V, f, a, m, B, o⟩ L ↔ Admissible K o L)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := (h (form_symm.{u, v} ℚ 1) (form_pos ℚ 1) (unit_ne ℚ 0) []).2.2
    (admissible_nil (form_symm ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0))
  exact lt_irrefl _ h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), inferInstance, inferInstance, inferInstance,
      form ℚ 1, unit ℚ 0⟩, [], [unit ℚ 0], ?_⟩
  change gramRatio (form.{u, v} ℚ 1) (unit ℚ 0) [] ≠
    gramRatio (form.{u, v} ℚ 1) (unit ℚ 0) [unit ℚ 0]
  rw [gramRatio_nil (form_symm ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0),
    gramRatio_seed (form_symm ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0)]
  exact one_ne_zero

private abbrev statement : Prop := type_of% @innovations_mem_Icc.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@innovations_mem_Icc.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@innovations_mem_Icc.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.innovations_mem_Icc.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct.Range.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨K, V, x2, x3, x4, x5,
    x6⟩ L => @gramRatio K V x2 x3 x4 x5 x6 L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
    definition := none
    coordinates := #[0, 1, 5, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Range

end Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
