import D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
import Reg.Support.UniverseSingleReadout

/-! Registrations for the bounds and the values of the sum of the innovations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum

open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v

/-! ### The sum and the product of numbers -/

namespace Numbers

private abbrev sig : Signature :=
  signature (Σ K : Type u, Field K)
    (fun p => List p.1) (fun p => p.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ ⟨_, x1⟩ l => letI := x1; l.prod)
    (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ ⟨_, x1⟩ _ => letI := x1; -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {K : Type u} [f : Field K] [LinearOrder K] [IsStrictOrderedRing K] (l : List K),
      ((∀ t ∈ l, t ∈ Set.Icc (0 : K) 1) → l.sum ≤ l.length - 1 + r.readout () ⟨K, f⟩ l ∧
        (l.sum = l.length - 1 + l.prod ↔ l.countP (· ≠ 1) ≤ 1)) ∧
      ((∀ t ∈ l, 0 ≤ t) → l.prod ≤ (l.sum / l.length) ^ l.length ∧
        (l.prod = (l.sum / l.length) ^ l.length ↔ ∀ s ∈ l, ∀ t ∈ l, s = t))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 : ([] : List (ULift.{u} ℚ)).sum ≤ ([] : List (ULift.{u} ℚ)).length - 1 + -1 :=
    ((h (K := ULift.{u} ℚ) []).1 fun _ ht => absurd ht List.not_mem_nil).1
  have h2 : (0 : ℚ) ≤ ((0 : ℕ) : ℚ) - 1 + -1 := h1
  norm_num at h2

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, inferInstance⟩, [], [0], ?_⟩
  change ([] : List (ULift.{u} ℚ)).prod ≠ [(0 : ULift.{u} ℚ)].prod
  simp

private abbrev statement : Prop := type_of% @sum_prod_bounds.{u}

def source : Registration arena.{u} statement.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_prod_bounds.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_prod_bounds.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum.sum_prod_bounds.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum.Numbers.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ ⟨_, x1⟩ l => letI := x1; l.prod)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "arg",
          "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Numbers

/-! ### Bounds for the sum of the innovations -/

namespace Bounds

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V, Σ _ : Module K V,
    Σ _ : LinearMap.BilinForm K V, V)
    (fun p => List p.2.1) (fun p => p.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, x2, x3, x4, x5, x6⟩ L =>
      letI := x2; letI := x3; letI := x4; clock x5 x6 id L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, x2, _, _, _, _⟩ _ => letI := x2; 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {V : Type v} [f : Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [a : AddCommGroup V] [m : Module K V] {B : LinearMap.BilinForm K V} {o : V} (_ : B.IsSymm)
      (_ : ∀ x, x ≠ 0 → 0 < B x x) (_ : o ≠ 0) (L : List V),
      (r.readout () ⟨K, V, f, a, m, B, o⟩ L ≤ L.length - 1 + gramRatio B o L ∧
        (clock B o id L = L.length - 1 + gramRatio B o L ↔
          (innovations B (Submodule.span K {o}) L).countP (· ≠ 1) ≤ 1)) ∧
      gramRatio B o L ≤ (clock B o id L / L.length) ^ L.length ∧
        (gramRatio B o L = (clock B o id L / L.length) ^ L.length ↔
          ∀ s ∈ innovations B (Submodule.span K {o}) L,
            ∀ t ∈ innovations B (Submodule.span K {o}) L, s = t)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := (h (form_symm.{u, v} ℚ 1) (form_pos ℚ 1) (unit_ne ℚ 0) []).1.1
  rw [gramRatio_nil (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0)] at h1
  have h2 : (1 : ℚ) ≤ ((0 : ℕ) : ℚ) - 1 + 1 := h1
  norm_num at h2

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  have hs := form_symm.{u, v} ℚ 2
  have hB := form_ne.{u, v} ℚ 2
  have he : (ULift.up (Pi.single 1 1) : ULift.{v} (Fin 2 → ℚ)) ≠ 0 := fun h => by
    have := congrFun (congrArg ULift.down h) 1
    simp at this
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 2 → ℚ), inferInstance, inferInstance, inferInstance,
    form ℚ 2, unit ℚ 1⟩, [], [ULift.up (Pi.single 1 1)], ?_⟩
  change clock (form.{u, v} ℚ 2) (unit ℚ 1) id [] ≠
    clock (form.{u, v} ℚ 2) (unit ℚ 1) id [ULift.up (Pi.single 1 1)]
  have h1 : innovation (form.{u, v} ℚ 2) (Submodule.span _ {unit ℚ 1})
      (ULift.up (Pi.single 1 1)) = 1 :=
    ((innovation_values hs hB _).2.1 _ he).2 fun x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, LinearMap.smul_apply, form_apply]
      refine Eq.trans (congrArg (c • ·) (?_ : _ = (0 : ULift.{u} ℚ))) (smul_zero c)
      exact ULift.ext (by simp [unit])
  rw [clock_nil]
  simp [clock, innovations, h1]

private abbrev statement : Prop := type_of% @clock_id_bounds.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@clock_id_bounds.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clock_id_bounds.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum.clock_id_bounds.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum.Bounds.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨_, _, x2, x3, x4, x5, x6⟩ L =>
      letI := x2; letI := x3; letI := x4; clock x5 x6 id L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum
    definition := none
    coordinates := #[0, 1, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bounds

/-! ### The set of values of the sum -/

namespace Values

private abbrev sig : Signature :=
  signature (Σ V : Type u, Σ _ : AddCommGroup V, Σ _ : Module ℝ V, Σ _ : LinearMap.BilinForm ℝ V, V)
    (fun p => List p.1) (fun _ => ℝ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ ⟨_, x1, x2, x3, x4⟩ L =>
      letI := x1; letI := x2; clock x3 x4 id L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {V : Type u} [a : AddCommGroup V] [m : Module ℝ V] {B : LinearMap.BilinForm ℝ V} {o : V}
      (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → 0 < B x x) (_ : o ≠ 0) (n : ℕ) (D T : ℝ),
      (∃ L : List V, L.length = n ∧ Admissible ℝ o L ∧ gramRatio B o L = D ∧
        r.readout () ⟨V, a, m, B, o⟩ L = T) ↔
      ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V ∧ D ∈ Set.Ioc (0 : ℝ) 1 ∧
        T ∈ Set.Icc (n * D ^ (1 / n : ℝ)) (n - 1 + D)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hB : ∀ x, x ≠ 0 → realForm.{u} 1 x x ≠ 0 := fun x hx => (realForm_pos 1 x hx).ne'
  have h1 := (h (realForm_symm.{u} 1) (realForm_pos 1) (unit_ne ℝ 0) 0 1 (-1)).1
    ⟨[], rfl, admissible_nil (realForm_symm 1) hB (unit_ne ℝ 0),
      gramRatio_nil (realForm_symm 1) hB (unit_ne ℝ 0), rfl⟩
  have h3 := h1.2.2.1
  norm_num at h3

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  have hs := realForm_symm.{u} 2
  have hB : ∀ x, x ≠ 0 → realForm.{u} 2 x x ≠ 0 := fun x hx => (realForm_pos 2 x hx).ne'
  have he : (ULift.up (Pi.single 1 1) : ULift.{u} (Fin 2 → ℝ)) ≠ 0 := fun h => by
    have := congrFun (congrArg ULift.down h) 1
    simp at this
  refine ⟨⟨ULift.{u} (Fin 2 → ℝ), inferInstance, inferInstance, realForm 2, unit ℝ 1⟩, [],
    [ULift.up (Pi.single 1 1)], ?_⟩
  change clock (realForm.{u} 2) (unit ℝ 1) id [] ≠
    clock (realForm.{u} 2) (unit ℝ 1) id [ULift.up (Pi.single 1 1)]
  have h1 : innovation (realForm.{u} 2) (Submodule.span ℝ {unit ℝ 1})
      (ULift.up (Pi.single 1 1)) = 1 :=
    ((innovation_values hs hB _).2.1 _ he).2 fun x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, LinearMap.smul_apply]
      change c * ((Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ Pi.single 1 1) = 0
      simp
  rw [clock_nil]
  simp [clock, innovations, h1]

private abbrev statement : Prop := type_of% @clock_id_values.{u}

def source : Registration arena.{u} statement.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@clock_id_values.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clock_id_values.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum.clock_id_values.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum.Values.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ ⟨_, x1, x2, x3, x4⟩ L =>
      letI := x1; letI := x2; clock x3 x4 id L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Values

end Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum
