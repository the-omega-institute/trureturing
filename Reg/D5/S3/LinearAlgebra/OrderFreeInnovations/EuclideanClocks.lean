import D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
import Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
import Reg.Support.UniverseSingleReadout

/-! Registrations for clocks over fields in which every positive element is a square. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks

open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v w

private theorem isSquare_lift (a : ULift.{u} ℝ) (h : 0 ≤ a) : IsSquare a :=
  ⟨ULift.up √a.down, ULift.ext (Real.mul_self_sqrt h).symm⟩

private theorem three_le : (3 : Cardinal) ≤
    Module.rank (ULift.{u} ℝ) (ULift.{v} (Fin 3 → ℝ)) := by
  exact_mod_cast rank_form.{u, v} ℝ 3

/-! ### Lists with prescribed innovations -/

namespace Prescribed

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V, Σ _ : Module K V,
    Σ _ : LinearMap.BilinForm K V, V)
    (fun p => List p.2.1) (fun p => List p.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, _, x2, x3, x4, x5, x6⟩ L =>
      letI := x2; letI := x3; letI := x4; innovations x5 (Submodule.span K {x6}) L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, x2, _, _, _, _⟩ _ => letI := x2; [0]) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {V : Type v} [f : Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [a : AddCommGroup V] [m : Module K V] {B : LinearMap.BilinForm K V} {o : V} (_ : B.IsSymm)
      (_ : ∀ x, x ≠ 0 → 0 < B x x) (_ : o ≠ 0) (_ : ∀ a : K, 0 ≤ a → IsSquare a),
      (∀ c : List K,
        (∃ L : List V, Admissible K o L ∧ r.readout () ⟨K, V, f, a, m, B, o⟩ L = c) ↔
          ((c.length + 1 : ℕ) : Cardinal) ≤ Module.rank K V ∧ ∀ t ∈ c, t ∈ Set.Ioc (0 : K) 1) ∧
        (attained B o = Set.Ioc (0 : K) 1 ↔ 2 ≤ Module.rank K V)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨L, -, h1⟩ := ((h (form_symm.{u, v} ℝ 1) (form_pos ℝ 1) (unit_ne ℝ 0) isSquare_lift).1 []).2
    ⟨rank_form.{u, v} ℝ 1, fun _ ht => absurd ht List.not_mem_nil⟩
  exact List.cons_ne_nil _ _ h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℝ, ULift.{v} (Fin 1 → ℝ), inferInstance, inferInstance, inferInstance,
    form ℝ 1, unit ℝ 0⟩, [], [unit ℝ 0], ?_⟩
  exact fun h => List.cons_ne_nil _ _ h.symm

private abbrev statement : Prop := type_of% @exists_innovations_eq_iff.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_innovations_eq_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_innovations_eq_iff.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks.exists_innovations_eq_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks.Prescribed.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨K, _, x2, x3, x4, x5, x6⟩ L =>
      letI := x2; letI := x3; letI := x4; innovations x5 (Submodule.span K {x6}) L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks
    definition := none
    coordinates := #[0, 1, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "fn", "arg", "body", "fn", "arg", "arg", "body", "arg",
          "fn", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Prescribed

/-! ### All pairs are linked in dimension three -/

namespace LinkedPairs

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V, Σ _ : Module K V,
    Σ _ : LinearMap.BilinForm K V, Σ _ : V, K)
    (fun p => p.1) (fun _ => Bool)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, V, x2, x3, x4, x5, x6, x7⟩ s =>
      @decide (@Linked K V x2 x3 x4 x5 x6 x7 s) (Classical.propDecidable _))
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {V : Type v} [f : Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [a : AddCommGroup V] [m : Module K V] {B : LinearMap.BilinForm K V} {o : V} (_ : B.IsSymm)
      (_ : ∀ x, x ≠ 0 → 0 < B x x) (_ : o ≠ 0) (_ : ∀ a : K, 0 ≤ a → IsSquare a)
      (_ : 3 ≤ Module.rank K V) (c s : K),
      r.readout () ⟨K, V, f, a, m, B, o, c⟩ s = true ↔ c ∈ Set.Ioc (0 : K) 1 ∧ s ∈ Set.Ioc (0 : K) 1

private theorem law_iff : (type_of% @linked_iff_mem_Ioc.{u, v}) ↔ arena.{u, v}.Law actual := by
  constructor
  · intro h K V _ _ _ _ _ B o hs hp ho hK hV a s
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (h hs hp ho hK hV a s)
  · intro h K V _ _ _ _ _ B o hs hp ho hK hV a s
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm.trans (h hs hp ho hK hV a s)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := ((h (form_symm.{u, v} ℝ 3) (form_pos ℝ 3) (unit_ne ℝ 2) isSquare_lift three_le
    (ULift.up 2) 1).1 rfl).1.2
  have h2 : (2 : ℝ) ≤ 1 := h1
  norm_num at h2

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  have h1 := linked_iff_mem_Ioc (form_symm.{u, v} ℝ 3) (form_pos ℝ 3) (unit_ne ℝ 2) isSquare_lift
    three_le 1
  refine ⟨⟨ULift.{u} ℝ, ULift.{v} (Fin 3 → ℝ), inferInstance, inferInstance, inferInstance,
    form ℝ 3, unit ℝ 2, 1⟩, 1, 0, fun h2 => ?_⟩
  have h3 := @of_decide_eq_true _ (Classical.propDecidable _) (Eq.trans h2.symm
    (@decide_eq_true _ (Classical.propDecidable _) ((h1 1).2 ⟨⟨one_pos, le_rfl⟩, one_pos, le_rfl⟩)))
  exact lt_irrefl _ ((h1 0).1 h3).2.1

private abbrev statement : Prop := type_of% @linked_iff_mem_Ioc.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := law_iff
  variation := ⟨law_iff.1 @linked_iff_mem_Ioc.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@linked_iff_mem_Ioc.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks.linked_iff_mem_Ioc.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks.LinkedPairs.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨K, V, x2, x3, x4, x5, x6, x7⟩ s =>
      @decide (@Linked K V x2 x3 x4 x5 x6 x7 s) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks
    definition := none
    coordinates := #[0, 1, 7, 8, 14]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LinkedPairs

/-! ### Order-free clocks are characters -/

namespace Characters

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ A : Type w, Σ _ : Field K, Σ _ : AddCommGroup V,
    Σ _ : Module K V, Σ _ : LinearMap.BilinForm K V, Σ _ : V, Σ _ : AddCommGroup A, K → A)
    (fun p => List p.2.1) (fun ⟨_, _, A, _, _, _, _, _, _, _⟩ => A)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ ⟨K, V, A, x3, x4, x5, x6, x7, x8, x9⟩ L =>
      @clock K V A x3 x4 x5 x8 x6 x7 x9 L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ ⟨_, _, _, x3, _, _, _, _, _, x9⟩ _ => letI := x3; x9 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law r :=
    ∀ {K : Type u} {V : Type v} {A : Type w} [f : Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [a : AddCommGroup V] [m : Module K V] {B : LinearMap.BilinForm K V} {o : V}
      [b : AddCommGroup A]
      (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → 0 < B x x) (_ : o ≠ 0) (_ : ∀ a : K, 0 ≤ a → IsSquare a)
      (_ : 3 ≤ Module.rank K V) (g : K → A),
      ((∀ L L' : List V, Admissible K o L → L.Perm L' → clock B o g L = clock B o g L') ↔
        ∃! χ : Additive {x : K // 0 < x} →+ A,
          ∀ (t : K) (ht : 0 < t), t ≤ 1 → g t = g 1 + χ (Additive.ofMul ⟨t, ht⟩)) ∧
      ∀ χ : Additive {x : K // 0 < x} →+ A,
        (∀ (t : K) (ht : 0 < t), t ≤ 1 → g t = g 1 + χ (Additive.ofMul ⟨t, ht⟩)) →
        ∀ (L : List V) (hD : 0 < gramRatio B o L),
          r.readout () ⟨K, V, A, f, a, m, B, o, b, g⟩ L =
            L.length • g 1 + χ (Additive.ofMul ⟨gramRatio B o L, hD⟩)

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  have h1 := (h (form_symm.{u, v} ℝ 3) (form_pos ℝ 3) (unit_ne ℝ 2) isSquare_lift three_le
    (fun _ => (1 : ULift.{w} ℤ))).2 0 (fun t ht _ => (add_zero _).symm) [] (by
      rw [gramRatio_nil (form_symm ℝ 3) (form_ne ℝ 3) (unit_ne ℝ 2)]
      exact one_pos)
  change (1 : ULift.{w} ℤ) = _ at h1
  simp at h1

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), ULift.{w} ℤ, inferInstance, inferInstance,
    inferInstance,
    form ℚ 1, unit ℚ 0, inferInstance, fun _ => 1⟩, [], [unit ℚ 0], ?_⟩
  change clock (form.{u, v} ℚ 1) (unit ℚ 0) (fun _ => (1 : ULift.{w} ℤ)) [] ≠
    clock (form.{u, v} ℚ 1) (unit ℚ 0) (fun _ => (1 : ULift.{w} ℤ)) [unit ℚ 0]
  rw [clock_const, clock_const]
  simp

private abbrev statement : Prop := type_of% @euclidean_orderFree_iff.{u, v, w}

def source : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@euclidean_orderFree_iff.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@euclidean_orderFree_iff.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks.euclidean_orderFree_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks.Characters.source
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
      @clock K V A x3 x4 x5 x8 x6 x7 x9 L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks
    definition := none
    coordinates := #[0, 1, 2, 8, 9, 16]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body", "arg", "body", "body",
          "body", "body", "fn", "arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Characters

/-! ### Measurable order-free clocks are logarithms -/

namespace Logarithm

private abbrev sig : Signature :=
  signature (Σ V : Type u, Σ _ : AddCommGroup V, Σ _ : Module ℝ V, Σ _ : LinearMap.BilinForm ℝ V,
    Σ _ : V,
    ℝ → ℝ)
    (fun p => List p.1) (fun _ => ℝ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ ⟨_, x1, x2, x3, x4, x5⟩ L =>
      letI := x1; letI := x2; clock x3 x4 x5 L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ ⟨_, _, _, _, _, x5⟩ _ => x5 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {V : Type u} [a : AddCommGroup V] [m : Module ℝ V] {B : LinearMap.BilinForm ℝ V} {o : V}
      (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → 0 < B x x) (_ : o ≠ 0) (_ : 3 ≤ Module.rank ℝ V) {g : ℝ → ℝ}
      (_ : AEMeasurable g (MeasureTheory.volume.restrict (Set.Ioc 0 1))),
      ((∀ L L' : List V, Admissible ℝ o L → L.Perm L' → clock B o g L = clock B o g L') ↔
        ∃ c : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, g t = g 1 + c * Real.log t) ∧
      ∀ c : ℝ, (∀ t ∈ Set.Ioc (0 : ℝ) 1, g t = g 1 + c * Real.log t) →
        ∀ L : List V, Admissible ℝ o L →
          r.readout () ⟨V, a, m, B, o, g⟩ L =
            L.length * g 1 + c * Real.log (gramRatio B o L)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (h (realForm_symm.{u} 3) (realForm_pos 3) (unit_ne ℝ 2)
    (by exact_mod_cast rank_realForm.{u} 3) (g := fun _ => 1) aemeasurable_const).2 0
    (fun t _ => by simp) []
    (admissible_nil (realForm_symm 3) (fun x hx => (realForm_pos 3 x hx).ne') (unit_ne ℝ 2))
  change (1 : ℝ) = _ at h1
  simp at h1

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} (Fin 1 → ℝ), inferInstance, inferInstance, realForm 1, unit ℝ 0, fun _ => 1⟩,
    [], [unit ℝ 0], ?_⟩
  change clock (realForm.{u} 1) (unit ℝ 0) (fun _ => (1 : ℝ)) [] ≠
    clock (realForm.{u} 1) (unit ℝ 0) (fun _ => (1 : ℝ)) [unit ℝ 0]
  rw [clock_const, clock_const]
  simp

private abbrev statement : Prop := type_of% @real_orderFree_iff_log.{u}

def source : Registration arena.{u} statement.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_orderFree_iff_log.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_orderFree_iff_log.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks.real_orderFree_iff_log.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks.Logarithm.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ ⟨_, x1, x2, x3, x4, x5⟩ L =>
      letI := x1; letI := x2; clock x3 x4 x5 L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks
    definition := none
    coordinates := #[0, 3, 4, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Logarithm

end Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks
