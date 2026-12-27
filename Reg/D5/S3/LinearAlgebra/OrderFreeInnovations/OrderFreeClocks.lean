import D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
import Reg.Support.UniverseSingleReadout

/-! Registrations for the attained innovations and for clocks on lists. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks

open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v w x

theorem clock_nil {K : Type u} {V : Type v} {A : Type w} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A] (B : LinearMap.BilinForm K V) (o : V) (f : K → A) : clock B o f [] = 0 := by
  simp [clock, innovations]

/-- A constant function gives a multiple of the length. -/
theorem clock_const {K : Type u} {V : Type v} {A : Type w} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A] (B : LinearMap.BilinForm K V) (o : V) (c : A) (L : List V) :
    clock B o (fun _ => c) L = L.length • c := by
  have h : ∀ (L : List V) (U : Submodule K V), (innovations B U L).length = L.length := by
    intro L
    induction L with
    | nil => exact fun _ => rfl
    | cons x L ih => exact fun U => congrArg Nat.succ (ih _)
  rw [clock, List.map_const', List.sum_replicate, h]

private theorem one_ne : (1 : ULift.{w} ℤ) ≠ 0 := fun h => by
  have := congrArg ULift.down h
  norm_num at this

/-- Every vector of the line `ℚ¹` is a multiple of the unit vector. -/
private theorem mem_line (U : Submodule (ULift.{u} ℚ) (ULift.{v} (Fin 1 → ℚ)))
    (hU : unit ℚ 0 ∈ U) (x : ULift.{v} (Fin 1 → ℚ)) : x ∈ U := by
  have h : x = (ULift.up (x.down 0) : ULift.{u} ℚ) • unit ℚ 0 := by
    refine ULift.ext (funext fun i => ?_)
    fin_cases i
    simp [unit]
  rw [h]
  exact U.smul_mem _ hU

private theorem one_mem : (1 : ULift.{u} ℚ) ∈ attained (form.{u, v} ℚ 1) 0 := by
  refine ⟨one_ne_zero, [unit ℚ 0], fun x hx => ?_, ?_⟩
  · rw [List.mem_singleton.1 hx]
    exact unit_ne ℚ 0
  · rw [Submodule.span_zero_singleton]
    simp [innovations, innovation_bot (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0)]

private theorem one_notMem : (1 : ULift.{u} ℚ) ∉ attained (form.{u, v} ℚ 1) (unit ℚ 0) := by
  rw [(attained_eq (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0)).2.1]
  rintro ⟨U, x, _, hU, hx, _⟩
  exact hx (mem_line U hU x)

/-! ### Three descriptions of the attained innovations -/

namespace Attained

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V, Σ _ : Module K V,
    LinearMap.BilinForm K V)
    (fun p => p.2.1) (fun p => Set p.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, V, x2, x3, x4, x5⟩ o => @attained K V x2 x3 x4 x5 o)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {V : Type v} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} {o : V} (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → B x x ≠ 0) (_ : o ≠ 0),
      r.readout () ⟨K, V, f, a, m, B⟩ o =
          {a | ∃ L : List V, Admissible K o L ∧ a ∈ innovations B (Submodule.span K {o}) L} ∧
        attained B o = {a | ∃ (U : Submodule K V) (x : V), FiniteDimensional K U ∧ o ∈ U ∧
          x ∉ U ∧ a = innovation B U x} ∧
        (∀ a s : K, Linked B o a s → a ∈ attained B o ∧ s ∈ attained B o ∧ a * s ∈ attained B o) ∧
        (1 ∈ attained B o ↔ 2 ≤ Module.rank K V) ∧
        ((attained B o).Nonempty ↔ 2 ≤ Module.rank K V)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := (h (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0)).1.trans
    (attained_eq (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0)).1.symm
  have h2 : (0 : ULift.{u} ℚ) ∈ attained (form.{u, v} ℚ 1) (unit ℚ 0) := h1.subset (Set.mem_univ _)
  exact h2.1 rfl

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), inferInstance, inferInstance, inferInstance,
    form ℚ 1⟩, 0, unit ℚ 0, ?_⟩
  change attained (form.{u, v} ℚ 1) 0 ≠ attained (form.{u, v} ℚ 1) (unit ℚ 0)
  exact fun h => one_notMem.{u, v} (h.subset one_mem)

private abbrev statement : Prop := type_of% @attained_eq.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attained_eq.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attained_eq.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.attained_eq.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.Attained.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨K, V, x2, x3, x4,
    x5⟩ o => @attained K V x2 x3 x4 x5 o)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attained

/-! ### Clocks that are order-free on all lists -/

namespace AllLists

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
    ∀ {K : Type u} {V : Type v} {A : Type w} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} {o : V} [b : AddCommGroup A] (_ : B.IsSymm)
        (_ : ∀ x, x ≠ 0 → B x x ≠ 0) (_ : o ≠ 0) (g : K → A),
      [∀ L L' : List V, (∀ x ∈ L, x ≠ 0) → L.Perm L' →
          r.readout () ⟨K, V, A, f, a, m, B, o, b, g⟩ L = clock B o g L',
        ∀ (y : List V) (x z : V), (∀ v ∈ y ++ [x, z], v ≠ 0) →
          clock B o g (y ++ [x, z]) = clock B o g (y ++ [z, x]),
        ∀ L L' : List V, Admissible K o L → Admissible K o L' → core K o L = core K o L' →
          clock B o g L = clock B o g L',
        ∀ a ∈ attained B o, g a = g 1,
        ∀ L : List V, clock B o g L =
          L.length • g 0 + (Module.finrank K (core K o L) - 1) • (g 1 - g 0)].TFAE

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  have h1 := h (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0) (fun _ => (1 : ULift.{w} ℤ))
  have h3 := h1.out 4 1
  have h2 := h3.1 (fun _ _ => rfl) [] [] (fun x hx => absurd hx List.not_mem_nil)
    (List.Perm.refl _)
  rw [clock_nil] at h2
  exact one_ne h2

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), ULift.{w} ℤ, inferInstance, inferInstance,
    inferInstance,
    form ℚ 1, unit ℚ 0, inferInstance, fun _ => 1⟩, [], [unit ℚ 0], ?_⟩
  change clock (form.{u, v} ℚ 1) (unit ℚ 0) (fun _ => (1 : ULift.{w} ℤ)) [] ≠
    clock (form.{u, v} ℚ 1) (unit ℚ 0) (fun _ => (1 : ULift.{w} ℤ)) [unit ℚ 0]
  rw [clock_const, clock_const]
  simp

private abbrev statement : Prop := type_of% @clock_orderFree_tfae.{u, v, w}

def source : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@clock_orderFree_tfae.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clock_orderFree_tfae.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.clock_orderFree_tfae.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.AllLists.source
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
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
    definition := none
    coordinates := #[0, 1, 2, 6, 7, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "arg", "fn", "arg", "body", "body", "body", "body", "fn",
          "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AllLists

/-! ### Clocks that are order-free on independent lists -/

namespace IndependentLists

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
    ∀ {K : Type u} {V : Type v} {A : Type w} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} {o : V} [b : AddCommGroup A] (_ : B.IsSymm)
        (_ : ∀ x, x ≠ 0 → B x x ≠ 0) (_ : o ≠ 0) (g : K → A),
      [∀ L L' : List V, Admissible K o L → L.Perm L' → clock B o g L = clock B o g L',
        ∀ (y : List V) (x z : V), Admissible K o (y ++ [x, z]) →
          clock B o g (y ++ [x, z]) = clock B o g (y ++ [z, x]),
        ∀ a s : K, Linked B o a s → g (a * s) - g 1 = (g a - g 1) + (g s - g 1)].TFAE ∧
      ∀ L : List V, r.readout () ⟨K, V, A, f, a, m, B, o, b, g⟩ L =
        L.length • g 1 + ((innovations B (Submodule.span K {o}) L).map fun t => g t - g 1).sum

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  have h1 := (h (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0)
    (fun _ => (1 : ULift.{w} ℤ))).2 []
  change (1 : ULift.{w} ℤ) = _ at h1
  simp [innovations] at h1

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} (Fin 1 → ℚ), ULift.{w} ℤ, inferInstance, inferInstance,
    inferInstance,
    form ℚ 1, unit ℚ 0, inferInstance, fun _ => 1⟩, [], [unit ℚ 0], ?_⟩
  change clock (form.{u, v} ℚ 1) (unit ℚ 0) (fun _ => (1 : ULift.{w} ℤ)) [] ≠
    clock (form.{u, v} ℚ 1) (unit ℚ 0) (fun _ => (1 : ULift.{w} ℤ)) [unit ℚ 0]
  rw [clock_const, clock_const]
  simp

private abbrev statement : Prop := type_of% @clock_admissible_orderFree_tfae.{u, v, w}

def source : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@clock_admissible_orderFree_tfae.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clock_admissible_orderFree_tfae.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.clock_admissible_orderFree_tfae.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.IndependentLists.source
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
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
    definition := none
    coordinates := #[0, 1, 2, 6, 7, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IndependentLists

/-! ### Clocks from homomorphisms -/

namespace Homomorphism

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
    ∀ {K : Type u} {V : Type v} {A : Type w} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} {o : V} [b : AddCommGroup A] (_ : B.IsSymm)
        (_ : ∀ x, x ≠ 0 → B x x ≠ 0) {g : K → A}
      (G : Subgroup Kˣ) (χ : Additive G →+ A) (hG : ∀ u : Kˣ, (u : K) ∈ attained B o → u ∈ G)
      (_ : ∀ (u : Kˣ) (hu : (u : K) ∈ attained B o),
        g u - g 1 = χ (Additive.ofMul ⟨u, hG u hu⟩))
      {L : List V} (_ : Admissible K o L),
      ∃ d : G, ((d : Kˣ) : K) = gramRatio B o L ∧
        r.readout () ⟨K, V, A, f, a, m, B, o, b, g⟩ L = L.length • g 1 + χ (Additive.ofMul d)

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  obtain ⟨d, -, h1⟩ := h (form_symm.{u, v} ℚ 1) (form_ne ℚ 1)
    (g := fun _ => (1 : ULift.{w} ℤ)) ⊤ 0 (fun _ _ => Subgroup.mem_top _) (fun _ _ => sub_self _)
    (admissible_nil (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0))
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

private abbrev statement : Prop := type_of% @clock_eq_of_hom.{u, v, w}

def source : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@clock_eq_of_hom.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clock_eq_of_hom.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.clock_eq_of_hom.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.Homomorphism.source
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
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
    definition := none
    coordinates := #[0, 1, 2, 6, 7, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
          "arg", "fn", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Homomorphism

/-! ### Clocks that count vectors by their length -/

namespace ConstantOnOrthogonal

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
    ∀ {K : Type u} {V : Type v} {A : Type w} [f : Field K] [a : AddCommGroup V] [m : Module K V]
      {B : LinearMap.BilinForm K V} {o : V} [b : AddCommGroup A] {E : Type x} [AddCommGroup E]
      (_ : B.IsSymm) (_ : ∀ x, x ≠ 0 → B x x ≠ 0) {ε : K → E}
      (_ : ∀ a b : K, a ≠ 0 → b ≠ 0 → ε (a * b) = ε a + ε b) {e : E}
      (_ : ∀ m : V, m ≠ 0 → B o m = 0 → ε (B m m) = e) {φ : E → A} {g : K → A}
      (_ : ∀ t, t ≠ 0 → g t = φ (ε t)) {L : List V} (_ : Admissible K o L),
      r.readout () ⟨K, V, A, f, a, m, B, o, b, g⟩ L = (L.map fun x => φ (e - ε (B x x))).sum ∧
        ∀ L' : List V, L.Perm L' → clock B o g L = clock B o g L'

private theorem rejected_law : ¬ arena.{u, v, w, x}.Law rejected := by
  intro h
  have h1 := (h (E := PUnit.{x + 1}) (form_symm.{u, v} ℚ 1) (form_ne ℚ 1)
    (ε := fun _ => 0) (fun _ _ _ _ => rfl) (e := 0) (fun _ _ _ => rfl) (φ := fun _ => 1)
    (g := fun _ => (1 : ULift.{w} ℤ)) (fun _ _ => rfl)
    (admissible_nil (form_symm.{u, v} ℚ 1) (form_ne ℚ 1) (unit_ne ℚ 0))).1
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

private abbrev statement : Prop := type_of% @clock_eq_sum_of_constant_on_orthogonal.{u, v, w, x}

def source : Registration arena.{u, v, w, x} statement.{u, v, w, x} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@clock_eq_sum_of_constant_on_orthogonal.{u, v, w, x}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clock_eq_sum_of_constant_on_orthogonal.{u, v, w, x})
      (Realization sig.{u, v, w}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.clock_eq_sum_of_constant_on_orthogonal.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks.ConstantOnOrthogonal.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w, x}⟩
  objectArena := .source ⟨arena.{u, v, w, x}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w, x} ⟨source.{u, v, w, x}⟩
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
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
    definition := none
    coordinates := #[0, 1, 2, 6, 7, 18]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 20
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConstantOnOrthogonal

end Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
