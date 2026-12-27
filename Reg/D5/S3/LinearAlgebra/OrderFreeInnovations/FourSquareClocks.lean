import D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
import Reg.Support.UniverseSingleReadout

/-! Registrations for the dot product in dimensions four and eight. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks

open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v

private theorem single_ne {k : Type u} [Field k] (n : ℕ) :
    (Pi.single 0 1 : Fin (n + 1) → k) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero

private theorem dot_symm (k : Type u) [Field k] (n : ℕ) :
    LinearMap.BilinForm.IsSymm (M := Fin n → k) (dotProductBilin k k) :=
  ⟨fun x y => dotProduct_comm x y⟩

private theorem dot_ne (k : Type u) [Field k] [LinearOrder k] [IsStrictOrderedRing k] (n : ℕ)
    (x : Fin n → k) (hx : x ≠ 0) : dotProductBilin k k x x ≠ 0 :=
  dotProduct_self_eq_zero.not.2 hx

/-! ### Attained innovations in dimension four -/

namespace Attained

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ _ : Field K, Σ _ : K, K)
    (fun p => p.1) (fun p => p.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ ⟨_, x1, x2, x3⟩ c =>
      letI := x1; 1 / (1 + x2 ^ 2 + x3 ^ 2 + c ^ 2))
    (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ ⟨_, x1, _, _⟩ _ => letI := x1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {K : Type u} [f : Field K] [LinearOrder K] [IsStrictOrderedRing K] {o : Fin 4 → K}
      (_ : o ≠ 0),
      attained (dotProductBilin K K) o = {t | ∃ a b c : K, t = r.readout () ⟨K, f, a, b⟩ c}

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 : (0 : ULift.{u} ℚ) ∈ attained (dotProductBilin (ULift.{u} ℚ) (ULift.{u} ℚ))
      (Pi.single 0 1 : Fin 4 → ULift.{u} ℚ) :=
    (h (single_ne 3)).symm.subset ⟨0, 0, 0, rfl⟩
  exact h1.1 rfl

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, inferInstance, 0, 0⟩, 0, 1, fun h => ?_⟩
  have h1 : (1 : ℚ) / (1 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2) = 1 / (1 + 0 ^ 2 + 0 ^ 2 + 1 ^ 2) :=
    congrArg ULift.down h
  norm_num at h1

private abbrev statement : Prop := type_of% @attained_dotProduct_four.{u}

def source : Registration arena.{u} statement.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attained_dotProduct_four.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attained_dotProduct_four.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks.attained_dotProduct_four.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks.Attained.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ ⟨_, x1, x2, x3⟩ c =>
      letI := x1; 1 / (1 + x2 ^ 2 + x3 ^ 2 + c ^ 2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks
    definition := none
    coordinates := #[0, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg",
          "body", "arg", "body", "arg", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attained

/-! ### Invariant sums in dimensions four and eight -/

namespace DotProduct

private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ A : Type v, Σ _ : Field K, Σ _ : AddCommGroup A, Σ n : ℕ,
    Σ _ : Fin n → K, K → A)
    (fun ⟨K, _, _, _, n, _, _⟩ => List (Fin n → K)) (fun p => p.2.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ ⟨K, _, x2, x3, _, x5, x6⟩ L =>
      letI := x2; letI := x3; clock (dotProductBilin K K) x5 x6 L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ ⟨_, _, x2, _, _, _, x6⟩ _ => letI := x2; x6 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {A : Type v} [f : Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [b : AddCommGroup A] {n : ℕ} (_ : n = 4 ∨ n = 8) {o : Fin n → K} (_ : o ≠ 0) (g : K → A),
      [∀ L L' : List (Fin n → K), Admissible K o L → L.Perm L' →
          clock (dotProductBilin K K) o g L = clock (dotProductBilin K K) o g L',
        ∀ x z : Fin n → K, Admissible K o [x, z] →
          clock (dotProductBilin K K) o g [x, z] = clock (dotProductBilin K K) o g [z, x],
        ∃ χ : K → A, (∀ x y : Fin n → K, x ≠ 0 → y ≠ 0 →
            χ ((x ⬝ᵥ x) * (y ⬝ᵥ y)) = χ (x ⬝ᵥ x) + χ (y ⬝ᵥ y)) ∧
          ∀ a ∈ attained (dotProductBilin K K) o, g a = g 1 + χ a].TFAE ∧
      ∀ χ : K → A, (∀ x y : Fin n → K, x ≠ 0 → y ≠ 0 →
          χ ((x ⬝ᵥ x) * (y ⬝ᵥ y)) = χ (x ⬝ᵥ x) + χ (y ⬝ᵥ y)) →
        (∀ a ∈ attained (dotProductBilin K K) o, g a = g 1 + χ a) →
        (∀ L : List (Fin n → K), Admissible K o L →
          r.readout () ⟨K, A, f, b, n, o, g⟩ L =
            L.length • g 1 + χ (gramRatio (dotProductBilin K K) o L)) ∧
        ∀ χ' : K → A, (∀ x y : Fin n → K, x ≠ 0 → y ≠ 0 →
            χ' ((x ⬝ᵥ x) * (y ⬝ᵥ y)) = χ' (x ⬝ᵥ x) + χ' (y ⬝ᵥ y)) →
          (∀ a ∈ attained (dotProductBilin K K) o, g a = g 1 + χ' a) →
          ∀ x : Fin n → K, x ≠ 0 → χ' (x ⬝ᵥ x) = χ (x ⬝ᵥ x)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := ((h (K := ULift.{u} ℚ) (n := 4) (Or.inl rfl) (single_ne 3)
    (fun _ => (1 : ULift.{v} ℤ))).2 (fun _ => 0) (fun _ _ _ _ => (add_zero 0).symm)
    (fun _ _ => (add_zero _).symm)).1 []
    (admissible_nil (dot_symm _ 4) (dot_ne _ 4) (single_ne 3))
  change (1 : ULift.{v} ℤ) = _ at h1
  simp at h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} ℤ, inferInstance, inferInstance, 1, Pi.single 0 1, fun _ => 1⟩,
    [],
    [Pi.single 0 1], ?_⟩
  change clock (dotProductBilin _ _) (Pi.single 0 1 : Fin 1 → ULift.{u} ℚ)
      (fun _ => (1 : ULift.{v} ℤ)) [] ≠
    clock (dotProductBilin _ _) (Pi.single 0 1 : Fin 1 → ULift.{u} ℚ)
      (fun _ => (1 : ULift.{v} ℤ)) [Pi.single 0 1]
  rw [clock_const, clock_const]
  simp

private abbrev statement : Prop := type_of% @dotProduct_orderFree_tfae.{u, v}

def source : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dotProduct_orderFree_tfae.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dotProduct_orderFree_tfae.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks.dotProduct_orderFree_tfae.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks.DotProduct.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ ⟨K, _, x2, x3, _, x5, x6⟩ L =>
      letI := x2; letI := x3; clock (dotProductBilin K K) x5 x6 L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks
    definition := none
    coordinates := #[0, 1, 6, 8, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "arg", "body", "body", "body", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DotProduct

/-! ### The sum over the exponents of two -/

namespace Dyadic

private abbrev sig : Signature :=
  signature (Fin 4 → ℚ)
    (fun _ => List (Fin 4 → ℚ)) (fun _ => ℤ)

private def actual : Realization sig :=
  realize sig (fun _ o L => clock (dotProductBilin ℚ ℚ) o
      (fun t => if t = 0 then 0 else 2 + padicValRat 2 t) L)
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {o : Fin 4 → ℚ} (_ : o ≠ 0),
      let f : ℚ → ℤ := fun t => if t = 0 then 0 else 2 + padicValRat 2 t
      (∀ t ∈ attained (dotProductBilin ℚ ℚ) o, 0 ≤ f t) ∧
      (1 ∈ attained (dotProductBilin ℚ ℚ) o ∧ f 1 = 2) ∧
      (3 / 4 ∈ attained (dotProductBilin ℚ ℚ) o ∧ f (3 / 4) = 0) ∧
      ∀ L : List (Fin 4 → ℚ), Admissible ℚ o L →
        r.readout () o L =
          2 * L.length + padicValRat 2 (gramRatio (dotProductBilin ℚ ℚ) o L)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (h (single_ne 3)).2.2.2 [] (admissible_nil (dot_symm _ 4) (dot_ne _ 4) (single_ne 3))
  rw [gramRatio_nil (dot_symm _ 4) (dot_ne _ 4) (single_ne 3), padicValRat.one] at h1
  change (-1 : ℤ) = 2 * ((0 : ℕ) : ℤ) + 0 at h1
  norm_num at h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  have hs := dot_symm ℚ 4
  have hB := dot_ne ℚ 4
  have he : (Pi.single 1 1 : Fin 4 → ℚ) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  refine ⟨Pi.single 0 1, [], [Pi.single 1 1], ?_⟩
  change clock (dotProductBilin ℚ ℚ) (Pi.single 0 1 : Fin 4 → ℚ)
        (fun t => if t = 0 then 0 else 2 + padicValRat 2 t) [] ≠
    clock (dotProductBilin ℚ ℚ) (Pi.single 0 1 : Fin 4 → ℚ)
      (fun t => if t = 0 then 0 else 2 + padicValRat 2 t) [Pi.single 1 1]
  have h1 : innovation (dotProductBilin ℚ ℚ) (Submodule.span ℚ {(Pi.single 0 1 : Fin 4 → ℚ)})
      (Pi.single 1 1) = 1 :=
    ((innovation_values hs hB _).2.1 _ he).2 fun x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, LinearMap.smul_apply]
      change c * ((Pi.single 0 1 : Fin 4 → ℚ) ⬝ᵥ Pi.single 1 1) = 0
      simp
  rw [clock_nil]
  simp [clock, innovations, h1]

private abbrev statement : Prop := type_of% @dyadicClock_four

def source : Registration arena statement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dyadicClock_four, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dyadicClock_four) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks.dyadicClock_four.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks.Dyadic.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ o L => clock (dotProductBilin ℚ ℚ) o
      (fun t => if t = 0 then 0 else 2 + padicValRat 2 t) L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dyadic

end Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks
