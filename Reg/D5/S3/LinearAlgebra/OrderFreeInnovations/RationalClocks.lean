import D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
import Reg.Support.UniverseSingleReadout

/-! Registrations for the dot product on rational spaces. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks

open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

private theorem single_ne (n : ℕ) : (Pi.single 0 1 : Fin (n + 1) → ℚ) ≠ 0 :=
  Pi.single_ne_zero_iff.2 one_ne_zero

private theorem dot_symm (n : ℕ) :
    LinearMap.BilinForm.IsSymm (M := Fin n → ℚ) (dotProductBilin ℚ ℚ) :=
  ⟨fun x y => dotProduct_comm x y⟩

private theorem dot_ne (n : ℕ) (x : Fin n → ℚ) (hx : x ≠ 0) : dotProductBilin ℚ ℚ x x ≠ 0 :=
  dotProduct_self_eq_zero.not.2 hx

/-! ### Attained innovations of rational spaces -/

namespace Attained

private abbrev sig : Signature :=
  signature (ℕ)
    (fun n => Fin n → ℚ) (fun _ => Set ℚ)

private def actual : Realization sig :=
  realize sig (fun _ n o => attained (dotProductBilin ℚ ℚ : LinearMap.BilinForm ℚ (Fin n → ℚ)) o)
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {n : ℕ} {o : Fin n → ℚ} (_ : o ≠ 0), r.readout () n o = Set.Ioc (0 : ℚ) 1 ↔ 5 ≤ n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : (0 : ℚ) ∈ Set.Ioc (0 : ℚ) 1 :=
    ((h (n := 5) (o := Pi.single 0 1) (single_ne 4)).2 le_rfl).subset (Set.mem_univ _)
  exact lt_irrefl _ h1.1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  have hs := dot_symm 1
  have hB := dot_ne 1
  refine ⟨1, 0, Pi.single 0 1, fun h => ?_⟩
  have h1 : (1 : ℚ) ∈ attained (dotProductBilin ℚ ℚ) (0 : Fin 1 → ℚ) := by
    refine ⟨one_ne_zero, [Pi.single 0 1], fun x hx => ?_, ?_⟩
    · rw [List.mem_singleton.1 hx]
      exact single_ne 0
    · rw [Submodule.span_zero_singleton]
      simp [innovations, innovation_bot hs hB (single_ne 0)]
  have h2 : (1 : ℚ) ∈ attained (dotProductBilin ℚ ℚ) (Pi.single 0 1 : Fin 1 → ℚ) := h.subset h1
  rw [(attained_eq hs hB (single_ne 0)).2.1] at h2
  obtain ⟨U, x, _, hU, hx, _⟩ := h2
  refine hx ?_
  have h3 : x = x 0 • (Pi.single 0 1 : Fin 1 → ℚ) := by
    ext i
    fin_cases i
    simp
  rw [h3]
  exact U.smul_mem _ hU

private abbrev statement : Prop := type_of% @attained_dotProduct_rational

def source : Registration arena statement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attained_dotProduct_rational, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attained_dotProduct_rational) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks.attained_dotProduct_rational.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks.Attained.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ n o =>
      attained (dotProductBilin ℚ ℚ : LinearMap.BilinForm ℚ (Fin n → ℚ)) o)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attained

/-! ### One coefficient for each prime -/

namespace Primes

private abbrev sig : Signature :=
  signature (Σ A : Type u, Σ _ : AddCommGroup A, Σ n : ℕ, Σ _ : Fin n → ℚ, ℚ → A)
    (fun ⟨_, _, n, _, _⟩ => List (Fin n → ℚ)) (fun p => p.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ ⟨_, x1, _, x3, x4⟩ L =>
      letI := x1; clock (dotProductBilin ℚ ℚ) x3 x4 L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ ⟨_, _, _, _, x4⟩ _ => x4 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {A : Type u} [b : AddCommGroup A] {n : ℕ} {o : Fin n → ℚ} (_ : 4 ≤ n) (_ : o ≠ 0) (g : ℚ → A),
      ((∀ L L' : List (Fin n → ℚ), Admissible ℚ o L → L.Perm L' →
          clock (dotProductBilin ℚ ℚ) o g L = clock (dotProductBilin ℚ ℚ) o g L') ↔
        ∃! c : Nat.Primes → A, ∀ t ∈ attained (dotProductBilin ℚ ℚ) o,
          g t = g 1 + ∑ᶠ p : Nat.Primes, padicValRat p t • c p) ∧
      ∀ c : Nat.Primes → A, (∀ t ∈ attained (dotProductBilin ℚ ℚ) o,
          g t = g 1 + ∑ᶠ p : Nat.Primes, padicValRat p t • c p) →
        ∀ L : List (Fin n → ℚ), Admissible ℚ o L →
          r.readout () ⟨A, b, n, o, g⟩ L = L.length • g 1 +
            ∑ᶠ p : Nat.Primes, padicValRat p (gramRatio (dotProductBilin ℚ ℚ) o L) • c p

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (h (n := 4) le_rfl (single_ne 3) (fun _ => (1 : ULift.{u} ℤ))).2 (fun _ => 0)
    (fun _ _ => by simp) [] (admissible_nil (dot_symm 4) (dot_ne 4) (single_ne 3))
  change (1 : ULift.{u} ℤ) = _ at h1
  simp at h1

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℤ, inferInstance, 1, Pi.single 0 1, fun _ => 1⟩, [], [Pi.single 0 1], ?_⟩
  change clock (dotProductBilin ℚ ℚ) (Pi.single 0 1 : Fin 1 → ℚ) (fun _ => (1 : ULift.{u} ℤ)) [] ≠
    clock (dotProductBilin ℚ ℚ) (Pi.single 0 1 : Fin 1 → ℚ) (fun _ => (1 : ULift.{u} ℤ))
      [Pi.single 0 1]
  rw [clock_const, clock_const]
  simp

private abbrev statement : Prop := type_of% @rational_orderFree_iff.{u}

def source : Registration arena.{u} statement.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rational_orderFree_iff.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_orderFree_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks.rational_orderFree_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks.Primes.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ ⟨_, x1, _, x3, x4⟩ L =>
      letI := x1; clock (dotProductBilin ℚ ℚ) x3 x4 L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks
    definition := none
    coordinates := #[0, 2, 3, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "body",
          "body", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Primes

end Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.RationalClocks
