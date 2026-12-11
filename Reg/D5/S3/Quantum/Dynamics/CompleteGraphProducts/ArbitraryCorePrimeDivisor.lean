import D5.S3.Quantum.Dynamics.CompleteGraphProducts.ArbitraryCorePrimeDivisor
import Reg.D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor

/-! The return modulus as a function of real time in both core extension criteria. -/

namespace Reg.D5.S3.Quantum.Dynamics.CompleteGraphProducts.ArbitraryCorePrimeDivisor

open _root_.D5.S3.Quantum.Dynamics.CompleteGraphProducts
open _root_.D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor
open _root_.D5.S3.Quantum.Dynamics.CompleteGraphProducts.ArbitraryCorePrimeDivisor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

set_option autoImplicit false
noncomputable section

private abbrev Parameters := Σ a : ℕ, Σ l : List ℕ, productVertex a l

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p t => ‖amplitude (productGraph p.1 p.2.1) p.2.2 t‖)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual :=
  PartialPrimeDivisor.returnModulusFamily.dependence

private abbrev coreArena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ} [Fact p.Prime] (core bs : List ℕ),
    (∀ a ∈ core, 2 ≤ a) → (∀ b ∈ bs, 2 ≤ b) → core ++ bs ≠ [] → (∀ b ∈ bs, p ∣ b) →
    IsCoprime ((listNumerator core).map (Int.castRingHom (ZMod p)))
      ((listNumerator core).reverse.map (Int.castRingHom (ZMod p))) →
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (rest : List ℕ), (rest ++ [a]).Perm (core ++ bs) →
      ∀ (u : productVertex a rest) (t : ℝ), C ≤ R.readout () ⟨a, rest, u⟩ t

private theorem core_erased_fails : ¬ coreArena.Law erased := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcop : IsCoprime ((listNumerator []).map (Int.castRingHom (ZMod 2)))
      ((listNumerator []).reverse.map (Int.castRingHom (ZMod 2))) := by
    rw [listNumerator, reverse_X_pow_int, Polynomial.map_one]
    exact isCoprime_one_right
  obtain ⟨C, hC, hfloor⟩ := h (p := 2) [] [2] (by simp) (by simp) (by simp) (by simp) hcop
  exact hC.not_ge (hfloor 2 [] (List.Perm.refl _) (0 : Fin 3) 0)

def coreFamily : Registration coreArena (type_of% @productGraph_floor_of_coprime_core) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨productGraph_floor_of_coprime_core, erased, core_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ core_erased_fails
  dependence := dependence

def coreAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@productGraph_floor_of_coprime_core) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``productGraph_floor_of_coprime_core "__information_unit"
  realizationName := ``coreFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coreArena⟩
  objectArena := .source ⟨coreArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source coreArena ⟨coreFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p t => ‖amplitude (productGraph p.1 p.2.1) p.2.2 t‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.CompleteGraphProducts.ArbitraryCorePrimeDivisor
    definition := none
    coordinates := #[10, 11, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev trianglesArena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ} [Fact p.Prime] (bs : List ℕ),
    (∀ b ∈ bs, 2 ≤ b) → (∀ b ∈ bs, p ∣ b) → p ≠ 3 →
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (rest : List ℕ), (rest ++ [a]).Perm ([2, 2] ++ bs) →
      ∀ (u : productVertex a rest) (t : ℝ), C ≤ R.readout () ⟨a, rest, u⟩ t

private theorem triangles_erased_fails : ¬ trianglesArena.Law erased := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC, hfloor⟩ := h (p := 2) [] (by simp) (by simp) (by decide)
  exact hC.not_ge (hfloor 2 [2] (List.Perm.refl _) ((0 : Fin 3), (0 : Fin 3)) 0)

def trianglesFamily : Registration trianglesArena (type_of% @two_triangles_prime_extension_floor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_triangles_prime_extension_floor, erased, triangles_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ triangles_erased_fails
  dependence := dependence

def trianglesAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_triangles_prime_extension_floor) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``two_triangles_prime_extension_floor "__information_unit"
  realizationName := ``trianglesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨trianglesArena⟩
  objectArena := .source ⟨trianglesArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source trianglesArena ⟨trianglesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p t => ‖amplitude (productGraph p.1 p.2.1) p.2.2 t‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.CompleteGraphProducts.ArbitraryCorePrimeDivisor
    definition := none
    coordinates := #[7, 8, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Dynamics.CompleteGraphProducts.ArbitraryCorePrimeDivisor
