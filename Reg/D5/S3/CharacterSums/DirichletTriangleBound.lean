import D5.S3.CharacterSums.DirichletTriangleBound
import D5.S3.Zeros.GRH
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-faithful conditional families for the finite-height estimates. -/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Complex
open _root_.D5.S3.CharacterSums.DirichletCompletion
open _root_.D5.S3.CharacterSums.DirichletTrivialZeros
open _root_.D5.S3.CharacterSums.DirichletTrianglePerron
open _root_.D5.S3.CharacterSums.DirichletTriangleExplicit
open _root_.D5.S3.CharacterSums.DirichletTriangleBound
open _root_.D5.S3.Analytic.Resolvent.PoissonKernelTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.CharacterSums.DirichletTriangleBound

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

def rejected (K : ℝ) : Realization signature :=
  realize signature (fun _ _ _ => K + 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by norm_num [actual, realize]⟩

private theorem witness_modulus_prime : Nat.Prime 10007 := by norm_num

private theorem exists_witness_character : ∃ χ : DirichletCharacter ℂ 10007, χ ≠ 1 := by
  letI : Fact (2 < 10007) := ⟨by omega⟩
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (ZMod.neg_one_ne_one (n := 10007))
  refine ⟨χ, ?_⟩
  rintro rfl
  exact hχ (MulChar.one_apply_coe (-1 : (ZMod 10007)ˣ))

private def witness_character : DirichletCharacter ℂ 10007 :=
  Classical.choose exists_witness_character

private theorem witness_ne_one : witness_character ≠ 1 :=
  Classical.choose_spec exists_witness_character

private theorem witness_primitive : witness_character.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime witness_modulus_prime).mp
      witness_character.conductor_dvd_level with h | h
  · exact (witness_ne_one ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h)).elim
  · exact h

private theorem witness_nonvanishing (s : ℂ) (hs : 1 / 2 < s.re) :
    witness_character.LFunction s ≠ 0 :=
  _root_.LFunction_ne_zero_of_half_lt_re 10007 witness_character s hs (Or.inl witness_ne_one)

namespace Quantitative

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (_hχ : χ.IsPrimitive) (_hne : χ ≠ 1) {x T : ℝ} (_hx : 1 ≤ x) (_hT : 32 < T)
    (_hfree : ∀ s : ℂ, 1 / 2 < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0),
    R.readout () () (characterTriangle χ x) ≤
      (2 * Real.sqrt x + 4 + 2 / x) * (logDeriv (completion χ) 2).re +
        (x + 2 + 3 / x) * tailBound q T +
          (1 - 1 / x) * ‖logDeriv χ.LFunction 2‖ + ‖parityCorrection χ x‖

private theorem rejected_law {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {x T : ℝ} (hx : 1 ≤ x) (hT : 32 < T)
    (hfree : ∀ s : ℂ, 1 / 2 < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0) :
    ¬arena.Law (rejected ((2 * Real.sqrt x + 4 + 2 / x) *
      (logDeriv (completion χ) 2).re + (x + 2 + 3 / x) * tailBound q T +
        (1 - 1 / x) * ‖logDeriv χ.LFunction 2‖ + ‖parityCorrection χ x‖)) := by
  intro h
  have he := h hχ hne hx hT hfree
  change _ + 1 ≤ _ at he
  linarith

def family {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {x T : ℝ} (hx : 1 ≤ x) (hT : 32 < T)
    (hfree : ∀ s : ℂ, 1 / 2 < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0) :
    Registration arena (type_of% @characterTriangle_finite_height) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨@characterTriangle_finite_height, _, rejected_law hχ hne hx hT hfree⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual _
    (rejected_law hχ hne hx hT hfree)
  dependence := dependence

private def witness_family : Registration arena (type_of% @characterTriangle_finite_height) :=
  family witness_primitive witness_ne_one (x := 1) (T := 33)
    (by norm_num) (by norm_num) (fun s hs _ => witness_nonvanishing s hs)

def registered_family : Registration arena (type_of% @characterTriangle_finite_height) where
  actual := actual
  bridge := witness_family.bridge
  variation := witness_family.variation
  sensitivity := witness_family.sensitivity
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@characterTriangle_finite_height) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.CharacterSums.DirichletTriangleBound.characterTriangle_finite_height.__information_unit
  realizationName := `Reg.D5.S3.CharacterSums.DirichletTriangleBound.Quantitative.registered_family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨registered_family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.DirichletTriangleBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Quantitative

namespace Prime

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p)
    (_hprim : χ.IsPrimitive) (_hp : 10000 ≤ p)
    (_hfree : ∀ s : ℂ, 1 / 2 < s.re → |s.im| ≤ 4 * Real.sqrt p → χ.LFunction s ≠ 0),
    R.readout () () (characterTriangle χ p) ≤
      (165458 / 111375 : ℝ) * Real.sqrt p * Real.log p - 1 / (p : ℝ)

private theorem rejected_law (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p)
    (hprim : χ.IsPrimitive) (hp : 10000 ≤ p)
    (hfree : ∀ s : ℂ, 1 / 2 < s.re → |s.im| ≤ 4 * Real.sqrt p → χ.LFunction s ≠ 0) :
    ¬arena.Law (rejected ((165458 / 111375 : ℝ) * Real.sqrt p * Real.log p - 1 / (p : ℝ))) := by
  intro h
  have he := h p χ hprim hp hfree
  change _ + 1 ≤ _ at he
  linarith

def family (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p)
    (hprim : χ.IsPrimitive) (hp : 10000 ≤ p)
    (hfree : ∀ s : ℂ, 1 / 2 < s.re → |s.im| ≤ 4 * Real.sqrt p → χ.LFunction s ≠ 0) :
    Registration arena (type_of% @characterTriangle_prime_bound) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨@characterTriangle_prime_bound, _, rejected_law p χ hprim hp hfree⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual _
    (rejected_law p χ hprim hp hfree)
  dependence := dependence

private def witness_family : Registration arena (type_of% @characterTriangle_prime_bound) :=
  family 10007 witness_character witness_primitive (by norm_num)
    (fun s hs _ => witness_nonvanishing s hs)

def registered_family : Registration arena (type_of% @characterTriangle_prime_bound) where
  actual := actual
  bridge := witness_family.bridge
  variation := witness_family.variation
  sensitivity := witness_family.sensitivity
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@characterTriangle_prime_bound) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.CharacterSums.DirichletTriangleBound.characterTriangle_prime_bound.__information_unit
  realizationName := `Reg.D5.S3.CharacterSums.DirichletTriangleBound.Prime.registered_family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨registered_family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.DirichletTriangleBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Prime

#print axioms Quantitative.registered_family
#print axioms Prime.registered_family
end Reg.D5.S3.CharacterSums.DirichletTriangleBound
