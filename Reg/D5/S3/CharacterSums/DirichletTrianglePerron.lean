import D5.S3.CharacterSums.DirichletTrianglePerron
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The actual integer endpoint and its character-sieve value are observed. -/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Complex
open _root_.D5.S3.CharacterSums.DirichletTrianglePerron
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.CharacterSums.DirichletTrianglePerron

namespace Endpoint

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ p : ℕ, DirichletCharacter ℂ p) (fun _ => ℝ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ p x => characterTriangle p.2 x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p x => characterTriangle p.2 x + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p : ℕ) (χ : DirichletCharacter ℂ p),
    R.readout () ⟨p, χ⟩ (p : ℝ) =
      _root_.D5.S3.Arith.PrimitiveRoot.CharacterSieve.smoothedCharacterSum p χ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 1 1
  have he := characterTriangle_nat 1 1
  change _ + 1 = _ at hh
  rw [he] at hh
  have hz : (1 : ℂ) = 0 := by linear_combination hh
  exact one_ne_zero hz

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 1⟩, 0, 3, ?_⟩
  change characterTriangle (1 : DirichletCharacter ℂ 1) 0 ≠ characterTriangle 1 3
  have hχ (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 := by
    rw [show (n : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]
  have hI : Finset.Icc 1 (3 : ℕ) = {1, 2, 3} := by decide
  have hΛ := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  intro h
  have hr := congrArg Complex.re h
  norm_num [characterTriangle, hI, hχ, hΛ, Complex.log_re] at hr

def family : Registration arena (type_of% @characterTriangle_nat) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq]
      using @characterTriangle_nat,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@characterTriangle_nat) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.CharacterSums.DirichletTrianglePerron.characterTriangle_nat.__information_unit
  realizationName := `Reg.D5.S3.CharacterSums.DirichletTrianglePerron.Endpoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => characterTriangle p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.DirichletTrianglePerron
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Endpoint

end Reg.D5.S3.CharacterSums.DirichletTrianglePerron
