import D5.S3.Geometry.FiniteGeometry.LiFullCharacter.RankDescent
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Reg.Support.DependentFamily

/-! The readout counts the original indexed occurrences inside the returned flat.
The law keeps the supportedness and rank return and both mass inequalities. -/

namespace Reg.D5.S3.Geometry.FiniteGeometry.LiFullCharacter.RankDescent

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.FiniteGeometry.LiFullCharacter
open LeanInformationAudit Module Submodule

set_option autoImplicit false
set_option linter.checkUnivs false

noncomputable section

universe uK uE uι

private abbrev Params :=
  Σ (K : Type uK) (E : Type uE) (ι : Type uι) (field : Field K) (add : AddCommGroup E),
    letI := field
    letI := add
    Σ (_ : Module K E) (_ : Fintype ι), ι → E

abbrev signature : Signature where
  Params := Params.{uK, uE, uι}
  State p :=
    letI : Field p.1 := p.2.2.2.1
    letI : AddCommGroup p.2.1 := p.2.2.2.2.1
    letI : Module p.1 p.2.1 := p.2.2.2.2.2.1
    Submodule p.1 p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def count (p : Params.{uK, uE, uι}) (W : signature.State p) : ℕ :=
  letI : Field p.1 := p.2.2.2.1
  letI : AddCommGroup p.2.1 := p.2.2.2.2.1
  letI : Module p.1 p.2.1 := p.2.2.2.2.2.1
  letI : Fintype p.2.2.1 := p.2.2.2.2.2.2.1
  mass p.2.2.2.2.2.2.2 W

def actual : Realization signature.{uK, uE, uι} :=
  realize signature (fun _ => count) (fun e => nomatch e)

private def erased : Realization signature.{uK, uE, uι} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{uK, uE, uι}
  Law R := ∀ {K : Type uK} {E : Type uE} {ι : Type uι}
    [field : Field K] [add : AddCommGroup E] [mod : Module K E]
    [FiniteDimensional K E] [idx : Fintype ι]
    (v : ι → E) (_hv : span K (Set.range v) = ⊤) (V F : Submodule K E)
    (_hV : Supported v V) (_hpos : 0 < finrank K V)
    (_hF : mass v F = mass v V - 1),
    ∃ V' : Submodule K E, V' ≤ V ∧ Supported v V' ∧
      finrank K V' + 1 = finrank K V ∧
      2 * mass v V ≤ (Fintype.card ι - (finrank K E - finrank K F)) + 2 +
        R.readout () ⟨K, E, ι, field, add, mod, idx, v⟩ V' ∧
      (Fintype.card ι - (finrank K E - finrank K F)) - mass v V' ≤
        2 * ((Fintype.card ι - (finrank K E - finrank K F)) - mass v V) + 2

private abbrev TestField := ULift.{uK} ℚ
private abbrev TestSpace := ULift.{uE} ℚ
private abbrev TestIndices := ULift.{uι} (Fin 2)

private def points (i : TestIndices.{uι}) : TestSpace.{uE} :=
  if i.down = 0 then 0 else 1

private theorem mass_top_test :
    mass (K := TestField.{uK}) points.{uE, uι} ⊤ = 2 := by
  classical
  simp [mass, TestIndices]

private theorem mass_bot_test :
    mass (K := TestField.{uK}) points.{uE, uι} ⊥ = 1 := by
  classical
  have hfilter : (Finset.univ.filter fun i : TestIndices.{uι} =>
      points i ∈ (⊥ : Submodule TestField.{uK} TestSpace.{uE})) = {ULift.up 0} := by
    ext i
    simp [points, apply_ite, ULift.ext_iff]
  unfold mass
  rw [hfilter, Finset.card_singleton]

private theorem erased_fails : ¬ arena.{uK, uE, uι}.Law erased := by
  intro law
  let K := TestField.{uK}
  let E := TestSpace.{uE}
  have hline : span K ({1} : Set E) = ⊤ := by
    apply (span_singleton_eq_top_iff K (1 : E)).2
    intro x
    refine ⟨ULift.up x.down, ?_⟩
    apply ULift.ext
    change x.down * 1 = x.down
    exact mul_one _
  have hspan : span K (Set.range points.{uE, uι}) = ⊤ := by
    apply top_unique
    rw [← hline]
    apply span_mono
    intro x hx
    have hx' : x = (1 : E) := Set.mem_singleton_iff.mp hx
    exact ⟨ULift.up 1, by simp [points, hx']⟩
  have hdim : finrank K E = 1 := by
    rw [← finrank_top (R := K) (M := E), ← hline]
    exact finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0)
  let : FiniteDimensional K E := Module.finite_of_finrank_pos (hdim.symm ▸ Nat.zero_lt_one)
  have hsupport : Supported points.{uE, uι} (⊤ : Submodule K E) := by
    simpa [Supported, Set.image_univ] using hspan
  have hpos : 0 < finrank K (⊤ : Submodule K E) := by simp [hdim]
  have hcomparison : mass (K := K) points.{uE, uι} ⊥ = mass (K := K) points.{uE, uι} ⊤ - 1 := by
    change mass (K := TestField.{uK}) points.{uE, uι} ⊥ =
      mass (K := TestField.{uK}) points.{uE, uι} ⊤ - 1
    rw [mass_bot_test, mass_top_test]
  obtain ⟨W, _, _, _, hmass, _⟩ :=
    law points.{uE, uι} hspan ⊤ ⊥ hsupport hpos hcomparison
  change 2 * mass points (⊤ : Submodule K E) ≤
    (Fintype.card (TestIndices.{uι}) - (finrank K E - finrank K (⊥ : Submodule K E))) + 2 + 0 at hmass
  rw [mass_top_test, hdim, finrank_bot, Fintype.card_ulift, Fintype.card_fin] at hmass
  omega

def evidence : Registration arena.{uK, uE, uι} (type_of% @exists_rankDescent.{uK, uE, uι}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_rankDescent, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun j hj => (hj (Subsingleton.elim j role)).elim, rfl, erased_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro role
    refine ⟨⟨TestField.{uK}, TestSpace.{uE}, TestIndices.{uι},
      inferInstance, inferInstance, inferInstance, inferInstance, points⟩, ⊥, ⊤, ?_⟩
    change mass (K := TestField.{uK}) points.{uE, uι} ⊥ ≠
      mass (K := TestField.{uK}) points.{uE, uι} ⊤
    rw [mass_bot_test, mass_top_test]
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_rankDescent.{uK, uE, uι}) (Realization signature.{uK, uE, uι}) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGeometry.LiFullCharacter.exists_rankDescent.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.LiFullCharacter.RankDescent.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => count) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.LiFullCharacter.RankDescent
    definition := none
    coordinates := #[0, 1, 2, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.FiniteGeometry.LiFullCharacter.RankDescent
