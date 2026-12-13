import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.MaximizingDiameters
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Eccentric.Poklukar.MaximizingDiameters

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Poklukar.Classification
open LeanInformationAudit SimpleGraph
open scoped Classical

private abbrev scoreSignature : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := ℤ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization scoreSignature :=
  realize scoreSignature (fun _ ⟨n, Δ⟩ => fun d : ℤ => _root_.Poklukar.score n (Δ - 2 : ℕ) d)
    (fun e => nomatch e)

private def perturbed (role : Bool) : Realization scoreSignature :=
  realize scoreSignature (fun side p d =>
    if side = role then
      if side then actual.readout side p d - 1 else actual.readout side p d + 1
    else actual.readout side p d) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := scoreSignature
  Law R := ∀ {n Δ : ℕ}, 4 ≤ Δ → Δ ≤ n - 1 → ∀ d : ℤ,
    (∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = Δ ∧
      (T.diam : ℤ) = d ∧ IsMaximizer T) ↔
      CandidateScoreComparison n (Δ - 2 : ℕ)
        (R.readout false ⟨n, Δ⟩) (R.readout true ⟨n, Δ⟩) d

private theorem score_lt : _root_.Poklukar.score 7 2 3 < _root_.Poklukar.score 7 2 4 := by
  decide +kernel

private theorem perturbed_fails (role : Bool) : ¬ arena.Law (perturbed role) := by
  intro h
  have hset : _root_.Poklukar.candidates 7 2 = {(3 : ℤ), 4} := by decide +kernel
  have h4 : (4 : ℤ) ∈ _root_.Poklukar.candidates 7 2 := by decide +kernel
  have hmax4 := (maximizing_diameter_iff (n := 7) (Δ := 4) (by decide) (by decide) 4).mpr
    ⟨h4, fun e he => by
      change e ∈ _root_.Poklukar.candidates 7 2 at he
      rw [hset] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      obtain rfl | rfl := he
      · exact score_lt.le
      · exact le_rfl⟩
  have hwrong := ((h (n := 7) (Δ := 4) (by decide) (by decide) 4).mp hmax4).2 4 h4
  cases role <;> simp [perturbed, actual, realize] at hwrong <;> linarith

def scoreFamily : Registration arena (type_of% @maximizing_diameter_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maximizing_diameter_iff, perturbed false, perturbed_fails false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨perturbed role, ?_, ?_, perturbed_fails role⟩
      · intro other hne
        funext p d
        simp [perturbed, realize, hne]
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro _
    exact ⟨⟨7, 4⟩, 3, 4, score_lt.ne⟩

def scoreRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maximizing_diameter_iff) (Realization scoreSignature) Unit Unit where
  unitName := `Poklukar.Classification.maximizing_diameter_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Eccentric.Poklukar.MaximizingDiameters.scoreFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨scoreFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature
    (fun _ ⟨n, Δ⟩ => fun d : ℤ => _root_.Poklukar.score n (Δ - 2 : ℕ) d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eccentric.Poklukar.MaximizingDiameters
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "arg", "fn", "fn", "arg", "body"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "body"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms scoreFamily
#print axioms scoreRegistration

end Reg.D5.S3.Combinatorics.Graph.Eccentric.Poklukar.MaximizingDiameters
