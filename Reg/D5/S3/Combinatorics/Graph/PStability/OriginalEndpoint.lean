import D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.D5.S3.Combinatorics.Graph.PStability.Appendix

/-! Source-bound observations for the fixed-label perturbation proofs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

open PStableJoin PStableCompleteOriginal

abbrev evalSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature DegreeSequence
    (fun _ => Polynomial ℝ) (fun _ => ℝ)

def evalActual : Realization evalSignature :=
  realize evalSignature (fun _ D p => p.eval (length D : ℝ)) (fun e => nomatch e)

private def evalRejected : Realization evalSignature :=
  realize evalSignature (fun _ D _ => partialRatio D) (fun e => nomatch e)

abbrev evalArena : Arena where
  signature := evalSignature
  Law R := ¬ ∃ p : Polynomial ℝ, ∀ family : Set DegreeSequence, PaperPStable family →
    {D | D ∈ family ∧ IsGraphic D ∧ R.readout () D p < partialRatio D}.Finite

private theorem evalRejectedFails : ¬ evalArena.Law evalRejected := by
  intro h
  apply h
  refine ⟨0, fun family _ => ?_⟩
  have hempty : {D | D ∈ family ∧ IsGraphic D ∧ partialRatio D < partialRatio D} = ∅ := by
    ext D
    simp
  change {D | D ∈ family ∧ IsGraphic D ∧ partialRatio D < partialRatio D}.Finite
  rw [hempty]
  exact Set.finite_empty

private def emptySequence : DegreeSequence :=
  ⟨0, fun _ => 0, by intro a b h; exact Fin.elim0 a, by simp⟩

def evalFamily : Registration evalArena (type_of% paper_no_universal_polynomial) where
  actual := evalActual
  bridge := Iff.rfl
  variation := ⟨paper_no_universal_polynomial, evalRejected, evalRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    evalArena.Law evalActual evalRejected evalRejectedFails
  dependence := by
    intro role
    refine ⟨emptySequence, 0, 1, ?_⟩
    change (0 : Polynomial ℝ).eval _ ≠ (1 : Polynomial ℝ).eval _
    simp
abbrev violationsSignature := evalSignature
abbrev violationsActual := evalActual
abbrev violationsRejected := evalRejected

abbrev violationsArena : Arena where
  signature := violationsSignature
  Law R := ∀ p : Polynomial ℝ, ∃ family : Set DegreeSequence, PaperPStable family ∧
    (∀ D ∈ family, IsGraphic D) ∧
    ¬ {D | D ∈ family ∧ IsGraphic D ∧ R.readout () D p < partialRatio D}.Finite

private theorem violationsRejectedFails : ¬ violationsArena.Law violationsRejected := by
  intro h
  obtain ⟨family, _, _, infinite⟩ := h 0
  apply infinite
  change {D | D ∈ family ∧ IsGraphic D ∧ partialRatio D < partialRatio D}.Finite
  have hempty : {D | D ∈ family ∧ IsGraphic D ∧ partialRatio D < partialRatio D} = ∅ := by
    ext D
    simp
  rw [hempty]
  exact Set.finite_empty

def violationsFamily : Registration violationsArena
    (type_of% paper_infinitely_many_violations) where
  actual := violationsActual
  bridge := Iff.rfl
  variation := ⟨paper_infinitely_many_violations, violationsRejected, violationsRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    violationsArena.Law violationsActual violationsRejected violationsRejectedFails
  dependence := evalFamily.dependence

abbrev degreeSignature := evalSignature
abbrev degreeActual := evalActual
abbrev degreeRejected := evalRejected

abbrev degreeArena : Arena where
  signature := degreeSignature
  Law R := ∀ d : ℕ, ∃ family : Set DegreeSequence, PaperPStable family ∧
    (∀ D ∈ family, IsGraphic D) ∧
    (∀ cutoff : ℕ, ∃ D ∈ family, cutoff ≤ length D) ∧
    ∀ p : Polynomial ℝ, p.natDegree ≤ d → ∃ cutoff : ℕ,
      ∀ D ∈ family, cutoff ≤ length D → R.readout () D p < partialRatio D

private theorem degreeRejectedFails : ¬ degreeArena.Law degreeRejected := by
  intro h
  obtain ⟨family, _, _, unbounded, violations⟩ := h 0
  obtain ⟨cutoff, violates⟩ := violations 0 (by simp)
  obtain ⟨D, hD, hlen⟩ := unbounded cutoff
  have hbad := violates D hD hlen
  change partialRatio D < partialRatio D at hbad
  exact (lt_irrefl _) hbad

def degreeFamily : Registration degreeArena (type_of% paper_family_above_degree) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨paper_family_above_degree, degreeRejected, degreeRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    degreeArena.Law degreeActual degreeRejected degreeRejectedFails
  dependence := evalFamily.dependence


def evalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paper_no_universal_polynomial) (Realization evalSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint "paper_no_universal_polynomial")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint.evalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨evalArena⟩
  objectArena := .source ⟨evalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source evalArena ⟨evalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evalSignature
    (fun _ D p => p.eval (length D : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
    definition := some {
      path := #["arg"]
      owner := `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
      name := `PStableCompleteOriginal.PaperUniversalBound }
    coordinates := #[3]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "body", "arg", "arg", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def violationsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paper_infinitely_many_violations) (Realization violationsSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint "paper_infinitely_many_violations")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint.violationsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨violationsArena⟩
  objectArena := .source ⟨violationsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source violationsArena ⟨violationsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize violationsSignature
    (fun _ D p => p.eval (length D : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "arg", "arg", "arg", "arg",
        "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def degreeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paper_family_above_degree) (Realization degreeSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint "paper_family_above_degree")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint.degreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨degreeArena⟩
  objectArena := .source ⟨degreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source degreeArena ⟨degreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature
    (fun _ D p => p.eval (length D : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "arg", "arg", "body", "body",
        "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open PStableAppendix
open Reg.D5.S3.Combinatorics.Graph.PStability.Appendix
open scoped BigOperators

abbrev paperSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℕ (fun n => Fin n → ℕ) (fun _ => ℝ)

def paperActual : Realization paperSignature :=
  realize paperSignature (fun _ _ d => downRatio d) (fun e => nomatch e)

private def paperRejected : Realization paperSignature :=
  realize paperSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev paperArena : Arena where
  signature := paperSignature
  Law R := ∀ {n : ℕ} (d : Fin n → ℕ), R.readout () n d = paperDown d

private theorem paperRejectedFails : ¬ paperArena.Law paperRejected := by
  intro h
  have bad := h (fun _ : Fin 2 => 0)
  change (1 : ℝ) = paperDown (fun _ : Fin 2 => 0) at bad
  rw [← downRatio_eq_paperDown, zeroVectorDownRatio] at bad
  exact one_ne_zero bad

def paperFamily : Registration paperArena (type_of% @downRatio_eq_paperDown) where
  actual := paperActual
  bridge := Iff.rfl
  variation := ⟨@downRatio_eq_paperDown, paperRejected, paperRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    paperArena.Law paperActual paperRejected paperRejectedFails
  dependence := by
    intro role
    refine ⟨2, fun _ => 0, fun _ => 1, ?_⟩
    change downRatio (fun _ : Fin 2 => 0) ≠ downRatio (fun _ : Fin 2 => 1)
    rw [zeroVectorDownRatio]
    exact ne_of_lt (oneVectorDownRatioPositive (by simp))

private def singletonSequence : DegreeSequence :=
  ⟨1, fun _ => 0, by intro i j _; exact le_rfl, by simp⟩

private theorem singletonGraphic : IsGraphic singletonSequence := by
  have h (v : Fin 1) : vertexDegree (⊥ : SimpleGraph (Fin 1)) v = 0 := by
    simp [vertexDegree]
  exact ⟨⟨⊥, h⟩⟩

abbrev denominatorSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature DegreeSequence
    (fun D => Fin (length D) → ℕ) (fun _ => ℕ)

def denominatorActual : Realization denominatorSignature :=
  realize denominatorSignature (fun _ _ d => realizationCount d) (fun e => nomatch e)

private def denominatorRejected : Realization denominatorSignature :=
  realize denominatorSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev denominatorArena : Arena where
  signature := denominatorSignature
  Law R := ∀ D : DegreeSequence, IsGraphic D → 0 < R.readout () D (degrees D)

private theorem denominatorRejectedFails : ¬ denominatorArena.Law denominatorRejected :=
  fun h => (Nat.lt_irrefl 0) (h singletonSequence singletonGraphic)

def denominatorFamily : Registration denominatorArena (type_of% graphic_denominator_pos) where
  actual := denominatorActual
  bridge := Iff.rfl
  variation := ⟨graphic_denominator_pos, denominatorRejected, denominatorRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    denominatorArena.Law denominatorActual denominatorRejected denominatorRejectedFails
  dependence := by
    intro role
    refine ⟨singletonSequence, fun _ => 0, fun _ => 1, ?_⟩
    change realizationCount (degrees singletonSequence) ≠ realizationCount (fun _ : Fin 1 => 1)
    have hzero : realizationCount (fun _ : Fin 1 => 1) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      obtain ⟨G⟩ := (realizationCount_pos_iff _).1 hpos
      have hlt := vertexDegree_lt_card G.val (0 : Fin 1)
      rw [G.property, Fintype.card_fin] at hlt
      exact (Nat.lt_irrefl 1) hlt
    rw [hzero]
    exact ne_of_gt (graphic_denominator_pos singletonSequence singletonGraphic)

abbrev DegreeParameters := Σ D : DegreeSequence, Fin (length D)

abbrev degreesSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature DegreeParameters
    (fun p => Fin (length p.1) → ℕ) (fun _ => ℕ)

def degreesActual : Realization degreesSignature :=
  realize degreesSignature (fun _ p d => d p.2) (fun e => nomatch e)

private def degreesRejected : Realization degreesSignature :=
  realize degreesSignature (fun _ p _ => length p.1) (fun e => nomatch e)

abbrev degreesArena : Arena where
  signature := degreesSignature
  Law R := ∀ (D : DegreeSequence) (_ : IsGraphic D) (v : Fin (length D)),
    R.readout () ⟨D, v⟩ (degrees D) < length D

private theorem degreesRejectedFails : ¬ degreesArena.Law degreesRejected :=
  fun h => Nat.lt_irrefl _ (h singletonSequence singletonGraphic (⟨0, by decide⟩))

def degreesFamily : Registration degreesArena (type_of% graphic_degree_bound) where
  actual := degreesActual
  bridge := Iff.rfl
  variation := ⟨graphic_degree_bound, degreesRejected, degreesRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    degreesArena.Law degreesActual degreesRejected degreesRejectedFails
  dependence := by
    intro role
    refine ⟨⟨singletonSequence, ⟨0, by decide⟩⟩, fun _ => 0, fun _ => 1, ?_⟩
    exact Nat.zero_ne_one

universe u

abbrev SortParameters := Σ V : Type u, Σ _ : Fintype V, V → ℕ

abbrev sortingSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature SortParameters.{u} (fun p => p.1 → ℕ)
    (fun p => Fin (@Fintype.card p.1 p.2.1) → ℕ)

def sortingActual : Realization sortingSignature.{u} :=
  realize sortingSignature
    (fun _ p x => x ∘ @sortedLabels p.1 p.2.1 p.2.2) (fun e => nomatch e)

private def sortingRejected : Realization sortingSignature.{u} :=
  realize sortingSignature (fun _ _ _ i => i.val) (fun e => nomatch e)

abbrev sortingArena : Arena where
  signature := sortingSignature.{u}
  Law R := ∀ {V : Type u} [f : Fintype V] (d : V → ℕ),
    Antitone (R.readout () ⟨V, f, d⟩ d)

private theorem sortingRejectedFails : ¬ sortingArena.{u}.Law sortingRejected.{u} := by
  intro h
  let V := ULift.{u} (Fin 2)
  have hcard : Fintype.card V = 2 := by simp [V]
  let i : Fin (Fintype.card V) := ⟨0, by rw [hcard]; decide⟩
  let j : Fin (Fintype.card V) := ⟨1, by rw [hcard]; decide⟩
  have bad := h (fun _ : V => 0) (a := i) (b := j) (by change (0 : ℕ) ≤ 1; decide)
  exact Nat.not_succ_le_zero 0 bad

def sortingFamily : Registration sortingArena.{u} (type_of% @sortedLabels_antitone.{u}) where
  actual := sortingActual
  bridge := Iff.rfl
  variation := ⟨@sortedLabels_antitone.{u}, sortingRejected, sortingRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    sortingArena.Law sortingActual sortingRejected sortingRejectedFails
  dependence := by
    intro role
    let V := ULift.{u} (Fin 2)
    refine ⟨⟨V, inferInstance, fun _ => 0⟩, fun _ => 0, fun _ => 1, ?_⟩
    intro h
    have v : Fin (Fintype.card V) := ⟨0, by simp [V]⟩
    exact Nat.zero_ne_one (congrFun h v)

def paperRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@downRatio_eq_paperDown) (Realization paperSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint "downRatio_eq_paperDown")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint.paperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨paperArena⟩
  objectArena := .source ⟨paperArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source paperArena ⟨paperFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize paperSignature
    (fun _ _ d => downRatio d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def denominatorRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@graphic_denominator_pos) (Realization denominatorSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint "graphic_denominator_pos")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint.denominatorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨denominatorArena⟩
  objectArena := .source ⟨denominatorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source denominatorArena ⟨denominatorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize denominatorSignature
    (fun _ _ d => realizationCount d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def degreesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@graphic_degree_bound) (Realization degreesSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint "graphic_degree_bound")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint.degreesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨degreesArena⟩
  objectArena := .source ⟨degreesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source degreesArena ⟨degreesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreesSignature
    (fun _ p d => d p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def sortingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sortedLabels_antitone.{u}) (Realization sortingSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint "sortedLabels_antitone")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint.sortingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sortingArena.{u}⟩
  objectArena := .source ⟨sortingArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sortingArena.{u} ⟨sortingFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sortingSignature.{u}
    (fun _ p x => x ∘ @sortedLabels p.1 p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Combinatorics.Graph.PStability.OriginalEndpoint
