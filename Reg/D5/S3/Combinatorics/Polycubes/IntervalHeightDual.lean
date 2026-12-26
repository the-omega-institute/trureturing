import D5.S3.Combinatorics.Polycubes.IntervalHeightDual
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Primal and dual objective readouts for interval-column height programs. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.IntervalHeightDual

open _root_.D5.S3.Combinatorics.Polycubes.IntervalHeightDual
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem actual_dependence (i : Unit) :
    ∃ (state : signature.Params) (x y : ℝ),
      actual.readout i state x ≠ actual.readout i state y := by
  refine ⟨(), 0, 1, ?_⟩
  intro same
  have impossible : (1 : ℝ) = 0 := Eq.mp (congrFun same 0) rfl
  exact one_ne_zero impossible

private abbrev multisetArena : Arena where
  signature := signature
  Law R := ∀ {G : Type} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ)
    (_ : ∀ i g, B i g = 0 ∨ B i g = 1)
    (_ : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (d : Fin (m + 1) → ℝ) (c : G → ℝ) (_ : ∀ g, 0 ≤ c g)
    (q : ℕ) (v : G → ℤ),
    ∃ p s, IsGreatest (heightValues B d c q v) p ∧
      IsLeast (multisetCosts B d c q v) s ∧ R.readout () () p s

private theorem multiset_reject : ¬ multisetArena.Law rejected := by
  intro law
  let B : Matrix (Fin 1) Empty ℤ := fun _ _ => 0
  obtain ⟨_, _, _, _, impossible⟩ := law B (fun _ g => nomatch g)
    (fun _ _ _ g => nomatch g) (fun _ => 0) (fun g => nomatch g)
    (fun g => nomatch g) 0 (fun g => nomatch g)
  exact impossible

def multisetFamily : Registration multisetArena (type_of% @interval_height_attained_duality) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@interval_height_attained_duality, rejected, multiset_reject⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ multiset_reject
  dependence := actual_dependence

def multisetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@interval_height_attained_duality) (Realization signature) Unit Unit where
  unitName :=
    Lean.Name.str
      `D5.S3.Combinatorics.Polycubes.IntervalHeightDual.interval_height_attained_duality
      "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.IntervalHeightDual.multisetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨multisetArena⟩
  objectArena := .source ⟨multisetArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source multisetArena ⟨multisetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.IntervalHeightDual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev pairArena : Arena where
  signature := signature
  Law R := ∀ {G : Type} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ)
    (_ : ∀ i g, B i g = 0 ∨ B i g = 1)
    (_ : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (d : Fin (m + 1) → ℝ) (c : G → ℝ) (_ : ∀ g, 0 ≤ c g),
    ∃ (t : ℝ) (x : G → ℝ) (i j : Fin (m + 1)),
      (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
      (∀ k, t + ∑ g, (B k g : ℝ) * x g ≤ d k) ∧
      R.readout () () (2 * t + (∑ g, x g))
        (d i + d j + ∑ g, if B i g = 0 ∧ B j g = 0 then c g else 0) ∧
      ∀ k l, 2 * t + (∑ g, x g) ≤ d k + d l +
        ∑ g, if B k g = 0 ∧ B l g = 0 then c g else 0

private theorem pair_reject : ¬ pairArena.Law rejected := by
  intro law
  let B : Matrix (Fin 1) Empty ℤ := fun _ _ => 0
  obtain ⟨_, _, _, _, _, _, impossible, _⟩ := law B (fun _ g => nomatch g)
    (fun _ _ _ g => nomatch g) (fun _ => 0) (fun g => nomatch g) (fun g => nomatch g)
  exact impossible

def pairFamily : Registration pairArena (type_of% @height_pair_of_intervals) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@height_pair_of_intervals, rejected, pair_reject⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ pair_reject
  dependence := actual_dependence

def pairRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@height_pair_of_intervals) (Realization signature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.Polycubes.IntervalHeightDual.height_pair_of_intervals
      "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.IntervalHeightDual.pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source pairArena ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.IntervalHeightDual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.IntervalHeightDual
