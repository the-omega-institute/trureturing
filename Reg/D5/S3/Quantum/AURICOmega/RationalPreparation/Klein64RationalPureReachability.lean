import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability

open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module

set_option autoImplicit false

private abbrev Parameters := Σ _ : ℚ, ℕ

private theorem center (r : ℚ) (k : ℕ) :
    ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 1 ∧
      (step r)^[k+1] M = output 0 0 :=
  (rank_one_reachability r k _).mpr ⟨0, 0, ⟨1, 0, 0, by norm_num⟩, by simp⟩

private theorem pole (r : ℚ) :
    ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 1 ∧
      (step r)^[0+1] M = output 0 1 :=
  (rank_one_reachability r 0 _).mpr ⟨0, -1, ⟨0, 0, 0, by norm_num⟩, by norm_num⟩

private theorem output_zero_ne_zero (x : ℚ) : (0 : State) ≠ output x 0 := by
  intro h
  have entry := congrArg (fun M : State => M (false, 0) (false, 0)) h
  norm_num [output, sheet] at entry

private theorem center_ne_pole : output 0 0 ≠ output 0 1 := by
  intro h
  have entry := congrArg (fun M : State => M (false, 0) (false, 0)) h
  norm_num [output, sheet] at entry

private theorem input_dependence (r : ℚ) :
    ∃ M N : State, (step r)^[0+1] M ≠ (step r)^[0+1] N := by
  obtain ⟨M, _, _, _, hM⟩ := center r 0
  obtain ⟨N, _, _, _, hN⟩ := pole r
  exact ⟨M, N, by rw [hM, hN]; exact center_ne_pole⟩

private abbrev orbitSignature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun _ => State) (fun _ => State)

private abbrev zeroSignature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => State) (fun _ => State)

private abbrev comparisonSignature : Signature where
  Params := Parameters
  State _ := State
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := State
  Anchor := Empty
  finiteAnchor := inferInstance

private def comparisonActual : Realization comparisonSignature :=
  realize comparisonSignature (fun _ p M => (step p.1)^[p.2+1] M) (fun e => nomatch e)

private def comparisonIntervention (i : Bool) (f : Parameters → State → State) :
    Realization comparisonSignature :=
  realize comparisonSignature
    (fun j p M => if j = i then f p M else (step p.1)^[p.2+1] M)
    (fun e => nomatch e)

private theorem comparisonSensitivity (law : Realization comparisonSignature → Prop)
    (f : Bool → Parameters → State → State)
    (reject : ∀ i, ¬ law (comparisonIntervention i (f i))) :
    Sensitivity ⟨comparisonSignature, law⟩ comparisonActual := by
  constructor
  · intro i
    refine ⟨comparisonIntervention i (f i), ?_, rfl, reject i⟩
    intro j hj
    funext p M
    simp [comparisonActual, comparisonIntervention, realize, hj]
  · intro i
    exact nomatch i

private theorem comparisonDependence : ObservationalDependence comparisonSignature comparisonActual := by
  intro i
  obtain ⟨M, N, h⟩ := input_dependence 0
  exact ⟨⟨0, 0⟩, M, N, h⟩

namespace RankOne

private def actual : Realization orbitSignature :=
  realize orbitSignature (fun _ p M => (step p.1)^[p.2+1] M) (fun e => nomatch e)

private def erased : Realization orbitSignature :=
  realize orbitSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := orbitSignature
  Law R := ∀ (r : ℚ) (k : ℕ) (N : State),
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 1 ∧ R.readout () ⟨r,k⟩ M = N) ↔
      ∃ x z : ℚ, (∃ i j l : ℚ, x^2 + z^2 + i^2 + j^2 + l^2 = 1) ∧
        N = output (r^(k+1)*x) ((-1:ℚ)^(k+1)*z)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨_, _, _, _, he⟩ := (h 0 0 (output 0 0)).mpr ⟨0, 0, ⟨1, 0, 0, by norm_num⟩, by simp⟩
  exact output_zero_ne_zero _ he

def source : Registration arena (type_of% @rank_one_reachability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rank_one_reachability, erased, erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro i
    obtain ⟨M, N, h⟩ := input_dependence 0
    exact ⟨⟨0, 0⟩, M, N, h⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rank_one_reachability) (Realization orbitSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.rank_one_reachability.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.RankOne.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitSignature (fun _ p M => (step p.1)^[p.2+1] M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
        path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg",
          "arg", "arg", "fn", "arg"],
        stateBinder := 3, functionOperand := false,
        stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RankOne

namespace Strict

private abbrev arena : Arena where
  signature := comparisonSignature
  Law R := ∀ (r : ℚ) (_hr : r ≠ 0) (k : ℕ),
    let N := output (3*r^(k+1)/4) 0
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ R.readout false ⟨r,k⟩ M = N) ∧
    ¬ (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 1 ∧ R.readout true ⟨r,k⟩ M = N)

private def replacement (i : Bool) (p : Parameters) (_ : State) : State :=
  if i then output (3*p.1^(p.2+1)/4) 0 else 0

private theorem intervention_fails (i : Bool) :
    ¬ arena.Law (comparisonIntervention i (replacement i)) := by
  intro h
  have law := h 1 (by norm_num) 0
  cases i
  · obtain ⟨_, _, _, he⟩ := law.1
    exact output_zero_ne_zero _ he
  · obtain ⟨M, hp, ht, hr, _⟩ := center 1 0
    exact law.2 ⟨M, hp, ht, hr, rfl⟩

def source : Registration arena (type_of% @strict_mixed_pure) where
  actual := comparisonActual
  bridge := Iff.rfl
  variation :=
    ⟨strict_mixed_pure, comparisonIntervention false (replacement false), intervention_fails false⟩
  sensitivity := comparisonSensitivity arena.Law replacement intervention_fails
  dependence := comparisonDependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_mixed_pure) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.strict_mixed_pure.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.Strict.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ p M => (step p.1)^[p.2+1] M)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
        path := #["body", "body", "body", "body", "fn", "arg", "arg", "body",
          "arg", "arg", "fn", "arg"],
        stateBinder := 4, functionOperand := false,
        stateOperand := none, booleanPredicate := false },
      {
        path := #["body", "body", "body", "body", "arg", "arg", "arg", "body",
          "arg", "arg", "arg", "fn", "arg"],
        stateBinder := 4, functionOperand := false,
        stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Strict

namespace Zero

private def actual : Realization zeroSignature :=
  realize zeroSignature (fun _ k M => (step 0)^[k+1] M) (fun e => nomatch e)

private def erased : Realization zeroSignature :=
  realize zeroSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := zeroSignature
  Law R := ∀ (k : ℕ) (N : State),
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 1 ∧ R.readout () k M = N) ↔
    ∃ Z : ℚ, Z^2 ≤ 1 ∧ N = output 0 Z

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨_, _, _, _, he⟩ := (h 0 (output 0 0)).mpr ⟨0, by norm_num, rfl⟩
  exact output_zero_ne_zero _ he

def source : Registration arena (type_of% @zero_retention_segment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zero_retention_segment, erased, erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro i
    obtain ⟨M, N, h⟩ := input_dependence 0
    exact ⟨0, M, N, h⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@zero_retention_segment) (Realization zeroSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.zero_retention_segment.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.Zero.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize zeroSignature (fun _ k M => (step 0)^[k+1] M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
    definition := none
    coordinates := #[0]
    readouts := #[{
        path := #["body", "body", "fn", "arg", "arg", "body", "arg", "arg",
          "arg", "fn", "arg"],
        stateBinder := 2, functionOperand := false,
        stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Zero

namespace RankTwo

private abbrev arena : Arena where
  signature := comparisonSignature
  Law R := ∀ (r : ℚ) (k : ℕ) (N : State),
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ R.readout false ⟨r,k⟩ M = N) ↔
      ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank ≤ 2 ∧ R.readout true ⟨r,k⟩ M = N

private theorem intervention_fails (i : Bool) :
    ¬ arena.Law (comparisonIntervention i (fun _ _ => 0)) := by
  intro h
  have law := h 0 0 (output 0 0)
  obtain ⟨M, hp, ht, hr, he⟩ := center 0 0
  cases i
  · have hr' : M.rank ≤ 2 := hr.le.trans (by decide)
    obtain ⟨_, _, _, hz⟩ := law.mpr ⟨M, hp, ht, hr', he⟩
    exact output_zero_ne_zero _ hz
  · obtain ⟨_, _, _, _, hz⟩ := law.mp ⟨M, hp, ht, he⟩
    exact output_zero_ne_zero _ hz

def source : Registration arena (type_of% @rank_at_most_two_suffices) where
  actual := comparisonActual
  bridge := Iff.rfl
  variation :=
    ⟨rank_at_most_two_suffices, comparisonIntervention false (fun _ _ => 0), intervention_fails false⟩
  sensitivity := comparisonSensitivity arena.Law (fun _ _ _ => 0) intervention_fails
  dependence := comparisonDependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rank_at_most_two_suffices) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.rank_at_most_two_suffices.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.RankTwo.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ p M => (step p.1)^[p.2+1] M)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
        path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg",
          "arg", "fn", "arg"],
        stateBinder := 3, functionOperand := false,
        stateOperand := none, booleanPredicate := false },
      {
        path := #["body", "body", "body", "arg", "arg", "body", "arg", "arg",
          "arg", "fn", "arg"],
        stateBinder := 3, functionOperand := false,
        stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RankTwo


namespace Marginal

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℚ, ℚ)
    (fun _ => Index → ℚ) (fun _ => Matrix Bool Bool ℚ)

private abbrev marginal (f : Index → ℚ) : Matrix Bool Bool ℚ :=
  sheetTrace ((∑ i, f i ^ 2)⁻¹ • Matrix.vecMulVec f f)

private def actual : Realization signature :=
  realize signature (fun _ _ f => marginal f) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ x z : ℚ,
    (∃ f : Index → ℚ, f ≠ 0 ∧ R.readout () ⟨x, z⟩ f = sheet x z) ↔
      ∃ i j k : ℚ, 1 - x ^ 2 - z ^ 2 = i ^ 2 + j ^ 2 + k ^ 2

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, _, equality⟩ := (law 0 0).mpr ⟨1, 0, 0, by norm_num⟩
  change (0 : Matrix Bool Bool ℚ) = sheet 0 0 at equality
  have entry := congrArg (fun matrix : Matrix Bool Bool ℚ => matrix false false) equality
  norm_num [sheet] at entry

private theorem depends_on_input : ObservationalDependence signature actual := by
  intro role
  cases role
  obtain ⟨center, _, center_eq⟩ := (rational_pure_sheet_marginal 0 0).mpr
    ⟨1, 0, 0, by norm_num⟩
  obtain ⟨pole, _, pole_eq⟩ := (rational_pure_sheet_marginal 0 1).mpr
    ⟨0, 0, 0, by norm_num⟩
  refine ⟨⟨0, 0⟩, center, pole, ?_⟩
  change marginal center ≠ marginal pole
  rw [show marginal center = sheet 0 0 from center_eq, show marginal pole = sheet 0 1 from pole_eq]
  intro equality
  have entry := congrArg (fun matrix : Matrix Bool Bool ℚ => matrix false false) equality
  norm_num [sheet] at entry

def source : Registration arena (type_of% @rational_pure_sheet_marginal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rational_pure_sheet_marginal, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := depends_on_input

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rational_pure_sheet_marginal) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.rational_pure_sheet_marginal.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability.Marginal.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => marginal f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"],
      stateBinder := 2, functionOperand := false,
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Marginal

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
