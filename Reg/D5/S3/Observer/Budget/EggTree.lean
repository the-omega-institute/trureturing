import D5.S3.Observer.Budget.EggTree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The predictions use the prefix evaluation. The resource test reads the egg budget. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.Observer.Budget.EggTree.Prediction

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev Grid : Type :=
  Σ (d : ℕ), Fin d → ℕ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Grid
    (fun (g : Grid) => SmallTree g.2)
    (fun (g : Grid) => Point g.2 → Point g.2)

private def actual : Realization signature :=
  realize signature
    (fun (_ : Unit) (g : Grid) (tree : SmallTree g.2) =>
      SmallTree.eval tree)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun (_ : Unit) (g : Grid) (_tree : SmallTree g.2)
      (hidden : Point g.2) => hidden)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d : ℕ} {N : Fin d → ℕ}
      (tree : SmallTree N) (eggs drops : ℕ)
      (he : SmallTree.eggBound tree ≤ eggs)
      (hd : SmallTree.depth tree ≤ drops)
      (hidden : Point N),
      prediction (SmallTree.compile tree eggs drops he hd) hidden =
        R.readout () (⟨d, N⟩ : Grid) tree hidden

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let sides : Fin 1 → ℕ := fun (_ : Fin 1) => 2
  let zeroPoint : Point sides := fun (_ : Fin 1) => (0 : Fin 2)
  let onePoint : Point sides := fun (_ : Fin 1) => (1 : Fin 2)
  have bad :=
    h (N := sides) (SmallTree.leaf zeroPoint) 0 0
      (Nat.le_refl 0) (Nat.le_refl 0) onePoint
  have impossible : (0 : Fin 2) = 1 :=
    congrFun bad (0 : Fin 1)
  exact (by decide : (0 : Fin 2) ≠ 1) impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let sides : Fin 1 → ℕ := fun (_ : Fin 1) => 2
  let zeroPoint : Point sides := fun (_ : Fin 1) => (0 : Fin 2)
  let onePoint : Point sides := fun (_ : Fin 1) => (1 : Fin 2)
  refine ⟨(⟨1, sides⟩ : Grid),
    SmallTree.leaf zeroPoint, SmallTree.leaf onePoint, ?_⟩
  intro same
  have impossible : (0 : Fin 2) = 1 :=
    congrFun (congrFun same zeroPoint) (0 : Fin 1)
  exact (by decide : (0 : Fin 2) ≠ 1) impossible

def sourceRegistration :
    Registration arena (type_of% @SmallTree.prediction_compile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SmallTree.prediction_compile, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@SmallTree.prediction_compile) (Realization signature) Unit Unit where
  unitName := .str ``SmallTree.prediction_compile "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun (_ : Unit) (g : Grid) (tree : SmallTree g.2) =>
      SmallTree.eval tree)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EggTree
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggTree.Prediction

namespace Reg.D5.S3.Observer.Budget.EggTree.Bounds

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun (_ : Unit) => Nat) (fun (_ : Unit) => Nat)

private def actual : Realization signature :=
  realize signature
    (fun (_ : Unit) (_ : Unit) (eggs : Nat) => eggs)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun (_ : Unit) (_ : Unit) (_eggs : Nat) => 0)
    (fun e => nomatch e)

/-- Replace only the LHS egg-budget occurrence.
The RHS retains the original budget and every structural terminal. -/
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d : Nat} {N : Fin d → Nat}
      (tree : SmallTree N) (next : Nat → Point N → SmallTree N)
      (eggs drops : Nat),
      (SmallTree.eggBound (SmallTree.andThen tree next) ≤ R.readout () () eggs ∧
        SmallTree.depth (SmallTree.andThen tree next) ≤ drops) ↔
        ∀ (used spent : Nat) (guess : Point N),
          SmallTree.Terminal tree used spent guess →
            used + SmallTree.eggBound (next used guess) ≤ eggs ∧
            spent + SmallTree.depth (next used guess) ≤ drops

/-- The same instance has true terminal budgets but a false erased LHS. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let sides : Fin 1 → Nat := fun (_ : Fin 1) => 1
  let x : Point sides := fun (_ : Fin 1) => ⟨0, by decide⟩
  let q : Query sides := fun (_ : Fin 1) => ⟨0, by decide⟩
  let tree : SmallTree sides := .ask q (.leaf x) (.leaf x)
  let next : Nat → Point sides → SmallTree sides :=
    fun (_used : Nat) (_guess : Point sides) => .leaf x
  have fits :
      SmallTree.eggBound (SmallTree.andThen tree next) ≤ 1 ∧
      SmallTree.depth (SmallTree.andThen tree next) ≤ 1 := by
    change (1 : Nat) ≤ 1 ∧ (1 : Nat) ≤ 1
    exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  have terminalBudgets :=
    (SmallTree.andThen_bounds_iff tree next 1 1).mp fits
  have bad :=
    ((h (N := sides) tree next 1 1).mpr terminalBudgets).1
  change (1 : Nat) ≤ 0 at bad
  exact (by decide : ¬ (1 : Nat) ≤ 0) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : Nat) ≠ 1
  decide

/-- Identity observation recovers the exact source proposition definitionally. -/
def sourceRegistration :
    Registration arena (type_of% @SmallTree.andThen_bounds_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SmallTree.andThen_bounds_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@SmallTree.andThen_bounds_iff) (Realization signature) Unit Unit where
  unitName := .str ``SmallTree.andThen_bounds_iff "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun (_ : Unit) (_ : Unit) (eggs : Nat) => eggs)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EggTree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggTree.Bounds

namespace Reg.D5.S3.Observer.Budget.EggTree.Continuation

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev Grid : Type :=
  Σ (d : Nat), Fin d → Nat

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Grid
    (fun (g : Grid) => SmallTree g.2)
    (fun (g : Grid) => Point g.2 → Point g.2)

private def actual : Realization signature :=
  realize signature
    (fun (_ : Unit) (g : Grid) (tree : SmallTree g.2) =>
      SmallTree.eval tree)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun (_ : Unit) (g : Grid) (_tree : SmallTree g.2)
      (hidden : Point g.2) => hidden)
    (fun e => nomatch e)

/-- Replace only the prefix evaluation supplied as the continuation's label.
The original prefix break count and all budget hypotheses are retained. -/
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d : Nat} {N : Fin d → Nat}
      (tree : SmallTree N)
      (next : Nat → Point N → SmallTree N)
      (eggs drops : Nat)
      (he : SmallTree.eggBound (SmallTree.andThen tree next) ≤ eggs)
      (hd : SmallTree.depth (SmallTree.andThen tree next) ≤ drops)
      (hidden : Point N),
      prediction
          (SmallTree.compile (SmallTree.andThen tree next)
            eggs drops he hd) hidden =
        SmallTree.eval
          (next (SmallTree.breakCount tree hidden)
            (R.readout () (⟨d, N⟩ : Grid) tree hidden)) hidden

/-- Echoing the prefix label makes erasure change this exact equality. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let sides : Fin 1 → Nat := fun (_ : Fin 1) => 2
  let zeroPoint : Point sides := fun (_ : Fin 1) => (0 : Fin 2)
  let onePoint : Point sides := fun (_ : Fin 1) => (1 : Fin 2)
  have bad :=
    h (N := sides) (SmallTree.leaf zeroPoint)
      (fun (_ : Nat) (guess : Point sides) => SmallTree.leaf guess)
      0 0 (Nat.le_refl 0) (Nat.le_refl 0) onePoint
  change zeroPoint = onePoint at bad
  have impossible : (0 : Fin 2) = 1 :=
    congrFun bad (0 : Fin 1)
  exact (by decide : (0 : Fin 2) ≠ 1) impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let sides : Fin 1 → Nat := fun (_ : Fin 1) => 2
  let zeroPoint : Point sides := fun (_ : Fin 1) => (0 : Fin 2)
  let onePoint : Point sides := fun (_ : Fin 1) => (1 : Fin 2)
  refine ⟨(⟨1, sides⟩ : Grid),
    SmallTree.leaf zeroPoint, SmallTree.leaf onePoint, ?_⟩
  intro same
  have impossible : (0 : Fin 2) = 1 :=
    congrFun (congrFun same zeroPoint) (0 : Fin 1)
  exact (by decide : (0 : Fin 2) ≠ 1) impossible

def sourceRegistration :
    Registration arena (type_of% @SmallTree.prediction_compileAndThen) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@SmallTree.prediction_compileAndThen, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@SmallTree.prediction_compileAndThen)
      (Realization signature) Unit Unit where
  unitName :=
    .str ``SmallTree.prediction_compileAndThen "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun (_ : Unit) (g : Grid) (tree : SmallTree g.2) =>
      SmallTree.eval tree)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EggTree
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggTree.Continuation
