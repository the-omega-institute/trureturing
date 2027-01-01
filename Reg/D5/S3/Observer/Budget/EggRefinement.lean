import D5.S3.Observer.Budget.EggRefinement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.Observer.Budget.EggRefinement.Bounds

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation.EggRefinement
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

/-- Replace only the egg budget in the left-hand inequality. -/
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d : Nat} {N M : Fin d → Nat}
      (tree : SmallTree N)
      (next : Nat → Point N → SmallTree M)
      (eggs drops : Nat),
      (SmallTree.eggBound (compose tree next) ≤ R.readout () () eggs ∧
        SmallTree.depth (compose tree next) ≤ drops) ↔
        ∀ (used spent : Nat) (guess : Point N),
          SmallTree.Terminal tree used spent guess →
            used + SmallTree.eggBound (next used guess) ≤ eggs ∧
            spent + SmallTree.depth (next used guess) ≤ drops

/-- A leaf prefix followed by one query requires one structural egg.
This argument uses the exact composition criterion without unfolding compose. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let sides : Fin 1 → Nat := fun (_ : Fin 1) => 1
  let x : Point sides := fun (_ : Fin 1) => ⟨0, by decide⟩
  let q : Query sides := fun (_ : Fin 1) => ⟨0, by decide⟩
  let tree : SmallTree sides := .leaf x
  let next : Nat → Point sides → SmallTree sides :=
    fun (_used : Nat) (_guess : Point sides) =>
      .ask q (.leaf x) (.leaf x)
  have terminalBudgets :
      ∀ (used spent : Nat) (guess : Point sides),
        SmallTree.Terminal tree used spent guess →
          used + SmallTree.eggBound (next used guess) ≤ 1 ∧
          spent + SmallTree.depth (next used guess) ≤ 1 := by
    intro used spent guess path
    change SmallTree.Terminal (.leaf x) used spent guess at path
    cases path
    change (1 : Nat) ≤ 1 ∧ (1 : Nat) ≤ 1
    exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  have erasedBounds :
      SmallTree.eggBound (compose tree next) ≤ 0 ∧
      SmallTree.depth (compose tree next) ≤ 1 :=
    (h (N := sides) (M := sides) tree next 1 1).mpr terminalBudgets
  have bad :=
    ((compose_bounds_iff tree next 0 1).mp erasedBounds
      0 0 x (SmallTree.Terminal.leaf x)).1
  change (1 : Nat) ≤ 0 at bad
  exact Nat.not_succ_le_zero 0 bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : Nat) ≠ 1
  decide

def sourceRegistration :
    Registration arena (type_of% @compose_bounds_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compose_bounds_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@compose_bounds_iff) (Realization signature) Unit Unit where
  unitName := .str ``compose_bounds_iff "__information_unit"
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
    owner := `D5.S3.Observer.Budget.EggRefinement
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Seven binders: d, N, M, tree, next, eggs, drops.
      -- Then Iff LHS, And LHS, inequality RHS.
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggRefinement.Bounds

namespace Reg.D5.S3.Observer.Budget.EggRefinement.Prediction

open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
open _root_.D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation.EggRefinement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open SmallTree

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
      eval tree)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun (_ : Unit) (g : Grid) (_tree : SmallTree g.2)
      (x : Point g.2) => x)
    (fun e => nomatch e)

/-- Observe only the coarse evaluation in the first conjunct.
Keep both point quantifiers outside the conjunction, including on empty grids. -/
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d : Nat} {N M : Fin d → Nat}
      (tree : SmallTree N)
      (next : Nat → Point N → SmallTree M)
      (eggs drops : Nat)
      (he : eggBound (compose tree next) ≤ eggs)
      (hd : depth (compose tree next) ≤ drops),
      Correct (compile (compose tree next) eggs drops he hd) ↔
        ∀ (x : Point N) (y : Point M),
          R.readout () (⟨d, N⟩ : Grid) tree x = x ∧
            eval (next (breakCount tree x) x) y = y

/-- The constant coarse tree solves neither the coarse grid nor the product.
Its singleton continuation makes the erased right-hand side true. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let coarse : Fin 1 → Nat := fun (_ : Fin 1) => 2
  let fine : Fin 1 → Nat := fun (_ : Fin 1) => 1
  let zeroPoint : Point coarse :=
    fun (_ : Fin 1) => (0 : Fin 2)
  let onePoint : Point coarse :=
    fun (_ : Fin 1) => (1 : Fin 2)
  let finePoint : Point fine :=
    fun (_ : Fin 1) => (0 : Fin 1)
  let tree : SmallTree coarse := .leaf zeroPoint
  let next : Nat → Point coarse → SmallTree fine :=
    fun (_used : Nat) (_guess : Point coarse) => .leaf finePoint
  let eggs : Nat := eggBound (compose tree next)
  let drops : Nat := depth (compose tree next)
  have he : eggBound (compose tree next) ≤ eggs := Nat.le_refl _
  have hd : depth (compose tree next) ≤ drops := Nat.le_refl _

  have coarse_wrong :
      ¬ (∀ (x : Point coarse), eval tree x = x) := by
    intro good
    have impossible : (0 : Fin 2) = 1 :=
      congrFun (good onePoint) (0 : Fin 1)
    exact (by decide : (0 : Fin 2) ≠ 1) impossible

  have composite_wrong :
      ¬ Correct (compile (compose tree next) eggs drops he hd) := by
    intro good
    have both :=
      (correct_compose_iff tree next eggs drops he hd).mp good
    apply coarse_wrong
    intro x
    exact (both x finePoint).1

  apply composite_wrong
  apply
    (h (N := coarse) (M := fine) tree next eggs drops he hd).mpr
  intro x y
  constructor
  · rfl
  · change finePoint = y
    funext i
    change (0 : Fin 1) = (y i : Fin 1)
    exact Subsingleton.elim _ _

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let sides : Fin 1 → Nat := fun (_ : Fin 1) => 2
  let zeroPoint : Point sides :=
    fun (_ : Fin 1) => (0 : Fin 2)
  let onePoint : Point sides :=
    fun (_ : Fin 1) => (1 : Fin 2)
  refine ⟨(⟨1, sides⟩ : Grid),
    SmallTree.leaf zeroPoint, SmallTree.leaf onePoint, ?_⟩
  intro same
  have impossible : (0 : Fin 2) = 1 :=
    congrFun (congrFun same zeroPoint) (0 : Fin 1)
  exact (by decide : (0 : Fin 2) ≠ 1) impossible

def sourceRegistration :
    Registration arena
      (type_of% @correct_compose_iff) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@correct_compose_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@correct_compose_iff)
      (Realization signature) Unit Unit where
  unitName :=
    .str ``correct_compose_iff "__information_unit"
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
      eval tree)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EggRefinement
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- Binders: d, N, M, tree, next, eggs, drops, he, hd.
      -- Then Iff RHS → x body → y body → And LHS
      --       → Eq LHS → function of (eval tree x).
      -- The selected expression is eval tree.
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "body", "body",
        "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Budget.EggRefinement.Prediction
