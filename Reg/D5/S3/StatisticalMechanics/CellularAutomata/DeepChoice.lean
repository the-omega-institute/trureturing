import D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice

open _root_.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice (choose unbalanced_independence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private def parity (w : BitVec 3) : Bool := decide (w.cpopNatRec 3 0 % 2 = 1)

private abbrev choiceSignature : Signature :=
  signature (Σ _shell : BitVec 3, BitVec 3) (fun _ => List (BitVec 9)) (fun _ => Bool)

private def actual : Realization choiceSignature :=
  realize choiceSignature (fun _ p xs => choose p.1 p.2 xs) (fun e => nomatch e)

private def rejected : Realization choiceSignature :=
  realize choiceSignature (fun _ _ xs => xs.isEmpty) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := choiceSignature
  Law O := ∀ (shell environment : BitVec 3), parity shell ≠ parity environment →
    ∀ xs ys : List (BitVec 9), O.readout () ⟨shell, environment⟩ xs = O.readout () ⟨shell, environment⟩ ys

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have diff : parity 5 ≠ parity 1 := by decide +kernel
  exact (by decide : true ≠ false) (h 5 1 diff [] [0])

private theorem actual_dependence : ObservationalDependence choiceSignature actual := by
  intro i
  cases i
  exact ⟨⟨5, 5⟩, [42], [43], by decide +kernel⟩

def family : Registration arena (type_of% unbalanced_independence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unbalanced_independence, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    unbalanced_independence (Realization choiceSignature) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.unbalanced_independence.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize choiceSignature (fun _ p xs => choose p.1 p.2 xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.BalancedReadout

open _root_.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice (choose balanced_bit_flip)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev balancedSignature : Signature where
  Params := Σ _shell : BitVec 3, BitVec 3
  State _ := List (BitVec 9)
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization balancedSignature :=
  realize balancedSignature (fun _ p xs => choose p.1 p.2 xs) (fun e => nomatch e)

private def negated (role : Bool) : Realization balancedSignature :=
  realize balancedSignature (fun r p xs =>
    if r = role then !(actual.readout r p xs) else actual.readout r p xs) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := balancedSignature
  Law O := ∀ (shell environment : BitVec 3), parity shell = parity environment →
    ∀ (before after : List (BitVec 9)) (u : BitVec 9) (i : Fin 9),
      O.readout false ⟨shell, environment⟩ (before ++ (u ^^^ ((1 : BitVec 9) <<< i.val)) :: after) ≠
        O.readout true ⟨shell, environment⟩ (before ++ u :: after)

private theorem negated_fails (role : Bool) : ¬ arena.Law (negated role) := by
  intro law
  have comparison := law 5 5 rfl [] [] 42 0
  cases role <;> exact comparison (by decide +kernel)

private theorem balanced_dependence : ObservationalDependence balancedSignature actual := by
  intro _
  exact actual_dependence ()

def family : Registration arena (type_of% balanced_bit_flip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨balanced_bit_flip, negated false, negated_fails false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨negated role, ?_, rfl, negated_fails role⟩
      intro other different
      funext p xs
      simp [negated, realize, different]
    · intro e
      exact nomatch e
  dependence := balanced_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    balanced_bit_flip (Realization balancedSignature) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.balanced_bit_flip.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.BalancedReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize balancedSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      -- The compiled Fintype Bool lists true before false.
      { path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.BalancedReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.BoundaryReadout

open _root_.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice
  (choose every_positive_depth_boundary_sensitivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev boundarySignature : Signature where
  Params := Nat
  State _ := BitVec 3
  Role := Fin 4
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization boundarySignature :=
  realize boundarySignature (fun role n word => match role.val with
    | 0 | 1 => choose word 5 (42 :: List.replicate n 0)
    | _ => choose 5 word (43 :: List.replicate n 0)) (fun e => nomatch e)

private def negated (role : Fin 4) : Realization boundarySignature :=
  realize boundarySignature (fun r n word =>
    if r = role then !(actual.readout r n word) else actual.readout r n word) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := boundarySignature
  Law O := ∀ n : Nat,
    (∀ i : Fin 3, O.readout 0 n (5 ^^^ ((1 : BitVec 3) <<< i.val)) ≠ O.readout 1 n 5) ∧
      (∀ i : Fin 3, O.readout 2 n (5 ^^^ ((1 : BitVec 3) <<< i.val)) ≠ O.readout 3 n 5)

private theorem negated_fails (role : Fin 4) : ¬ arena.Law (negated role) := by
  intro law
  have positions : role = 0 ∨ role = 1 ∨ role = 2 ∨ role = 3 := by omega
  rcases positions with rfl | rfl | rfl | rfl
  · exact (law 0).1 0 (by decide +kernel)
  · exact (law 0).1 0 (by decide +kernel)
  · exact (law 0).2 0 (by decide +kernel)
  · exact (law 0).2 0 (by decide +kernel)

private theorem actual_dependence : ObservationalDependence boundarySignature actual := by
  intro role
  refine ⟨0, 5 ^^^ ((1 : BitVec 3) <<< 0), 5, ?_⟩
  change Fin 4 at role
  have positions : role = 0 ∨ role = 1 ∨ role = 2 ∨ role = 3 := by omega
  rcases positions with rfl | rfl | rfl | rfl
  · exact (every_positive_depth_boundary_sensitivity 0).1 0
  · exact (every_positive_depth_boundary_sensitivity 0).1 0
  · exact (every_positive_depth_boundary_sensitivity 0).2 0
  · exact (every_positive_depth_boundary_sensitivity 0).2 0

private theorem reconstructed : (type_of% every_positive_depth_boundary_sensitivity) ↔ arena.Law actual := by
  simp only [actual, realize]
  rfl

def family : Registration arena (type_of% every_positive_depth_boundary_sensitivity) where
  actual := actual
  bridge := reconstructed
  variation := ⟨reconstructed.mp every_positive_depth_boundary_sensitivity, negated 0, negated_fails 0⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨negated role, ?_, rfl, negated_fails role⟩
      intro other different
      funext n word
      simp [negated, realize, different]
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    every_positive_depth_boundary_sensitivity (Realization boundarySignature) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.every_positive_depth_boundary_sensitivity.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.BoundaryReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundarySignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "fn", "arg", "body", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["fn", "fn", "arg"]
        booleanPredicate := false },
      { path := #["body", "fn", "arg", "body", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["fn", "fn", "arg"]
        booleanPredicate := false },
      { path := #["body", "arg", "body", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["fn", "arg"]
        booleanPredicate := false },
      { path := #["body", "arg", "body", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["fn", "arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.DeepChoice.BoundaryReadout
