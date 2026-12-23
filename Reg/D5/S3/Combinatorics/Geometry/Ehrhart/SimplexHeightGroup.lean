import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup


namespace Reg.D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

noncomputable section
universe u t s o

private abbrev signature (P : Type t) (S : P → Type s) (O : P → Type o) :
    Signature.{t,s,0,o,0} where
  Params := P
  State := S
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := O
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev one (P : Type t) (S : P → Type s) (O : P → Type o)
    (f : ∀ p, S p → O p) : Realization (signature P S O) :=
  realize (signature P S O) (fun _ => f) (fun e => nomatch e)

private def complete {Q : Type t} {S : Q → Type s} {O : Q → Type o}
    {law : Realization (signature Q S O) → Prop} {P : Prop}
    (actual : Realization (signature Q S O))
    (bridge : P ↔ law actual) (positive : P)
    (bad : Realization (signature Q S O)) (rejected : ¬ law bad)
    (depends : ∃ p x y, actual.readout () p x ≠ actual.readout () p y) :
    Registration ⟨signature Q S O, law⟩ P where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp positive, bad, rejected⟩
  sensitivity := by
    constructor
    · intro role
      cases role
      use bad
      refine ⟨?_, ?_, rejected⟩
      · intro other different
        exact (different (Subsingleton.elim _ _)).elim
      · funext a
        exact nomatch a
    · intro a
      exact nomatch a
  dependence := by
    intro role
    cases role
    exact depends

private theorem circleRepDiff : rep (0 : Circle) ≠ rep (((1 / 2 : ℝ)) : Circle) := by
  rw [show (0 : Circle) = ((0 : ℝ) : Circle) by simp,
      rep_unique (x := 0) (by norm_num [Set.mem_Ico]),
      rep_unique (x := 1 / 2) (by norm_num [Set.mem_Ico])]
  norm_num

private abbrev circleSig := signature Unit (fun _ => Circle) (fun _ => ℝ)
private abbrev realSig := signature Unit (fun _ => ℝ) (fun _ => ℝ)
def circleActual : Realization circleSig :=
  realize circleSig (fun _ _ => rep) (fun e => nomatch e)
def realActual : Realization realSig :=
  realize realSig (fun _ _ x => rep (x : Circle)) (fun e => nomatch e)

namespace rep_mem_attempt
abbrev arena : Arena where
  signature := circleSig
  Law R := ∀ x : Circle, R.readout () () x ∈ Set.Ico (0 : ℝ) 1

private def proofs : Registration arena (type_of% (@rep_mem)) := complete (law := arena.Law) circleActual Iff.rfl rep_mem
  (one Unit (fun _ => Circle) (fun _ => ℝ) (fun _ _ => 2))
  (by intro h; have e := h 0; change (2 : ℝ) ∈ Set.Ico 0 1 at e; norm_num [Set.mem_Ico] at e)
  ⟨(), 0, (((1 / 2 : ℝ)) : Circle), circleRepDiff⟩
def family : Registration arena (type_of% (@rep_mem)) where
  actual := circleActual
  bridge := Iff.rfl
  variation := proofs.variation
  sensitivity := proofs.sensitivity
  dependence := proofs.dependence

end rep_mem_attempt

namespace circle_rep_attempt
abbrev arena : Arena where
  signature := circleSig
  Law R := ∀ x : Circle, (R.readout () () x : Circle) = x

private def proofs : Registration arena (type_of% (@circle_rep)) := complete (law := arena.Law) circleActual Iff.rfl circle_rep
  (one Unit (fun _ => Circle) (fun _ => ℝ) (fun _ _ => 0))
  (by
    intro h
    have e : (0 : Circle) = (((1 / 2 : ℝ)) : Circle) := by simpa [one, realize] using h (((1 / 2 : ℝ)) : Circle)
    exact circleRepDiff (congrArg rep e))
  ⟨(), 0, (((1 / 2 : ℝ)) : Circle), circleRepDiff⟩
def family : Registration arena (type_of% (@circle_rep)) where
  actual := circleActual
  bridge := Iff.rfl
  variation := proofs.variation
  sensitivity := proofs.sensitivity
  dependence := proofs.dependence

end circle_rep_attempt

namespace rep_unique_attempt
abbrev arena : Arena where
  signature := realSig
  Law R := ∀ {x : ℝ}, x ∈ Set.Ico (0 : ℝ) 1 → R.readout () () x = x

private def proofs : Registration arena (type_of% (@rep_unique)) := complete (law := arena.Law) realActual Iff.rfl (@rep_unique)
  (one Unit (fun _ => ℝ) (fun _ => ℝ) (fun _ _ => 2))
  (by
    intro h
    have e := h (x := 0) (by norm_num [Set.mem_Ico])
    change (2 : ℝ) = 0 at e
    norm_num at e)
  ⟨(), 0, 1 / 2, by
    change rep ((0 : ℝ) : Circle) ≠ rep (((1 / 2 : ℝ)) : Circle)
    simpa using circleRepDiff⟩
def family : Registration arena (type_of% (@rep_unique)) where
  actual := realActual
  bridge := Iff.rfl
  variation := proofs.variation
  sensitivity := proofs.sensitivity
  dependence := proofs.dependence

end rep_unique_attempt

namespace rep_cast_attempt
abbrev arena : Arena where
  signature := realSig
  Law R := ∀ x : ℝ, R.readout () () x = Int.fract x

private def proofs : Registration arena (type_of% (@rep_cast)) := complete (law := arena.Law) realActual Iff.rfl rep_cast
  (one Unit (fun _ => ℝ) (fun _ => ℝ) (fun _ _ => 2))
  (by intro h; have bad := h 0; norm_num [one, realize] at bad)
  ⟨(), 0, 1 / 2, by
    change rep ((0 : ℝ) : Circle) ≠ rep (((1 / 2 : ℝ)) : Circle)
    simpa using circleRepDiff⟩
def family : Registration arena (type_of% (@rep_cast)) where
  actual := realActual
  bridge := Iff.rfl
  variation := proofs.variation
  sensitivity := proofs.sensitivity
  dependence := proofs.dependence

end rep_cast_attempt

namespace rep_mem_attempt

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rep_mem) (Realization circleSig) Unit Unit where
  unitName := `D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.rep_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.rep_mem_attempt.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize circleSig (fun _ _ => rep) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end rep_mem_attempt

namespace circle_rep_attempt

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@circle_rep) (Realization circleSig) Unit Unit where
  unitName := `D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.circle_rep.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.circle_rep_attempt.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize circleSig (fun _ _ => rep) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end circle_rep_attempt

namespace rep_unique_attempt

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rep_unique) (Realization realSig) Unit Unit where
  unitName := `D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.rep_unique.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.rep_unique_attempt.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realSig (fun _ _ x => rep (x : Circle)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end rep_unique_attempt

namespace rep_cast_attempt

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rep_cast) (Realization realSig) Unit Unit where
  unitName := `D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.rep_cast.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.rep_cast_attempt.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realSig (fun _ _ x => rep (x : Circle)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end rep_cast_attempt

end

end Reg.D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
