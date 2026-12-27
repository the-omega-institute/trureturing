import D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaMath.Algebra.OrderedRing.Instances
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the kernel on the unit quaternions with positive rational weights. The rejected
realizations replace it by a constant. The weights one and one refute them. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings

open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FieldOps FiniteRatio OrderedRingOps SeparatedBiInvariantKernel WeightedQuat
  rationalRing rationalRingLaws)
open Omega.RationalQuat (Point group kernel half)

noncomputable section

/-- The unit of the group with both weights equal to one. -/
private abbrev unit : Point FiniteRatio.one FiniteRatio.one :=
  (group FiniteRatio.one FiniteRatio.one).one

/-- The negative of the unit. -/
private abbrev turned : Point FiniteRatio.one FiniteRatio.one :=
  Omega.UnitQuat.neg rationalRingLaws unit

private theorem separated :
    SeparatedBiInvariantKernel (group FiniteRatio.one FiniteRatio.one) kernel :=
  (kernel_on_unit_group FiniteRatio.zero_lt_one FiniteRatio.zero_lt_one).2.1

private theorem unit_same : (group FiniteRatio.one FiniteRatio.one).eqv unit unit :=
  (Omega.UnitQuat.group_laws rationalRingLaws).1.1 unit

private theorem unit_value : (kernel unit unit).Equivalent FiniteRatio.one :=
  (separated.separated _ _).2 unit_same

private theorem turned_value : (kernel unit turned).Equivalent FiniteRatio.zero :=
  Omega.RationalQuat.kernel_neg_one _ _

private theorem zero_ne_one : ¬ FiniteRatio.zero.Equivalent FiniteRatio.one := by
  intro h
  exact absurd (show (0 : ℤ) = 1 from h) (by decide)

private theorem kernel_varies : kernel unit unit ≠ kernel unit turned := by
  intro h
  have g : (kernel unit turned).Equivalent FiniteRatio.one := h ▸ unit_value
  exact zero_ne_one (FiniteRatio.equivalent_trans (FiniteRatio.equivalent_symm turned_value) g)

private theorem rows_vary : (kernel unit : Point _ _ → FiniteRatio) ≠ kernel turned := by
  intro h
  have g : (kernel turned unit).Equivalent FiniteRatio.one := congrFun h unit ▸ unit_value
  exact zero_ne_one (FiniteRatio.equivalent_trans (FiniteRatio.equivalent_symm turned_value)
    (FiniteRatio.equivalent_trans (separated.symm unit turned) g))

namespace UnitGroup

private abbrev Params := Σ _ : FiniteRatio, FiniteRatio

private abbrev sig : Signature :=
  signature Params (fun p => Point p.1 p.2)
    (fun p => Point p.1 p.2 → FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ x => kernel x)
    (fun e => nomatch e)

/-- The kernel is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => FiniteRatio.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {a b : FiniteRatio} (_ : FiniteRatio.Lt FiniteRatio.zero a)
    (_ : FiniteRatio.Lt FiniteRatio.zero b),
    Omega.And (group a b).Laws
      (Omega.And (SeparatedBiInvariantKernel (group a b) (R.readout () ⟨a, b⟩))
        (Omega.And
          (Omega.Exists (fun u : Point a b => Omega.Exists (fun v : Point a b =>
            Omega.Not ((group a b).eqv ((group a b).mul u v) ((group a b).mul v u)))))
          (Omega.Exists (fun p : Point a b =>
            (kernel (group a b).one p).Equivalent FiniteRatio.zero))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact zero_ne_one
    (((h FiniteRatio.zero_lt_one FiniteRatio.zero_lt_one).2.1.separated unit unit).2 unit_same)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨⟨FiniteRatio.one, FiniteRatio.one⟩, unit, turned, rows_vary⟩

def source : Registration arena (type_of% @kernel_on_unit_group) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernel_on_unit_group, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_on_unit_group) (Realization sig) Unit Unit where
  unitName := .str ``kernel_on_unit_group "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => kernel x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnitGroup

namespace QuarterNorm

private abbrev Params := Σ a : FiniteRatio, Σ b : FiniteRatio, Point a b

private abbrev sig : Signature :=
  signature Params (fun p => Point p.1 p.2.1)
    (fun _ => FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ p y => kernel p.2.2 y)
    (fun e => nomatch e)

/-- The kernel in the first statement is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => FiniteRatio.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {a b : FiniteRatio} (x y : Point a b),
    Omega.And
      (((half.mul half).mul (WeightedQuat.norm rationalRing a b
          (WeightedQuat.add rationalRing x.val
            (WeightedQuat.scale rationalRing FiniteRatio.one y.val)))).Equivalent
        (R.readout () ⟨a, b, x⟩ y))
      (((half.mul half).mul (WeightedQuat.norm rationalRing a b
          (WeightedQuat.add rationalRing x.val
            (WeightedQuat.scale rationalRing FiniteRatio.one.neg y.val)))).Equivalent
        (FiniteRatio.one.sub (kernel x y)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact zero_ne_one (FiniteRatio.equivalent_trans (FiniteRatio.equivalent_symm (h unit unit).1)
    (FiniteRatio.equivalent_trans (kernel_is_quarter_norm unit unit).1 unit_value))

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨⟨FiniteRatio.one, FiniteRatio.one, unit⟩, unit, turned, kernel_varies⟩

def source : Registration arena (type_of% @kernel_is_quarter_norm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernel_is_quarter_norm, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_is_quarter_norm) (Realization sig) Unit Unit where
  unitName := .str ``kernel_is_quarter_norm "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p y => kernel p.2.2 y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuarterNorm

namespace PrescribedReadings

private abbrev Params := Σ _ : FiniteRatio, FiniteRatio

private abbrev sig : Signature :=
  signature Params (fun p => Point p.1 p.2)
    (fun _ => FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ p y => kernel (group p.1 p.2).one y)
    (fun e => nomatch e)

/-- The reading at the unit and `y` is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => FiniteRatio.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (t d : FiniteRatio) (_ : FiniteRatio.Le FiniteRatio.zero t)
    (_ : FiniteRatio.Le (d.mul d) (FiniteRatio.one.sub t)),
    Omega.Exists (fun a : FiniteRatio => Omega.Exists (fun b : FiniteRatio =>
      Omega.And
        (Omega.And (FiniteRatio.Lt FiniteRatio.zero a) (FiniteRatio.Lt FiniteRatio.zero b))
        (Omega.And (group a b).Laws
          (Omega.And (SeparatedBiInvariantKernel (group a b) kernel)
            (Omega.And
              (Omega.Exists (fun p : Point a b =>
                (kernel (group a b).one p).Equivalent FiniteRatio.zero))
              (Omega.And
                (Omega.Exists (fun u : Point a b => Omega.Exists (fun v : Point a b =>
                  Omega.Not
                    ((group a b).eqv ((group a b).mul u v) ((group a b).mul v u)))))
                (Omega.Exists (fun y : Point a b => Omega.Exists (fun z : Point a b =>
                  Omega.And ((R.readout () ⟨a, b⟩ y).Equivalent t)
                    (Omega.And
                      ((kernel (group a b).one z).Equivalent
                        (half.mul (FiniteRatio.one.add d)))
                      ((kernel y z).Equivalent
                        (half.mul (FiniteRatio.one.sub d)))))))))))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, value, _⟩ := h FiniteRatio.one FiniteRatio.zero
    (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one) (FiniteRatio.le_of_equivalent rfl)
  exact zero_ne_one value

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨⟨FiniteRatio.one, FiniteRatio.one⟩, unit, turned, kernel_varies⟩

def source : Registration arena (type_of% @group_with_prescribed_readings) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@group_with_prescribed_readings, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@group_with_prescribed_readings) (Realization sig) Unit Unit where
  unitName := .str ``group_with_prescribed_readings "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p y => kernel (group p.1 p.2).one y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings
    definition := none
    coordinates := #[4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "arg", "arg", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrescribedReadings

namespace AttainableReadings

private abbrev Params := Σ _ : FiniteRatio, FiniteRatio

private abbrev sig : Signature :=
  signature Params (fun p => Point p.1 p.2)
    (fun _ => FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ p y => kernel (group p.1 p.2).one y)
    (fun e => nomatch e)

/-- The reading at the unit and `y` is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => FiniteRatio.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ t d : FiniteRatio,
    Omega.Iff
      (Omega.Exists (fun a : FiniteRatio => Omega.Exists (fun b : FiniteRatio =>
        Omega.And (FiniteRatio.Lt FiniteRatio.zero a)
          (Omega.And (FiniteRatio.Lt FiniteRatio.zero b)
            (Omega.Exists (fun y : Point a b => Omega.Exists (fun z : Point a b =>
              Omega.And ((R.readout () ⟨a, b⟩ y).Equivalent t)
                (Omega.And
                  ((kernel (group a b).one z).Equivalent (half.mul (FiniteRatio.one.add d)))
                  ((kernel y z).Equivalent (half.mul (FiniteRatio.one.sub d)))))))))))
      (Omega.And (FiniteRatio.Le FiniteRatio.zero t)
        (FiniteRatio.Le (d.mul d) (FiniteRatio.one.sub t)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, value, _⟩ := (h FiniteRatio.one FiniteRatio.zero).2
    ⟨FiniteRatio.le_of_lt FiniteRatio.zero_lt_one, FiniteRatio.le_of_equivalent rfl⟩
  exact zero_ne_one value

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨⟨FiniteRatio.one, FiniteRatio.one⟩, unit, turned, kernel_varies⟩

def source : Registration arena (type_of% @readings_exist_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@readings_exist_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readings_exist_iff) (Realization sig) Unit Unit where
  unitName := .str ``readings_exist_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p y => kernel (group p.1 p.2).one y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AttainableReadings

namespace QuadraticForms

private abbrev Params := Σ _ : FiniteRatio, FiniteRatio

private abbrev sig : Signature :=
  signature Params (fun p => Point p.1 p.2)
    (fun p => Point p.1 p.2 → FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ x => kernel x)
    (fun e => nomatch e)

/-- The kernel is replaced by minus one. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => FiniteRatio.one.neg) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {A : Type} {relation : A → A → Prop} {f : FieldOps A relation}
    (_ : f.Laws) {o : OrderedRingOps A relation} (_ : o.Laws) (_ : Omega.Eq o.ring f.ring)
    {a b : FiniteRatio} (_ : FiniteRatio.Lt FiniteRatio.zero a)
    (_ : FiniteRatio.Lt FiniteRatio.zero b) (n : Omega.Nat) (x : Omega.Nat → Point a b)
    (w : Omega.Nat → A),
    o.le f.ring.zero
      (Omega.quadraticForm f.ring
        (fun i j => f.ratioCast (R.readout () ⟨a, b⟩ (x i) (x j))) w n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have g : (0 : ℤ) ≤ -1 := h Omega.rationalFieldLaws Omega.ratioOrderedLaws rfl
    FiniteRatio.zero_lt_one FiniteRatio.zero_lt_one 1 (fun _ => unit) (fun _ => FiniteRatio.one)
  exact absurd g (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨⟨FiniteRatio.one, FiniteRatio.one⟩, unit, turned, rows_vary⟩

def source : Registration arena (type_of% @quadratic_forms_nonnegative) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_forms_nonnegative, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_forms_nonnegative) (Realization sig) Unit Unit where
  unitName := .str ``quadratic_forms_nonnegative "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => kernel x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings
    definition := none
    coordinates := #[7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "fn", "fn", "arg", "body", "body", "arg",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuadraticForms

end

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.UnitGroupReadings
