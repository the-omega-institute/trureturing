import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Algebra.QuadraticCayleyTorus
import Reg.Support.DependentFamily
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Algebra.QuadraticCayleyTorus
open _root_.D5.S3.Algebra.QuadraticCayleyTorus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open QuadraticAlgebra
universe u

structure Parameters where
  K : Type u
  field : Field K
  a : K
  b : K

attribute [instance] Parameters.field

/-- One algebra coordinate is fixed and the other is the observed state. -/
structure Coefficient where
  K : Type u
  field : Field K
  c : K

attribute [instance] Coefficient.field

private abbrev Q := ULift.{u} ℚ
private def sample (a b : ℚ) : Parameters.{u} := ⟨Q, inferInstance, ⟨a⟩, ⟨b⟩⟩

private theorem two_ne : (2 : Q.{u}) ≠ 0 := by
  intro h
  have := congrArg ULift.down h
  norm_num [ULift.down_ofNat] at this

private def omegaUnit : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private theorem omegaUnit_not_scalar : omegaUnit.{u} ∉ scalars (K := Q.{u}) ⟨-1⟩ ⟨0⟩ := by
  intro h
  have h' := (mem_ker_cayley_iff omegaUnit.{u}).mpr (.inl h)
  have h1 : cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩ omegaUnit = 1 := h'
  have h2 := congrArg (fun w : unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩) =>
    (w : QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩).re) h1
  have h3 := congrArg ULift.down h2
  simp [cayley, omegaUnit] at h3
  norm_num at h3

namespace Kernel

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature Parameters.{u}
  (fun p => (QuadraticAlgebra p.K p.a p.b)ˣ) (fun _ => Prop)

def actual : Realization signature.{u} := realize signature
  (fun _ p x => x ∈ (cayley p.a p.b).ker) (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature
  (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [Field K] {a b : K} (z : (QuadraticAlgebra K a b)ˣ),
    R.readout () ⟨K, inferInstance, a, b⟩ z ↔ z ∈ scalars a b ∨ ((2 : K) = 0 ∧ b = 0)

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact (h (K := Q.{u}) (a := ⟨-1⟩) (b := ⟨0⟩) 1).mpr (.inl (one_mem _))

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨sample (-1) 0, (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ), omegaUnit, ?_⟩
  intro h
  have h1 : omegaUnit.{u} ∈ (cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩).ker := cast h (one_mem _)
  rcases (mem_ker_cayley_iff _).mp h1 with h2 | h2
  · exact omegaUnit_not_scalar h2
  · exact two_ne h2.1

def family : Registration arena.{u} (arena.{u}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_ker_cayley_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.mem_ker_cayley_iff.{u})
    (type_of% (realize signature.{u} (fun _ p x => x ∈ (cayley p.a p.b).ker) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.Kernel.mem_ker_cayley_iff
  realizationName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.Kernel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => x ∈ (cayley p.a p.b).ker) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Kernel

namespace Range

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature Parameters.{u}
  (fun p => unitary (QuadraticAlgebra p.K p.a p.b)) (fun _ => Prop)

def actual : Realization signature.{u} := realize signature
  (fun _ p x => x ∈ (cayley p.a p.b).range) (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature
  (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [Field K] (a b : K) (w : unitary (QuadraticAlgebra K a b)),
    R.readout () ⟨K, inferInstance, a, b⟩ w ↔ IsUnit (1 + (w : QuadraticAlgebra K a b)) ∨
      (w = -1 ∧ (discr a b ≠ 0 ∨ (2 : K) = 0))

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact (h (K := Q.{u}) ⟨0⟩ ⟨0⟩ 1).mpr ((mem_range_cayley_iff _ _ _).mp (one_mem _))

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨sample 0 0, (1 : unitary (QuadraticAlgebra Q.{u} ⟨0⟩ ⟨0⟩)),
    (-1 : unitary (QuadraticAlgebra Q.{u} ⟨0⟩ ⟨0⟩)), ?_⟩
  intro h
  have h1 : (-1 : unitary (QuadraticAlgebra Q.{u} ⟨0⟩ ⟨0⟩)) ∈
      (cayley (K := Q.{u}) ⟨0⟩ ⟨0⟩).range := cast h (one_mem _)
  rcases (mem_range_cayley_iff _ _ _).mp h1 with h2 | ⟨_, h2 | h2⟩
  · apply not_isUnit_zero (M₀ := QuadraticAlgebra Q.{u} ⟨0⟩ ⟨0⟩)
    rwa [Unitary.coe_neg, OneMemClass.coe_one, add_neg_cancel] at h2
  · apply h2
    change discr (0 : Q.{u}) 0 = 0
    simp [discr_def]
  · exact two_ne h2

def family : Registration arena.{u} (arena.{u}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_range_cayley_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.mem_range_cayley_iff.{u})
    (type_of% (realize signature.{u} (fun _ p x => x ∈ (cayley p.a p.b).range) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.Range.mem_range_cayley_iff
  realizationName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.Range.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => x ∈ (cayley p.a p.b).range) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Range

namespace ScalarKernel

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature Coefficient.{u}
  (fun p => p.K) (fun _ => Prop)

def actual : Realization signature.{u} := realize signature
  (fun _ p x => (cayley p.c x).ker = scalars p.c x) (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature
  (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [Field K] (a b : K),
    R.readout () ⟨K, inferInstance, a⟩ b ↔ ¬ ((2 : K) = 0 ∧ b = 0)

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact (h (K := Q.{u}) 0 0).mpr fun h => two_ne h.1

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨ULift.{u} (ZMod 2), inferInstance, 1⟩, (0 : ULift.{u} (ZMod 2)),
    (1 : ULift.{u} (ZMod 2)), ?_⟩
  intro h
  have h1 : (cayley (1 : ULift.{u} (ZMod 2)) 0).ker = scalars 1 0 :=
    cast h.symm ((cayley_ker_eq_scalars_iff _ _).mpr fun h => one_ne_zero h.2)
  exact (cayley_ker_eq_scalars_iff _ _).mp h1 ⟨by rfl, rfl⟩

def family : Registration arena.{u} (arena.{u}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cayley_ker_eq_scalars_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.cayley_ker_eq_scalars_iff.{u})
    (type_of% (realize signature.{u} (fun _ p x => (cayley p.c x).ker = scalars p.c x) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.ScalarKernel.cayley_ker_eq_scalars_iff
  realizationName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.ScalarKernel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => (cayley p.c x).ker = scalars p.c x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,1,2]
    readouts := #[{
      path := #["body","body","body","body","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end ScalarKernel

namespace Surjective

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature Coefficient.{u}
  (fun p => p.K) (fun _ => Prop)

def actual : Realization signature.{u} := realize signature
  (fun _ p x => Function.Surjective (cayley p.c x)) (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature
  (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [Field K] (a b : K),
    R.readout () ⟨K, inferInstance, a⟩ b ↔ discr a b ≠ 0 ∨ ((2 : K) = 0 ∧ ¬ IsSquare a)

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact (h (K := Q.{u}) 0 1).mpr (.inl (by simp [discr_def]))

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 0⟩, (1 : Q.{u}), (0 : Q.{u}), ?_⟩
  intro h
  have h1 : Function.Surjective (cayley (0 : Q.{u}) 0) :=
    cast h ((cayley_surjective_iff _ _).mpr (.inl (by simp [discr_def])))
  rcases (cayley_surjective_iff _ _).mp h1 with h2 | h2
  · exact h2 (by simp [discr_def])
  · exact two_ne h2.1

def family : Registration arena.{u} (arena.{u}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cayley_surjective_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.cayley_surjective_iff.{u})
    (type_of% (realize signature.{u} (fun _ p x => Function.Surjective (cayley p.c x)) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.Surjective.cayley_surjective_iff
  realizationName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.Surjective.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => Function.Surjective (cayley p.c x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,1,2]
    readouts := #[{
      path := #["body","body","body","body","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Surjective

namespace Quotient

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature Parameters.{u}
  (fun p => (QuadraticAlgebra p.K p.a p.b)ˣ) (fun p => unitary (QuadraticAlgebra p.K p.a p.b))

def actual : Realization signature.{u} := realize signature
  (fun _ p x => cayley p.a p.b x) (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature
  (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [Field K] {a b : K} (_ : discr a b ≠ 0),
    ∃ e : (QuadraticAlgebra K a b)ˣ ⧸ scalars a b ≃* unitary (QuadraticAlgebra K a b),
      (∀ z : (QuadraticAlgebra K a b)ˣ,
        e (QuotientGroup.mk z) = R.readout () ⟨K, inferInstance, a, b⟩ z ∧
        (e (QuotientGroup.mk z) : QuadraticAlgebra K a b) =
          (z : QuadraticAlgebra K a b).norm⁻¹ • ((z : QuadraticAlgebra K a b) * z)) ∧
      (∀ w : unitary (QuadraticAlgebra K a b), (w : QuadraticAlgebra K a b) ≠ -1 →
        ∃ u : (QuadraticAlgebra K a b)ˣ, (u : QuadraticAlgebra K a b) = 1 + w ∧
          e.symm w = QuotientGroup.mk u) ∧
      ∃ u : (QuadraticAlgebra K a b)ˣ, (u : QuadraticAlgebra K a b) = ω - star ω ∧
        e.symm (-1) = QuotientGroup.mk u

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨e, he, _⟩ := h (K := Q.{u}) (a := ⟨-1⟩) (b := ⟨0⟩) (by
    intro h
    have := congrArg ULift.down h
    simp [discr_def] at this)
  have h1 := (he omegaUnit).1
  have h2 : (QuotientGroup.mk omegaUnit.{u} :
      (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ ⧸ scalars (K := Q.{u}) ⟨-1⟩ ⟨0⟩) = 1 :=
    e.injective (h1.trans (map_one e).symm)
  exact omegaUnit_not_scalar ((QuotientGroup.eq_one_iff _).mp h2)

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨sample (-1) 0, (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ), omegaUnit, ?_⟩
  intro h
  have h1 : cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩ omegaUnit = 1 := h.symm.trans (map_one _)
  rcases (mem_ker_cayley_iff _).mp h1 with h2 | h2
  · exact omegaUnit_not_scalar h2
  · exact two_ne h2.1

def family : Registration arena.{u} (arena.{u}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cayley_quotient_equiv.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.cayley_quotient_equiv.{u})
    (type_of% (realize signature.{u} (fun _ p x => cayley p.a p.b x) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.Quotient.cayley_quotient_equiv
  realizationName := `Reg.D5.S3.Algebra.QuadraticCayleyTorus.Quotient.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => cayley p.a p.b x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","arg","body","fn","arg","body","fn","arg","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Quotient

end Reg.D5.S3.Algebra.QuadraticCayleyTorus
