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

private abbrev Q := ULift.{u} ℚ
private def sample (a b : ℚ) : (Σ K : Type u, Σ _ : Field K, Σ _ : K, K) := ⟨Q, inferInstance, ⟨a⟩, ⟨b⟩⟩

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

private theorem neg_one_ne : (-1 : unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)) ≠ 1 := by
  intro h
  have h1 := congrArg (fun w : unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩) =>
    ((w : QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩).re).down) h
  norm_num [Unitary.coe_neg] at h1

private theorem sample_surjective : Function.Surjective (cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩) :=
  (cayley_surjective_iff _ _).mpr (.inl (by
    intro h
    have := congrArg ULift.down h
    simp [discr_def] at this))

namespace Kernel

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ K : Type u, Σ _ : Field K, Σ _ : K, K)
  (fun p => letI := p.2.1; (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)) (fun p => letI := p.2.1; Subgroup (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ)

def actual : Realization signature.{u} := realize signature
  (fun _ p x => letI := p.2.1; (x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)).ker) (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature
  (fun _ p _ => letI := p.2.1; (⊤ : Subgroup (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [Field K] {a b : K} (z : (QuadraticAlgebra K a b)ˣ),
    z ∈ (R.readout () ⟨K, inferInstance, a, b⟩ (cayley a b) : Subgroup (QuadraticAlgebra K a b)ˣ) ↔
      z ∈ scalars a b ∨ ((2 : K) = 0 ∧ b = 0)

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  rcases (h (K := Q.{u}) omegaUnit).mp trivial with h1 | h1
  · exact omegaUnit_not_scalar h1
  · exact two_ne h1.1

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨sample (-1) 0, cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩, (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ →* unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)), ?_⟩
  intro h
  have h1 : (cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩).ker = (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ →* unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)).ker := h
  have h2 : omegaUnit.{u} ∈ (cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩).ker := by
    rw [h1]
    rfl
  rcases (mem_ker_cayley_iff _).mp h2 with h3 | h3
  · exact omegaUnit_not_scalar h3
  · exact two_ne h3.1

def family : Registration arena.{u} (type_of% @mem_ker_cayley_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_ker_cayley_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.mem_ker_cayley_iff.{u})
    (type_of% (realize signature.{u} (fun _ p x => letI := p.2.1; (x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)).ker) (fun e => nomatch e))) Unit Unit := {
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
  readout := some (realize signature.{u} (fun _ p x => letI := p.2.1; (x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)).ker) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Kernel

namespace Range

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ K : Type u, Σ _ : Field K, Σ _ : K, K)
  (fun p => letI := p.2.1; (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)) (fun p => letI := p.2.1; Subgroup (unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)))

def actual : Realization signature.{u} := realize signature
  (fun _ p x => letI := p.2.1; (x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)).range) (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature
  (fun _ p _ => letI := p.2.1; (⊤ : Subgroup (unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)))) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [Field K] (a b : K) (w : unitary (QuadraticAlgebra K a b)),
    w ∈ (R.readout () ⟨K, inferInstance, a, b⟩ (cayley a b) : Subgroup (unitary (QuadraticAlgebra K a b))) ↔
      IsUnit (1 + (w : QuadraticAlgebra K a b)) ∨
        (w = -1 ∧ (discr a b ≠ 0 ∨ (2 : K) = 0))

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  rcases (h (K := Q.{u}) ⟨0⟩ ⟨0⟩ (-1)).mp trivial with h2 | ⟨_, h2 | h2⟩
  · apply not_isUnit_zero (M₀ := QuadraticAlgebra Q.{u} ⟨0⟩ ⟨0⟩)
    rwa [Unitary.coe_neg, OneMemClass.coe_one, add_neg_cancel] at h2
  · apply h2
    change discr (0 : Q.{u}) 0 = 0
    simp [discr_def]
  · exact two_ne h2

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨sample (-1) 0, cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩, (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ →* unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)), ?_⟩
  intro h
  have h1 : (cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩).range = (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ →* unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)).range := h
  have h2 : (-1 : unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)) ∈ (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ →* unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)).range := by
    rw [← h1]
    exact sample_surjective _
  obtain ⟨_, h3⟩ := h2
  exact neg_one_ne h3.symm

def family : Registration arena.{u} (type_of% @mem_range_cayley_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_range_cayley_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.mem_range_cayley_iff.{u})
    (type_of% (realize signature.{u} (fun _ p x => letI := p.2.1; (x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)).range) (fun e => nomatch e))) Unit Unit := {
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
  readout := some (realize signature.{u} (fun _ p x => letI := p.2.1; (x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)).range) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Range

namespace ScalarKernel

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ K : Type u, Σ _ : Field K, Σ _ : K, K)
  (fun p => letI := p.2.1; (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)) (fun p => letI := p.2.1; Subgroup (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ)

def actual : Realization signature.{u} := realize signature
  (fun _ p x => letI := p.2.1; (x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)).ker) (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature
  (fun _ p _ => letI := p.2.1; (⊤ : Subgroup (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [Field K] (a b : K),
    (R.readout () ⟨K, inferInstance, a, b⟩ (cayley a b) : Subgroup (QuadraticAlgebra K a b)ˣ) = scalars a b ↔
      ¬ ((2 : K) = 0 ∧ b = 0)

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have h1 : (⊤ : Subgroup (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ) = scalars (K := Q.{u}) ⟨-1⟩ ⟨0⟩ :=
    (h (K := Q.{u}) ⟨-1⟩ ⟨0⟩).mpr fun h => two_ne h.1
  exact omegaUnit_not_scalar (h1 ▸ Subgroup.mem_top omegaUnit)

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨sample (-1) 0, cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩, (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ →* unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)), ?_⟩
  intro h
  have h1 : (cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩).ker = (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ →* unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)).ker := h
  have h2 : omegaUnit.{u} ∈ (cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩).ker := by
    rw [h1]
    rfl
  rcases (mem_ker_cayley_iff _).mp h2 with h3 | h3
  · exact omegaUnit_not_scalar h3
  · exact two_ne h3.1

def family : Registration arena.{u} (type_of% @cayley_ker_eq_scalars_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cayley_ker_eq_scalars_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.cayley_ker_eq_scalars_iff.{u})
    (type_of% (realize signature.{u} (fun _ p x => letI := p.2.1; (x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)).ker) (fun e => nomatch e))) Unit Unit := {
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
  readout := some (realize signature.{u} (fun _ p x => letI := p.2.1; (x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)).ker) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,2,3]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end ScalarKernel

namespace Surjective

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ K : Type u, Σ _ : Field K, Σ _ : K, K)
  (fun p => letI := p.2.1; (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)) (fun p => letI := p.2.1; (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ → unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2))

def actual : Realization signature.{u} := realize signature
  (fun _ p x => letI := p.2.1; ⇑(x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2))) (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature
  (fun _ p _ => letI := p.2.1; (1 : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ → unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2))) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [Field K] (a b : K),
    Function.Surjective (R.readout () ⟨K, inferInstance, a, b⟩ (cayley a b)) ↔
      discr a b ≠ 0 ∨ ((2 : K) = 0 ∧ ¬ IsSquare a)

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have h1 : Function.Surjective (fun _ : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ => (1 : unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩))) :=
    (h (K := Q.{u}) ⟨-1⟩ ⟨0⟩).mpr ((cayley_surjective_iff _ _).mp sample_surjective)
  obtain ⟨_, h2⟩ := h1 (-1)
  exact neg_one_ne h2.symm

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨sample (-1) 0, cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩, (1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ →* unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)), ?_⟩
  intro h
  have h1 : ⇑(cayley (K := Q.{u}) ⟨-1⟩ ⟨0⟩) = ⇑(1 : (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)ˣ →* unitary (QuadraticAlgebra Q.{u} ⟨-1⟩ ⟨0⟩)) := h
  obtain ⟨z, h2⟩ := sample_surjective (-1)
  exact neg_one_ne (h2.symm.trans (congrFun h1 z))

def family : Registration arena.{u} (type_of% @cayley_surjective_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cayley_surjective_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.cayley_surjective_iff.{u})
    (type_of% (realize signature.{u} (fun _ p x => letI := p.2.1; ⇑(x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2))) (fun e => nomatch e))) Unit Unit := {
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
  readout := some (realize signature.{u} (fun _ p x => letI := p.2.1; ⇑(x : (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ →* unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,2,3]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Surjective

namespace Quotient

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ K : Type u, Σ _ : Field K, Σ _ : K, K)
  (fun p => letI := p.2.1; (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2)ˣ) (fun p => letI := p.2.1; unitary (QuadraticAlgebra p.1 p.2.2.1 p.2.2.2))

def actual : Realization signature.{u} := realize signature
  (fun _ p x => letI := p.2.1; cayley p.2.2.1 p.2.2.2 x) (fun e => nomatch e)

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

def family : Registration arena.{u} (type_of% @cayley_quotient_equiv.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cayley_quotient_equiv.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Algebra.QuadraticCayleyTorus.cayley_quotient_equiv.{u})
    (type_of% (realize signature.{u} (fun _ p x => letI := p.2.1; cayley p.2.2.1 p.2.2.2 x) (fun e => nomatch e))) Unit Unit := {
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
  readout := some (realize signature.{u} (fun _ p x => letI := p.2.1; cayley p.2.2.1 p.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticCayleyTorus
    definition := none
    coordinates := #[0,2,3]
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
