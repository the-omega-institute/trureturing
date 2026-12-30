import D5.S3.Geometry.AngularReadouts.SignedCosineRigidity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact-source registrations for the signed-cosine criterion and dependent rigidity. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.SignedCosineRigidity

open _root_.D5.S3.Geometry.AngularReadouts.SignedCosineRigidity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
universe u v
noncomputable section

private abbrev SpaceOne := EuclideanSpace ℝ (ULift.{u} Unit)

private def liftOne : SpaceOne.{u} := EuclideanSpace.basisFun (ULift.{u} Unit) ℝ default

private theorem liftOne_norm : ‖liftOne.{u}‖ = 1 :=
  (EuclideanSpace.basisFun (ULift.{u} Unit) ℝ).norm_eq_one default

private theorem liftOne_ne : liftOne.{u} ≠ 0 := by
  intro h
  have ee := liftOne_norm.{u}
  rw [h, norm_zero] at ee
  exact zero_ne_one ee

namespace Criterion

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig := realize sig (fun _ _ x => x) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {I : Type v} [Fintype I] [DecidableEq I] (x : I → E) (q : E) (_ : q ≠ 0) (c : ℝ),
    ((∀ s : Finset I, signedSum x s ≠ 0 → squaredCosine q (signedSum x s) = c) ↔
      ∀ s : Finset I, s.card ≤ 2 → signedSum x s ≠ 0 → squaredCosine q (signedSum x s) = c) ∧
    ((∀ s : Finset I, signedSum x s ≠ 0 → squaredCosine q (signedSum x s) = c) ↔
      (∀ i j, i ≠ j → deviation q c (x i) (x j) = 0) ∧
      ∑ i, deviation q (R.readout () () c) (x i) (x i) = 0)

private theorem signed_singleton :
    ∀ s : Finset (ULift.{v} Unit),
      signedSum (fun _ => liftOne.{u}) s ≠ 0 →
        squaredCosine liftOne.{u} (signedSum (fun _ => liftOne.{u}) s) = 1 := by
  intro s _
  rw [signedSum, Fintype.sum_unique]
  split <;> simp [squaredCosine, liftOne_norm]

private theorem bad : ¬ arena.{u,v}.Law erased := by
  intro h
  have hi := (h (fun _ : ULift.{v} Unit => liftOne.{u}) liftOne liftOne_ne 1).2.mp signed_singleton
  have hs := hi.2
  rw [Fintype.sum_unique] at hs
  change deviation liftOne 0 liftOne liftOne = 0 at hs
  have e : deviation liftOne.{u} 0 liftOne liftOne = 1 := by
    simp [deviation, liftOne_norm]
  rw [e] at hs
  exact one_ne_zero hs

def source : Registration arena.{u,v} (type_of% @signed_cosine_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_cosine_iff.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_cosine_iff.{u,v}) (Realization sig) Unit Unit where
  unitName := .str ``signed_cosine_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.SignedCosineRigidity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion


namespace Dependent

private abbrev sig := signature (Type u) id id

private def actual : Realization sig.{u} := realize sig (fun _ _ x => x) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ x => Classical.choice ⟨x⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {I : Type v} [Fintype I] [DecidableEq I] (x : I → E) (_ : ∀ i, x i ≠ 0)
      (q : E) (_ : q ≠ 0) (_ : ¬ LinearIndependent ℝ x),
      CommonAngle x (R.readout () E q) ↔ OnOneLine x ∨ ∀ i, ⟪q, x i⟫ = 0

private abbrev SpaceThree := EuclideanSpace ℝ (ULift.{u} (Fin 3))

private abbrev exampleBasis : OrthonormalBasis (ULift.{u} (Fin 3)) ℝ SpaceThree.{u} :=
  EuclideanSpace.basisFun (ULift.{u} (Fin 3)) ℝ

private theorem example_ne_zero (i : ULift.{u} (Fin 3)) : exampleBasis.{u} i ≠ 0 := by
  intro h
  have e := exampleBasis.{u}.norm_eq_one i
  rw [h, norm_zero] at e
  exact zero_ne_one e

private def exampleRows (i : ULift.{v} (Fin 3)) : SpaceThree.{u} :=
  exampleBasis.{u} (if i.down = 2 then ⟨1⟩ else ⟨0⟩)

private theorem example_nonzero (i : ULift.{v} (Fin 3)) : exampleRows.{u,v} i ≠ 0 :=
  example_ne_zero _

private theorem example_dep : ¬ LinearIndependent ℝ exampleRows.{u,v} := by
  intro h
  have e : (⟨0⟩ : ULift.{v} (Fin 3)) = ⟨1⟩ := h.injective (by rfl)
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg ULift.down e)

private theorem example_not_line : ¬ OnOneLine exampleRows.{u,v} := by
  rintro ⟨y, hy, hall⟩
  obtain ⟨a, ha⟩ := hall ⟨0⟩
  obtain ⟨b, hb⟩ := hall ⟨2⟩
  have aNe : a ≠ 0 := by intro h; exact example_nonzero ⟨0⟩ (by rw [ha, h, zero_smul])
  have bNe : b ≠ 0 := by intro h; exact example_nonzero ⟨2⟩ (by rw [hb, h, zero_smul])
  have h : ⟪exampleRows.{u,v} ⟨0⟩, exampleRows.{u,v} ⟨2⟩⟫ = 0 :=
    exampleBasis.{u}.inner_eq_zero (by decide : (⟨0⟩ : ULift.{u} (Fin 3)) ≠ ⟨1⟩)
  rw [ha, hb, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  exact mul_ne_zero aNe (mul_ne_zero bNe (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))) h

private theorem bad : ¬ arena.{u,v}.Law erased.{u} := by
  intro law
  let q₀ := exampleBasis.{u} ⟨2⟩
  let q₁ := exampleBasis.{u} ⟨0⟩
  have ortho (i : ULift.{v} (Fin 3)) : ⟪q₀, exampleRows.{u,v} i⟫ = 0 := by
    unfold exampleRows
    split
    · exact exampleBasis.{u}.inner_eq_zero (by decide)
    · exact exampleBasis.{u}.inner_eq_zero (by decide)
  have first := (law exampleRows.{u,v} example_nonzero q₀ (example_ne_zero _) example_dep).mpr
    (Or.inr ortho)
  have second : CommonAngle exampleRows.{u,v} (erased.{u}.readout () SpaceThree.{u} q₁) := first
  have h := (law exampleRows.{u,v} example_nonzero q₁ (example_ne_zero _) example_dep).mp second
  rcases h with h | h
  · exact example_not_line h
  · have h' := h ⟨0⟩
    change ⟪q₁, q₁⟫ = 0 at h'
    rw [real_inner_self_eq_norm_sq, exampleBasis.{u}.norm_eq_one] at h'
    norm_num at h'

def source : Registration arena.{u,v} (type_of% @dependent_common_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dependent_common_iff.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨SpaceOne.{u}, liftOne.{u}, (0 : SpaceOne.{u}), ?_⟩
    exact liftOne_ne.{u}

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dependent_common_iff.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``dependent_common_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.SignedCosineRigidity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dependent

end
end Reg.D5.S3.Geometry.AngularReadouts.SignedCosineRigidity
