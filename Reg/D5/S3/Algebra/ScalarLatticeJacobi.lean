import D5.S3.Algebra.ScalarLatticeJacobi
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Ring.ULift
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.ScalarLatticeJacobi

open _root_.D5.S3.Algebra.ScalarLatticeJacobi
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev signature : Signature where
  Params := Σ K : Type u, CommRing K
  State p := @Finsupp (ℤ × ℤ) p.1 p.2.toZero
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := @AddMonoidAlgebra p.1 (ℤ × ℤ × ℤ) p.2.toSemiring
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p b => @jacobiLaurent p.1 p.2 b) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ p _ => by letI := p.2; exact (0 : AddMonoidAlgebra p.1 (ℤ × ℤ × ℤ)))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [ring : CommRing K] [IsDomain K] [CharZero K]
    (b : (ℤ × ℤ) →₀ K), (∀ i j, b (i, j) = -b (j, i)) →
    (R.readout () ⟨K, ring⟩ b = 0 ↔ b = 0)

private def sample : (ℤ × ℤ) →₀ ULift.{u} ℤ :=
  Finsupp.single (0, 1) 1 - Finsupp.single (1, 0) 1

private theorem sample_anti (i j : ℤ) : sample.{u} (i, j) = -sample.{u} (j, i) := by
  have h₀ : ((0, 1) : ℤ × ℤ) = (i, j) ↔ (1, 0) = (j, i) := by simp [and_comm]
  have h₁ : ((1, 0) : ℤ × ℤ) = (i, j) ↔ (0, 1) = (j, i) := by simp [and_comm]
  simp only [sample, Finsupp.sub_apply, Finsupp.single_apply, neg_sub, h₀, h₁]

private theorem sample_ne_zero : sample.{u} ≠ 0 := by
  intro h
  have hv := congrArg (fun b : (ℤ × ℤ) →₀ ULift.{u} ℤ => (b (0, 1)).down) h
  norm_num [sample, Finsupp.sub_apply, Finsupp.single_apply, ULift.sub_down] at hv

private instance sample_domain : IsDomain (ULift.{u} ℤ) :=
  (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toMulEquiv.isDomain ℤ

private instance sample_charZero : CharZero (ULift.{u} ℤ) where
  cast_injective := by
    intro n m h
    simpa only [ULift.down_natCast, Nat.cast_inj] using congrArg ULift.down h

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  exact sample_ne_zero ((h sample sample_anti).mp rfl)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℤ, inferInstance⟩, sample, 0, ?_⟩
  change jacobiLaurent sample.{u} ≠ jacobiLaurent (0 : (ℤ × ℤ) →₀ ULift.{u} ℤ)
  have hz : jacobiLaurent (0 : (ℤ × ℤ) →₀ ULift.{u} ℤ) = 0 :=
    (jacobiLaurent_eq_zero_iff 0 (by simp)).mpr rfl
  rw [hz]
  exact fun h => sample_ne_zero ((jacobiLaurent_eq_zero_iff _ sample_anti).mp h)

def source : Registration arena.{u} (type_of% @jacobiLaurent_eq_zero_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨jacobiLaurent_eq_zero_iff, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jacobiLaurent_eq_zero_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Algebra.ScalarLatticeJacobi.jacobiLaurent_eq_zero_iff.__information_unit
  realizationName := `Reg.D5.S3.Algebra.ScalarLatticeJacobi.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p b => @jacobiLaurent p.1 p.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.ScalarLatticeJacobi
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Algebra.ScalarLatticeJacobi
