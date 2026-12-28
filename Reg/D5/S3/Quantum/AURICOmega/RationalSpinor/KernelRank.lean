import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank
import Reg.Support.UniverseSingleReadout

/-! The observation is the number of rational coordinates that is compared with the rank. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank
open Omega (PythSpinor)
open Omega.KernelRank (FactorsThrough)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZeroNat (n : Omega.Nat) : Bool :=
  Omega.Nat.rec true (fun _ _ => false) n

namespace Signed

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Omega.Nat) (fun _ => Omega.Nat)

def actual : Realization signature :=
  realize signature (fun _ _ x => x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => Omega.Nat.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ m : Omega.Nat,
    Omega.Iff (FactorsThrough PythSpinor.kappa_spin m)
      (Omega.Nat.le Omega.KernelRank.five (R.readout () () m))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (Omega.Nat.not_succ_le_zero _ ((h Omega.KernelRank.five).mp
    ((signed_fidelity_rank_five Omega.KernelRank.five).mpr (Omega.Nat.le_refl _)))).elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Omega.Nat.zero.succ, Omega.Nat.zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZeroNat h)

def family : Registration arena (type_of% @signed_fidelity_rank_five) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_fidelity_rank_five, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_fidelity_rank_five) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank.Signed.signed_fidelity_rank_five
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank.Signed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Signed

namespace Projective

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Omega.Nat) (fun _ => Omega.Nat)

def actual : Realization signature :=
  realize signature (fun _ _ x => x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => Omega.Nat.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ m : Omega.Nat,
    Omega.Iff (FactorsThrough Omega.Ternion.ProjTernion.kappa m)
      (Omega.Nat.le Omega.KernelRank.ten (R.readout () () m))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (Omega.Nat.not_succ_le_zero _ ((h Omega.KernelRank.ten).mp
    ((projective_fidelity_rank_ten Omega.KernelRank.ten).mpr (Omega.Nat.le_refl _)))).elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Omega.Nat.zero.succ, Omega.Nat.zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZeroNat h)

def family : Registration arena (type_of% @projective_fidelity_rank_ten) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projective_fidelity_rank_ten, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projective_fidelity_rank_ten) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank.Projective.projective_fidelity_rank_ten
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank.Projective.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Projective

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank
