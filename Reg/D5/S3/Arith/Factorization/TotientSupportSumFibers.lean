import D5.S3.Arith.Factorization.TotientSupportSumFibers
import D5.S3.Arith.Density.DyadicPrimeAbundance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Factorization.TotientSupportSumFibers

open _root_.D5.S3.Arith.Factorization.TotientSupportSumFibers
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace LargeFiber

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ W => W.card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {B m K : ℕ} (_hm : 3 ≤ m) (_hB : 0 < B)
    (_hBs : B.primeFactors ⊆ Nat.primesLE m)
    (_hcount : (2*m)^2 * K ≤ 2^(upperPrimes m).card),
    ∃ s : ℕ, s < (2*m)^2 ∧ ∃ W : Finset ℕ, K ≤ R.readout () () W ∧
      ∀ n ∈ W, 4 ≤ n ∧ ¬ n.Prime ∧ n.totient = commonTotient B m ∧ supportSum n = s

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨j, hj, hpos, hdensity⟩ :=
    _root_.D5.S3.Arith.Density.DyadicPrimeAbundance.exists_large_dyadicPrimes 4
  let m := 2^(j-1)
  have hm : 3 ≤ m := by
    dsimp [m]
    exact (by omega : 3 ≤ j - 1).trans Nat.lt_two_pow_self.le
  have htwo : 2*m = 2^j := by
    dsimp [m]
    have hj' : j = (j-1)+1 := by omega
    conv_rhs => rw [hj']
    rw [pow_succ, mul_comm]
  have hd : 3*j ≤ (upperPrimes m).card := by
    unfold upperPrimes
    simpa only [htwo, m, _root_.D5.S3.Arith.Density.DyadicPrimeAbundance.dyadicPrimes] using hdensity
  have hcount : (2*m)^2 * 1 ≤ 2^(upperPrimes m).card := by
    rw [mul_one, htwo, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsupport : (1 : ℕ).primeFactors ⊆ Nat.primesLE m := by simp
  obtain ⟨s, hs, W, hW, hw⟩ := h (B := 1) (m := m) (K := 1) hm (by decide) hsupport hcount
  change 1 ≤ 0 at hW
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), ∅, {1}, ?_⟩
  change (∅ : Finset ℕ).card ≠ ({1} : Finset ℕ).card
  decide

def family : Registration arena (type_of% @exists_large_fiber) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_large_fiber, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_large_fiber) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``exists_large_fiber "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ W => W.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Factorization.TotientSupportSumFibers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LargeFiber

namespace CommonTotient

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ m B => commonTotient B m) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {B m : ℕ}, B ≤ R.readout () m B

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h (B := 1) (m := 0)
  change 1 ≤ 0 at hh
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 0, 1, ?_⟩
  change commonTotient 0 0 ≠ commonTotient 1 0
  decide

def family : Registration arena (type_of% @le_commonTotient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@le_commonTotient, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@le_commonTotient) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``le_commonTotient "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m B => commonTotient B m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Factorization.TotientSupportSumFibers
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CommonTotient

end
end Reg.D5.S3.Arith.Factorization.TotientSupportSumFibers
