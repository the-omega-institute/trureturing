import D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration for the upper-bound clause of Mane v5, Conjecture 6.6. -/

namespace Reg.D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound

open Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound
  (amplitude conjecture_6_6_upper_bound)
open _root_.D5.S3.Zeros.NegativeIndexFibonacciReciprocal (a_eq_zero_of_quotient_lt_remainder)
open _root_.D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation (a F zeta)

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℤ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ k n => amplitude k (F k n)) (fun e => nomatch e)

def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} {n : ℤ} (_hk : 3 ≤ k) (_hn : n < 0),
    R.readout () k n ≤ ((n.natAbs / k : ℕ) : ℝ)

private theorem constant_one_rejected : ¬ arena.Law constantOne := by
  intro h
  have hbad := h (k := 3) (n := -1) (by norm_num) (by norm_num)
  change (1 : ℝ) ≤ (((-1 : ℤ).natAbs / 3 : ℕ) : ℝ) at hbad
  norm_num at hbad

private theorem tribonacci_at_neg_one : F 3 (-1) = 0 := by
  change a 3 2 = 0
  exact a_eq_zero_of_quotient_lt_remainder (k := 3) (h := 0) (r := 2)
    (by decide) (by decide) (by decide)

private theorem amplitude_at_neg_six_pos : 0 < amplitude 3 (F 3 (-6)) := by
  classical
  have hfactor : F 3 (-6) = -X * (X ^ 3 + 2) := by
    have h := _root_.D5.S3.Zeros.NegativeIndexFibonacciFactorization.result
    specialize h 3 (by decide) 2 (by decide) (by decide)
    simpa only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat, pow_zero, mul_one, map_ofNat]
      using h
  have hmap : ((F 3 (-6)).map (Int.castRingHom ℂ)) = -X * (X ^ 3 + 2) := by
    rw [hfactor]
    simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_ofNat]
  have hmap_ne : ((F 3 (-6)).map (Int.castRingHom ℂ)) ≠ 0 := by
    intro h
    rw [hmap] at h
    have hzero := congrArg (fun p : Polynomial ℂ => p.eval 1) h
    norm_num [eval_pow] at hzero
  have hp : F 3 (-6) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mp hmap_ne
  rw [amplitude, ite_eq_right hp, zeta]
  let values : Set ℝ := (fun z : ℂ => ‖z‖ ^ 3) ''
    {z | z ≠ 0 ∧ ((F 3 (-6)).map (Int.castRingHom ℂ)).eval z = 0}
  change 0 < sSup values
  have hroots := Polynomial.finite_setOfPred_isRoot hmap_ne
  have hfinite : values.Finite := (hroots.subset (fun _ hz => hz.2)).image _
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : ℂ) (by decide : 0 < (3 : ℕ))
  have hz_ne : z ≠ 0 := by
    intro hzero
    norm_num [hzero] at hz
  have hroot : ((F 3 (-6)).map (Int.castRingHom ℂ)).eval z = 0 := by
    rw [hmap]
    norm_num [eval_pow, hz]
  exact (pow_pos (norm_pos_iff.mpr hz_ne) 3).trans_le
    (le_csSup hfinite.bddAbove ⟨z, ⟨hz_ne, hroot⟩, rfl⟩)

private theorem amplitude_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨3, -1, -6, ?_⟩
  change amplitude 3 (F 3 (-1)) ≠ amplitude 3 (F 3 (-6))
  rw [tribonacci_at_neg_one]
  have hzero : amplitude 3 0 = 0 := by simp [amplitude]
  rw [hzero]
  exact ne_of_lt amplitude_at_neg_six_pos

def source_registration : Registration arena (type_of% @conjecture_6_6_upper_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture_6_6_upper_bound, constantOne, constant_one_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantOne constant_one_rejected
  dependence := amplitude_dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@conjecture_6_6_upper_bound) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound.unit
  realizationName := ``source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k n => amplitude k (F k n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Descend through k, n and their hypotheses to the left operand of ≤.
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound
