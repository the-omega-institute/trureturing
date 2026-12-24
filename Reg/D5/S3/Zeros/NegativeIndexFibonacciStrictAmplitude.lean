import D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration for Mane v5, Conjecture 8.8. -/

namespace Reg.D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude

open Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound (amplitude)
open _root_.D5.S3.Zeros.NegativeIndexFibonacciReciprocal (a_eq_zero_of_quotient_lt_remainder)
open _root_.D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude (conjecture_8_8)
open _root_.D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation (a F zeta)

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-- The source audit packs the fixed pair `(k, r)` as a sigma with constant second type. -/
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ kr q => amplitude kr.1 (F kr.1 (1 - (q : ℤ) * kr.1 - kr.2)))
    (fun e => nomatch e)

def constantTen : Realization signature :=
  realize signature (fun _ _ _ => 10) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k q r : ℕ} (_hk : 3 ≤ k) (_hr : 1 ≤ r) (_hrk : r < k)
    (_hq : k + r + 1 < q), R.readout () ⟨k, r⟩ q < (q : ℝ) / r

private theorem constant_ten_rejected : ¬ arena.Law constantTen := by
  intro h
  have hbad := h (k := 3) (q := 6) (r := 1) (by decide) (by decide) (by decide) (by decide)
  have hread : constantTen.readout () ⟨3, 1⟩ 6 = (10 : ℝ) := rfl
  rw [hread] at hbad
  norm_num at hbad

private theorem tribonacci_at_zero : F 3 0 = 0 := by
  change a 3 1 = 0
  exact a_eq_zero_of_quotient_lt_remainder (k := 3) (h := 0) (r := 1)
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
  refine ⟨⟨3, 1⟩, 0, 2, ?_⟩
  change amplitude 3 (F 3 0) ≠ amplitude 3 (F 3 (-6))
  rw [tribonacci_at_zero]
  have hzero : amplitude 3 0 = 0 := by simp [amplitude]
  rw [hzero]
  exact ne_of_lt amplitude_at_neg_six_pos

def source_registration : Registration arena (type_of% @conjecture_8_8) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture_8_8, constantTen, constant_ten_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantTen constant_ten_rejected
  dependence := amplitude_dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@conjecture_8_8) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude.unit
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
  readout := some (realize signature
    (fun _ kr q => amplitude kr.1 (F kr.1 (1 - (q : ℤ) * kr.1 - kr.2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      -- Descend through k, q, r and the four guards to the left operand of <.
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      -- Select q (binder 1) inside the cast, with r fixed by coordinate 2.
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "fn", "arg", "arg", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude
