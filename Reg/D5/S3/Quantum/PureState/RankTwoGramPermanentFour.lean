import D5.S3.Quantum.PureState.RankTwoGramPermanentFour
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.PureState.RankTwoGramPermanentFour

open Matrix
open _root_.D5.S3.Quantum.PureState.RankTwoGramPermanentFour
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev Family (n : ℕ) := Fin n → EuclideanSpace ℂ (Fin 2)

private abbrev signature (n : ℕ) := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Family n) (fun _ => Family n)

private def actual (n : ℕ) : Realization (signature n) :=
  realize (signature n) (fun _ _ u => u) (fun e => nomatch e)

private def zero (n : ℕ) : Realization (signature n) :=
  realize (signature n) (fun _ _ _ => 0) (fun e => nomatch e)

private def pole (n : ℕ) : Family n := fun _ => EuclideanSpace.single 0 1

private theorem norm_pole (n : ℕ) (i : Fin n) : ‖pole n i‖ = 1 := by
  simp [pole, EuclideanSpace.single, PiLp.norm_single]

private theorem depends (n : ℕ) [NeZero n] : ObservationalDependence (signature n) (actual n) := by
  intro i
  refine ⟨(), 0, pole n, ?_⟩
  intro h
  change (0 : Family n) = pole n at h
  have h0 := norm_pole n 0
  rw [← h] at h0
  simp at h0

private theorem permanent_zero_family (n : ℕ) [NeZero n] :
    (gram ℂ (0 : Family n)).permanent = 0 := by
  rw [show gram ℂ (0 : Family n) = 0 by ext i j; simp [gram_apply], permanent_zero]

private abbrev threeArena : Arena where
  signature := signature 3
  Law R := ∀ (u : Family 3), (∀ i, ‖u i‖ = 1) →
    (gram ℂ (R.readout () () u)).permanent / 6 =
      ((1 / 4 + ‖∑ i, bloch (u i)‖ ^ 2 / 12 : ℝ) : ℂ)

private theorem three_rejected : ¬ threeArena.Law (zero 3) := by
  intro h
  have h0 := h (pole 3) (norm_pole 3)
  change (gram ℂ (0 : Family 3)).permanent / 6 = _ at h0
  rw [permanent_zero_family, zero_div, eq_comm, Complex.ofReal_eq_zero] at h0
  have : 0 ≤ ‖∑ i, bloch (pole 3 i)‖ ^ 2 := by positivity
  linarith

def threeFamily : Registration threeArena (type_of% @permanent_gram_three) where
  actual := actual 3
  bridge := Iff.rfl
  variation := ⟨@permanent_gram_three, zero 3, three_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ three_rejected
  dependence := depends 3

def threeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@permanent_gram_three) (Realization (signature 3)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.RankTwoGramPermanentFour.permanent_gram_three.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.RankTwoGramPermanentFour.threeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨threeArena⟩
  objectArena := .source ⟨threeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source threeArena ⟨threeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature 3) (fun _ _ u => u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.RankTwoGramPermanentFour
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev fourArena : Arena where
  signature := signature 4
  Law R := ∀ (u : Family 4), (∀ i, ‖u i‖ = 1) →
    (gram ℂ (R.readout () () u)).permanent / 24 = ((5 / 16 * (1
      + (inner ℝ (bloch (u 0)) (bloch (u 1)) + inner ℝ (bloch (u 0)) (bloch (u 2))
        + inner ℝ (bloch (u 0)) (bloch (u 3)) + inner ℝ (bloch (u 1)) (bloch (u 2))
        + inner ℝ (bloch (u 1)) (bloch (u 3)) + inner ℝ (bloch (u 2)) (bloch (u 3))) / 3
      + (inner ℝ (bloch (u 0)) (bloch (u 1)) * inner ℝ (bloch (u 2)) (bloch (u 3))
        + inner ℝ (bloch (u 0)) (bloch (u 2)) * inner ℝ (bloch (u 1)) (bloch (u 3))
        + inner ℝ (bloch (u 0)) (bloch (u 3)) * inner ℝ (bloch (u 1)) (bloch (u 2))) / 15)
      : ℝ) : ℂ)

private theorem four_rejected : ¬ fourArena.Law (zero 4) := by
  intro h
  have h0 := h (pole 4) (norm_pole 4)
  change (gram ℂ (0 : Family 4)).permanent / 24 = _ at h0
  rw [permanent_zero_family, zero_div, eq_comm, Complex.ofReal_eq_zero] at h0
  simp only [pole] at h0
  have hx : 0 ≤ inner ℝ (bloch (EuclideanSpace.single 0 1)) (bloch (EuclideanSpace.single 0 1)) :=
    real_inner_self_nonneg
  have hy := mul_nonneg hx hx
  linarith

def fourFamily : Registration fourArena (type_of% @permanent_gram_four) where
  actual := actual 4
  bridge := Iff.rfl
  variation := ⟨@permanent_gram_four, zero 4, four_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ four_rejected
  dependence := depends 4

def fourRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@permanent_gram_four) (Realization (signature 4)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.RankTwoGramPermanentFour.permanent_gram_four.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.RankTwoGramPermanentFour.fourFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fourArena⟩
  objectArena := .source ⟨fourArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fourArena ⟨fourFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature 4) (fun _ _ u => u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.RankTwoGramPermanentFour
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev boundArena : Arena where
  signature := signature 4
  Law R := ∀ (u : Family 4), (∀ i, ‖u i‖ = 1) →
    (gram ℂ u).permanent.im = 0 ∧
      8 / 3 ≤ (gram ℂ (R.readout () () u)).permanent.re ∧
      1 / 9 + ‖∑ i, bloch (u i)‖ ^ 2 / 36 + (‖∑ i, bloch (u i)‖ ^ 2) ^ 2 / 576 ≤
        (gram ℂ u).permanent.re / 24 ∧
      ((gram ℂ u).permanent.re = 8 / 3 ↔
        ∀ i j, i ≠ j → ‖inner ℂ (u i) (u j)‖ ^ 2 = 1 / 3)

private theorem bound_rejected : ¬ boundArena.Law (zero 4) := by
  intro h
  have h0 := (h (pole 4) (norm_pole 4)).2.1
  change 8 / 3 ≤ (gram ℂ (0 : Family 4)).permanent.re at h0
  rw [permanent_zero_family] at h0
  norm_num at h0

def boundFamily : Registration boundArena (type_of% @permanent_gram_four_ge) where
  actual := actual 4
  bridge := Iff.rfl
  variation := ⟨@permanent_gram_four_ge, zero 4, bound_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bound_rejected
  dependence := depends 4

def boundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@permanent_gram_four_ge) (Realization (signature 4)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.RankTwoGramPermanentFour.permanent_gram_four_ge.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.RankTwoGramPermanentFour.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature 4) (fun _ _ u => u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.RankTwoGramPermanentFour
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev leastArena : Arena where
  signature := signature 4
  Law R := IsLeast {r : ℝ | ∃ u : Family 4,
    (∀ i, ‖u i‖ = 1) ∧ (gram ℂ (R.readout () () u)).permanent = (r : ℂ)} (8 / 3)

private theorem least_rejected : ¬ leastArena.Law (zero 4) := by
  intro h
  obtain ⟨u, _, h0⟩ := h.1
  change (gram ℂ (0 : Family 4)).permanent = _ at h0
  rw [permanent_zero_family, eq_comm, Complex.ofReal_eq_zero] at h0
  norm_num at h0

def leastFamily : Registration leastArena (type_of% @isLeast_permanent_gram_four) where
  actual := actual 4
  bridge := Iff.rfl
  variation := ⟨@isLeast_permanent_gram_four, zero 4, least_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ least_rejected
  dependence := depends 4

def leastRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isLeast_permanent_gram_four) (Realization (signature 4)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.RankTwoGramPermanentFour.isLeast_permanent_gram_four.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.RankTwoGramPermanentFour.leastFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leastArena⟩
  objectArena := .source ⟨leastArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leastArena ⟨leastFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature 4) (fun _ _ u => u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.RankTwoGramPermanentFour
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.RankTwoGramPermanentFour
