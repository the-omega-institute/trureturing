import D5.S3.Quantum.Measurement.Dephasing.WalshRetainedFailureCapacity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open D5.S3.Quantum.Measurement.Dephasing.WalshRetainedFailureCapacity
open D5.S3.Quantum.PureState.PureStateHandshake (rankOneDensity)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.WalshRetainedFailureCapacity

private abbrev Parameters := Σ d : ℕ, Fin d → ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => Fin p.1 → ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p g => failureOverlap p.2 g) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {N : ℕ} {a : Fin (N + 1) → Type} {d : ℕ}
    [∀ m, Fintype (a m)] [∀ m, DecidableEq (a m)]
    (A B : (m : Fin (N + 1)) → Matrix (a m) (a m) ℂ) (p t : ℝ) (f g : Fin d → ℂ),
    (∀ m, (A m).PosSemidef) → (∀ m, (A m).trace = 1) → (∀ m, (B m).PosDef) →
    star f ⬝ᵥ f = 1 → star g ⬝ᵥ g = 1 → 0 ≤ p → p ≤ 1 → 0 ≤ t →
    (FlaggedConclusive
      (fun m => A m ⊗ₖ rankOneDensity (repeatedVector (m : ℕ) f))
      (fun m => B m ⊗ₖ rankOneDensity (repeatedVector (m : ℕ) g))
      (fun m => flagWeight N p m) t ↔
      t ≤ jointCapacity N p (R.readout () ⟨d, f⟩ g))

private def a0 : Fin 2 → ℂ := ![1, 0]
private def a1 : Fin 2 → ℂ := ![0, 1]
private def oneClock (_ : Fin 2) : Matrix Unit Unit ℂ := 1

private lemma a0_unit : star a0 ⬝ᵥ a0 = 1 := by norm_num [a0, dotProduct, Fin.sum_univ_two]

private lemma same_overlap : failureOverlap a0 a0 = 1 := by
  rw [failureOverlap, a0_unit]
  norm_num

private lemma other_overlap : failureOverlap a0 a1 = 0 := by
  norm_num [failureOverlap, a0, a1, dotProduct, Fin.sum_univ_two]

private lemma erased_fails : ¬ arena.Law erased := by
  intro h
  have he := (h (N := 1) (a := fun _ => Unit) oneClock oneClock 0 1 a0 a0
    (fun _ => Matrix.PosSemidef.one) (fun _ => by simp [oneClock, Matrix.trace_one])
    (fun _ => Matrix.PosDef.one) a0_unit a0_unit (by norm_num) (by norm_num) (by norm_num)).mpr
      (by change (1 : ℝ) ≤ jointCapacity 1 0 0; norm_num [jointCapacity])
  have hfalse := (retained_failure_threshold (N := 1) (a := fun _ => Unit)
    oneClock oneClock 0 1 a0 a0
    (fun _ => Matrix.PosSemidef.one) (fun _ => by simp [oneClock, Matrix.trace_one])
    (fun _ => Matrix.PosDef.one) a0_unit a0_unit (by norm_num) (by norm_num) (by norm_num)).mp he
  norm_num [same_overlap, jointCapacity] at hfalse

private lemma dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, a0⟩, a0, a1, ?_⟩
  change failureOverlap a0 a0 ≠ failureOverlap a0 a1
  norm_num [same_overlap, other_overlap]

def source : Registration arena (type_of% @retained_failure_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@retained_failure_threshold, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@retained_failure_threshold) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.WalshRetainedFailureCapacity.retained_failure_threshold.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.WalshRetainedFailureCapacity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p g => failureOverlap p.2 g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.WalshRetainedFailureCapacity
    definition := none
    coordinates := #[2, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.WalshRetainedFailureCapacity
