import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers

/-! Positive-width full-spectrum readout for the prime-power classification. -/

noncomputable section

open LeanInformationAudit Real Set
open scoped ContDiff
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers
open Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth (signature actual)

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) Empty.elim

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {η : ℝ}, 0 < η →
    ContDiffOn ℝ ∞ (fun t => R.readout () () η t - primePowerResponse η t) (Ioi 0) ∧
      (∀ {t : ℝ}, 0 < t →
        (DifferentiableAt ℝ (R.readout () () η) t ↔ ∀ n : ℕ, IsPrimePow n → t ≠ log n)) ∧
      (∀ {n : ℕ}, IsPrimePow n →
        DifferentiableWithinAt ℝ (R.readout () () η) (Iic (log n)) (log n) ∧
        DifferentiableWithinAt ℝ (R.readout () () η) (Ici (log n)) (log n) ∧
        derivWithin (R.readout () () η) (Ici (log n)) (log n) -
          derivWithin (R.readout () () η) (Iic (log n)) (log n) =
            ArithmeticFunction.vonMangoldt n / sqrt n)

private theorem bridge : (type_of% @classify) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hd : DifferentiableAt ℝ (rejected.readout () () 1) (log 2) :=
    differentiableAt_const (c := (0 : ℝ))
  have hclasses := ((h (η := 1) (by norm_num)).2.1 hlog).mp hd
  exact hclasses 2 (Nat.prime_two.prime.isPrimePow) rfl

def source : Registration arena (type_of% @classify) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@classify), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := ActualPoissonWidth.source.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@classify) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers.unit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers
