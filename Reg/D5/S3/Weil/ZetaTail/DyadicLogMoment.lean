import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.ZetaTail.DyadicLogMoment
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! The integration measure is observed through its exact dyadic tail. -/

namespace Reg.D5.S3.Weil.ZetaTail.DyadicLogMoment

open _root_.D5.S3.Weil.ZetaTail.DyadicLogMoment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped ENNReal

noncomputable section

@[reducible] def signature : Signature where
  Params := Unit
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Measure ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ν => ν) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

@[reducible] def arena : Arena where
  signature := signature
  Law O := ∀ (ν : Measure ℝ) {s G c C : ℝ},
    0 ≤ s → 2 ≤ G → 0 < c →
    (∀ j : ℕ,
      let x := G * 2 ^ j
      ENNReal.ofReal (c * (x * Real.log x)) ≤ ν (Ioc x (2 * x)) ∧
      ν (Ioc x (2 * x)) ≤ ENNReal.ofReal (C * (x * Real.log x))) →
    let tail := ∫⁻ t in Ioi G, ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂O.readout () () ν
    (2 < s →
      let integralBound := Real.log G ^ (2 - s) / ((s - 2) * Real.log 2)
      ENNReal.ofReal ((c / 2 ^ (s + 1)) * integralBound) ≤ tail ∧
      tail ≤ ENNReal.ofReal (C * (Real.log G ^ (1 - s) + integralBound))) ∧
    (s ≤ 2 → tail = ∞)

private def dyadicHeight (j : ℕ) : ℝ := 2 * 2 ^ j

private def witness : Measure ℝ :=
  Measure.sum (fun j : ℕ =>
    ENNReal.ofReal (dyadicHeight j * Real.log (dyadicHeight j)) •
      Measure.dirac (2 * dyadicHeight j))

private theorem witness_band (j : ℕ) :
    witness (Ioc (dyadicHeight j) (2 * dyadicHeight j)) =
      ENNReal.ofReal (dyadicHeight j * Real.log (dyadicHeight j)) := by
  have hpos (k : ℕ) : 0 < dyadicHeight k := by dsimp [dyadicHeight]; positivity
  have hstrict : StrictMono dyadicHeight := by
    intro k l hkl
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hkl) (by norm_num)
  have hnext (k : ℕ) : dyadicHeight (k + 1) = 2 * dyadicHeight k := by
    simp only [dyadicHeight, pow_succ]
    ring
  have hmem (k : ℕ) :
      2 * dyadicHeight k ∈ Ioc (dyadicHeight j) (2 * dyadicHeight j) ↔ k = j := by
    constructor
    · intro h
      refine le_antisymm ?_ ?_
      · exact hstrict.le_iff_le.mp (by linarith [h.2])
      · by_contra! hkj
        have hle := hstrict.monotone (Nat.succ_le_of_lt hkj)
        rw [hnext] at hle
        exact (not_lt_of_ge hle) h.1
    · rintro rfl
      exact ⟨by linarith [hpos k], le_rfl⟩
  rw [witness, Measure.sum_apply _ measurableSet_Ioc, tsum_eq_single j]
  · simp [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioc, hmem]
  · intro k hk
    simp [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioc, hmem, hk]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcount (j : ℕ) :
      ENNReal.ofReal (1 * (dyadicHeight j * Real.log (dyadicHeight j))) ≤
        witness (Ioc (dyadicHeight j) (2 * dyadicHeight j)) ∧
      witness (Ioc (dyadicHeight j) (2 * dyadicHeight j)) ≤
        ENNReal.ofReal (1 * (dyadicHeight j * Real.log (dyadicHeight j))) := by
    simp [witness_band]
  have hbad := (h witness (s := 2) (G := 2) (c := 1) (C := 1)
    (by norm_num) (by norm_num) (by norm_num) hcount).2 le_rfl
  simp [rejected, realize, signature] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, Measure.dirac 0, ?_⟩
  intro h
  have hmass := congrArg (fun μ : Measure ℝ => μ univ) h
  simp [actual, realize, signature] at hmass

def sourceRegistration : Registration arena (type_of% (@logMomentTail_of_dyadic_count)) where
  actual := realize signature (fun _ _ ν => ν) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨logMomentTail_of_dyadic_count, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

def registration_1 :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@logMomentTail_of_dyadic_count)
    (type_of% (realize signature (fun _ _ ν => ν) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.Weil.ZetaTail.DyadicLogMoment.logMomentTail_of_dyadic_count,
  realizationName := `Reg.D5.S3.Weil.ZetaTail.DyadicLogMoment.sourceRegistration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨sourceRegistration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ _ ν => ν) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.DyadicLogMoment,
    definition := none,
    coordinates := #[0],
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "value", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

end
end Reg.D5.S3.Weil.ZetaTail.DyadicLogMoment
