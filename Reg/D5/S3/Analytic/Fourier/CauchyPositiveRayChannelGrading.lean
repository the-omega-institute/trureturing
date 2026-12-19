import D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The count bound and the five exterior degrees as dependent readouts. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading

open _root_.D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev countSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Fin n → Channel) (fun _ => ℕ)

private def countReadout (n : ℕ) (channels : Fin n → Channel) : ℕ :=
  countBound n (highCount channels) (twoCount channels)

private def countActual : Realization countSignature :=
  realize countSignature (fun _ => countReadout) (fun e => nomatch e)

private def countRejected : Realization countSignature :=
  realize countSignature (fun _ n channels => countReadout n channels + 1) (fun e => nomatch e)

private def countArena : Arena where
  signature := countSignature
  Law family := ∀ {n : ℕ} (channels : Fin n → Channel)
    (rows cols : Fin n → ℕ), Function.Injective channels →
    StrictMono rows → StrictMono cols →
    ∀ (σ rowPerm colPerm : Equiv.Perm (Fin n)),
      Antitone (fun i => slope (channels (σ i))) →
      family.readout () n channels ≤ assignmentCost channels Fin.val Fin.val σ σ ∧
      assignmentCost channels Fin.val Fin.val σ σ + offsetExcess rows cols ≤
        assignmentCost channels rows cols σ σ ∧
      assignmentCost channels rows cols σ σ ≤ assignmentCost channels rows cols rowPerm colPerm ∧
      (assignmentCost channels rows cols σ σ = assignmentCost channels rows cols rowPerm colPerm ↔
        Antitone (fun i => slope (channels (rowPerm i))) ∧
        Antitone (fun i => slope (channels (colPerm i))))

private theorem countRejected_fails : ¬ countArena.Law countRejected := by
  intro h
  let a : Fin 0 → Channel := Fin.elim0
  have hbad := (h a Fin.val Fin.val (fun x => Fin.elim0 x) (fun x => Fin.elim0 x)
    (fun x => Fin.elim0 x) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (fun x => Fin.elim0 x)).1
  exact Nat.not_succ_le_zero 0 hbad

set_option maxHeartbeats 800000 in
-- The sensitivity proof elaborates the complete assignment law.
def countEvidence : Registration countArena (type_of% @weighted_assignment_bound) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@weighted_assignment_bound, countRejected, countRejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    countArena.Law countActual countRejected countRejected_fails
  dependence := by
    intro _
    let left : Fin 2 → Channel := ![Channel.lower 0 0, Channel.upper 0 0]
    let right : Fin 2 → Channel := ![Channel.lower 1 0, Channel.upper 1 0]
    refine ⟨(2 : ℕ), left, right, ?_⟩
    change countReadout 2 left ≠ countReadout 2 right
    decide

def countAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_assignment_bound) (Realization countSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading.weighted_assignment_bound.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading.countEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ n channels =>
    countBound n (highCount channels) (twoCount channels)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev exteriorSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 5) (fun _ => ℕ)

private def exteriorActual : Realization exteriorSignature :=
  realize exteriorSignature (fun _ _ => exteriorMinimum) (fun e => nomatch e)

private def exteriorRejected : Realization exteriorSignature :=
  realize exteriorSignature (fun _ _ k => exteriorMinimum k + 1) (fun e => nomatch e)

private def exteriorArena : Arena where
  signature := exteriorSignature
  Law family := ∀ (k : Fin 5),
    let n := k.val + 6
    (∀ p s : ℕ, p + s ≤ n →
      family.readout () () k ≤ countBound n p s ∧
      (countBound n p s = exteriorMinimum k ↔ minimizingCounts k p s)) ∧
    (∀ (channels : Fin n → Channel) (rows cols : Fin n → ℕ),
      Function.Injective channels → StrictMono rows → StrictMono cols →
      ∀ rowPerm colPerm : Equiv.Perm (Fin n),
        exteriorMinimum k + offsetExcess rows cols ≤
          assignmentCost channels rows cols rowPerm colPerm) ∧
    (∀ p s : ℕ, minimizingCounts k p s →
      ∃ channels : Fin n → Channel,
        Function.Injective channels ∧ Antitone (slope ∘ channels) ∧
        highCount channels = p ∧ twoCount channels = s ∧
        assignmentCost channels Fin.val Fin.val (Equiv.refl _) (Equiv.refl _) =
          exteriorMinimum k)

private theorem exteriorRejected_fails : ¬ exteriorArena.Law exteriorRejected := by
  intro h
  have hbad : (43 : ℕ) ≤ 42 := ((h 0).1 0 2 (by decide)).1
  omega

def exteriorEvidence : Registration exteriorArena (type_of% exterior_assignment_minima) where
  actual := exteriorActual
  bridge := Iff.rfl
  variation := ⟨exterior_assignment_minima, exteriorRejected, exteriorRejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    exteriorArena.Law exteriorActual exteriorRejected exteriorRejected_fails
  dependence := by
    intro _
    refine ⟨(), (0 : Fin 5), (1 : Fin 5), ?_⟩
    change exteriorMinimum 0 ≠ exteriorMinimum 1
    decide

def exteriorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exterior_assignment_minima (Realization exteriorSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading.exterior_assignment_minima.audit
  realizationName :=
    `Reg.D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading.exteriorEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨exteriorArena⟩
  objectArena := .source ⟨exteriorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exteriorArena ⟨exteriorEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exteriorSignature (fun _ _ k => exteriorMinimum k)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading
