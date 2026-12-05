import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Weil.ZetaExplicit.LandauFixed.Right

namespace Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Right

open Complex Filter
open scoped Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaExplicit.LandauFixed.Right
open _root_.Reg.Support
open LeanInformationAudit

noncomputable section

abbrev limitSignature := UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def limitActual : Realization limitSignature :=
  realize limitSignature (fun _ _ => realMangoldt) Empty.elim

def limitRejected : Realization limitSignature :=
  realize limitSignature (fun _ _ x => realMangoldt x + 1) Empty.elim

theorem limit_dependence : ObservationalDependence limitSignature limitActual := by
  intro role
  have hrole : role = () := Subsingleton.elim _ _
  subst role
  refine ⟨(), 1, 2, ?_⟩
  change realMangoldt 1 ≠ realMangoldt 2
  have h₁ (n : ℕ) : realMangoldt (n : ℝ) = ArithmeticFunction.vonMangoldt n := by
    simp [realMangoldt]
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    h₁, h₁, ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  exact (Real.log_pos (by norm_num)).ne'

abbrev limitArena : Arena where
  signature := limitSignature
  Law observation := ∀ {x c : ℝ}, 0 < x → 1 < c →
    Tendsto (fun H : ℝ => (∫ t in 1..H, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
      (- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I))) /
      (H : ℂ)) atTop (𝓝 (observation.readout () () x : ℂ))

private theorem limit_rejected_law : ¬ limitArena.Law limitRejected := by
  intro h
  have h₀ := normalized_right_limit (x := 2) (c := 2) (by norm_num) (by norm_num)
  have h₁ := h (x := 2) (c := 2) (by norm_num) (by norm_num)
  have he := Complex.ofReal_injective (tendsto_nhds_unique h₀ h₁)
  change realMangoldt 2 = realMangoldt 2 + 1 at he
  linarith

def limitEvidence : Registration limitArena (type_of% @normalized_right_limit) where
  actual := limitActual
  bridge := Iff.rfl
  variation := ⟨normalized_right_limit, limitRejected, limit_rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity limitArena.Law limitActual
    limitRejected limit_rejected_law
  dependence := limit_dependence

def limitRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@normalized_right_limit) (Realization limitSignature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.LandauFixed.Right.normalized_right_limit.audit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Right.limitEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨limitEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize limitSignature (fun _ _ => realMangoldt) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.LandauFixed.Right
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Right
