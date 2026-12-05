import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Weil.ZetaExplicit.LandauFixed.Left
import Mathlib.NumberTheory.LSeries.Positivity

namespace Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Left

open Complex Filter
open scoped Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaExplicit.LandauFixed.Left
open _root_.Reg.Support
open LeanInformationAudit

noncomputable section

open scoped ArithmeticFunction ComplexOrder

abbrev limitSignature := UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ)

def limitActual : Realization limitSignature :=
  realize limitSignature (fun _ _ => logDeriv riemannZeta) Empty.elim

private def limitRejected : Realization limitSignature :=
  realize limitSignature (fun _ _ s => -(2 : ℂ) ^ (-s)) Empty.elim

abbrev limitArena : Arena where
  signature := limitSignature
  Law observation := ∀ {x : ℝ}, 1 < x →
    Tendsto (fun H : ℝ => (∫ t in 1..H, (x : ℂ) ^ ((-1 / 4 : ℂ) + (t : ℂ) * I) *
      (-observation.readout () () ((-1 / 4 : ℂ) + (t : ℂ) * I))) /
      (H : ℂ)) atTop (𝓝 0)

private theorem limit_rejected_law : ¬ limitArena.Law limitRejected := by
  intro hlaw
  have h := hlaw (x := 2) (by norm_num)
  change Tendsto (fun H : ℝ =>
    (∫ t in 1..H, (2 : ℂ) ^ ((-1 / 4 : ℂ) + (t : ℂ) * I) *
      (-(-(2 : ℂ) ^ (-((-1 / 4 : ℂ) + (t : ℂ) * I))))) / (H : ℂ)) atTop (𝓝 0) at h
  have integrand (s : ℂ) : (2 : ℂ) ^ s * (-(-(2 : ℂ) ^ (-s))) = 1 := by
    rw [neg_neg, ← cpow_add _ _ (by norm_num), add_neg_cancel, cpow_zero]
  simp only [integrand, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    ofReal_sub, ofReal_one, sub_div] at h
  have hInv := (continuous_ofReal.tendsto (0 : ℝ)).comp
    (tendsto_inv_atTop_zero : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0))
  have hOne : Tendsto (fun H : ℝ => (H : ℂ) / (H : ℂ) - 1 / (H : ℂ)) atTop (𝓝 1) := by
    have h' := (tendsto_const_nhds (x := (1 : ℂ))).sub hInv
    simp only [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    simp [Function.comp_def, hH.ne', one_div]
  exact zero_ne_one (tendsto_nhds_unique h hOne)

private theorem limit_dependence : ObservationalDependence limitSignature limitActual := by
  intro role
  have hrole : role = () := Subsingleton.elim _ _
  subst role
  refine ⟨(), -2, 2, ?_⟩
  change logDeriv riemannZeta (-2) ≠ logDeriv riemannZeta 2
  have htrivial : riemannZeta (-2) = 0 := by
    simpa using riemannZeta_neg_two_mul_nat_add_one 0
  rw [logDeriv_apply, htrivial, div_zero]
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hp : 0 < LSeries (fun n => (Λ n : ℂ)) (2 : ℂ) := by
    change 0 < ∑' n, LSeries.term (fun n => (Λ n : ℂ)) (2 : ℂ) n
    refine Summable.tsum_pos (ArithmeticFunction.LSeriesSummable_vonMangoldt hs) ?_ 2 ?_
    · intro n
      exact LSeries.term_nonneg (by simpa using ArithmeticFunction.vonMangoldt_nonneg (n := n)) 2
    · refine LSeries.term_pos (by norm_num) ?_ 2
      simpa using ArithmeticFunction.vonMangoldt_pos_iff.mpr Nat.prime_two.prime.isPrimePow
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div] at hp
  exact fun he => hp.ne' (by rw [← he, neg_zero])

def limitEvidence : Registration limitArena (type_of% @normalized_left_limit) where
  actual := limitActual
  bridge := Iff.rfl
  variation := ⟨normalized_left_limit, limitRejected, limit_rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity limitArena.Law limitActual
    limitRejected limit_rejected_law
  dependence := limit_dependence

def limitRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@normalized_left_limit) (Realization limitSignature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.LandauFixed.Left.normalized_left_limit.audit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Left.limitEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨limitEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize limitSignature (fun _ _ => logDeriv riemannZeta) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.LandauFixed.Left
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn", "arg", "body", "fn", "arg", "fn", "fn", "fn", "arg", "body", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Left
