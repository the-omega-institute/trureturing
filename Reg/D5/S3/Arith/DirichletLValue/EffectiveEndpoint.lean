import D5.S3.Arith.DirichletLValue.EffectiveEndpoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped Classical BigOperators
open _root_.D5.S3.Arith.DirichletLValue.EffectiveEndpoint
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Arith.DirichletLValue.EffectiveEndpoint

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
    Real.exp (-1) /
      (Real.log (χ.conductor : ℝ) +
        (∑ p ∈ q.primeFactors.filter (fun p => ¬p ∣ χ.conductor),
          Real.log (p : ℝ) / ((p : ℝ) - 1)) + 5) ≤
      R.readout () () (χ.LFunction 1)

private def sample : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem sample_ne_one : sample ≠ 1 := by
  intro h
  have hh := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  have hone : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
    MulChar.one_apply (by
      change IsUnit ((3 : ℕ) : ZMod 4)
      rw [ZMod.isUnit_iff_coprime]
      norm_num)
  have hs : sample (3 : ZMod 4) = (-1 : ℂ) := by
    norm_num [sample, MulChar.ringHomComp_apply, ZMod.χ₄]
  rw [hs, hone] at hh
  norm_num at hh

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hh := h (χ := sample) sample_ne_one
  have hlog : 0 ≤ Real.log (sample.conductor : ℝ) :=
    Real.log_nonneg (by exact_mod_cast
      Nat.one_le_iff_ne_zero.mpr sample.conductor_ne_zero)
  have hcost : 0 ≤ ∑ p ∈ (4 : ℕ).primeFactors.filter (fun p => ¬p ∣ sample.conductor),
      Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.sum_nonneg
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
    exact div_nonneg (Real.log_nonneg hp1) (sub_nonneg.mpr hp1)
  have hden : 0 < Real.log (sample.conductor : ℝ) +
      (∑ p ∈ (4 : ℕ).primeFactors.filter (fun p => ¬p ∣ sample.conductor),
        Real.log (p : ℝ) / ((p : ℝ) - 1)) + 5 := by
    linarith
  have hpos := div_pos (Real.exp_pos (-1)) hden
  change Real.exp (-1) / _ ≤ (-1 : ℝ) at hh
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by norm_num [actual, realize]⟩

def family : Registration arena (type_of% @nonprincipal_effective_lvalue) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nonprincipal_effective_lvalue, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nonprincipal_effective_lvalue) (Realization signature) Unit Unit where
  unitName := (`D5.S3.Arith.DirichletLValue.EffectiveEndpoint.nonprincipal_effective_lvalue).str
    "__information_unit"
  realizationName := `Reg.D5.S3.Arith.DirichletLValue.EffectiveEndpoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.DirichletLValue.EffectiveEndpoint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.DirichletLValue.EffectiveEndpoint
