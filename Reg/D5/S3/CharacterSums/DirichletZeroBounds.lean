import LeanInformationAuditInterface.Contract.Registration
import D5.S3.CharacterSums.DirichletZeroBounds
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Complex Filter Topology
open scoped Classical
open _root_.D5.S3.CharacterSums.DirichletTrivialZeros
open _root_.D5.S3.CharacterSums.DirichletZeroBounds
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
namespace Reg.D5.S3.CharacterSums.DirichletZeroBounds
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
def actual : Realization signature :=
  realize signature (fun _ _ x => Real.log x) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => -5) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law V := ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
    χ.IsPrimitive → χ ≠ 1 → ∀ T t : ℝ, |t| ≤ T →
    (∀ ρ : {z : ℂ // χ.LFunction z = 0}, ρ.1.re < 1) ∧
    Summable (fun ρ : {z : ℂ // χ.LFunction z = 0} =>
      (analyticOrderNatAt χ.LFunction ρ.1 : ℝ) * ‖(2 + t * I - ρ.1)⁻¹‖ ^ 2) ∧
    (∑' ρ : {z : ℂ // χ.LFunction z = 0},
      (analyticOrderNatAt χ.LFunction ρ.1 : ℝ) * ‖(2 + t * I - ρ.1)⁻¹‖ ^ 2) <
      Real.log ((q : ℝ) * (|t| + 3)) / 2 + 7 / 4 ∧
    (∑' ρ : {z : ℂ // χ.LFunction z = 0},
      (analyticOrderNatAt χ.LFunction ρ.1 : ℝ) * ‖(2 + t * I - ρ.1)⁻¹‖ ^ 2) ≤
      V.readout () () ((q : ℝ) * (T + 3)) + 4 ∧
    (∑' ρ : {z : ℂ // χ.LFunction z = 0},
      (analyticOrderNatAt χ.LFunction ρ.1 : ℝ) * ‖(2 + t * I - ρ.1)⁻¹‖ ^ 2) ≤
      completionBudget χ t + 1 / 2
private def sample : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
private theorem sample_ne_one : sample ≠ 1 := by
  intro h
  have hh := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  have hone : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
    MulChar.one_apply (by decide)
  have hs : sample (3 : ZMod 4) = (-1 : ℂ) := by
    norm_num [sample, MulChar.ringHomComp_apply, ZMod.χ₄]
  rw [hs, hone] at hh
  norm_num at hh
private theorem primitive_ne_one : sample.primitiveCharacter ≠ 1 := by
  intro h
  have he := sample.changeLevel_primitiveCharacter
  rw [h, DirichletCharacter.changeLevel_one] at he
  exact sample_ne_one he.symm
private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  letI : NeZero sample.conductor := ⟨sample.conductor_ne_zero⟩
  have hh := (h sample.primitiveCharacter_isPrimitive primitive_ne_one 0 0 (by simp)).2.2.2.1
  have hn : 0 ≤ (∑' ρ : {z : ℂ // sample.primitiveCharacter.LFunction z = 0},
      (analyticOrderNatAt sample.primitiveCharacter.LFunction ρ.1 : ℝ) *
        ‖(2 + (0 : ℝ) * I - ρ.1)⁻¹‖ ^ 2) := tsum_nonneg (fun _ => by positivity)
  change _ ≤ (-5 : ℝ) + 4 at hh
  linarith
private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), 1, Real.exp 1, by simp [actual, realize]⟩
def family : Registration arena (type_of% @zero_square_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_square_bound, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@zero_square_bound) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.CharacterSums.DirichletZeroBounds.zero_square_bound "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.DirichletZeroBounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.log x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.DirichletZeroBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace LogarithmicSeries
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ)
def actual : Realization signature :=
  realize signature (fun _ _ x => Real.log x) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ x => x ^ 2) (fun e => nomatch e)
def arena : Arena where
  signature := signature
  Law M := Summable (fun n : ℕ => M.readout () () (n : ℝ) / (n : ℝ) ^ 2) ∧
    (∑' n : ℕ, Real.log n / (n : ℝ) ^ 2) ≤
      Real.log 2 / 4 + 4 * Real.log 3 / 9 + 1 / 3 ∧
    Real.log 2 / 4 + 4 * Real.log 3 / 9 + 1 / 3 < 1
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ 2 / (n : ℝ) ^ 2) := h.1
  have he : (fun n : ℕ => (n : ℝ) ^ 2 / (n : ℝ) ^ 2) =ᶠ[atTop]
      fun _ => (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_self (pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0)))
  have ht := hs.tendsto_atTop_zero.congr' he
  have hz : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at hz
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, 2, ?_⟩
  change Real.log 1 ≠ Real.log 2
  rw [Real.log_one]
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne
def family : Registration arena (type_of% @logarithmic_series_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨by
    simpa only [arena, actual, realize] using logarithmic_series_bound,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@logarithmic_series_bound) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.DirichletZeroBounds.logarithmic_series_bound
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.DirichletZeroBounds.LogarithmicSeries.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.log x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.DirichletZeroBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end LogarithmicSeries

namespace DirichletLog
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → Prop)
def actual : Realization signature :=
  realize signature (fun _ _ x => fun y => x ≤ y) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => fun _ => False) (fun e => nomatch e)
def arena : Arena where
  signature := signature
  Law M := ∀ {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ),
    M.readout () () ‖logDeriv χ.LFunction (2 + t * I)‖
      (∑' n : ℕ, Real.log n / (n : ℝ) ^ 2)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (1 : DirichletCharacter ℂ 1) 0
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hh := congrFun h 0
  norm_num [actual, realize] at hh
def family : Registration arena (type_of% @norm_logDeriv_LFunction_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨by
    simpa only [arena, actual, realize, decide_eq_true_eq] using @norm_logDeriv_LFunction_two,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@norm_logDeriv_LFunction_two) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.DirichletZeroBounds.norm_logDeriv_LFunction_two
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.DirichletZeroBounds.DirichletLog.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => fun y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.DirichletZeroBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end DirichletLog

namespace Vertical
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → Prop)
def actual : Realization signature :=
  realize signature (fun _ _ x => fun y => x ≤ y) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => fun _ => False) (fun e => nomatch e)
def arena : Arena where
  signature := signature
  Law M := ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
    M.readout () () (logDeriv (completion χ) (2 + t * I)).re
      ((Real.log (q : ℝ) - Real.log Real.pi + Real.log (|t| + 3) - Real.log 2 + 1 / 2 -
          (1 / ((2 + t * I) + (if χ.Even then 0 else 1))).re) / 2 +
        (∑' n : ℕ, Real.log n / (n : ℝ) ^ 2)) ∧
      (χ.IsPrimitive → χ ≠ 1 → 0 ≤ (logDeriv (completion χ) (2 + t * I)).re)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h (1 : DirichletCharacter ℂ 1) 0).1
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hh := congrFun h 0
  norm_num [actual, realize] at hh
def family : Registration arena (type_of% @completion_vertical_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨by
    simpa only [arena, actual, realize, decide_eq_true_eq] using @completion_vertical_bound,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@completion_vertical_bound) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.DirichletZeroBounds.completion_vertical_bound
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.DirichletZeroBounds.Vertical.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => fun y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.DirichletZeroBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Vertical

end Reg.D5.S3.CharacterSums.DirichletZeroBounds
