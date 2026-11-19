import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic
import Mathlib.Analysis.Real.Sqrt

/-! The real comparison readouts for the one-bit moment and projection-weight bounds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.WuEndpointFiniteArithmetic

namespace Reg.D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private def weak : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def strict : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)

private theorem weak_dependence : ObservationalDependence signature weak := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (Eq.mp (congrFun h 0) (le_refl 0))

private theorem strict_dependence : ObservationalDependence signature strict := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact (lt_irrefl (1 : ℝ)) (Eq.mp (congrFun h 1) (by norm_num : (0 : ℝ) < 1))

namespace CenteredComparison

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℝ}, -a ≤ b → b ≤ a → 
    R.readout () () ((a ^ 4 + 4 * a ^ 2 * b ^ 2 + (4 / 9) * b ^ 4) ^ 3)
      ((a ^ 3 + 3 * a * b ^ 2) ^ 4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (a := 1) (b := 0) (by norm_num) (by norm_num)

def family : Registration arena (type_of% @bernoulli_moment_le) where
  actual := weak
  bridge := Iff.rfl
  variation := ⟨@bernoulli_moment_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law weak rejected rejected_law
  dependence := weak_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@bernoulli_moment_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.bernoulli_moment_le.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.CenteredComparison.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature weak.readout weak.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic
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

end CenteredComparison

namespace CenteredStrictness

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℝ}, -a ≤ b → b ≤ a → b ≠ 0 →
    R.readout () () ((a ^ 4 + 4 * a ^ 2 * b ^ 2 + (4 / 9) * b ^ 4) ^ 3)
      ((a ^ 3 + 3 * a * b ^ 2) ^ 4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num)

def family : Registration arena (type_of% @bernoulli_moment_lt) where
  actual := strict
  bridge := Iff.rfl
  variation := ⟨@bernoulli_moment_lt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law strict rejected rejected_law
  dependence := strict_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@bernoulli_moment_lt) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.bernoulli_moment_lt.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.CenteredStrictness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature strict.readout strict.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CenteredStrictness

namespace NoiseComparison

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {lam x y : ℝ}, lam ^ 2 = 2 / 3 → 0 ≤ x → 0 ≤ y → 
    R.readout () ()
      (((((1 + lam) / 2 * x + (1 - lam) / 2 * y) ^ 4 +
        ((1 - lam) / 2 * x + (1 + lam) / 2 * y) ^ 4) / 2) ^ 3)
      (((x ^ 3 + y ^ 3) / 2) ^ 4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (lam := Real.sqrt (2 / 3)) (x := 1) (y := 1)
    (Real.sq_sqrt (by norm_num)) (by norm_num) (by norm_num)

def family : Registration arena (type_of% @bernoulli_noise_moment_le) where
  actual := weak
  bridge := Iff.rfl
  variation := ⟨@bernoulli_noise_moment_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law weak rejected rejected_law
  dependence := weak_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@bernoulli_noise_moment_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.bernoulli_noise_moment_le.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.NoiseComparison.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature weak.readout weak.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NoiseComparison

namespace NoiseStrictness

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {lam x y : ℝ}, lam ^ 2 = 2 / 3 → 0 ≤ x → 0 ≤ y → x ≠ y →
    R.readout () ()
      (((((1 + lam) / 2 * x + (1 - lam) / 2 * y) ^ 4 +
        ((1 - lam) / 2 * x + (1 + lam) / 2 * y) ^ 4) / 2) ^ 3)
      (((x ^ 3 + y ^ 3) / 2) ^ 4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (lam := Real.sqrt (2 / 3)) (x := 1) (y := 0)
    (Real.sq_sqrt (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

def family : Registration arena (type_of% @bernoulli_noise_moment_lt) where
  actual := strict
  bridge := Iff.rfl
  variation := ⟨@bernoulli_noise_moment_lt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law strict rejected rejected_law
  dependence := strict_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@bernoulli_noise_moment_lt) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.bernoulli_noise_moment_lt.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.NoiseStrictness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature strict.readout strict.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NoiseStrictness

namespace ProjectionWeights

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {α β f₀ f₁ f₂ f₃ f₄ : ℝ},
    0 ≤ β → β ≤ α → α + β = 1 → f₀ ≤ 1 → f₀ + f₁ ≤ 4 →
    1 ≤ f₃ + f₄ → 0 ≤ f₄ → f₀ + f₁ + f₂ + f₃ + f₄ = 8 →
    R.readout () ()
      (α ^ 4 * f₀ + α ^ 3 * β * f₁ + α ^ 2 * β ^ 2 * f₂ + α * β ^ 3 * f₃ + β ^ 4 * f₄)
      α

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (α := 1) (β := 0) (f₀ := 0) (f₁ := 0) (f₂ := 0) (f₃ := 8) (f₄ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

def family : Registration arena (type_of% @rank_one_rank_two_weighted_le) where
  actual := weak
  bridge := Iff.rfl
  variation := ⟨@rank_one_rank_two_weighted_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law weak rejected rejected_law
  dependence := weak_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rank_one_rank_two_weighted_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.rank_one_rank_two_weighted_le.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic.ProjectionWeights.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature weak.readout weak.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProjectionWeights

end Reg.D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic
