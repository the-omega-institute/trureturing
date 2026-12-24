import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analysis.HausdorffMomentInterval
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the weights and of the approximating measures in the Hausdorff moment
theorem on `[-1, 1]`.

Each audited observation is a term of the source statement, as a function of one of its
variables, and each rejected law replaces it by a constant. The observations are the value of the
moment functional on a monomial and on a power, the polynomial behind a weight, the term of order
zero, the weight in the homogeneity law, the total of the weights, the approximating measure, its
moments, their limits and its total mass. -/

namespace Reg.D5.S3.Analysis.HausdorffMomentInterval

open _root_.D5.S3.Analysis.HausdorffMomentInterval
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory Filter Polynomial
open scoped Topology


set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-- A point mass at a point of `[-1, 1]` is carried by `[-1, 1]`. -/
theorem ae_dirac_Icc {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ q ∂Measure.dirac p, q ∈ Set.Icc (-1 : ℝ) 1 :=
  (ae_dirac_iff measurableSet_Icc).2 hp

/-- The moments of the point mass at `1` are all equal to one. -/
theorem moments_dirac_one (k : ℕ) : ∫ q, q ^ k ∂Measure.dirac (1 : ℝ) = 1 := by
  simp [integral_dirac]

/-- The weights of the constant sequence one are nonnegative. -/
theorem nonneg_one : ∀ N s, s ≤ N → 0 ≤ momentWeight (fun _ => 1) N s :=
  fun N s _ => momentWeight_nonneg (ae_dirac_Icc (p := 1) (by norm_num)) moments_dirac_one N s

/-- The weights of the constant sequence minus one are not all nonnegative. -/
theorem not_nonneg_neg_one : ¬ ∀ N s, s ≤ N → 0 ≤ momentWeight (fun _ => -1) N s := by
  intro h
  have h0 := h 0 0 le_rfl
  rw [momentWeight_zero_zero] at h0
  norm_num at h0

/-! The value on a monomial, as a function of its degree. -/
namespace Monomial

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℝ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p k => p.2 * p.1 k) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (m : ℕ → ℝ) (a : ℝ) (k : ℕ), momentFunctional m (C a * X ^ k) = r.readout () ⟨m, a⟩ k

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : momentFunctional (fun _ => 1) (C 1 * X ^ 0) = 0 := h (fun _ => 1) 1 0
  rw [momentFunctional_C_mul_X_pow] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun k => (k : ℝ), 1⟩, 0, 1, fun h => ?_⟩
  have h' : (1 : ℝ) * ((0 : ℕ) : ℝ) = 1 * ((1 : ℕ) : ℝ) := h
  norm_num at h'

def source : Registration arena (type_of% @momentFunctional_C_mul_X_pow) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentFunctional_C_mul_X_pow, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Monomial

def momentFunctional_C_mul_X_pow_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentFunctional_C_mul_X_pow)
      (Realization Monomial.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Monomial.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Monomial.source
  realizationSource := none
  generated := false
  arena := .source ⟨Monomial.arena⟩
  objectArena := .source ⟨Monomial.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Monomial.arena ⟨Monomial.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Monomial.signature (fun _ p k => p.2 * p.1 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The value on a power, as a function of the exponent. -/
namespace Power

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℕ → ℝ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ m k => m k) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (m : ℕ → ℝ) (k : ℕ), momentFunctional m (X ^ k) = r.readout () m k

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : momentFunctional (fun _ => 1) (X ^ 0) = 0 := h (fun _ => 1) 0
  rw [momentFunctional_X_pow] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨fun k => (k : ℝ), 0, 1, fun h => ?_⟩
  have h' : ((0 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := h
  norm_num at h'

def source : Registration arena (type_of% @momentFunctional_X_pow) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentFunctional_X_pow, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Power

def momentFunctional_X_pow_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentFunctional_X_pow)
      (Realization Power.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Power.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Power.source
  realizationSource := none
  generated := false
  arena := .source ⟨Power.arena⟩
  objectArena := .source ⟨Power.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Power.arena ⟨Power.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Power.signature (fun _ m k => m k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The polynomial behind the weight, as a function of `s`. -/
namespace WeightPolynomial

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun _ => ℕ) (fun _ => ℝ[X])

def actual : Realization signature :=
  realize signature (fun _ N s => (1 + X) ^ (N - s) * (1 - X) ^ s) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (m : ℕ → ℝ) (N s : ℕ), momentWeight m N s = momentFunctional m (r.readout () N s)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : momentWeight (fun _ => 1) 0 0 = momentFunctional (fun _ => 1) 0 := h (fun _ => 1) 0 0
  rw [momentWeight_zero_zero, map_zero] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨0, 0, 1, fun h => ?_⟩
  have h' : (1 + X : ℝ[X]) ^ (0 - 0) * (1 - X) ^ 0 = (1 + X) ^ (0 - 1) * (1 - X) ^ 1 := h
  have h0 := congrArg (Polynomial.eval 1) h'
  norm_num at h0

def source : Registration arena (type_of% @momentWeight_eq_momentFunctional) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentWeight_eq_momentFunctional, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end WeightPolynomial

def momentWeight_eq_momentFunctional_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentWeight_eq_momentFunctional)
      (Realization WeightPolynomial.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.WeightPolynomial.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.WeightPolynomial.source
  realizationSource := none
  generated := false
  arena := .source ⟨WeightPolynomial.arena⟩
  objectArena := .source ⟨WeightPolynomial.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source WeightPolynomial.arena ⟨WeightPolynomial.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize WeightPolynomial.signature
    (fun _ N s => (1 + X) ^ (N - s) * (1 - X) ^ s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The term of order zero, as a function of the sequence. -/
namespace ZeroTerm

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ m => m 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ m : ℕ → ℝ, momentWeight m 0 0 = r.readout () () m

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : momentWeight (fun _ => 1) 0 0 = 0 := h fun _ => 1
  rw [momentWeight_zero_zero] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : (0 : ℝ) = 1 := h
  norm_num at h'

def source : Registration arena (type_of% @momentWeight_zero_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentWeight_zero_zero, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end ZeroTerm

def momentWeight_zero_zero_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentWeight_zero_zero)
      (Realization ZeroTerm.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.ZeroTerm.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.ZeroTerm.source
  realizationSource := none
  generated := false
  arena := .source ⟨ZeroTerm.arena⟩
  objectArena := .source ⟨ZeroTerm.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ZeroTerm.arena ⟨ZeroTerm.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ZeroTerm.signature (fun _ _ m => m 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight on the right of the homogeneity law, as a function of `s`. -/
namespace Homogeneity

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p s => momentWeight p.1 p.2 s) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (m : ℕ → ℝ) (c : ℝ) (N s : ℕ),
    momentWeight (fun k => c * m k) N s = c * r.readout () ⟨m, N⟩ s

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : momentWeight (fun _ => 1 * 1) 0 0 = 1 * 0 := h (fun _ => 1) 1 0 0
  rw [momentWeight_zero_zero] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun _ => 1, 1⟩, 0, 1, fun h => ?_⟩
  have h' : momentWeight (fun _ => 1) 1 0 = momentWeight (fun _ => 1) 1 1 := h
  norm_num [momentWeight, Finset.sum_range_succ] at h'

def source : Registration arena (type_of% @momentWeight_const_mul) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentWeight_const_mul, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Homogeneity

def momentWeight_const_mul_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentWeight_const_mul)
      (Realization Homogeneity.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Homogeneity.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Homogeneity.source
  realizationSource := none
  generated := false
  arena := .source ⟨Homogeneity.arena⟩
  objectArena := .source ⟨Homogeneity.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Homogeneity.arena ⟨Homogeneity.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Homogeneity.signature
    (fun _ p s => momentWeight p.1 p.2 s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The total of the weights, as a function of `N`. -/
namespace Total

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℕ → ℝ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ m N => 2 ^ N * m 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (m : ℕ → ℝ) (N : ℕ),
    ∑ s ∈ Finset.range (N + 1), (N.choose s : ℝ) * momentWeight m N s = r.readout () m N

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : ∑ s ∈ Finset.range (0 + 1),
      (Nat.choose 0 s : ℝ) * momentWeight (fun _ => 1) 0 s = 0 := h (fun _ => 1) 0
  rw [sum_choose_mul_momentWeight] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨fun _ => 1, 0, 1, fun h => ?_⟩
  have h' : (2 : ℝ) ^ 0 * 1 = 2 ^ 1 * 1 := h
  norm_num at h'

def source : Registration arena (type_of% @sum_choose_mul_momentWeight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_choose_mul_momentWeight, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Total

def sum_choose_mul_momentWeight_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_choose_mul_momentWeight)
      (Realization Total.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Total.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Total.source
  realizationSource := none
  generated := false
  arena := .source ⟨Total.arena⟩
  objectArena := .source ⟨Total.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Total.arena ⟨Total.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Total.signature (fun _ m N => 2 ^ N * m 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The approximating measure, as a function of `N`. -/
namespace Carrier

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℕ → ℝ)
    (fun _ => ℕ) (fun _ => Measure ℝ)

def actual : Realization signature :=
  realize signature (fun _ m N => approximant m N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => Measure.dirac 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (m : ℕ → ℝ) (N : ℕ), ∀ᵐ q ∂r.readout () m N, q ∈ Set.Icc (-1 : ℝ) 1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : ∀ᵐ q ∂Measure.dirac (2 : ℝ), q ∈ Set.Icc (-1 : ℝ) 1 := h (fun _ => 0) 0
  have h1 := ((ae_dirac_iff measurableSet_Icc).1 h0).2
  norm_num at h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨fun k => if k = 0 then -1 else 2, 0, 1, fun h => ?_⟩
  have h' : approximant (fun k => if k = 0 then -1 else 2) 0 =
      approximant (fun k => if k = 0 then -1 else 2) 1 := h
  have h0 := congrArg (fun ρ : Measure ℝ => ρ Set.univ) h'
  norm_num [approximant, momentWeight, Finset.sum_range_succ] at h0
  rw [ENNReal.ofReal_of_nonpos (p := -1) (by norm_num),
    ENNReal.ofReal_of_nonpos (p := -(3 / 2)) (by norm_num), add_zero, eq_comm,
    ENNReal.ofReal_eq_zero] at h0
  norm_num at h0

def source : Registration arena (type_of% @ae_mem_Icc_approximant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ae_mem_Icc_approximant, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Carrier

def ae_mem_Icc_approximant_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@ae_mem_Icc_approximant)
      (Realization Carrier.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Carrier.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Carrier.source
  realizationSource := none
  generated := false
  arena := .source ⟨Carrier.arena⟩
  objectArena := .source ⟨Carrier.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Carrier.arena ⟨Carrier.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Carrier.signature (fun _ m N => approximant m N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The moment of an approximating measure, as a function of its order. -/
namespace Moments

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p k => ∑ s ∈ Finset.range (p.2 + 1),
    (p.2.choose s : ℝ) * momentWeight p.1 p.2 s / 2 ^ p.2 * (1 - 2 * (s : ℝ) / p.2) ^ k)
    (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ → ℝ}, (∀ N s, s ≤ N → 0 ≤ momentWeight m N s) → ∀ N k : ℕ,
    ∫ q, q ^ k ∂approximant m N = r.readout () ⟨m, N⟩ k

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : ∫ q, q ^ 0 ∂approximant (fun _ => 1) 0 = 0 := h nonneg_one 0 0
  simp only [pow_zero, integral_const, approximant_real_univ nonneg_one] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun k => if k = 0 then 1 else 0, 1⟩, 0, 1, fun h => ?_⟩
  norm_num [actual, realize, momentWeight, Finset.sum_range_succ] at h

def source : Registration arena (type_of% @integral_pow_approximant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_pow_approximant, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Moments

def integral_pow_approximant_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@integral_pow_approximant)
      (Realization Moments.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Moments.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Moments.source
  realizationSource := none
  generated := false
  arena := .source ⟨Moments.arena⟩
  objectArena := .source ⟨Moments.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Moments.arena ⟨Moments.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Moments.signature
    (fun _ p k => ∑ s ∈ Finset.range (p.2 + 1),
    (p.2.choose s : ℝ) * momentWeight p.1 p.2 s / 2 ^ p.2 * (1 - 2 * (s : ℝ) / p.2) ^ k)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The limit of the moments, as a function of their order. -/
namespace MomentLimit

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℕ → ℝ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ m k => m k) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ → ℝ}, (∀ N s, s ≤ N → 0 ≤ momentWeight m N s) → ∀ k : ℕ,
    Tendsto (fun N => ∫ q, q ^ k ∂approximant m N) atTop (𝓝 (r.readout () m k))

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : Tendsto (fun N => ∫ q, q ^ 0 ∂approximant (fun _ => 1) N) atTop (𝓝 0) :=
    h nonneg_one 0
  have h1 := tendsto_nhds_unique h0 (tendsto_integral_pow_approximant nonneg_one 0)
  norm_num at h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨fun k => (k : ℝ), 0, 1, fun h => ?_⟩
  have h' : ((0 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := h
  norm_num at h'

def source : Registration arena (type_of% @tendsto_integral_pow_approximant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tendsto_integral_pow_approximant, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end MomentLimit

def tendsto_integral_pow_approximant_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tendsto_integral_pow_approximant)
      (Realization MomentLimit.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.MomentLimit.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.MomentLimit.source
  realizationSource := none
  generated := false
  arena := .source ⟨MomentLimit.arena⟩
  objectArena := .source ⟨MomentLimit.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source MomentLimit.arena ⟨MomentLimit.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MomentLimit.signature (fun _ m k => m k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The total mass of the approximating measures, as a function of the sequence. -/
namespace TotalMass

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ m => m 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ → ℝ}, (∀ N s, s ≤ N → 0 ≤ momentWeight m N s) → ∀ N : ℕ,
    (approximant m N).real Set.univ = r.readout () () m

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (approximant (fun _ => 1) 0).real Set.univ = 0 := h nonneg_one 0
  rw [approximant_real_univ nonneg_one] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : (0 : ℝ) = 1 := h
  norm_num at h'

def source : Registration arena (type_of% @approximant_real_univ) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@approximant_real_univ, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end TotalMass

def approximant_real_univ_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@approximant_real_univ)
      (Realization TotalMass.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.TotalMass.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.TotalMass.source
  realizationSource := none
  generated := false
  arena := .source ⟨TotalMass.arena⟩
  objectArena := .source ⟨TotalMass.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source TotalMass.arena ⟨TotalMass.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize TotalMass.signature (fun _ _ m => m 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analysis.HausdorffMomentInterval
