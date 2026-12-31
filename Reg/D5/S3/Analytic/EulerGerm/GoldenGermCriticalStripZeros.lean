import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
import Reg.Support.SingleDependentReadout

/-! Observe the vanishing tests, the strict lower bound, the sign and the real order. -/

open _root_.D5.S3.Analytic.GoldenEulerBeta
open _root_.D5.S3.Analytic.EulerGerm.GoldenLocalFactor
open _root_.D5.S3.Analytic.EulerGerm.FiniteIntegerEulerCancellation
open _root_.D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct
open _root_.D5.S3.Analytic.EulerGerm.GoldenGermContinuation
open _root_.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros

noncomputable section

local notation "a₂" => (Real.goldenRatio ^ 2 : ℝ)
local notation "a₃" => (Real.goldenRatio ^ 3 : ℝ)
local notation "d" => (2 * Real.goldenRatio ^ 2 : ℝ)
local notation "b₄" => (1 / Real.goldenRatio ^ 4 : ℝ)


private theorem cuts :
    2 ≤ (1 : ℂ).re * o5Beta (0 + 1) ∧ 2 ≤ ((0 : ℕ) + 1 : ℝ) * (1 : ℂ).re * a₂ := by
  have h : 2 ≤ a₂ := by
    rw [Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  simpa only [Complex.one_re, Nat.zero_add, Nat.cast_zero, zero_add, one_mul,
    o5_beta_power_law.1, and_self] using h

private theorem line : 1 / d ≤ (1 : ℂ).re := by
  rw [Complex.one_re, div_le_iff₀ (by positivity), one_mul, Real.goldenRatio_sq]
  linarith [Real.goldenRatio_pos]

private theorem none_at_one : ¬ ∃ p : Nat.Primes, germLocalFactor 1 p = 0 := by
  rintro ⟨p, hp⟩
  exact _root_.D5.S3.Analytic.EulerGerm.GermProductNonvanishing.germ_local_factor_ne_zero_of_re_ge
    1 (by simp) p hp

namespace ComplexEq

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ x y => x ≠ y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he : (1 : ℂ) = 0 := (congrFun h 0).mp rfl
  exact one_ne_zero he

end ComplexEq

namespace Test

open ComplexEq

def arena : Arena where
  signature := signature
  Law Q := ∀ (M N : ℕ) (c : FunctionMode (Fin M) N → ℤ) (s : ℂ),
    Summable (fun p => ‖goldenCorrected M N c p s - 1‖) →
    (Q.readout () () (∏' p, goldenCorrected M N c p s) 0 ↔
      ∃ p : Nat.Primes, germLocalFactor s p = 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨c, hc⟩ := golden_corrected_closed 0 0
  obtain ⟨hs, he⟩ := hc 1 cuts.1 cuts.2
  exact none_at_one ((h 0 0 c 1 hs).mp (he.not.mpr none_at_one))

def family : Registration arena (type_of% @golden_corrected_product_zero_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_corrected_product_zero_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_corrected_product_zero_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Test.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Test.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Test

namespace Boundary

open ComplexEq

def arena : Arena where
  signature := signature
  Law Q := ∀ M N : ℕ,
    ∃ c : FunctionMode (Fin M) N → ℤ, ∀ s : ℂ,
      2 ≤ s.re * o5Beta (M + 1) → 2 ≤ (N + 1 : ℝ) * s.re * a₂ →
      Summable (fun p => ‖goldenCorrected M N c p s - 1‖) ∧
        (Q.readout () () (∏' p, goldenCorrected M N c p s) 0 ↔
          ∃ p : Nat.Primes, germLocalFactor s p = 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨c, hc⟩ := h 0 0
  obtain ⟨hs, he⟩ := hc 1 cuts.1 cuts.2
  exact none_at_one (he.mp ((golden_corrected_product_zero_iff 0 0 c 1 hs).not.mpr none_at_one))

def family : Registration arena (type_of% @golden_corrected_closed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_corrected_closed, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_corrected_closed) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Boundary.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Boundary.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Boundary

namespace Small

open ComplexEq

def arena : Arena where
  signature := signature
  Law Q := ∀ s : ℂ, 1 / d ≤ s.re →
    ((∃ p : Nat.Primes, germLocalFactor s p = 0) ↔
      Q.readout () () (germLocalFactor s 2) 0 ∨ germLocalFactor s 3 = 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hn : germLocalFactor 1 2 ≠ 0 := fun e => none_at_one ⟨⟨2, Nat.prime_two⟩, e⟩
  exact none_at_one ((h 1 line).mpr (.inl hn))

def family : Registration arena (type_of% @golden_local_zeros) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_local_zeros, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_local_zeros) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Small.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Small.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Small

namespace Strip

open ComplexEq

def arena : Arena where
  signature := signature
  Law Q := ∀ Zqc : ℂ → ℂ, MeromorphicNFOn Zqc {s : ℂ | b₄ < s.re} →
    (∀ s : ℂ, 1 / a₂ < s.re → Zqc s = ∏' p : Nat.Primes, germLocalFactor s p) →
    (∀ s : ℂ, 1 / d ≤ s.re → s.im ≠ 0 →
      AnalyticAt ℂ Zqc s ∧ (Q.readout () () (Zqc s) 0 ↔
        riemannZeta ((a₂ : ℂ) * s) = 0 ∨ riemannZeta ((a₃ : ℂ) * s) = 0 ∨
        germLocalFactor s 2 = 0 ∨ germLocalFactor s 3 = 0)) ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 ≤ ρ.re →
    AnalyticAt ℂ Zqc (ρ / (a₂ : ℂ)) ∧ Zqc (ρ / (a₂ : ℂ)) = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨Z, _, hn, he, _⟩ := golden_germ_continuation
  have hz : MeromorphicNFOn Z {s : ℂ | b₄ < s.re} :=
    fun _ hs => hn (lt_trans (by positivity : 0 < b₄) hs)
  let s := 1 + Complex.I
  have hs : 1 / d ≤ s.re := by simpa [s] using line
  have hi : s.im ≠ 0 := by simp [s]
  have e := ((golden_germ_critical_halfplane_zeros Z hz he).1 s hs hi).2
  have e' := ((h Z hz he).1 s hs hi).2
  by_cases hzero : Z s = 0
  · exact e'.mpr (e.mp hzero) hzero
  · exact hzero (e.mpr (e'.mp hzero))

def family : Registration arena (type_of% @golden_germ_critical_halfplane_zeros) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_germ_critical_halfplane_zeros, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_germ_critical_halfplane_zeros) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Strip.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Strip.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body",
        "body", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Strip

namespace IntEq

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ x y => x ≠ y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he : (1 : ℤ) = 0 := (congrFun h 0).mp rfl
  exact one_ne_zero he

end IntEq

namespace Modes

open IntEq

def arena : Arena where
  signature := signature
  Law Q := ∀ (M N : ℕ) (c : FunctionMode (Fin M) N → ℤ),
    (∀ j : Fin M, ∀ k : ℕ, k ≤ N → (k = 1 ∨ k = 2 ∧ j.val = 0) →
      (residual (fun _ => 1) (polynomialMode N) c).coeff (Finsupp.single j k) = 0) →
    ∀ u : FunctionMode (Fin M) N,
    ((∑ j, u.val j) = 1 → Q.readout () () (c u) 1) ∧
    (c u < 0 → 2 ≤ ∑ j, u.val j ∧ d ≤ modeWeight u) ∧
    (modeWeight u ≤ d ↔
      ∃ j : Fin M,
        (polynomialMode N u = Finsupp.single j 1 ∧ j.val ≤ 1 ∧
          c u = 1 ∧ modeWeight u = if j.val = 0 then a₂ else a₃) ∨
        (polynomialMode N u = Finsupp.single j 2 ∧ j.val = 0 ∧
          c u = -1 ∧ modeWeight u = d))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨c, hc, _⟩ := finite_integer_euler_cancellation (fun _ : Fin 1 => 1) 1
  have hr (j : Fin 1) (k : ℕ) (hk : k ≤ 1) :
      (residual (fun _ => 1) (polynomialMode 1) c).coeff (Finsupp.single j k) = 0 := by
    simpa using hc (Finsupp.single j k) (by rw [Finsupp.univ_sum_single_apply]; exact hk)
  let u : FunctionMode (Fin 1) 1 := ⟨fun _ => 1, by simp⟩
  have hu : ∑ j, u.val j = 1 := by simp [u]
  exact (h 1 1 c (fun j k hk _ => hr j k hk) u).1 hu
    ((golden_cancellation_modes 1 1 c (fun j k hk _ => hr j k hk) u).1 hu)

def family : Registration arena (type_of% @golden_cancellation_modes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_cancellation_modes, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_cancellation_modes) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Modes.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Modes.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Modes

namespace Strict

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ x y => x ≥ y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he : (1 : ℝ) < 1 := (congrFun h 1).mp one_pos
  exact lt_irrefl _ he

end Strict

namespace RealAxis

open Strict

def arena : Arena where
  signature := signature
  Law Q := ∀ σ : ℝ, 0 < σ →
    (∀ p : Nat.Primes, Q.readout () () 1 (germLocalFactor (σ : ℂ) p).re) ∧
    ∀ (M N : ℕ) (c : FunctionMode (Fin M) N → ℤ),
      Summable (fun p => ‖goldenCorrected M N c p (σ : ℂ) - 1‖) →
      (∏' p, goldenCorrected M N c p (σ : ℂ)) ≠ 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  exact ((golden_real_factors 1 one_pos).1 p).not_ge ((h 1 one_pos).1 p)

def family : Registration arena (type_of% @golden_real_factors) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_real_factors, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_real_factors) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.RealAxis.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.RealAxis.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RealAxis

namespace OrderEq

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => WithTop ℤ) (fun _ => WithTop ℤ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ x y => x ≠ y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he : (1 : WithTop ℤ) = 0 := (congrFun h 0).mp rfl
  exact one_ne_zero he

end OrderEq

namespace Orders

open OrderEq

def arena : Arena where
  signature := signature
  Law Q := ∀ Zqc : ℂ → ℂ, MeromorphicOn Zqc {s : ℂ | b₄ < s.re} →
    (∀ s : ℂ, 1 / a₂ < s.re → Zqc s = ∏' p : Nat.Primes, germLocalFactor s p) →
    Q.readout () ()
      (meromorphicOrderAt Zqc (1 / (Real.goldenRatio : ℂ) ^ 2)) (-1) ∧
    meromorphicOrderAt Zqc (1 / (Real.goldenRatio : ℂ) ^ 3) = -1 ∧
    meromorphicOrderAt Zqc (1 / (2 * (Real.goldenRatio : ℂ) ^ 2)) = 1 ∧
    ∀ σ : ℝ, b₄ < σ → σ ≠ 1 / a₂ → σ ≠ 1 / a₃ → σ ≠ 1 / d →
      meromorphicOrderAt Zqc (σ : ℂ) = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨Z, hm, _, he, _⟩ := golden_germ_continuation
  have hz : MeromorphicOn Z {s : ℂ | b₄ < s.re} :=
    fun s hs => hm s (lt_trans (by positivity : 0 < b₄) hs)
  exact (h Z hz he).1 (golden_germ_real_axis_singularities Z hz he).1

def family : Registration arena (type_of% @golden_germ_real_axis_singularities) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_germ_real_axis_singularities, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_germ_real_axis_singularities) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Orders.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros.Orders.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Orders

end

end Reg.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
