import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.EulerGerm.GoldenGermContinuation
import Reg.Support.SingleDependentReadout

/-! Observe the equality of the two complex values in each product identity. -/

open _root_.D5.S3.Analytic.EulerGerm.GoldenLocalFactor
open _root_.D5.S3.Analytic.EulerGerm.GermProductNonvanishing
open _root_.D5.S3.Analytic.EulerGerm.FiniteIntegerEulerCancellation
open _root_.D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct
open _root_.D5.S3.Analytic.EulerGerm.GoldenGermContinuation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Analytic.EulerGerm.GoldenGermContinuation

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ y => (0 : ℂ) = y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he : (1 : ℂ) = 0 := (congrFun h 0).mp rfl
  exact one_ne_zero he

private theorem one_mem : 1 / Real.goldenRatio ^ 2 < (1 : ℂ).re := by
  rw [Complex.one_re, div_lt_iff₀ (by positivity), one_mul, Real.goldenRatio_sq]
  linarith [Real.goldenRatio_pos]

namespace Factorization

def arena : Arena where
  signature := signature
  Law Q := ∀ (M N : ℕ) (c : FunctionMode (Fin M) N → ℤ) (s : ℂ),
    1 / Real.goldenRatio ^ 2 < s.re →
    Q.readout () () (∏' p : Nat.Primes, germLocalFactor s p)
      ((∏ u, riemannZeta ((modeWeight u : ℂ) * s) ^ c u) *
        ∏' p : Nat.Primes, goldenCorrected M N c p s)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let c : FunctionMode (Fin 1) 1 → ℤ := fun _ => -1
  exact germ_product_ne_zero_of_re_ge 1 (by simp)
    ((golden_germ_factorization 1 1 c 1 one_mem).trans (Eq.symm (h 1 1 c 1 one_mem)))

def family : Registration arena (type_of% @golden_germ_factorization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_germ_factorization, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_germ_factorization) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.EulerGerm.GoldenGermContinuation.golden_germ_factorization.audit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermContinuation.Factorization.family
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
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermContinuation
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

end Factorization

namespace Continuation

def arena : Arena where
  signature := signature
  Law Q := ∃ Zqc : ℂ → ℂ, MeromorphicOn Zqc {s : ℂ | 0 < s.re} ∧
    MeromorphicNFOn Zqc {s : ℂ | 0 < s.re} ∧
    (∀ s : ℂ, 1 / Real.goldenRatio ^ 2 < s.re →
      Q.readout () () (Zqc s) (∏' p : Nat.Primes, germLocalFactor s p)) ∧
    ∀ W : ℂ → ℂ, MeromorphicNFOn W {s : ℂ | 0 < s.re} →
      (∀ s : ℂ, 1 / Real.goldenRatio ^ 2 < s.re →
        W s = ∏' p : Nat.Primes, germLocalFactor s p) →
      Set.EqOn W Zqc {s : ℂ | 0 < s.re}

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨_, _, _, h, _⟩
  exact germ_product_ne_zero_of_re_ge 1 (by simp) (Eq.symm (h 1 one_mem))

def family : Registration arena (type_of% @golden_germ_continuation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_germ_continuation, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_germ_continuation) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.EulerGerm.GoldenGermContinuation.golden_germ_continuation.audit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermContinuation.Continuation.family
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
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermContinuation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "fn", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Continuation

end

end Reg.D5.S3.Analytic.EulerGerm.GoldenGermContinuation
