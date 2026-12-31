import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy
import Reg.Support.SingleDependentReadout

/-! Observe the forced value at a continuous point and agreement with the prime product. -/

open _root_.D5.S3.Analytic.GoldenEulerBeta
open _root_.D5.S3.Analytic.GermWindow.GermZeroCertificateReduction
open _root_.D5.S3.Analytic.EulerGerm.GoldenLocalFactor
open _root_.D5.S3.Analytic.EulerGerm.GoldenGermContinuation
open _root_.D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Topology
open scoped goldenRatio

namespace Reg.D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy

noncomputable section

local notation "U" => (Set.ofPred (fun s : ℂ => 0 < Complex.re s))
local notation "a" => (1 / φ ^ 2 : ℝ)
local notation "b" => (1 / (2 * φ ^ 3) : ℝ)
local notation "l" => (1 / (2 * φ ^ 2) : ℝ)
local notation "G" => (fun s : ℂ => ∏' p : Nat.Primes, germLocalFactor s p)
local notation "P" => (fun s : ℂ => ∏' p : ℕ, ite (Nat.Prime p)
  (∑' v : ℕ, (p : ℂ) ^ (-s * (o5Beta v : ℂ))) 1)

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

namespace Forced

def arena : Arena where
  signature := signature
  Law Q :=
    ∃ z ∈ Metric.ball c (1 / 10 ^ 8), germLocalFactor z 2 = 0 ∧
      b < z.re ∧ l < z.re ∧ z.re < a ∧ z.re ≠ l ∧ z.im ≠ 0 ∧
      ∀ Z : ℂ → ℂ, MeromorphicOn Z U →
      ((∀ s : ℂ, a < s.re → Z s = G s) ∨ (∀ s : ℂ, a < s.re → Z s = P s)) →
      0 < meromorphicOrderAt Z z ∧ meromorphicOrderAt Z z ≠ ⊤ ∧
      Tendsto Z (𝓝[≠] z) (𝓝 0) ∧
      (ContinuousAt Z z → Q.readout () () (Z z) 0) ∧
      (MeromorphicNFAt Z z → AnalyticAt ℂ Z z ∧ Z z = 0) ∧
      (¬ ∀ w : ℂ, b < w.re → w.re < a → 0 < meromorphicOrderAt Z w → w.re = l) ∧
      (ContinuousAt Z z →
        ¬ ∀ w : ℂ, b < w.re → w.re < a → ContinuousAt Z w → Z w = 0 → w.re = l) ∧
      (MeromorphicNFAt Z z →
        ¬ ∀ w : ℂ, b < w.re → w.re < a → AnalyticAt ℂ Z w → Z w = 0 → w.re = l)

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨z, _, _, _, hl, _, _, _, hall⟩
  obtain ⟨N, hm, hn, he, _⟩ := golden_germ_continuation
  have hu : 0 < z.re := lt_trans (by positivity : 0 < l) hl
  have ht := hall N hm (.inl he)
  obtain ⟨ha, hv⟩ := ht.2.2.2.2.1 (hn hu)
  exact ht.2.2.2.1 ha.continuousAt hv

def family : Registration arena (type_of% @golden_germ_meromorphic_offline_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_germ_meromorphic_offline_zero, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_germ_meromorphic_offline_zero) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy.Forced.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy.Forced.family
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
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Forced

namespace Surgery

def arena : Arena where
  signature := signature
  Law Q :=
    ∃ Z : ℂ → ℂ, MeromorphicOn Z U ∧
      (∀ s : ℂ, a < s.re → Q.readout () () (Z s) (G s) ∧ Z s = P s) ∧
      (∀ s : ℂ, b < s.re → s.re < a → Z s = 0 → s.re = l) ∧
      ∃ N : ℂ → ℂ, MeromorphicNFOn N U ∧ (∀ s : ℂ, a < s.re → N s = G s) ∧
        (∀ w : ℂ, 0 < w.re → meromorphicOrderAt N w ≠ ⊤ ∧
          (∀ᶠ u in 𝓝[≠] w, N u ≠ 0) ∧ Z =ᶠ[𝓝[≠] w] N ∧
          meromorphicOrderAt Z w = meromorphicOrderAt N w) ∧
        (∀ w : ℂ, Z w = if b < w.re ∧ w.re < a ∧ w.re ≠ l ∧ N w = 0 then 1 else N w) ∧
        (∀ w : ℂ, b < w.re → w.re < a → w.re ≠ l → N w = 0 →
          Z w = 1 ∧ meromorphicOrderAt Z w ≠ ⊤ ∧ meromorphicOrderAt Z w ≠ 0 ∧
          (0 < meromorphicOrderAt Z w ↔ AnalyticAt ℂ N w) ∧
          ¬ ContinuousAt Z w ∧ ¬ AnalyticAt ℂ Z w) ∧
        ∃ z ∈ Metric.ball c (1 / 10 ^ 8), germLocalFactor z 2 = 0 ∧
          b < z.re ∧ l < z.re ∧ z.re < a ∧ z.im ≠ 0 ∧ N z = 0 ∧ Z z = 1 ∧
          0 < meromorphicOrderAt Z z ∧ meromorphicOrderAt Z z ≠ ⊤ ∧
          ¬ ContinuousAt Z z ∧ ¬ AnalyticAt ℂ Z z

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨Z, _, he, _, N, _, hn, _, hv, _⟩
  have hu : a < (1 : ℂ).re := by
    rw [Complex.one_re, div_lt_iff₀ (by positivity), one_mul, Real.goldenRatio_sq]
    linarith [Real.goldenRatio_pos]
  apply (he 1 hu).1
  rw [hv, ite_eq_right (fun h => hu.not_gt h.2.1)]
  exact hn 1 hu

def family : Registration arena (type_of% @golden_germ_bare_meromorphic_o5_evasion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_germ_bare_meromorphic_o5_evasion, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_germ_bare_meromorphic_o5_evasion) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy.Surgery.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy.Surgery.family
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
    owner := `D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "fn", "arg", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Surgery

end

end Reg.D5.S3.Analytic.EulerGerm.GoldenGermO5Dichotomy
