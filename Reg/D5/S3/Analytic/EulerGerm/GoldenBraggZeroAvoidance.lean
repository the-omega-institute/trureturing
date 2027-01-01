import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance
import Reg.Support.SingleDependentReadout

/-! Sensitivity of the deviation estimate, constructive interference and zero criterion. -/

open _root_.D5.S3.Analytic.EulerGerm.GoldenLocalFactor
open _root_.D5.S3.Analytic.EulerGerm.GoldenGermContinuation
open _root_.D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
open _root_.D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Topology

namespace Reg.D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance

noncomputable section

local notation "φ" => Real.goldenRatio
local notation "L" => germLocalFactor

namespace Deviation

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ x y => x > y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he : (1 : ℝ) ≤ 0 := (congrFun h 0).mp le_rfl
  exact one_pos.not_ge he

def arena : Arena where
  signature := signature
  Law Q := ∀ (p : Nat.Primes) (σ : ℝ) (m : ℤ) (k : ℕ) (t : ℝ),
    Q.readout () () ‖L (σ + t * Complex.I) p - L (σ : ℂ) p‖ (braggBound p σ m k t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  exact (golden_bragg_deviation_bound p 1 0 0 0).not_gt (h p 1 0 0 0)

def family : Registration arena (type_of% @golden_bragg_deviation_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_bragg_deviation_bound, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_bragg_deviation_bound) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance.Deviation.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance.Deviation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance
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

end Deviation

namespace Peaks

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

def arena : Arena where
  signature := signature
  Law Q := ∀ (p : Nat.Primes) (σ : ℝ), 0 < σ → ∀ m : ℤ,
    Q.readout () () 1 (L (σ : ℂ) p).re ∧
    Tendsto (fun k => L (σ + braggFreq p m k * Complex.I) p) atTop (𝓝 (L (σ : ℂ) p)) ∧
    (∀ᶠ k in atTop, 0 < braggRadius p σ m k) ∧
    ∀ k : ℕ,
      (∀ t : ℝ, (L (σ : ℂ) p).re - braggBound p σ m k t ≤
          (L (σ + t * Complex.I) p).re ∧
        (braggBound p σ m k t < (L (σ : ℂ) p).re →
          0 < (L (σ + t * Complex.I) p).re ∧ L (σ + t * Complex.I) p ≠ 0)) ∧
      (∀ s : ℂ, σ ≤ s.re → |s.im - braggFreq p m k| ≤ braggRadius p σ m k →
        0 < (L s p).re ∧ L s p ≠ 0) ∧
      ∀ s : ℂ, σ ≤ s.re → L s p = 0 →
        (L (s.re : ℂ) p).re ≤ braggBound p s.re m k s.im ∧
        braggRadius p σ m k < |s.im - braggFreq p m k|

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  exact ((golden_real_factors 1 one_pos).1 p).not_ge (h p 1 one_pos 0).1

def family : Registration arena (type_of% @golden_bragg_zero_avoidance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_bragg_zero_avoidance, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_bragg_zero_avoidance) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance.Peaks.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance.Peaks.family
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
    owner := `D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance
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

end Peaks

namespace Overlap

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

def arena : Arena where
  signature := signature
  Law Q := ∀ Zqc : ℂ → ℂ, MeromorphicNFOn Zqc {s : ℂ | 1 / φ ^ 4 < s.re} →
    (∀ s : ℂ, 1 / φ ^ 2 < s.re → Zqc s = ∏' p : Nat.Primes, L s p) →
    ∀ s : ℂ, 1 / (2 * φ ^ 2) ≤ s.re → s.im ≠ 0 →
    (∀ p : Nat.Primes, p.val ≤ 3 → ∃ (m : ℤ) (k : ℕ),
      braggBound p s.re m k s.im < (L (s.re : ℂ) p).re) →
    AnalyticAt ℂ Zqc s ∧ (Q.readout () () (Zqc s) 0 ↔
      riemannZeta (((φ ^ 2 : ℝ) : ℂ) * s) = 0 ∨
      riemannZeta (((φ ^ 3 : ℝ) : ℂ) * s) = 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨Z, _, hn, he, _⟩ := golden_germ_continuation
  have hz : MeromorphicNFOn Z {s : ℂ | 1 / φ ^ 4 < s.re} :=
    fun _ hs => hn (lt_trans (by positivity : 0 < 1 / φ ^ 4) hs)
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  have near (p : Nat.Primes) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      braggBound p 1 0 0 t < (L (1 : ℂ) p).re := by
    have hc : Continuous (braggBound p 1 0 0) := by
      unfold braggBound
      fun_prop
    have hb : braggBound p 1 0 0 0 < (L (1 : ℂ) p).re := by
      have hp := zero_lt_one.trans ((golden_real_factors 1 one_pos).1 p)
      simpa [braggBound, braggDefect, braggFreq] using hp
    exact (hc.continuousAt.eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, h₂, h₃⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin).and ((near p₂).and (near p₃))).exists
  let s : ℂ := ⟨1, t⟩
  have hs : 1 / (2 * φ ^ 2) ≤ s.re := by
    change 1 / (2 * φ ^ 2) ≤ 1
    rw [div_le_iff₀ (by positivity), Real.goldenRatio_sq]
    linarith [Real.goldenRatio_pos]
  have hi : s.im ≠ 0 := ht.ne'
  have hw : ∀ p : Nat.Primes, p.val ≤ 3 → ∃ (m : ℤ) (k : ℕ),
      braggBound p s.re m k s.im < (L (s.re : ℂ) p).re := by
    rintro ⟨p, hp⟩ hp'
    refine ⟨0, 0, ?_⟩
    change p ≤ 3 at hp'
    have := hp.two_le
    interval_cases p
    · exact h₂
    · exact h₃
  have ha := (golden_bragg_critical_zeros Z hz he s hs hi hw).2
  have hb := (h Z hz he s hs hi hw).2
  by_cases hzero : Z s = 0
  · exact hb.mpr (ha.mp hzero) hzero
  · exact hzero (ha.mpr (hb.mp hzero))

def family : Registration arena (type_of% @golden_bragg_critical_zeros) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_bragg_critical_zeros, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_bragg_critical_zeros) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance.Overlap.unit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance.Overlap.family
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
    owner := `D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Overlap

end

end Reg.D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance
