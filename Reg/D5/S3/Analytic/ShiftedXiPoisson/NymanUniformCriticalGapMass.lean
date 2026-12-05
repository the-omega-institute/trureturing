import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The critical mass readout must vary with the cutoff. For four unit gap rates
and two unit depth rates, the normalized comparison is a positive constant. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass (critical_mass_uniform_bound)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth (depthRates reciprocalProduct positiveRemainder)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing (binomialWeight gapRemainder_eq_positiveRemainder)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanApproachingTail (approachingTripleGapVector)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail
  (tetrahedronAverage tetrahedronAverage_eq tetrahedronExp)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections (higherRemainderMass)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplex_volume)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory

private abbrev Parameters := ℕ × ℕ × ℝ × ℕ

private abbrev massSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => Fin (p.2.1 + 3 + 1) → ℝ) (fun _ => ℝ)

private def actualMass : Realization massSignature :=
  realize massSignature
    (fun _ ⟨m, N, a, k⟩ p => higherRemainderMass m k (N + 3) a p)
    (fun e => nomatch e)

private def zeroMass : Realization massSignature :=
  realize massSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def massArena : Arena where
  signature := massSignature
  Law R := ∀ (m N : ℕ) {a b v : ℝ},
    0 < a → 0 < b → 0 < v → b * v = 1 →
    ∀ (d : ℕ) {D : List ℝ},
      (depthRates m a).Perm (List.replicate (d + 1) b ++ D) →
      (∀ t ∈ D, 0 ≤ t ∧ t < b) →
      ∀ (α β γ : ℝ) (q : Fin N → ℝ), (∀ j, (q j)^2 < v) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ 1 →
        let n := N + 3
        let lam := (k : ℝ) * (1 - r)
        let p := approachingTripleGapVector v α β γ (fun _ => r) q k
        let HD := reciprocalProduct (D.map (· / b)) (-1)
        let HG := reciprocalProduct (List.ofFn fun j => (q j)^2 / v) (-1)
        (1 + lam) * |R.readout () ⟨m, N, a, k⟩ p /
            (binomialWeight d (n + k + 1) * (k : ℝ)^3) -
          (a^m)⁻¹ * b^(n + 1) * HD * HG / (6 * Real.sqrt b) *
            tetrahedronAverage α β γ (-lam)| ≤ C / k

private def unitGaps (k : ℕ) : Fin (0 + 3 + 1) → ℝ :=
  approachingTripleGapVector 1 0 0 0 (fun _ => 1) Fin.elim0 k

private theorem tetrahedronAverage_zero : tetrahedronAverage 0 0 0 0 = 1 := by
  have h (x : Fin 3 → ℝ) : tetrahedronExp 0 0 0 0 x = 1 := by simp [tetrahedronExp]
  rw [tetrahedronAverage_eq]
  simp_rw [h]
  rw [setIntegral_const, measureReal_def, simplex_volume 3]
  norm_num

private theorem unit_mass_ne_zero (R : Realization massSignature) (hR : massArena.Law R) :
    ∃ k : ℕ, 0 < k ∧ R.readout () ⟨0, 0, 1, k⟩ (unitGaps k) ≠ 0 := by
  have hperm : (depthRates 0 1).Perm (List.replicate (1 + 1) 1 ++ []) := by
    simp [depthRates]
  obtain ⟨C, hC, hbound⟩ := hR 0 0 (a := 1) (b := 1) (v := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (D := [])
    hperm (by simp) 0 0 0 Fin.elim0 (fun j => j.elim0)
  obtain ⟨k, hk⟩ := exists_nat_gt (6 * C)
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hkNat : 0 < k := by exact_mod_cast hk0
  refine ⟨k, hkNat, ?_⟩
  have hspecial := hbound k 1 hkNat (by norm_num) le_rfl
  have herror : |R.readout () ⟨0, 0, 1, k⟩ (unitGaps k) /
      (binomialWeight 1 (3 + k + 1) * (k : ℝ)^3) - 1 / 6| ≤ C / k := by
    simpa [unitGaps, reciprocalProduct, tetrahedronAverage_zero] using hspecial
  intro hzero
  rw [hzero, zero_div, zero_sub, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)] at herror
  have hcontra := (le_div_iff₀ hk0).1 herror
  linarith

private theorem zero_mass_rejected : ¬ massArena.Law zeroMass := by
  intro h
  obtain ⟨k, _, hk⟩ := unit_mass_ne_zero zeroMass h
  exact hk rfl

private theorem mass_at_zero_gaps (k : ℕ) (hk : 0 < k) :
    higherRemainderMass 0 k 3 1 (fun _ => 0) = 0 := by
  have hR (n : ℕ) (s : ℝ) :
      positiveRemainder (List.replicate n (0 : ℝ)) k s = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    induction n with
    | zero => simp [positiveRemainder]
    | succ n ih => simp [List.replicate_succ, positiveRemainder.eq_3, ih]
  unfold higherRemainderMass
  have hzero (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
      _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.gapRemainder
        k 3 (fun _ => 0) u = 0 := by
    rw [gapRemainder_eq_positiveRemainder k 3 (fun _ => 0) u (Set.mem_Ioi.mp hu)]
    simpa using hR 4 (u ^ 2)⁻¹
  have hh : (∫ u in Set.Ioi (0 : ℝ),
      _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.gapRemainder
        k 3 (fun _ => 0) u *
      _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.depthRemainder 0
        (3 + k + 1) 1 (u ^ 2)) = 0 := by
    rw [← integral_zero (α := ℝ) (μ := volume.restrict (Set.Ioi (0 : ℝ))) (E := ℝ)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    rw [hzero u hu, zero_mul]
  rw [hh, mul_zero]

private theorem actual_mass_dependence : ObservationalDependence massSignature actualMass := by
  intro role
  cases role
  obtain ⟨k, hk, hne⟩ := unit_mass_ne_zero actualMass critical_mass_uniform_bound
  refine ⟨⟨0, 0, 1, k⟩, unitGaps k, fun _ => 0, ?_⟩
  change higherRemainderMass 0 k 3 1 (unitGaps k) ≠ higherRemainderMass 0 k 3 1 (fun _ => 0)
  rw [mass_at_zero_gaps k hk]
  exact hne

def massFamily : Registration massArena (type_of% @critical_mass_uniform_bound) where
  actual := actualMass
  bridge := Iff.rfl
  variation := ⟨@critical_mass_uniform_bound, zeroMass, zero_mass_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity massArena.Law
    actualMass zeroMass zero_mass_rejected
  dependence := actual_mass_dependence

def massAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@critical_mass_uniform_bound) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass.massAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass.massFamily
  realizationSource := none
  generated := false
  arena := .source ⟨massArena⟩
  objectArena := .source ⟨massArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source massArena ⟨massFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature actualMass.readout actualMass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
    definition := none
    coordinates := #[0, 1, 2, 19]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
