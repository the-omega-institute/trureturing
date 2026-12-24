import D5.S3.Analytic.Fourier.CauchyCompoundSharpness
import Reg.D5.S3.Analytic.Fourier.CauchyCompoundMoment
import Batteries.Tactic.OpenPrivate

/-! Source observations of the curvature infimum, minimizing sequence, and chord modulus. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.CauchyCompoundSharpness

open Filter LeanInformationAudit Set
open scoped Topology
open _root_.D5.S3.Analytic.Fourier.CauchyCompoundMoment
open _root_.D5.S3.Analytic.Fourier.CauchyCompoundCurvature
open _root_.D5.S3.Analytic.Fourier.CauchyCompoundSharpness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open private increasingPair increasingPair_mem compound_at_pair_pos from
  Reg.D5.S3.Analytic.Fourier.CauchyCompoundMoment

private theorem zero_mem_interval : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num

private theorem floor_pos : 0 < curvatureFloor 2 1 3 := by
  norm_num [curvatureFloor]

private theorem zero_kernel (t : ℝ) :
    continuedCauchyCompound 1 t increasingPair 0 = 0 := by
  unfold continuedCauchyCompound
  exact Matrix.det_zero_of_column_eq (show (0 : Fin 2) ≠ 1 by decide) (fun _ => rfl)

private theorem curvature_at_pair_pos :
    0 < deriv (deriv (fun t => Real.log
      (continuedCauchyCompound 1 t increasingPair increasingPair))) 0 := by
  have gap := continuedCauchyCompound_logCurvature_gap (k := 2) 1 3 increasingPair increasingPair
    (by decide) (by norm_num) (by norm_num) zero_mem_interval increasingPair_mem increasingPair_mem
  have fourth := compactMean_base_fourth_pos (k := 2) (by decide)
  have nonneg : 0 ≤ compactMean (0 : Fin 2 → ℝ) 0 (fun y => ∑ j, y j ^ 4) / (1 + 3) ^ 2 :=
    div_nonneg fourth.le (sq_nonneg _)
  exact lt_of_lt_of_le floor_pos (le_trans (le_add_of_nonneg_right
    (mul_nonneg nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))))
    gap.le)

private abbrev infimumSignature : Signature :=
  signature (Σ k : ℕ, Σ _ : ℝ, Σ _ : ℝ, Fin k → ℝ)
    (fun p => Fin p.1 → ℝ) (fun _ => ℝ)

private def infimumActual : Realization infimumSignature :=
  realize infimumSignature (fun _ p X => deriv (deriv (fun t => Real.log
    (continuedCauchyCompound p.2.1 t p.2.2.2 X))) p.2.2.1) (fun e => nomatch e)

private def infimumRejected : Realization infimumSignature :=
  realize infimumSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def infimumArena : Arena where
  signature := infimumSignature
  Law R := ∀ {k : ℕ} {N m : ℝ}, 0 < k → 0 < N → 0 < m →
    sInf {r : ℝ | ∃ b ∈ Icc (-N) N, ∃ U ∈ orderedChamber (k := k) m,
      ∃ X ∈ orderedChamber m, r = R.readout () ⟨k, N, b, U⟩ X} = curvatureFloor k N m

private theorem infimum_rejected : ¬ infimumArena.Law infimumRejected := by
  intro h
  have hbad := h (k := 2) (N := 1) (m := 3) (by decide) (by norm_num) (by norm_num)
  change sInf {r : ℝ | ∃ b ∈ Icc (-1 : ℝ) 1, ∃ U ∈ orderedChamber (k := 2) 3,
    ∃ X ∈ orderedChamber (k := 2) 3, r = 0} = curvatureFloor 2 1 3 at hbad
  have hs : {r : ℝ | ∃ b ∈ Icc (-1 : ℝ) 1, ∃ U ∈ orderedChamber (k := 2) 3,
      ∃ X ∈ orderedChamber (k := 2) 3, r = 0} = {0} := by
    ext r
    exact ⟨fun ⟨_, _, _, _, _, _, hr⟩ => hr,
      fun hr => ⟨0, zero_mem_interval, increasingPair, increasingPair_mem,
        increasingPair, increasingPair_mem, hr⟩⟩
  rw [hs, csInf_singleton] at hbad
  exact floor_pos.ne' hbad.symm

private theorem infimum_dependence : ObservationalDependence infimumSignature infimumActual := by
  intro role
  cases role
  refine ⟨⟨2, 1, 0, increasingPair⟩, increasingPair, 0, ?_⟩
  change deriv (deriv (fun t => Real.log
    (continuedCauchyCompound 1 t increasingPair increasingPair))) 0 ≠
      deriv (deriv (fun t => Real.log (continuedCauchyCompound 1 t increasingPair 0))) 0
  simpa [zero_kernel] using curvature_at_pair_pos.ne'

def infimumFamily : Registration infimumArena
    (type_of% @continuedCauchyCompound_curvature_sInf) where
  actual := infimumActual
  bridge := Iff.rfl
  variation := ⟨continuedCauchyCompound_curvature_sInf, infimumRejected, infimum_rejected⟩
  sensitivity := sensitivity infimumArena.Law infimumActual infimumRejected infimum_rejected
  dependence := infimum_dependence

private abbrev minimizingSignature : Signature :=
  signature (Σ k : ℕ, Σ _ : ℝ, Σ _ : ℕ → ℝ, ℕ → Fin k → ℝ)
    (fun p => ℕ → Fin p.1 → ℝ) (fun _ => ℕ → ℝ)

private def minimizingActual : Realization minimizingSignature :=
  realize minimizingSignature (fun _ p X n => deriv (deriv (fun t => Real.log
    (continuedCauchyCompound p.2.1 t (p.2.2.2 n) (X n)))) (p.2.2.1 n)) (fun e => nomatch e)

private def minimizingRejected : Realization minimizingSignature :=
  realize minimizingSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def minimizingArena : Arena where
  signature := minimizingSignature
  Law R := ∀ {k : ℕ} {N m : ℝ}, 0 < k → 0 < N → 0 < m →
    ∀ {b : ℕ → ℝ} {U X : ℕ → Fin k → ℝ},
    (∀ n, b n ∈ Icc (-N) N) →
    (∀ n, U n ∈ orderedChamber m) → (∀ n, X n ∈ orderedChamber m) →
    (Tendsto (R.readout () ⟨k, N, b, U⟩ X) atTop (𝓝 (curvatureFloor k N m)) ↔
      Tendsto b atTop (𝓝 0) ∧ Tendsto U atTop (𝓝 fun _ => m) ∧
        Tendsto X atTop (𝓝 fun _ => m))

private theorem minimizing_rejected : ¬ minimizingArena.Law minimizingRejected := by
  intro h
  obtain ⟨U, hU, hlim, _⟩ := continuedCauchyCompound_recovery (k := 2) (N := 1) (m := 3)
    (by decide) (by norm_num) (by norm_num)
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (curvatureFloor 2 1 3)) :=
    (h (k := 2) (N := 1) (m := 3) (by decide) (by norm_num) (by norm_num)
      (fun _ => zero_mem_interval) hU hU).2 ⟨tendsto_const_nhds, hlim, hlim⟩
  exact floor_pos.ne' (tendsto_nhds_unique hz tendsto_const_nhds)

private theorem minimizing_dependence :
    ObservationalDependence minimizingSignature minimizingActual := by
  intro role
  cases role
  refine ⟨⟨2, 1, fun _ => 0, fun _ => increasingPair⟩, fun _ => increasingPair, 0, ?_⟩
  intro heq
  have h := congrFun heq 0
  change deriv (deriv (fun t => Real.log
    (continuedCauchyCompound 1 t increasingPair increasingPair))) 0 =
      deriv (deriv (fun t => Real.log (continuedCauchyCompound 1 t increasingPair 0))) 0 at h
  have hz : deriv (deriv (fun t => Real.log
      (continuedCauchyCompound 1 t increasingPair 0))) 0 = 0 := by
    simp [zero_kernel]
  exact curvature_at_pair_pos.ne' (h.trans hz)

def minimizingFamily : Registration minimizingArena
    (type_of% @continuedCauchyCompound_minimizing_iff) where
  actual := minimizingActual
  bridge := Iff.rfl
  variation := ⟨continuedCauchyCompound_minimizing_iff, minimizingRejected, minimizing_rejected⟩
  sensitivity :=
    sensitivity minimizingArena.Law minimizingActual minimizingRejected minimizing_rejected
  dependence := minimizing_dependence

private abbrev kernelSignature : Signature :=
  signature (Σ k : ℕ, Σ _ : ℝ, Σ _ : Fin k → ℝ, ℝ)
    (fun p => Fin p.1 → ℝ) (fun _ => ℝ)

private def kernelActual : Realization kernelSignature :=
  realize kernelSignature (fun _ p X =>
    continuedCauchyCompound p.2.1 p.2.2.2 p.2.2.1 X) (fun e => nomatch e)

private def kernelRejected : Realization kernelSignature :=
  realize kernelSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def chordArena : Arena where
  signature := kernelSignature
  Law R := ∀ {k : ℕ} {N m : ℝ}, 0 < k → 0 < N → 0 < m →
    IsGreatest {C : ℝ | ∀ U ∈ orderedChamber (k := k) m, ∀ X ∈ orderedChamber m,
      ConvexOn ℝ (Icc (-N) N) (fun b => Real.log (R.readout () ⟨k, N, U, b⟩ X) -
        C / 2 * b ^ 2)} (curvatureFloor k N m)

private theorem negative_quadratic_nonconvex :
    ¬ ConvexOn ℝ (Icc (-1 : ℝ) 1)
      (fun b => Real.log 1 - curvatureFloor 2 1 3 / 2 * b ^ 2) := by
  intro h
  have hmid := @h.2 (-1) (by norm_num) 1 (by norm_num)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul, curvatureFloor] at hmid

private theorem chord_rejected : ¬ chordArena.Law kernelRejected := by
  intro h
  exact negative_quadratic_nonconvex
    ((h (k := 2) (N := 1) (m := 3) (by decide) (by norm_num) (by norm_num)).1
      increasingPair increasingPair_mem increasingPair increasingPair_mem)

private theorem kernel_dependence : ObservationalDependence kernelSignature kernelActual := by
  intro role
  cases role
  refine ⟨⟨2, 1, increasingPair, 0⟩, increasingPair, 0, ?_⟩
  change continuedCauchyCompound 1 0 increasingPair increasingPair ≠
    continuedCauchyCompound 1 0 increasingPair 0
  rw [zero_kernel]
  exact compound_at_pair_pos.ne'

def chordFamily : Registration chordArena
    (type_of% @continuedCauchyCompound_chordModulus_isGreatest) where
  actual := kernelActual
  bridge := Iff.rfl
  variation := ⟨continuedCauchyCompound_chordModulus_isGreatest, kernelRejected, chord_rejected⟩
  sensitivity := sensitivity chordArena.Law kernelActual kernelRejected chord_rejected
  dependence := kernel_dependence

def infimumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompound_curvature_sInf) (Realization infimumSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundSharpness.continuedCauchyCompound_curvature_sInf.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundSharpness.infimumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨infimumArena⟩
  objectArena := .source ⟨infimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source infimumArena ⟨infimumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize infimumSignature (fun _ p X => deriv (deriv (fun t => Real.log
      (continuedCauchyCompound p.2.1 t p.2.2.2 X))) p.2.2.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundSharpness
    definition := none
    coordinates := #[0, 1, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg",
        "body", "arg", "body", "arg", "arg", "body", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def minimizingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompound_minimizing_iff) (Realization minimizingSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundSharpness.continuedCauchyCompound_minimizing_iff.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundSharpness.minimizingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨minimizingArena⟩
  objectArena := .source ⟨minimizingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimizingArena ⟨minimizingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize minimizingSignature (fun _ p X n => deriv (deriv (fun t => Real.log
      (continuedCauchyCompound p.2.1 t (p.2.2.2 n) (X n)))) (p.2.2.1 n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundSharpness
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def chordAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompound_chordModulus_isGreatest) (Realization kernelSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundSharpness.continuedCauchyCompound_chordModulus_isGreatest.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundSharpness.chordFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chordArena⟩
  objectArena := .source ⟨chordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chordArena ⟨chordFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize kernelSignature
    (fun _ p X => continuedCauchyCompound p.2.1 p.2.2.2 p.2.2.1 X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundSharpness
    definition := none
    coordinates := #[0, 1, 7, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def strictArena : Arena where
  signature := kernelSignature
  Law R := ∀ {k : ℕ} {N m : ℝ}, 0 < k → 0 < N → 0 < m →
    ∀ {U X : Fin k → ℝ}, U ∈ orderedChamber m → X ∈ orderedChamber m →
    StrictConvexOn ℝ (Icc (-N) N) (fun b => Real.log (R.readout () ⟨k, N, U, b⟩ X) -
      curvatureFloor k N m / 2 * b ^ 2)

private theorem strict_rejected : ¬ strictArena.Law kernelRejected := by
  intro h
  exact negative_quadratic_nonconvex
    (h (k := 2) (N := 1) (m := 3) (by decide) (by norm_num) (by norm_num)
      increasingPair_mem increasingPair_mem).convexOn

def strictFamily : Registration strictArena (type_of% @continuedCauchyCompound_strictConvexOn) where
  actual := kernelActual
  bridge := Iff.rfl
  variation := ⟨continuedCauchyCompound_strictConvexOn, kernelRejected, strict_rejected⟩
  sensitivity := sensitivity strictArena.Law kernelActual kernelRejected strict_rejected
  dependence := kernel_dependence

private abbrev recoverySignature : Signature :=
  signature (Σ _ : ℕ, ℝ) (fun p => ℕ → Fin p.1 → ℝ) (fun _ => ℕ → ℝ)

private def recoveryActual : Realization recoverySignature :=
  realize recoverySignature (fun _ p U n => deriv (deriv (fun t => Real.log
    (continuedCauchyCompound p.2 t (U n) (U n)))) 0) (fun e => nomatch e)

private def recoveryRejected : Realization recoverySignature :=
  realize recoverySignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def recoveryArena : Arena where
  signature := recoverySignature
  Law R := ∀ {k : ℕ} {N m : ℝ}, 0 < k → 0 < N → 0 < m →
    ∃ U : ℕ → Fin k → ℝ, (∀ n, U n ∈ orderedChamber m) ∧
      Tendsto U atTop (𝓝 fun _ => m) ∧
      Tendsto (R.readout () ⟨k, N⟩ U) atTop (𝓝 (curvatureFloor k N m))

private theorem recovery_rejected : ¬ recoveryArena.Law recoveryRejected := by
  intro h
  obtain ⟨_, _, _, hlim⟩ := h (k := 2) (N := 1) (m := 3) (by decide) (by norm_num) (by norm_num)
  exact floor_pos.ne' (tendsto_nhds_unique hlim (tendsto_const_nhds (x := (0 : ℝ))))

private theorem recovery_dependence : ObservationalDependence recoverySignature recoveryActual := by
  intro role
  cases role
  refine ⟨⟨2, 1⟩, fun _ => increasingPair, 0, ?_⟩
  intro heq
  have h := congrFun heq 0
  change deriv (deriv (fun t => Real.log
    (continuedCauchyCompound 1 t increasingPair increasingPair))) 0 =
      deriv (deriv (fun t => Real.log (continuedCauchyCompound 1 t (0 : Fin 2 → ℝ) 0))) 0 at h
  have hz (t : ℝ) : continuedCauchyCompound 1 t (0 : Fin 2 → ℝ) 0 = 0 := by
    unfold continuedCauchyCompound
    exact Matrix.det_zero_of_row_eq (show (0 : Fin 2) ≠ 1 by decide) rfl
  simp [hz] at h
  exact curvature_at_pair_pos.ne' h

def recoveryFamily : Registration recoveryArena (type_of% @continuedCauchyCompound_recovery) where
  actual := recoveryActual
  bridge := Iff.rfl
  variation := ⟨continuedCauchyCompound_recovery, recoveryRejected, recovery_rejected⟩
  sensitivity := sensitivity recoveryArena.Law recoveryActual recoveryRejected recovery_rejected
  dependence := recovery_dependence

private abbrev momentSignature : Signature := signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def momentActual : Realization momentSignature :=
  realize momentSignature
    (fun _ _ k => compactMean (0 : Fin k → ℝ) 0 (fun y => ∑ j, y j ^ 4)) (fun e => nomatch e)

private def momentRejected : Realization momentSignature :=
  realize momentSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def momentArena : Arena where
  signature := momentSignature
  Law R := ∀ {k : ℕ}, 0 < k → 0 < R.readout () () k

private theorem moment_rejected : ¬ momentArena.Law momentRejected := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (h Nat.one_pos)

private theorem moment_dependence : ObservationalDependence momentSignature momentActual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  change compactMean (0 : Fin 0 → ℝ) 0 (fun y => ∑ j, y j ^ 4) ≠
    compactMean (0 : Fin 1 → ℝ) 0 (fun y => ∑ j, y j ^ 4)
  have hz : compactMean (0 : Fin 0 → ℝ) 0 (fun y => ∑ j, y j ^ 4) = 0 := by
    simp [compactMean]
  rw [hz]
  exact (compactMean_base_fourth_pos Nat.one_pos).ne

def momentFamily : Registration momentArena (type_of% @compactMean_base_fourth_pos) where
  actual := momentActual
  bridge := Iff.rfl
  variation := ⟨compactMean_base_fourth_pos, momentRejected, moment_rejected⟩
  sensitivity := sensitivity momentArena.Law momentActual momentRejected moment_rejected
  dependence := moment_dependence

def strictAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompound_strictConvexOn) (Realization kernelSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundSharpness.continuedCauchyCompound_strictConvexOn.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundSharpness.strictFamily
  realizationSource := none
  generated := false
  arena := .source ⟨strictArena⟩
  objectArena := .source ⟨strictArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source strictArena ⟨strictFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize kernelSignature
    (fun _ p X => continuedCauchyCompound p.2.1 p.2.2.2 p.2.2.1 X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundSharpness
    definition := none
    coordinates := #[0, 1, 6, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def recoveryAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompound_recovery) (Realization recoverySignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundSharpness.continuedCauchyCompound_recovery.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundSharpness.recoveryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨recoveryArena⟩
  objectArena := .source ⟨recoveryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recoveryArena ⟨recoveryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recoverySignature (fun _ p U n => deriv (deriv (fun t => Real.log
      (continuedCauchyCompound p.2 t (U n) (U n)))) 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundSharpness
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg",
        "fn", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def momentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compactMean_base_fourth_pos) (Realization momentSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundSharpness.compactMean_base_fourth_pos.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundSharpness.momentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨momentArena⟩
  objectArena := .source ⟨momentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source momentArena ⟨momentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature
    (fun _ _ k => compactMean (0 : Fin k → ℝ) 0 (fun y => ∑ j, y j ^ 4)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundSharpness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCompoundSharpness
