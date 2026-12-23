import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Decoherence.CompleteDephasingPrefix
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the dephasing and unitary channel laws. -/

namespace Reg.D5.S3.Quantum.Decoherence.CompleteDephasingPrefix

open _root_.D5.S3.Quantum.Decoherence.CompleteDephasingPrefix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open scoped ComplexOrder Matrix

set_option autoImplicit false
noncomputable section

private abbrev dephaseSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Qubit) (fun _ => Qubit)

private def actualDephase : Realization dephaseSignature :=
  realize dephaseSignature (fun _ _ X => dephase X) (fun e => nomatch e)

private def identityDephase : Realization dephaseSignature :=
  realize dephaseSignature (fun _ _ X => X) (fun e => nomatch e)

private theorem dephaseDependence : ObservationalDependence dephaseSignature actualDephase := by
  intro i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he := congrArg (fun X : Qubit => X 0 0) h
  simp [actualDephase, realize, dephase] at he

private theorem dimensionOneIdentity (X : Qubit) : reduced (1 : Joint 1) 1 1 X = X := by
  have ht := _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation.partialTraceRight_kronecker
    X (1 : Environment 1)
  simpa [reduced] using ht

private abbrev boundArena : Arena where
  signature := dephaseSignature
  Law R := ∀ {d N : ℕ} {σ : Environment d} {W : Joint d},
    σ.PosSemidef → trace σ = 1 → W ∈ unitaryGroup (JointIndex d) ℂ →
    (∀ k, 1 ≤ k → k ≤ N → ∀ X, reduced W σ k X = R.readout () () X) →
      N + 1 ≤ d * d

private theorem boundRejected : ¬ boundArena.Law identityDephase := by
  intro h
  have hbad := h (d := 1) (N := 1) (σ := 1) (W := 1)
    Matrix.PosSemidef.one (by simp) (one_mem _)
    (fun k hk hkN X => by
      have : k = 1 := by omega
      subst k
      exact dimensionOneIdentity X)
  omega

def boundFamily : Registration boundArena (type_of% @prefix_bound) where
  actual := actualDephase
  bridge := Iff.rfl
  variation := ⟨@prefix_bound, identityDephase, boundRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    boundArena.Law actualDephase identityDephase boundRejected
  dependence := dephaseDependence

private abbrev iffArena : Arena where
  signature := dephaseSignature
  Law R := ∀ {d N : ℕ}, 0 < d →
    ((∃ (σ : Environment d) (W : Joint d),
      σ.PosSemidef ∧ trace σ = 1 ∧ W ∈ unitaryGroup (JointIndex d) ℂ ∧
      ∀ k, 1 ≤ k → k ≤ N → ∀ X, reduced W σ k X = R.readout () () X) ↔ N + 1 ≤ d * d)

private theorem iffRejected : ¬ iffArena.Law identityDephase := by
  intro h
  have hbad := (h (d := 1) (N := 1) (by decide)).mp
    ⟨1, 1, Matrix.PosSemidef.one, by simp, one_mem _, fun k hk hkN X => by
      have : k = 1 := by omega
      subst k
      exact dimensionOneIdentity X⟩
  omega

def iffFamily : Registration iffArena (type_of% @prefix_iff) where
  actual := actualDephase
  bridge := Iff.rfl
  variation := ⟨@prefix_iff, identityDephase, iffRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    iffArena.Law actualDephase identityDephase iffRejected
  dependence := dephaseDependence

private abbrev clockArena : Arena where
  signature := dephaseSignature
  Law R := ∀ {d : ℕ}, 0 < d → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (d * d) →
    (mixed d).PosSemidef ∧ trace (mixed d) = 1 ∧
      clockStep d ζ ∈ unitaryGroup (JointIndex d) ℂ ∧
      ∀ k X, reduced (clockStep d ζ) (mixed d) k X =
        if d * d ∣ k then X else R.readout () () X

private theorem clockRejected : ¬ clockArena.Law identityDephase := by
  intro h
  let ζ := Complex.exp (2 * Real.pi * Complex.I / 4)
  have hζ : IsPrimitiveRoot ζ (2 * 2) := Complex.isPrimitiveRoot_exp 4 (by decide)
  let X : Qubit := single 0 1 1
  have ha := (clock_step_periodic (by decide) hζ).2.2.2 1 X
  have hb := (h (d := 2) (by decide) hζ).2.2.2 1 X
  have hX : dephase X = X := by
    simpa [identityDephase, realize] using ha.symm.trans hb
  have he := congrArg (fun Y : Qubit => Y 0 1) hX
  simp [X, dephase] at he

def clockFamily : Registration clockArena (type_of% @clock_step_periodic) where
  actual := actualDephase
  bridge := Iff.rfl
  variation := ⟨@clock_step_periodic, identityDephase, clockRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    clockArena.Law actualDephase identityDephase clockRejected
  dependence := dephaseDependence

private abbrev diagonalSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Fin 2 → ℂ) (fun _ => Qubit)

private def actualDiagonal : Realization diagonalSignature :=
  realize diagonalSignature (fun _ _ δ => Matrix.diagonal δ) (fun e => nomatch e)

private def zeroDiagonal : Realization diagonalSignature :=
  realize diagonalSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev revivalArena : Arena where
  signature := diagonalSignature
  Law R := ∀ {d : ℕ}, 2 ≤ d → ∀ {σ : Environment d} {W : Joint d},
    σ.PosSemidef → trace σ = 1 → W ∈ unitaryGroup (JointIndex d) ℂ →
    (∀ k, 1 ≤ k → k < d * d → ∀ X, reduced W σ k X = dephase X) →
    (∃ A : Fin 2 → unitaryGroup (Fin d) ℂ, W = controlled (fun b => (A b : Environment d))) ∧
      ∃ D : unitaryGroup (Fin 2) ℂ, ∃ δ : Fin 2 → ℂ, (D : Qubit) = R.readout () () δ ∧
        ∀ X : Qubit, reduced W σ (d * d) X = (D : Qubit) * X * (D : Qubit)ᴴ

private theorem revivalRejected : ¬ revivalArena.Law zeroDiagonal := by
  intro h
  let ζ := Complex.exp (2 * Real.pi * Complex.I / 4)
  have hζ : IsPrimitiveRoot ζ (2 * 2) := Complex.isPrimitiveRoot_exp 4 (by decide)
  obtain ⟨hσ, ht, hW, hp⟩ := clock_step_periodic (by decide) hζ
  have hp' (k : ℕ) (hk : 1 ≤ k) (hk4 : k < 2 * 2) (X : Qubit) :
      reduced (clockStep 2 ζ) (mixed 2) k X = dephase X := by
    rw [hp, ite_eq_right]
    exact fun hd => (not_le_of_gt hk4) (Nat.le_of_dvd hk hd)
  obtain ⟨_, D, δ, hD, _⟩ := h (d := 2) (by decide) hσ ht hW hp'
  have hu := Unitary.star_mul_self_of_mem D.property
  change (D : Qubit) = 0 at hD
  rw [hD, star_zero, zero_mul] at hu
  exact zero_ne_one hu

private theorem diagonalDependence : ObservationalDependence diagonalSignature actualDiagonal := by
  intro i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he := congrArg (fun X : Qubit => X 0 0) h
  exact (zero_ne_one : (0 : ℂ) ≠ 1) he

def revivalFamily : Registration revivalArena (type_of% @saturated_prefix_revival) where
  actual := actualDiagonal
  bridge := Iff.rfl
  variation := ⟨@saturated_prefix_revival, zeroDiagonal, revivalRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    revivalArena.Law actualDiagonal zeroDiagonal revivalRejected
  dependence := diagonalDependence

private abbrev mapSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Qubit → Qubit)
    (fun _ => Qubit) (fun _ => Qubit)

private def actualMap : Realization mapSignature :=
  realize mapSignature (fun _ F X => F X) (fun e => nomatch e)

private def zeroMap : Realization mapSignature :=
  realize mapSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev dimensionOneArena : Arena where
  signature := mapSignature
  Law R := ∀ (σ : Environment 1), trace σ = 1 → ∀ (F : Qubit → Qubit),
    ((∃ W : unitaryGroup (JointIndex 1) ℂ, ∀ X, reduced (W : Joint 1) σ 1 X = F X) ↔
      ∃ U : unitaryGroup (Fin 2) ℂ, ∀ X, (U : Qubit) * X * (U : Qubit)ᴴ = R.readout () F X)

private theorem dimensionOneRejected : ¬ dimensionOneArena.Law zeroMap := by
  intro h
  obtain ⟨U, hU⟩ := (h 1 (by simp) id).mp ⟨1, dimensionOneIdentity⟩
  have hu := Unitary.mul_star_self_of_mem U.property
  have hU' := hU 1
  change (U : Qubit) * 1 * (U : Qubit)ᴴ = 0 at hU'
  rw [mul_one] at hU'
  exact zero_ne_one (hU'.symm.trans hu)

private theorem mapDependence : ObservationalDependence mapSignature actualMap := by
  intro i
  exact ⟨id, 0, 1, zero_ne_one⟩

def dimensionOneFamily : Registration dimensionOneArena (type_of% @dimension_one_next_channel) where
  actual := actualMap
  bridge := Iff.rfl
  variation := ⟨@dimension_one_next_channel, zeroMap, dimensionOneRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    dimensionOneArena.Law actualMap zeroMap dimensionOneRejected
  dependence := mapDependence

def boundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prefix_bound) (Realization dephaseSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.prefix_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dephaseSignature (fun _ _ X => dephase X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "body",
        "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def iffRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prefix_iff) (Realization dephaseSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.prefix_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.iffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨iffArena⟩
  objectArena := .source ⟨iffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source iffArena ⟨iffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dephaseSignature (fun _ _ X => dephase X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def clockRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clock_step_periodic) (Realization dephaseSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.clock_step_periodic.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.clockFamily
  realizationSource := none
  generated := false
  arena := .source ⟨clockArena⟩
  objectArena := .source ⟨clockArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source clockArena ⟨clockFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dephaseSignature (fun _ _ X => dephase X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "body", "body", "arg",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def revivalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@saturated_prefix_revival) (Realization diagonalSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.saturated_prefix_revival.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.revivalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨revivalArena⟩
  objectArena := .source ⟨revivalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source revivalArena ⟨revivalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize diagonalSignature (fun _ _ δ => diagonal δ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def dimensionOneRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dimension_one_next_channel) (Realization mapSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.dimension_one_next_channel.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.CompleteDephasingPrefix.dimensionOneFamily
  realizationSource := none
  generated := false
  arena := .source ⟨dimensionOneArena⟩
  objectArena := .source ⟨dimensionOneArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source dimensionOneArena ⟨dimensionOneFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mapSignature (fun _ F X => F X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.CompleteDephasingPrefix
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Decoherence.CompleteDephasingPrefix
