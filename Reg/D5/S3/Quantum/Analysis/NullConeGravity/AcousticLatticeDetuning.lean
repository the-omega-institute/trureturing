import D5.S3.Quantum.Analysis.NullConeGravity.AcousticLatticeDetuning
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.AcousticLatticeDetuning
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.AcousticLatticeDetuning

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Fin 3 → ℤ)
    (fun _ => (Fin 3 → ℤ) → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => detuning p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let gap : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ := R.readout () ()
    (∀ (p q : Fin 3 → ℤ) (radius : ℝ), p ≠ 0 → q ≠ 0 →
      1 ≤ radius → modeLength p ≤ radius → modeLength q ≤ radius →
      modeLength (p + q) ≤ radius → 0 < gap p q →
      4 ≤ radius ^ 2 * gap p q * (gap p q + 2 * radius)) ∧
    (∀ n : ℕ, let p := neighbor n
      let q := neighbor (n + 1)
      let k := modeLength (p + q)
      1 < k ∧ modeLength p ≤ k ∧ modeLength q ≤ k ∧
        0 < gap p q ∧ gap p q * k * (k ^ 2 - 1) ≤ 2)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law.2 0).2.2.2.1
  change (0 : ℝ) < 0 at h
  exact (lt_irrefl 0) h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let axial : Fin 3 → ℤ := ![1, 0, 0]
  refine ⟨(), neighbor 0, axial, ?_⟩
  intro hs
  have hf := congrArg (fun f : (Fin 3 → ℤ) → ℝ => f (neighbor 0)) hs
  change detuning (neighbor 0) (neighbor 0) = detuning axial (neighbor 0) at hf
  have hroot : Real.sqrt (2 : ℝ) < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hsame : detuning (neighbor 0) (neighbor 0) = 0 := by
    norm_num [detuning, modeLength, neighbor, Pi.add_apply]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), sub_self]
  have hperp : detuning axial (neighbor 0) = 2 - Real.sqrt 2 := by
    norm_num [detuning, modeLength, axial, neighbor, Pi.add_apply]
  rw [hsame, hperp] at hf
  exact (sub_pos.mpr hroot).ne' hf.symm

def source : Registration arena (type_of% @acoustic_lattice_detuning) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@acoustic_lattice_detuning, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@acoustic_lattice_detuning) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.AcousticLatticeDetuning.acoustic_lattice_detuning.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.AcousticLatticeDetuning.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => detuning p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.AcousticLatticeDetuning
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.AcousticLatticeDetuning
