import D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound readouts of the folded constraints and the cosine moment map. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit PrimePowerRelations PositiveOrbitTransfer Set
open scoped BigOperators

noncomputable section

private abbrev ModulusParameters := Σ _ : ℕ, ℕ

private def modulus (pe : ModulusParameters) : ℕ := pe.1 ^ (pe.2 + 1)

private def firstIndex : PathIndex 3 := ⟨1, by decide⟩

private abbrev torusSignature : Signature :=
  signature ModulusParameters (fun _ => ℕ) (fun pe => Set (PathIndex (modulus pe) → Circle))

private def torusActual : Realization torusSignature :=
  realize torusSignature (fun _ pe h => foldedPhaseTorus (modulus pe) h) (fun e => nomatch e)

private def torusRejected : Realization torusSignature :=
  realize torusSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev torusArena : Arena where
  signature := torusSignature
  Law R := ∀ {p e : ℕ}, p.Prime → Odd p →
    let q := p ^ (e + 1)
    let h := p ^ e
    closure (phaseOrbit q '' Ioi 0) = R.readout () ⟨p, e⟩ h

private theorem torusRejected_fails : ¬ torusArena.Law torusRejected := by
  intro rejected
  have h := rejected (p := 3) (e := 0) (by decide) (by decide)
  have hmem : phaseOrbit 3 1 ∈ closure (phaseOrbit 3 '' Ioi 0) :=
    subset_closure ⟨1, by norm_num, rfl⟩
  rw [show closure (phaseOrbit 3 '' Ioi 0) = ∅ from h] at hmem
  exact hmem

def torusFamily : Registration torusArena (type_of% @closure_positive_phaseOrbit) where
  actual := torusActual
  bridge := Iff.rfl
  variation := ⟨@closure_positive_phaseOrbit, torusRejected, torusRejected_fails⟩
  sensitivity := sensitivity _ _ _ torusRejected_fails
  dependence := by
    intro _
    refine ⟨⟨3, 0⟩, 1, 3, ?_⟩
    change foldedPhaseTorus 3 1 ≠ foldedPhaseTorus 3 3
    intro h
    let z : PathIndex 3 → Circle := fun _ => Circle.exp Real.pi
    have hz : z ∈ foldedPhaseTorus 3 1 := by simp [foldedPhaseTorus]
    rw [h] at hz
    have hprod := hz 1 (by decide)
    rw [show Finset.univ.filter (fun i : PathIndex 3 => foldedResidue 3 i.val = 1) =
      {firstIndex} by decide, Finset.prod_singleton] at hprod
    exact Circle.exp_pi_ne_one hprod

def torusAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@closure_positive_phaseOrbit) (Realization torusSignature) Unit Unit where
  unitName := Lean.Name.str ``closure_positive_phaseOrbit "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer.torusFamily
  realizationSource := none
  generated := false
  arena := .source ⟨torusArena⟩
  objectArena := .source ⟨torusArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source torusArena ⟨torusFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize torusSignature (fun _ pe h => foldedPhaseTorus (modulus pe) h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev MomentVector (q : ℕ) := PathIndex q × PathIndex q → ℝ

private abbrev momentSignature : Signature :=
  signature ℕ (fun _ => ℝ) MomentVector

private def momentActual : Realization momentSignature :=
  realize momentSignature (fun _ => timeMoments) (fun e => nomatch e)

private def momentRejected : Realization momentSignature :=
  realize momentSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev momentArena : Arena where
  signature := momentSignature
  Law R := ∀ {q : ℕ} (t : ℝ),
    phaseMoments (phaseOrbit q t) = R.readout () q t

private theorem momentRejected_fails : ¬ momentArena.Law momentRejected := by
  intro rejected
  have h := congrFun (rejected (q := 3) 0) (firstIndex, firstIndex)
  change phaseMoments (phaseOrbit 3 0) (firstIndex, firstIndex) = 0 at h
  norm_num [phaseMoments_phaseOrbit, timeMoments] at h

private theorem timeMoments_three_dependence : timeMoments 3 0 ≠ timeMoments 3 (Real.pi / 2) := by
  intro h
  have hfreq : frequency 3 firstIndex = -1 := by
    unfold frequency
    norm_num only [firstIndex, Nat.cast_ofNat]
    rw [show 2 * Real.pi * (1 : ℝ) / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hslot : momentFrequency 3 (firstIndex, firstIndex) = -2 := by
    simp [momentFrequency, hfreq]
    norm_num
  have hentry := congrFun h (firstIndex, firstIndex)
  change Real.cos (momentFrequency 3 (firstIndex, firstIndex) * 0) =
    Real.cos (momentFrequency 3 (firstIndex, firstIndex) * (Real.pi / 2)) at hentry
  rw [hslot, show (-2 : ℝ) * (Real.pi / 2) = -Real.pi by ring] at hentry
  norm_num [Real.cos_neg, Real.cos_pi] at hentry

def momentFamily : Registration momentArena (type_of% @phaseMoments_phaseOrbit) where
  actual := momentActual
  bridge := Iff.rfl
  variation := ⟨@phaseMoments_phaseOrbit, momentRejected, momentRejected_fails⟩
  sensitivity := sensitivity _ _ _ momentRejected_fails
  dependence := fun _ => ⟨3, 0, Real.pi / 2, timeMoments_three_dependence⟩

def momentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phaseMoments_phaseOrbit) (Realization momentSignature) Unit Unit where
  unitName := Lean.Name.str ``phaseMoments_phaseOrbit "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer.momentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨momentArena⟩
  objectArena := .source ⟨momentArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source momentArena ⟨momentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature (fun _ => timeMoments) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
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

universe u

private abbrev transferSignature : Signature :=
  signature ModulusParameters (fun _ => ℝ) (fun pe => MomentVector (modulus pe))

private def transferActual : Realization transferSignature :=
  realize transferSignature (fun _ pe => timeMoments (modulus pe)) (fun e => nomatch e)

private def transferRejected : Realization transferSignature :=
  realize transferSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev transferArena : Arena where
  signature := transferSignature
  Law R := ∀ {p e : ℕ}, p.Prime → Odd p → ∀ {A : Type u} [Fintype A],
    let q := p ^ (e + 1)
    let h := p ^ e
    ∀ (z : A → PathIndex q → Circle) (w : A → ℝ) (u : MomentVector q) (l : ℝ),
      (∀ a, z a ∈ foldedPhaseTorus q h) →
      (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
      1 < l → (∑ a, w a • phaseMoments (z a)) = l • u →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ (q / 2)^2 + 1 ∧
        ∃ (t v : Fin k → ℝ), Function.Injective t ∧ (∀ j, 0 < t j) ∧
          (∀ j, 0 < v j) ∧ (∑ j, v j) = 1 ∧ (∑ j, v j • R.readout () ⟨p, e⟩ (t j)) = u

private theorem transferRejected_fails : ¬ transferArena.{u}.Law transferRejected := by
  intro rejected
  have law := rejected (p := 3) (e := 0) (by decide) (by decide) (A := ULift.{u} Unit)
    (fun _ _ => 1) (fun _ => 1) (fun _ => (1 : ℝ) / 2) 2
  obtain ⟨k, _, _, t, v, _, _, _, _, hv⟩ := law
    (fun _ => by simp [foldedPhaseTorus]) (by simp) (by simp) (by norm_num) (by
      ext ij
      simp [phaseMoments])
  have heq := congrFun hv (firstIndex, firstIndex)
  change (∑ j : Fin k, v j • (0 : MomentVector 3)) (firstIndex, firstIndex) = (1 : ℝ) / 2 at heq
  norm_num at heq

def transferFamily : Registration transferArena.{u} (type_of% @exists_positive_time_law.{u}) where
  actual := transferActual
  bridge := Iff.rfl
  variation := ⟨@exists_positive_time_law.{u}, transferRejected, transferRejected_fails.{u}⟩
  sensitivity := sensitivity _ _ _ transferRejected_fails.{u}
  dependence := fun _ => ⟨⟨3, 0⟩, 0, Real.pi / 2, timeMoments_three_dependence⟩

def transferAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_positive_time_law.{u}) (Realization transferSignature) Unit Unit where
  unitName := Lean.Name.str ``exists_positive_time_law "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer.transferFamily
  realizationSource := none
  generated := false
  arena := .source ⟨transferArena.{u}⟩
  objectArena := .source ⟨transferArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source transferArena.{u} ⟨transferFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize transferSignature (fun _ pe => timeMoments (modulus pe)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg",
        "fn", "arg", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
