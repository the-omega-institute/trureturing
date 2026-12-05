import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution

open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution
open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Resolution

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℚ) (fun _ => ℕ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ r n => r^(n+1)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (1/2 : ℚ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r : ℚ) (n : ℕ),
    let m := R.readout () r n
    ∀ (M H : ℕ) (N : State), 0 < m → 0 < M → M ≤ H → clears M N →
      (∃ A : State, A.PosSemidef ∧ A.trace = 1 ∧ (step r)^[n+1] A = N) →
      (H : ℚ) * m ≤ 8 →
      ∃ X Z : ℚ, N = output X Z ∧ (X / m)^2 + Z^2 ≤ 1 ∧
        ((H : ℚ) * m < 8 → X = 0) ∧
        (X = 0 ∨ ((H : ℚ) * m = 8 ∧ (X = m ∨ X = -m) ∧ Z = 0 ∧
          (X / m)^2 + Z^2 = 1 ∧ M = H ∧ 8 ∣ H ∧
          IsLeast {K : ℕ | 0 < K ∧ clears K N} H ∧
          ∀ K : ℕ, clears K N ↔ H ∣ K))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have actual := (physical_horizontal_tips_sharp 8 (by decide) 1 (Or.inl (by norm_num))).mpr (dvd_refl 8)
  have clear : clears 8 (output 1 0) := by simpa using actual.2.1.2
  have reachable : ∃ A : State, A.PosSemidef ∧ A.trace = 1 ∧ (step 1)^[0+1] A = output 1 0 := by
    simpa using actual.1
  obtain ⟨x,z,e,_,strict,_⟩ := h 1 0 8 8 (output 1 0) (by change 0 < (1/2 : ℚ); norm_num) (by decide)
    le_rfl clear reachable (by change (8 : ℚ)*(1/2) ≤ 8; norm_num)
  have h0 : x = 0 := strict (by change (8 : ℚ)*(1/2) < 8; norm_num)
  have ep : ((1,0) : ℚ × ℚ) = (x,z) := inject_output e
  have hx : (1 : ℚ) = x := congrArg Prod.fst ep
  linarith

def source : Registration arena (type_of% @physical_output_resolution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨physical_output_resolution, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro role
    refine ⟨2, 0, 1, ?_⟩
    change (2 : ℚ) ^ (0+1) ≠ 2 ^ (1+1)
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_output_resolution) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution.physical_output_resolution.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r n => r^(n+1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Resolution

namespace Sharp

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℕ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ H => (8 : ℚ) / H) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℚ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (H : ℕ), 0 < H →
    let m := R.readout () () H
    ∀ X : ℚ, (X = m ∨ X = -m) →
      (((∃ A : State, A.PosSemidef ∧ A.trace = 1 ∧ step m A = output X 0) ∧
        IsLeast {K : ℕ | 0 < K ∧ clears K (output X 0)} H) ↔ 8 ∣ H)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have wrong := (h 16 (by decide) 1 (Or.inl rfl)).mpr (by decide)
  have unit := (physical_horizontal_tips_sharp 8 (by decide) 1 (Or.inl (by norm_num))).mpr (dvd_refl 8)
  have bad : 16 ≤ 8 := wrong.2.2 unit.2.1
  omega

def source : Registration arena (type_of% @physical_horizontal_tips_sharp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨physical_horizontal_tips_sharp, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    change (8 : ℚ) / 0 ≠ 8 / 1
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_horizontal_tips_sharp) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution.physical_horizontal_tips_sharp.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => (8 : ℚ) / H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sharp

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution
