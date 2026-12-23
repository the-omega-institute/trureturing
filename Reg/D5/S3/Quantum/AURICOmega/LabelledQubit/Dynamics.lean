import D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private def pole (j : Row) : Population := fun i => if i = j then 1 else 0

private theorem pole_physical (j : Row) : physical (pole j) := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h : i = j <;> simp [pole, h]
  · fin_cases j <;> norm_num [radiusSq, pole, Fin.sum_univ_three]

namespace Amplitude

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Row)
    (fun _ => Population) (fun _ => Population)

private def actual : Realization signature :=
  realize signature (fun _ j v => beat j (populations v)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (j : Row) (v : Row → ℝ), populations (blochBeat j v) = r.readout () j v

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := congrFun (h 0 (fun _ => 0)) 0
  norm_num [erased, realize, populations, blochBeat] at bad

def family : Registration arena (type_of% @populations_blochBeat) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@populations_blochBeat, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨0, fun _ => 0, pole 0, ?_⟩
    intro h
    have bad := congrFun h 0
    norm_num [actual, realize, beat, dampedSq, populations, pole, attenuation,
      Fin.sum_univ_three] at bad

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@populations_blochBeat) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.populations_blochBeat.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ j v => beat j (populations v)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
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

end Amplitude

namespace Orbit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ → Row, Population)
    (fun _ => ℕ) (fun _ => Population)

private def actual : Realization signature :=
  realize signature (fun _ p t => orbit p.1 p.2 t) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (rows : ℕ → Row) {q : Population} (_ : physical q) (t : ℕ),
    physical (r.readout () ⟨rows, q⟩ t) ∧ (∀ i, 0 < orbit rows q t i ↔ 0 < q i) ∧
      1 / 4 ≤ purity (orbit rows q t) ∧ purity (orbit rows q t) ≤ 1 / 2

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h (fun _ => 0) (pole_physical 0) 0).1.1 0
  norm_num [erased, realize] at bad

def family : Registration arena (type_of% @orbit_physical_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orbit_physical_support, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨⟨fun _ => 0, fun i => if i = 0 then 1 / 2 else 0⟩, 0, 1, ?_⟩
    intro h
    have bad := congrFun h 0
    norm_num [actual, realize, orbit, beat, dampedSq, attenuation, Fin.sum_univ_three] at bad

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orbit_physical_support) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.orbit_physical_support.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => orbit p.1 p.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Orbit

namespace Purity

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Row)
    (fun _ => Population) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ j q => purity (beat j q)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1 / 4) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (j : Row) {q : Population} (_ : physical q), r.readout () j q = 1 / 2 ↔ q j = 1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h 0 (pole_physical 0)).mpr (by simp [pole])
  norm_num [erased, realize] at bad

def family : Registration arena (type_of% @beat_purity_eq_half_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@beat_purity_eq_half_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨0, fun _ => 0, pole 0, ?_⟩
    intro h
    have hp := (beat_purity_eq_half_iff 0 (pole_physical 0)).mpr (by simp [pole])
    change purity (beat 0 (fun _ => 0)) = purity (beat 0 (pole 0)) at h
    rw [hp] at h
    norm_num [purity, radiusSq, beat] at h

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@beat_purity_eq_half_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.beat_purity_eq_half_iff.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ j q => purity (beat j q)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Purity

end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
