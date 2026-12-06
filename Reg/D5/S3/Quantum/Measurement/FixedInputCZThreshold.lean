import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.FixedInputCZThreshold

noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.FixedInputCZThreshold

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.FixedInputCZThreshold

abbrev inputSignature : Signature where
  Params := Calibration
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization inputSignature :=
  realize inputSignature (fun _ _ s => s) (fun e => nomatch e)

def offset : Realization inputSignature :=
  realize inputSignature (fun _ _ s => s+1) (fun e => nomatch e)

/-- Change only the reported trial score inside the achievable-score set. -/
abbrev arena : Arena where
  signature := inputSignature
  Law Q := ∃ p : Calibration, IsGreatest {s : ℝ | ∃ (n : ℕ) (K : Fin n → Gate),
      Complete K ∧ Separable (fixedOutput K) ∧ score K = Q.readout () p s} (threshold p) ∧
      Complete (attainer p) ∧ score (attainer p) = threshold p ∧
      fixedOutput (attainer p) = productMixture

private theorem offset_fails : ¬ arena.Law offset := by
  rintro ⟨p,hp,_⟩
  obtain ⟨q,hq,_⟩ := separable_fixed_input_sharp
  obtain ⟨n,K,hk,hs,hscore⟩ := hp.1
  have hle := hq.2 (show score K ∈ {s : ℝ | ∃ (m : ℕ) (L : Fin m → Gate),
      Complete L ∧ Separable (fixedOutput L) ∧ score L = s} from ⟨n,K,hk,hs,rfl⟩)
  have ht := (fixed_input_sharp p).1.unique (fixed_input_sharp q).1
  change score K = threshold p + 1 at hscore
  linarith

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@separable_fixed_input_sharp, offset, offset_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨offset, fun j h => (h (Subsingleton.elim j i)).elim, rfl, offset_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    obtain ⟨p⟩ := calibration_exists
    exact ⟨p,(0:ℝ),1,by change (0:ℝ) ≠ 1; norm_num⟩

def sourceRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@separable_fixed_input_sharp) (Realization inputSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.FixedInputCZThreshold.separable_fixed_input_sharp.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.FixedInputCZThreshold.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize inputSignature (fun _ _ X => X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.FixedInputCZThreshold
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "fn", "arg", "fn", "arg", "arg", "body",
                "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.FixedInputCZThreshold
