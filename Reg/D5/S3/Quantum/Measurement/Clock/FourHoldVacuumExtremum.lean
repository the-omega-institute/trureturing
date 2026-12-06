import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Clock.FourHoldVacuumExtremum

/-! Registration of the dependence on the spectral test readout. -/
noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.Clock.FourHoldVacuumExtremum

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Clock.FourHoldVacuumExtremum

abbrev sig : Signature where
  Params := Unit
  State _ := ℝ → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ f => f) (fun e => nomatch e)
def flatReadout : Realization sig := realize sig (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q :=
    IsLeast {v : ℝ | ∃ S : Spectrum, Geometric S ∧ average S imbalance=v} minimum ∧
      ∀ S : Spectrum, Geometric S → (average S imbalance=minimum ↔
        ∀ f : ℝ→ℝ, average S (Q.readout () () f)=average optimizer f)

private theorem flatReadout_fails : ¬arena.Law flatReadout := by
  intro h
  obtain ⟨S,hg,hm⟩ := sharp.1.1
  have bad := ((h.2 S hg).mp hm) (fun _ => 0)
  change average S (fun _ => 1)=average optimizer (fun _ => 0) at bad
  rw [hg.1] at bad
  simp [average] at bad

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp, flatReadout, flatReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨flatReadout, fun j h => (h (Subsingleton.elim j i)).elim, rfl, flatReadout_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (fun _ => 0), (fun _ => 1), ?_⟩
    intro equal
    have h : (0:ℝ) = 1 := congrFun equal 0
    norm_num at h

def clockRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@sharp) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Clock.FourHoldVacuumExtremum.sharp.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Clock.FourHoldVacuumExtremum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Clock.FourHoldVacuumExtremum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg","body","body","arg","body","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Clock.FourHoldVacuumExtremum
