import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Foundation.TwoFringeMomentDisk

/-! Registration of the dependence on the second fringe supplied to the existing moment body. -/
noncomputable section
namespace Reg.D5.S3.Quantum.Foundation.TwoFringeMomentDisk

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.TwoFringeMomentDisk
open _root_.D5.S3.Quantum.Foundation.TrigonometricMomentGap

abbrev sig : Signature where
  Params := Unit
  State _ := ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ f => f) (fun e => nomatch e)
def flatReadout : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q :=
    ∀ m n : ℂ,
    (quadratures m (Q.readout () () n) ∈ body ↔ ‖n-m^2‖ ≤ 1-‖m‖^2) ∧
    (‖n-m^2‖ = 1-‖m‖^2 ↔ OnChord m n) ∧
    (‖n-m^2‖ < 1-‖m‖^2 → ∀ z : ℂ, ‖z‖=1 → ∃ a : ℝ, ∃ j k : ℂ,
      0<a ∧ a<1 ∧ OnChord j k ∧ (a:ℂ)*z+(1-a:ℝ)*j=m ∧ (a:ℂ)*z^2+(1-a:ℝ)*k=n)

private theorem flatReadout_fails : ¬arena.Law flatReadout := by
  intro h
  have h0 := (disk_and_chord 0 0).1.mpr (by norm_num)
  have hx := (h 0 2).1.mp h0
  norm_num at hx

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@disk_and_chord, flatReadout, flatReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨flatReadout, fun j h => (h (Subsingleton.elim j i)).elim, rfl, flatReadout_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0:ℂ) ≠ 1
    norm_num

def diskRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@disk_and_chord) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.TwoFringeMomentDisk.disk_and_chord.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Foundation.TwoFringeMomentDisk.family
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
    owner := `D5.S3.Quantum.Foundation.TwoFringeMomentDisk
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg","fn","arg","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Foundation.TwoFringeMomentDisk
