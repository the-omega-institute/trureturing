import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Entropy.Thermodynamics.ThreeBinUnitaryWork

noncomputable section
namespace Reg.D5.S3.Entropy.Thermodynamics.ThreeBinUnitaryWork

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Entropy.Thermodynamics.ThreeBinUnitaryWork

abbrev sig : Signature where
  Params := Unit
  State _ := ℝ × ℝ × ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ × ℝ × ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ f => f) (fun e => nomatch e)
def mixedReadout : Realization sig := realize sig (fun _ _ _ => (1/4,9/14,3/28)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q := ∀ (g : Gibbs) (t : ℝ × ℝ × ℝ), (∃ U : Drive, bins g U = t) →
    Consistent g (Q.readout () () t)

private theorem mixedReadout_fails : ¬arena.Law mixedReadout := by
  intro h
  let g : Gibbs := ⟨1/2, by norm_num, by norm_num⟩
  let U : Drive := default
  have bad := h g (bins g U) ⟨U,rfl⟩
  change Consistent g (1/4,9/14,3/28) at bad
  norm_num [Consistent,g] at bad

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_bin_bound, mixedReadout, mixedReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨mixedReadout, fun j h => (h (Subsingleton.elim j i)).elim, rfl, mixedReadout_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (0,0,0), (1,0,0), ?_⟩
    intro equal
    have h : (0:ℝ) = 1 := congrArg Prod.fst equal
    norm_num at h

def threeBinRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@three_bin_bound) (Realization sig) Unit Unit where
  unitName := `D5.S3.Entropy.Thermodynamics.ThreeBinUnitaryWork.three_bin_bound.__information_unit
  realizationName := `Reg.D5.S3.Entropy.Thermodynamics.ThreeBinUnitaryWork.family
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
    owner := `D5.S3.Entropy.Thermodynamics.ThreeBinUnitaryWork
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Entropy.Thermodynamics.ThreeBinUnitaryWork
