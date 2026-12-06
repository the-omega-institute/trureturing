import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Analytic.Hardy.ThreeFrequencyPoleEnvelope

/-! Registration of the dependence on the attained uniform-error readout. -/
noncomputable section
namespace Reg.D5.S3.Analytic.Hardy.ThreeFrequencyPoleEnvelope

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.Hardy.ThreeFrequencyPoleEnvelope

abbrev sig : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ f => f) (fun e => nomatch e)
def flatReadout : Realization sig := realize sig (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q :=
    (∀ (L : List Pole) (a : ℝ), 0 ≤ a → a ≤ 1 → reading L 1=L.length*a →
      (reading L (4/5)+reading L (5/4))/2 ≤ L.length*envelope a) ∧
    (∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1 → ∃ L : List Pole,
      L.length=2*n ∧ reading L 1=(2*n)*a ∧
      reading L (4/5)=(2*n)*envelope a ∧ reading L (5/4)=(2*n)*envelope a) ∧
    IsLeast {n : ℕ | ∃ L : List Pole, L.length=n ∧ Fits L 0} 9 ∧
    (∃ e : ℝ, Q.readout () () e ∈ Set.Icc (1044/100000) (1045/100000) ∧
      8*envelope ((6+e)/8)=6-e ∧
      IsLeast {d : ℝ | ∃ L : List Pole, L.length≤8 ∧ Fits L d} e)

private theorem flatReadout_fails : ¬arena.Law flatReadout := by
  intro h
  obtain ⟨e,he,_,_⟩ := h.2.2.2
  have hn := he.1
  change (1044/100000:ℝ) ≤ -1 at hn
  norm_num at hn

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
    refine ⟨(), 0, 1, ?_⟩
    change (0:ℝ) ≠ 1
    norm_num

def poleRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@sharp) (Realization sig) Unit Unit where
  unitName := `D5.S3.Analytic.Hardy.ThreeFrequencyPoleEnvelope.sharp.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Hardy.ThreeFrequencyPoleEnvelope.family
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
    owner := `D5.S3.Analytic.Hardy.ThreeFrequencyPoleEnvelope
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg","arg","arg","arg","body","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Hardy.ThreeFrequencyPoleEnvelope
