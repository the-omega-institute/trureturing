import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Entropy.Thermodynamics.OscillatorWitnessCone

noncomputable section
namespace Reg.D5.S3.Entropy.Thermodynamics.OscillatorWitnessCone

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Entropy.Thermodynamics.OscillatorWitnessCone

abbrev sig : Signature where
  Params := Unit
  State _ := ℤ → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ f => f) (fun e => nomatch e)
def blank : Realization sig := realize sig (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q := ∀ (q : ℝ) (_ : 0<q) (_ : q<1) (drives : Set Kernel)
    (_ : perm (Equiv.refl ℕ) ∈ drives)
    (_ : ∀ d e : ℕ, (hd : 0<d) → (he : 0<e) → @perm (@rotation d e ⟨by omega⟩) ∈ drives)
    (f : ℤ → ℝ), Valid q drives (Q.readout () () f) ↔ 0 ≤ f 0 ∧ ∀ d e : ℕ, 0<d → 0<e →
      -f (-(e:ℤ))/(q^(-(e:ℤ))-1) ≤ f d/(1-q^d)

private theorem blank_fails : ¬arena.Law blank := by
  intro h
  have law := h (1/2) (by norm_num) (by norm_num) Set.univ (by trivial)
    (fun _ _ _ _ => Set.mem_univ _) (fun _ => -1)
  have good : Valid (1/2) Set.univ (fun _ => 0) := by
    intro K _ _
    simp [score]
  have := (law.mp good).1
  norm_num at this

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@witness_iff, blank, blank_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨blank, fun j h => (h (Subsingleton.elim j i)).elim, rfl, blank_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), fun _ => 0, fun _ => 1, ?_⟩
    intro h
    have := congrFun h 0
    norm_num [actual,realize] at this

def witnessRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@witness_iff) (Realization sig) Unit Unit where
  unitName := `D5.S3.Entropy.Thermodynamics.OscillatorWitnessCone.witness_iff.__information_unit
  realizationName := `Reg.D5.S3.Entropy.Thermodynamics.OscillatorWitnessCone.family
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
    owner := `D5.S3.Entropy.Thermodynamics.OscillatorWitnessCone
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Entropy.Thermodynamics.OscillatorWitnessCone
