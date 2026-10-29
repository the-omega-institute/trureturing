import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Solenoid.DyadicDoublingEntropy

/-! The observation varies the subset in the actual coverEntropy expression.
The law reconstructs the complete closed source equality at the full carrier. -/

noncomputable section
namespace Reg.D5.S1.Solenoid.DyadicDoublingEntropy

open _root_.D5.S1.Solenoid
open _root_.D5.S1.Solenoid.DyadicSolenoid
open _root_.D5.S3.ConceptDynamics.InformationEscape
open Dynamics

def signature : DependentFamily.Signature where
  Params := Unit
  State := fun _ => Set DyadicSolenoid
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => EReal
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ s => coverEntropy (fun x : DyadicSolenoid => 2 • x) s)
    (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law r := r.readout () () Set.univ = (Real.log 2 : EReal)

abbrev sourceScope := type_of% dyadic_doubling_entropy

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => (⊥ : EReal)) (fun e => nomatch e)

theorem rejected_law : ¬ arena.Law rejected := by
  change ¬ (⊥ : EReal) = (Real.log 2 : EReal)
  simp

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp dyadic_doubling_entropy, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨(), ∅, Set.univ, ?_⟩
    change coverEntropy (fun x : DyadicSolenoid => 2 • x) ∅ ≠
      coverEntropy (fun x : DyadicSolenoid => 2 • x) Set.univ
    rw [coverEntropy_empty]
    intro he
    have hn := coverEntropy_nonneg (fun x : DyadicSolenoid => 2 • x)
      (show (Set.univ : Set DyadicSolenoid).Nonempty from ⟨0, trivial⟩)
    rw [← he] at hn
    simp at hn

def registration : LeanInformationAudit.Contract.Registration
    dyadic_doubling_entropy (DependentFamily.Realization signature) Type Unit where
  unitName := `D5.S1.Solenoid.DyadicSolenoid.dyadic_doubling_entropy.__information_unit
  realizationName := `Reg.D5.S1.Solenoid.DyadicDoublingEntropy.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ _ s => coverEntropy (fun x : DyadicSolenoid => 2 • x) s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some (Set DyadicSolenoid)
  sourceSelection := some {
    owner := `D5.S1.Solenoid.DyadicDoublingEntropy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms familyRegistration

end Reg.D5.S1.Solenoid.DyadicDoublingEntropy
