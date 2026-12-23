import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.FixedTraces
import Reg.Support.DependentFamily

/-! Observe the stable subset size. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.FixedTraces

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.FixedTraces

noncomputable section

abbrev signature : Signature where
  Params := Type
  State P := Finset P
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y.card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open Classical in
def arena : Arena where
  signature := signature
  Law O := ∀ {G P : Type} [Group G] [Fintype P] [MulAction G P] (_p : IsPGroup 7 G),
    (∀ S : Finset P, (∀ g : G, ∀ x ∈ S, g • x ∈ S) →
      O.readout () P S ≡ (S ∩ fixed G P).card [MOD 7]) ∧
    ∀ {B : Type} [Fintype B] [MulAction G B] (R : P → B → Prop),
      regular R → regular (flip R) →
      (∀ (g : G) x b, R x b → R (g • x) (g • b)) →
      (∃ y : P, y ∉ fixed G P) → (∃ b : B, b ∉ fixed G B) →
      trace R (fixed G P) (fixed G B) ∧ trace (flip R) (fixed G B) (fixed G P) ∧
      ((fixed G P = ∅ ∧ fixed G B = ∅) ∨
        ((fixed G P).card = 7 ∧ (fixed G B).card = 7))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have p := IsPGroup.of_subsingleton 7 Unit
  have h := (law (P := Unit) p).1 Finset.univ (by simp)
  have k := (fixed_traces (P := Unit) p).1 Finset.univ (by simp)
  have bad : 0 ≡ (Finset.univ : Finset Unit).card [MOD 7] := Nat.ModEq.trans h k.symm
  simp [Nat.ModEq] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨Unit, ∅, {()}, ?_⟩
  change (∅ : Finset Unit).card ≠ ({()} : Finset Unit).card
  decide

def source_registration : Registration arena (type_of% (@fixed_traces)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_traces, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (@Subsingleton.elim Unit _ j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_traces) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.FixedTraces.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.FixedTraces.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.FixedTraces
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg","body","body","fn","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.FixedTraces
