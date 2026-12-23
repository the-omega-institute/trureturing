import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectionMatching
import Reg.Support.DependentFamily

/-! Observe the complementary factor. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.AffineCover

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectionMatching

noncomputable section

abbrev signature : Signature.{0, 0, 0, 0, 0} where
  Params := Factor
  State _ := Factor
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Factor
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => fun _ _ => false) (fun e => nomatch e)

def arena : Arena.{0, 0, 0, 0, 0} where
  signature := signature
  Law M := ∀ (A B C : Factor) (f : Chart), complementary A B C →
    realizes f A → realizes f B → realizes f (M.readout () A C) ∧ capacity

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (stepEdge 1) (stepEdge 2) (stepEdge 3) (Equiv.refl _)
    (by unfold complementary; decide +kernel)
    ⟨1,by decide,fun _ _ _ => rfl⟩ ⟨2,by decide,fun _ _ _ => rfl⟩).1
  obtain ⟨d,nd,e⟩ := h
  have bad : false = stepEdge d 0 d := e 0 d (Ne.symm nd)
  simp [stepEdge] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(fun _ _ => false), (fun _ _ => false), (fun _ _ => true), ?_⟩
  intro eq
  exact Bool.false_ne_true (congrFun (congrFun eq 0) 0)

def source_registration : Registration arena (type_of% (@projection_matching)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projection_matching, rejected, rejected_law⟩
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
    (@projection_matching) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectionMatching.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectionMatching.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectionMatching
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectionMatching
