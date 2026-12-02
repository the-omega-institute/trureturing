import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.DecisionRisk.ReversibleParityRepair
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Estimation.DecisionRisk.ReversibleParityRepair

open _root_.D5.S3.Estimation.DecisionRisk.ReversibleParityRepair
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev Params := Σ _ : Bool, Σ _ : ℝ, Σ _ : ℝ, ℝ

def reading (p : Params) (f : Encoder) : ℝ := loss p.1 p.2.1 p.2.2.1 p.2.2.2 f

abbrev sig : Signature where
  Params := Params
  State _ := Encoder
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig :=
  realize sig (fun _ p f => reading p f) (fun e => nomatch e)

/-- An uncalibrated observer reports the cheaper loss for either horizontal screen. -/
def shifted : Realization sig :=
  realize sig (fun _ p f => loss p.1 p.2.1 p.2.2.2 p.2.2.2 f) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law R := ∀ (k : Nat) (p : Bool) (V W S : ℝ) (_hw : W ≤ V) (_hs : S ≤ W),
    Function.Injective (repair (min k 32) p) ∧
    edits (repair (min k 32) p) = min k 32 ∧
    loss p V W S (repair (min k 32) p) = frontier k V W S ∧
    ∀ f : Encoder, Function.Injective f → edits f ≤ k →
      frontier k V W S ≤ R.readout () ⟨p,V,W,S⟩ f

private theorem shifted_fails : ¬ arena.Law shifted := by
  intro h
  obtain ⟨inj,cost,_,_⟩ := reversible_parity_repair 32 false 3 2 1 (by norm_num) (by norm_num)
  have bad := (h 32 false 3 2 1 (by norm_num) (by norm_num)).2.2.2 _ inj (by omega)
  change frontier 32 3 2 1 ≤ loss false 3 1 1 (repair (min 32 32) false) at bad
  rw [(reversible_parity_repair 32 false 3 1 1 (by norm_num) (by norm_num)).2.2.1] at bad
  norm_num [frontier] at bad

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨false,3,2,1⟩,repair (min 0 32) false,repair (min 1 32) false,?_⟩
  intro eq
  change loss false 3 2 1 (repair (min 0 32) false) = loss false 3 2 1 (repair (min 1 32) false) at eq
  rw [(reversible_parity_repair 0 false 3 2 1 (by norm_num) (by norm_num)).2.2.1,
      (reversible_parity_repair 1 false 3 2 1 (by norm_num) (by norm_num)).2.2.1] at eq
  norm_num [frontier] at eq

def evidence : Registration arena (type_of% (@reversible_parity_repair)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reversible_parity_repair,shifted,shifted_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨shifted,?_,rfl,shifted_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def lossRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reversible_parity_repair) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.ReversibleParityRepair.reversible_parity_repair.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.ReversibleParityRepair.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p v => reading p v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.ReversibleParityRepair
    definition := none
    coordinates := #[1,2,3,4]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","arg","arg","body","body","body","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms lossRegistration

end Reg.D5.S3.Estimation.DecisionRisk.ReversibleParityRepair
