import LeanInformationAuditInterface.Contract.Registration
import D5.S3.TotalVariation.AffineClassIdentifiability
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.TotalVariation.AffineClassIdentifiability
open _root_.D5.S3.TotalVariation.AffineClassIdentifiability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open Finset

abbrev referenceSig : Signature := SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
def referenceActual : Realization referenceSig := realize referenceSig (fun _ _ x => x) (fun e => nomatch e)
def referenceErased : Realization referenceSig := realize referenceSig (fun _ _ _ => 0) (fun e => nomatch e)
private theorem referenceDependence : ObservationalDependence referenceSig referenceActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  change (0:ℕ)≠1
  decide

abbrev referenceArena : Arena where
  signature := referenceSig
  Law R := ∀ {n d : ℕ} (C : Columns n d) (label : Fin n → ℕ) (r : ℕ)
    (_spans : ∀ i, C i ∈ affineSpan ℝ (C '' {k | label k=r})) (f : ℕ → ℝ),
    identifiable C (fun i => f (label i)) ↔ ∀ i, f (label i)=f (R.readout () () r)

private theorem referenceFails : ¬ referenceArena.Law referenceErased := by
  intro h
  let C : Columns 1 1 := fun _ _ => 0
  let label : Fin 1 → ℕ := fun _ => 1
  let f : ℕ → ℝ := fun k => k
  have spans : ∀ i, C i ∈ affineSpan ℝ (C '' {k | label k=1}) :=
    fun i => subset_affineSpan ℝ _ ⟨i,rfl,rfl⟩
  have yes := (spanning_class C label 1 spans f).mpr (fun _ => rfl)
  have bad := ((h C label 1 spans f).mp yes) 0
  norm_num [referenceErased,realize,f,label] at bad

def referenceEvidence : Registration referenceArena (type_of% (@spanning_class)) where
  actual := referenceActual
  bridge := Iff.rfl
  variation := ⟨@spanning_class,referenceErased,referenceFails⟩
  sensitivity := SingleDependentReadout.sensitivity referenceArena.Law referenceActual referenceErased referenceFails
  dependence := referenceDependence

def referenceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spanning_class) (Realization referenceSig) Unit Unit where
  unitName := `D5.S3.TotalVariation.AffineClassIdentifiability.spanning_class.audit
  realizationName := `Reg.D5.S3.TotalVariation.AffineClassIdentifiability.referenceEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨referenceArena⟩
  objectArena := .source ⟨referenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source referenceArena ⟨referenceEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize referenceSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the reference.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.AffineClassIdentifiability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","body","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev partitionSig : Signature := SingleDependentReadout.signature ℕ (fun n => Fin n → Bool) (fun n => Fin n → Bool)
def partitionActual : Realization partitionSig := realize partitionSig (fun _ _ x => x) (fun e => nomatch e)
def partitionErased : Realization partitionSig := realize partitionSig (fun _ _ _ => (fun _ => false)) (fun e => nomatch e)
private theorem partitionDependence : ObservationalDependence partitionSig partitionActual := by
  intro _
  refine ⟨1,(fun _ => false),(fun _ => true),?_⟩
  intro e
  have := congrFun e (0 : Fin 1)
  contradiction

abbrev partitionArena : Arena where
  signature := partitionSig
  Law R := ∀ {n d : ℕ} (C : Columns n d) (s : Fin n → Bool) (w : Weights n)
    (_hw : ∀ i, 0≤w i) (_hp : 0 < sideMass s w)
    (_hb : sideMass s w=sideMass (fun i => !(s i)) w)
    (_hc : observe C (fun i => if s i then w i else -w i)=0),
    ∃ p q : Weights n, law p ∧ law q ∧ observe C p=observe C q ∧
      sideMass (R.readout () n s) p=1 ∧ sideMass s q=0 ∧
      IsLeast (Set.range (pairRisk C s p q)) (1/2:ℝ)

private theorem partitionFails : ¬ partitionArena.Law partitionErased := by
  intro h
  let C : Columns 2 1 := fun _ _ => 0
  let s : Fin 2 → Bool := fun i => decide (i=0)
  let w : Weights 2 := fun _ => 1
  have hp : 0 < sideMass s w := by norm_num [sideMass,s,w,Fin.sum_univ_two]
  have hb : sideMass s w=sideMass (fun i => !(s i)) w := by norm_num [sideMass,s,w,Fin.sum_univ_two]
  have hc : observe C (fun i => if s i then w i else -w i)=0 := by
    funext j; simp [observe,mean,C]
  obtain ⟨p,q,_,_,_,bad,_,_⟩ := h C s w (fun _ => zero_le_one) hp hb hc
  simp [partitionErased,realize,sideMass] at bad

def partitionEvidence : Registration partitionArena (type_of% (@signed_collision)) where
  actual := partitionActual
  bridge := Iff.rfl
  variation := ⟨@signed_collision,partitionErased,partitionFails⟩
  sensitivity := SingleDependentReadout.sensitivity partitionArena.Law partitionActual partitionErased partitionFails
  dependence := partitionDependence

def partitionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_collision) (Realization partitionSig) Unit Unit where
  unitName := `D5.S3.TotalVariation.AffineClassIdentifiability.signed_collision.audit
  realizationName := `Reg.D5.S3.TotalVariation.AffineClassIdentifiability.partitionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨partitionArena⟩
  objectArena := .source ⟨partitionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source partitionArena ⟨partitionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize partitionSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the partition.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.AffineClassIdentifiability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","arg","body","arg","body","arg","arg","arg","fn","arg","fn","arg","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.TotalVariation.AffineClassIdentifiability
