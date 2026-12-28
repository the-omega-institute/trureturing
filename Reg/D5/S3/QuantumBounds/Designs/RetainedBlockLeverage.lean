import D5.S3.QuantumBounds.Designs.RetainedBlockLeverage
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.QuantumBounds.Designs.RetainedBlockLeverage

open _root_.D5.S3.QuantumBounds.Designs.RetainedBlockLeverage
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Finset
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

universe e i a

private abbrev scoreSignature := signature Unit (fun _ => ℝ) (fun _ => ℝ)
private def identity := realize scoreSignature (fun _ _ z => z) (fun q => nomatch q)
private def oneReadout := realize scoreSignature (fun _ _ _ => 1) (fun q => nomatch q)
private def zeroReadout := realize scoreSignature (fun _ _ _ => 0) (fun q => nomatch q)

private theorem dependence : ObservationalDependence scoreSignature identity := by
  intro _
  exact ⟨(), 0, 1, zero_ne_one⟩

private abbrev retainedArena : Arena where
  signature := scoreSignature
  Law R := ∀ {E : Type e} {I : Type i} {A : Type a}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype A] [DecidableEq I] (key : A → E) (owner : A → I) (v : I → E) (s : Finset I),
    let d : ℝ := Module.finrank ℝ E
    let m := ∑ x ∈ univ.filter (fun x => owner x ∉ s), ‖key x‖ ^ 2
    R.readout () () (∑ j ∈ s, score key owner j (v j)) ≤
      d - (d - 1 + Real.sqrt (1 + m)) ^ 2 / (d + ∑ x, ‖key x‖ ^ 2)

private theorem retained_rejected : ¬ retainedArena.{e,i,a}.Law oneReadout := by
  intro law
  let E := EuclideanSpace ℝ (ULift.{e} (Fin 0))
  let key : ULift.{a} Unit → E := fun _ => 0
  let owner : ULift.{a} Unit → ULift.{i} Unit := fun _ => ⟨()⟩
  let v : ULift.{i} Unit → E := fun _ => 0
  have h := law key owner v (∅ : Finset (ULift.{i} Unit))
  change (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) -
    ((Module.finrank ℝ E : ℝ) - 1 + Real.sqrt (1 + _)) ^ 2 /
      ((Module.finrank ℝ E : ℝ) + _) at h
  norm_num [E, key, finrank_euclideanSpace] at h

def retainedSource.{E,I,A} :
    Registration retainedArena.{E,I,A} (type_of% @retained_bound.{E,I,A}) where
  actual := identity
  bridge := Iff.rfl
  variation := ⟨@retained_bound.{E,I,A}, oneReadout, retained_rejected⟩
  sensitivity := sensitivity retainedArena.Law identity oneReadout retained_rejected
  dependence := dependence

private abbrev fullArena : Arena where
  signature := scoreSignature
  Law R := ∀ {E : Type e} {I : Type i}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq I]
    {J : Type a} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (key : I × J → E) (v : I → E) (_ : ∀ x, ‖key x‖ = 1) (_ : ∀ j, ‖v j‖ = 1),
    let d : ℝ := Module.finrank ℝ E
    let n : ℝ := Fintype.card I
    let b : ℝ := Fintype.card J
    let total := ∑ j, score key Prod.fst j (v j)
    total ≤ R.readout () () (min (n * b * d / (n * b + d)) (n * b / (1 + b))) ∧
    (total = n * b * d / (n * b + d) ↔
      (∀ j k, key (j, k) = v j ∨ key (j, k) = -v j) ∧
      ∀ x : E, ∑ j, ⟪v j, x⟫_ℝ ^ 2 = (n / d) * ‖x‖ ^ 2) ∧
    (total = n * b / (1 + b) ↔
      (∀ j k, key (j, k) = v j ∨ key (j, k) = -v j) ∧
      Pairwise fun j k => ⟪v j, v k⟫_ℝ = 0)

private theorem full_rejected : ¬ fullArena.{e,i,a}.Law zeroReadout := by
  intro law
  let D := ULift.{e} (Fin 1)
  let E := EuclideanSpace ℝ D
  let f : E := EuclideanSpace.basisFun D ℝ ⟨0⟩
  let key : ULift.{i} Unit × ULift.{a} Unit → E := fun _ => f
  let v : ULift.{i} Unit → E := fun _ => f
  have hf : ‖f‖ = 1 := (EuclideanSpace.basisFun D ℝ).norm_eq_one _
  have hbad := (law key v (fun _ => hf) (fun _ => hf)).1
  change (∑ j, score key Prod.fst j (v j)) ≤ 0 at hbad
  have hs (j : ULift.{i} Unit) : score key Prod.fst j (v j) = 1 / 2 := by
    have hh (x : ULift.{i} Unit × ULift.{a} Unit) : x.1 = j := Subsingleton.elim _ _
    norm_num [score, key, v, hh, hf]
  simp_rw [hs, sum_const, card_univ, nsmul_eq_mul] at hbad
  norm_num at hbad

def fullSource.{E,I,J} :
    Registration fullArena.{E,I,J} (type_of% @full_bound.{E,I,J}) where
  actual := identity
  bridge := Iff.rfl
  variation := ⟨@full_bound.{E,I,J}, zeroReadout, full_rejected⟩
  sensitivity := sensitivity fullArena.Law identity zeroReadout full_rejected
  dependence := dependence

def retainedAudit.{E,I,A} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@retained_bound.{E,I,A}) (Realization scoreSignature) Unit Unit where
  unitName := .str ``retained_bound "audit"
  realizationName := ``retainedSource
  realizationSource := none
  generated := false
  arena := .source ⟨retainedArena.{E,I,A}⟩
  objectArena := .source ⟨retainedArena.{E,I,A}⟩
  catalog := .anonymous
  localNames := false
  realization := .source retainedArena.{E,I,A} ⟨retainedSource.{E,I,A}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ z => z) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.RetainedBlockLeverage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := some #["fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def fullAudit.{E,I,J} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@full_bound.{E,I,J}) (Realization scoreSignature) Unit Unit where
  unitName := .str ``full_bound "audit"
  realizationName := ``fullSource
  realizationSource := none
  generated := false
  arena := .source ⟨fullArena.{E,I,J}⟩
  objectArena := .source ⟨fullArena.{E,I,J}⟩
  catalog := .anonymous
  localNames := false
  realization := .source fullArena.{E,I,J} ⟨fullSource.{E,I,J}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ z => z) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.RetainedBlockLeverage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev majorityArena : Arena where
  signature := scoreSignature
  Law R := ∀ {E : Type e} {I : Type i}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq I]
    {J : Type a} [Fintype I] [Fintype J] [Nonempty J]
    (key : I × J → E) (v : I → E) (_ : ∀ x, ‖key x‖ = 1) (_ : ∀ j, ‖v j‖ = 1)
    (s : Finset I) (_ : s.Nonempty) (_ : ∀ j ∈ s, 1 / 2 <
      R.readout () () (score key Prod.fst j (v j))),
    let d : ℝ := Module.finrank ℝ E
    let n : ℝ := Fintype.card I
    let b : ℝ := Fintype.card J
    (s.card : ℝ) / 2 < d -
      (d - 1 + Real.sqrt (1 + (Fintype.card I - s.card : ℕ) * b)) ^ 2 / (d + n * b) ∧
    (s.card : ℝ) * b < d * (2 * b - 1) ∧ 1 < b

private theorem majority_rejected : ¬ majorityArena.{e,i,a}.Law oneReadout := by
  intro law
  let D := ULift.{e} (Fin 1)
  let E := EuclideanSpace ℝ D
  let f : E := EuclideanSpace.basisFun D ℝ ⟨0⟩
  let key : ULift.{i} Unit × ULift.{a} Unit → E := fun _ => f
  let v : ULift.{i} Unit → E := fun _ => f
  have hf : ‖f‖ = 1 := (EuclideanSpace.basisFun D ℝ).norm_eq_one _
  have hpred (j : ULift.{i} Unit) (_ : j ∈ (univ : Finset (ULift.{i} Unit))) :
      1 / 2 < oneReadout.readout () () (score key Prod.fst j (v j)) := by
    change (1 : ℝ) / 2 < 1
    norm_num
  have h := (law key v (fun _ => hf) (fun _ => hf) univ univ_nonempty hpred).2.2
  norm_num at h

def majoritySource.{E,I,J} :
    Registration majorityArena.{E,I,J} (type_of% @majority_count.{E,I,J}) where
  actual := identity
  bridge := Iff.rfl
  variation := ⟨@majority_count.{E,I,J}, oneReadout, majority_rejected⟩
  sensitivity := sensitivity majorityArena.Law identity oneReadout majority_rejected
  dependence := dependence
def majorityAudit.{E,I,J} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@majority_count.{E,I,J}) (Realization scoreSignature) Unit Unit where
  unitName := .str ``majority_count "audit"
  realizationName := ``majoritySource
  realizationSource := none
  generated := false
  arena := .source ⟨majorityArena.{E,I,J}⟩
  objectArena := .source ⟨majorityArena.{E,I,J}⟩
  catalog := .anonymous
  localNames := false
  realization := .source majorityArena.{E,I,J} ⟨majoritySource.{E,I,J}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ z => z) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.RetainedBlockLeverage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "domain", "body", "body", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuantumBounds.Designs.RetainedBlockLeverage
