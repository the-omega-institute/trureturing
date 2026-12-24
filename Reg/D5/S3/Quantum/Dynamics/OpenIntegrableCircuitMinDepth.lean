import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
open _root_.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
open _root_.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitDepthRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace PathLayers
abbrev signature : Signature where
  Params := ℕ
  State _ := Finset ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := List Gate
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N S => circuit N S) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (_h : 1 ≤ N) (S : Finset ℕ) (L : ℕ),
    RunsIn N (R.readout () N S) L ↔ ∃ g : ℕ → ℕ, (∀ k ≤ N, g k < L) ∧
      ∀ k < N, if k+1 ∈ S then g k < g (k+1) else g (k+1) < g k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := (h 1 (by decide) ∅ 0).mp ⟨id, by simp [rejected, realize], by simp [rejected, realize]⟩
  obtain ⟨g,hg,_⟩ := he
  have := hg 0 (by decide)
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, ∅, {1}, by decide⟩

def source_registration : Registration arena (type_of% @runsIn_iff_pathLayers) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨runsIn_iff_pathLayers, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@runsIn_iff_pathLayers) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.runsIn_iff_pathLayers.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.PathLayers.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N S => circuit N S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end PathLayers

namespace RunCap
abbrev signature : Signature where
  Params := ℕ
  State _ := Finset ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := List Gate
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N S => circuit N S) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (S : Finset ℕ) (L : ℕ), RunsIn N (R.readout () N S) L ↔ RunCap N S L

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcap := (h 0 ∅ 0).mp ⟨id, by simp [rejected, realize], by simp [rejected, realize]⟩
  have := hcap 0 0 le_rfl le_rfl (Or.inl (by omega))
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, ∅, {1}, by decide⟩

def source_registration : Registration arena (type_of% @runsIn_iff_runCap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨runsIn_iff_runCap, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@runsIn_iff_runCap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.runsIn_iff_runCap.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.RunCap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N S => circuit N S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end RunCap

namespace DepthCap
abbrev signature : Signature where
  Params := ℕ
  State _ := Finset ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := List Gate
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N S => circuit N S) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (S : Finset ℕ) (L : ℕ), depth N (R.readout () N S) ≤ L ↔ RunCap N S L

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz : depth 0 (rejected.readout () 0 ∅) ≤ 0 := Nat.sInf_le ⟨id, by simp [rejected, realize], by simp [rejected, realize]⟩
  have hcap := (h 0 ∅ 0).mp hz
  have := hcap 0 0 le_rfl le_rfl (Or.inl (by omega))
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, ∅, {1}, by decide⟩

def source_registration : Registration arena (type_of% @depth_le_iff_runCap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨depth_le_iff_runCap, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depth_le_iff_runCap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.depth_le_iff_runCap.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.DepthCap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N S => circuit N S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end DepthCap

namespace Complement
abbrev signature : Signature where
  Params := ℕ
  State _ := Finset ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := List Gate
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N S => circuit N S) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (S : Finset ℕ),
    depth N (circuit N (Finset.Icc 1 N \ S)) = depth N (R.readout () N S)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz : depth 0 (rejected.readout () 0 ∅) ≤ 0 := Nat.sInf_le ⟨id, by simp [rejected, realize], by simp [rejected, realize]⟩
  have hh := (depth_le_iff_runCap 0 (Finset.Icc 1 0 \ ∅) 0).mp ((h 0 ∅).trans_le hz)
  have := hh 0 0 le_rfl le_rfl (Or.inl (by omega))
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, ∅, {1}, by decide⟩

def source_registration : Registration arena (type_of% @depth_complement) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨depth_complement, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depth_complement) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.depth_complement.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.Complement.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N S => circuit N S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Complement

namespace AllCardinalities
abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N k => minDepth N k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N k : ℕ) (_h : k ≤ N), R.readout () N k = N / (min k (N-k)+1)+1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 0 0 le_rfl
  simp [rejected, realize] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨2, 0, 1, ?_⟩
  change minDepth 2 0 ≠ minDepth 2 1
  rw [minDepth_all 2 0 (by decide), minDepth_all 2 1 (by decide)]
  decide

def source_registration : Registration arena (type_of% @minDepth_all) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨minDepth_all, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minDepth_all) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.minDepth_all.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.AllCardinalities.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N k => minDepth N k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end AllCardinalities

namespace Unique
abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N k => min k (N-k)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N k : ℕ) (_h : k ≤ N), (∃! S, OptimalPlacement N k S) ↔ R.readout () N k+1 ∣ N+1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := (h 4 2 (by decide)).mpr (by simp [rejected, realize])
  have hd := (unique_optimizer_iff 4 2 (by decide)).mp he
  norm_num at hd

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨2, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @unique_optimizer_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unique_optimizer_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unique_optimizer_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.unique_optimizer_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.Unique.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N k => min k (N-k)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Unique

namespace Placement
abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N k => min k (N-k)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N k : ℕ) (_h : k ≤ N) (S : Finset ℕ)
    (_hS : OptimalPlacement N k S) (_hd : R.readout () N k+1 ∣ N+1),
    S = if k ≤ N-k then (Finset.Icc 1 N).filter (fun j => (N/(k+1)+1) ∣ j)
        else Finset.Icc 1 N \ (Finset.Icc 1 N).filter (fun j => (N/(N-k+1)+1) ∣ j)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hr : RunsIn 4 (circuit 4 {1,3}) 2 :=
    ⟨fun i => [0,0,0,1,1].getD i 0, by decide, by decide⟩
  have hm : minDepth 4 2 = 2 := minDepth_all 4 2 (by decide)
  have hd : depth 4 (circuit 4 {1,3}) = 2 := by
    apply le_antisymm (Nat.sInf_le hr)
    rw [← hm]
    exact Nat.sInf_le ⟨{1,3}, by decide, by decide, rfl⟩
  have ho : OptimalPlacement 4 2 {1,3} := ⟨by decide, by decide, hd.trans hm.symm⟩
  have he := h 4 2 (by decide) {1,3} ho (by simp [rejected, realize])
  exact (by decide : ({1,3} : Finset ℕ) ≠
    if 2 ≤ 4-2 then (Finset.Icc 1 4).filter (fun j => (4/(2+1)+1) ∣ j)
      else Finset.Icc 1 4 \ (Finset.Icc 1 4).filter (fun j => (4/(4-2+1)+1) ∣ j)) he

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨2, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @optimizer_eq_of_dvd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨optimizer_eq_of_dvd, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimizer_eq_of_dvd) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.optimizer_eq_of_dvd.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth.Placement.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N k => min k (N-k)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Placement

end
end Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
