import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Dynamics.ClosedBusLowFrequency

noncomputable section
namespace Reg.D5.S3.Quantum.Dynamics.ClosedBusLowFrequency
open Filter
open scoped Topology BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Dynamics.ClosedBusLowFrequency

abbrev phaseSignature : Signature where
  Params := ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization phaseSignature :=
  realize phaseSignature (fun _ _ P => P) (fun e => nomatch e)

def offset : Realization phaseSignature :=
  realize phaseSignature (fun _ _ P => P+1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := phaseSignature
  Law Q := ∀ (r : ℝ) (_ : 0 ≤ r) (_ : r ≤ 9/4) (a b : Response)
    (_ : ∀ e, Tendsto (fun N => velocity N a e) atTop (𝓝 0))
    (_ : ∀ e, Tendsto (fun N => velocity N b e) atTop (𝓝 0))
    (A B P : ℝ) (_ : Tendsto (fun N => energy N r a) atTop (𝓝 A))
    (_ : Tendsto (fun N => energy N r b) atTop (𝓝 B))
    (_ : Tendsto (fun N => crossPhase N r a b) atTop (𝓝 P)),
    16*(Q.readout () r P)^2 ≤ A*B

private theorem offset_fails : ¬ arena.Law offset := by
  intro h
  let z : Response := fun _ _ => 0
  have hv (e : Bool) : Tendsto (fun N => velocity N z e) atTop (𝓝 0) := by
    simpa [velocity,z] using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have he : Tendsto (fun N => energy N 0 z) atTop (𝓝 0) := by
    simpa [energy,force,z] using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have hp : Tendsto (fun N => crossPhase N 0 z z) atTop (𝓝 0) := by
    simpa [crossPhase,force,z] using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have bad := h 0 (by norm_num) (by norm_num) z z hv hv 0 0 0 he he hp
  norm_num [offset,realize] at bad

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@closed_cross_phase,offset,offset_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨offset,fun j h => (h (Subsingleton.elim j i)).elim,rfl,offset_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    exact ⟨0,0,1,zero_ne_one⟩

def phaseRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@closed_cross_phase) (Realization phaseSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.ClosedBusLowFrequency.closed_cross_phase.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.ClosedBusLowFrequency.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.ClosedBusLowFrequency
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "body","body","body","fn","arg","arg","fn","arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.ClosedBusLowFrequency
