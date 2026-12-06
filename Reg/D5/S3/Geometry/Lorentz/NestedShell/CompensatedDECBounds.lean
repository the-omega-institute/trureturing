import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.Lorentz.NestedShell.CompensatedDECBounds

/-! Registration of the observed dependence on the physical radius ratio. -/
noncomputable section
namespace Reg.D5.S3.Geometry.Lorentz.NestedShell.CompensatedDECBounds

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.NestedShell.CompensatedDECBounds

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
def zeroRadius : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q := ∀ (y : ℝ), 0<y → y<1 →
    Fits y (ceiling (Q.readout () () y)) ∧ ∃ seq : ℕ → Pair y,
      Filter.Tendsto (fun n => response (seq n)) Filter.atTop (nhds (ceiling y))

private theorem zeroRadius_fails : ¬arena.Law zeroRadius := by
  intro h
  obtain ⟨seq,hseq⟩ := (sharp (1/2) (by norm_num) (by norm_num)).2
  have bounds (n : ℕ) := ((h (1/2) (by norm_num) (by norm_num)).1 (seq n)).2.1.le
  have hlim := (continuous_fst.tendsto _).comp hseq
  have hbound := le_of_tendsto hlim (Filter.Eventually.of_forall bounds)
  change (ceiling (1/2)).1 ≤ (ceiling 0).1 at hbound
  norm_num [ceiling,floorRoot,vac,Real.sq_sqrt,div_pow] at hbound

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp, zeroRadius, zeroRadius_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroRadius, fun j h => (h (Subsingleton.elim j i)).elim, rfl, zeroRadius_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    intro equal
    have h : (0:ℝ) = 1 := equal
    norm_num at h

def shellRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@sharp) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.NestedShell.CompensatedDECBounds.sharp.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.NestedShell.CompensatedDECBounds.family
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
    owner := `D5.S3.Geometry.Lorentz.NestedShell.CompensatedDECBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Lorentz.NestedShell.CompensatedDECBounds
