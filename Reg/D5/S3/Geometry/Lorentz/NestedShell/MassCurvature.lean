import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.Lorentz.NestedShell.MassCurvature

noncomputable section
namespace Reg.D5.S3.Geometry.Lorentz.NestedShell.MassCurvature
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.NestedShell.MassCurvature

abbrev sig : Signature where
  Params := ℝ
  State _ := Stack
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Stack
  Anchor := Empty
  finiteAnchor := inferInstance

private def totals : Stack → ℝ × ℝ
  | .first s => (s.mass, s.rate)
  | .outer i s => ((totals i).1+s.mass, (totals i).2+s.rate)

/-- Collapse the radial distribution onto a single shell while keeping total load and rate. -/
def collapse (i : Stack) : Stack := .first ⟨radius i, (totals i).1, (totals i).2⟩

def actual : Realization sig := realize sig (fun _ _ i => i) (fun e => nomatch e)
def compressed : Realization sig := realize sig (fun _ _ i => collapse i) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q := ∀ (c : ℝ) (i : Stack) (_ : Ordered c i) (_ : PositiveOuterRoots c i),
    deriv (deriv (exterior c i)) 0 ≤ 0 ∧
      (deriv (deriv (exterior c (Q.readout () c i))) 0 = 0 ↔ ¬Active i)

private def inner : Stack := .first ⟨4,1,1⟩
private def pair : Stack := .outer inner ⟨9,1,-1⟩

private theorem compressed_fails : ¬arena.Law compressed := by
  intro h
  have hs4 : Real.sqrt 4 = 2 := by norm_num
  have hs9 : Real.sqrt 9 = 3 := by norm_num
  have hi : gap 0 inner 0 = 3/2 := by
    change Real.sqrt (4-2*0) - (1+0*1)/Real.sqrt 4 = _
    norm_num
  have ho : PositiveOuterRoots 0 pair := by
    change True ∧ 0 < Real.sqrt (9-4+(gap 0 inner 0)^2) - _ / Real.sqrt 9
    rw [hi,hs9]; constructor
    · trivial
    · have hh : 1 < Real.sqrt (9-4+(3/2:ℝ)^2) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
      change 0 < Real.sqrt (9-4+(3/2:ℝ)^2) - (1+0*(-1))/3
      linarith
  have bad := (h 0 pair (by norm_num [pair,inner,Ordered,radius]) ho).2.mp
  have active : Active pair := Or.inl (by norm_num [inner,Active])
  have he : exterior 0 (compressed.readout () 0 pair) = fun _ => junction 9 0 2 := by
    funext t
    change junction 9 0 (1+1+t*(1+(-1))) = _
    ring_nf
  rw [he] at bad
  exact bad (by simp) active

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exterior_curvature, compressed, compressed_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨compressed,fun j h => (h (Subsingleton.elim j i)).elim,rfl,compressed_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    exact ⟨0,inner,pair,by intro h; cases h⟩

def curvatureRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@exterior_curvature) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.NestedShell.MassCurvature.exterior_curvature.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.NestedShell.MassCurvature.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ i => i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.NestedShell.MassCurvature
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","arg","fn","arg","fn","arg","fn","arg","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Lorentz.NestedShell.MassCurvature
