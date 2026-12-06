import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.LatitudeEnsembleDefect

noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.LatitudeEnsembleDefect
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.LatitudeEnsembleDefect

universe u

abbrev gridSignature : Signature where
  Params := Type u
  State ι := Grid ι
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ ι := Grid ι
  Anchor := Empty
  finiteAnchor := inferInstance

private def uniform (g : Grid ι) : Grid ι :=
  {g with multiplier := fun _ => 1, contractive := fun _ => by simp}

def actual : Realization gridSignature.{u} :=
  realize gridSignature.{u} (fun _ _ g => g) (fun e => nomatch e)

def uniformResponse : Realization gridSignature.{u} :=
  realize gridSignature.{u} (fun _ _ g => uniform g) (fun e => nomatch e)

abbrev arena : Arena where
  signature := gridSignature.{u}
  Law Q := ∀ {ι : Type u} [Fintype ι] (g : Grid ι) [Nonempty ι],
    ∃ r : ℝ, IsGLB (Set.range fun z : ℂ => ‖g.outputArm - z • g.arm‖) r ∧
      IsGreatest (gaps (Q.readout () ι g)) (2*r) ∧
      (r = 0 ↔ ∃ z : ℂ, ∀ i, g.arm i ≠ 0 → g.multiplier i = z) ∧
      ∀ (E : Prep ι) i, ∃ a b : ℝ, ∃ u : ℂ, 0 ≤ a ∧ 0 ≤ b ∧ ‖u‖=1 ∧
        a+b=E.weight i ∧ (a:ℂ)*u + (b:ℂ)*(-u) = E.transverse i

private def testGrid : Grid (ULift.{u} Bool) where
  population := fun i => if i.down then 3/4 else 1/4
  nonneg := by intro i; rcases i with ⟨i⟩; cases i <;> norm_num
  le_one := by intro i; rcases i with ⟨i⟩; cases i <;> norm_num
  multiplier := fun i => if i.down then -1 else 1
  contractive := by intro i; rcases i with ⟨i⟩; cases i <;> norm_num

private theorem collapse_fails : ¬ arena.{u}.Law uniformResponse := by
  intro h
  obtain ⟨r,_,hr,hzero,_⟩ := h testGrid
  obtain ⟨s,_,hs,hszero,_⟩ := sharp_ramsey (uniform testGrid)
  have hsz : s = 0 := hszero.mpr ⟨1,fun _ _ => rfl⟩
  have heq : 2*r = 2*s := hr.unique hs
  obtain ⟨z,hz⟩ := hzero.mp (by linarith)
  have hi (i : ULift.{u} Bool) : testGrid.arm i ≠ 0 := by
    rcases i with ⟨i⟩; cases i <;> norm_num [Grid.arm,testGrid]
  have hf := hz ⟨false⟩ (hi ⟨false⟩)
  have ht := hz ⟨true⟩ (hi ⟨true⟩)
  have bad : (1:ℂ) = -1 := hf.trans ht.symm
  norm_num at bad

def family : Registration arena.{u} (arena.{u}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_ramsey,uniformResponse,collapse_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨uniformResponse,fun j h => (h (Subsingleton.elim j i)).elim,rfl,collapse_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨ULift.{u} Bool,testGrid,uniform testGrid,?_⟩
    intro h
    have bad : (-1:ℂ) = 1 := congrArg (fun (g : Grid (ULift.{u} Bool)) => g.multiplier ⟨true⟩) h
    norm_num at bad

def responseRegistration :
    LeanInformationAudit.Contract.Registration.{u+1,0,1,0,0,0,u+1,u,0,u,0,0}
      (@sharp_ramsey.{u}) (Realization gridSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.LatitudeEnsembleDefect.sharp_ramsey.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.LatitudeEnsembleDefect.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gridSignature.{u} (fun _ _ g => g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.LatitudeEnsembleDefect
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","arg","body","arg","fn","arg","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.LatitudeEnsembleDefect
