import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Entanglement.MixedClockInvolution

noncomputable section
namespace Reg.D5.S3.Quantum.Entanglement.MixedClockInvolution
open Matrix
open scoped ComplexOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Entanglement.MixedClockInvolution
open _root_.D5.S3.Quantum.Dynamics.KickedIsingNegativityRefutation (partialTranspose)
open _root_.D5.S3.Resource.CompositeCones (separableCone)

abbrev visibility : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization visibility :=
  realize visibility (fun _ _ t => t) (fun e => nomatch e)

def alwaysVisible : Realization visibility :=
  realize visibility (fun _ _ _ => 1) (fun e => nomatch e)

/-- The selected t is the coefficient in the clock-order test for the path partial transpose. -/
abbrev arena : Arena where
  signature := visibility
  Law Q := ∀ {d : ℕ} (A U : Clock d) (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ 1)
    (_ : A.PosSemidef) (_ : Uᴴ = U) (_ : U * U = 1),
    (((partialTranspose (joint A U t))ᵀ).PosSemidef ↔
      (A - ((Q.readout () () t : ℝ):ℂ) • (U*A*U)).PosSemidef) ∧
    (separableCone (joint A U t) ↔ (A - (t:ℂ) • (U*A*U)).PosSemidef)

private theorem loss_matters : ¬ arena.Law alwaysVisible := by
  let A : Clock 2 := diagonal ![1,0]
  let U : Clock 2 := !![0,1;1,0]
  have ha : A.PosSemidef := PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hu : Uᴴ = U := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.conjTranspose_apply]
  have huu : U*U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.mul_apply,Fin.sum_univ_two]
  have ppt := (ppt_separable_iff A U 0 le_rfl zero_le_one ha hu huu).1.mpr (by simpa using ha)
  intro h
  have f := ((h A U 0 le_rfl zero_le_one ha hu huu).1.mp ppt).diag_nonneg (i := 1)
  norm_num [A,U,alwaysVisible,realize,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_two,Complex.le_def] at f

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ppt_separable_iff,alwaysVisible,loss_matters⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨alwaysVisible,fun j h => (h (Subsingleton.elim j i)).elim,rfl,loss_matters⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    exact ⟨(),0,1,zero_ne_one⟩

def visibilityRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@ppt_separable_iff) (Realization visibility) Unit Unit where
  unitName := `D5.S3.Quantum.Entanglement.MixedClockInvolution.ppt_separable_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.MixedClockInvolution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize visibility (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.MixedClockInvolution
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body",
        "fn","arg","arg","arg","arg","fn","arg","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Entanglement.MixedClockInvolution
