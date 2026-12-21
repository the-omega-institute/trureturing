import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectedBalance
import Reg.Support.DependentFamily

/-! Observe the proposed common row. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.AffineCover

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectedBalance

noncomputable section

abbrev signature : Signature.{0, 0, 0, 0, 0} where
  Params := Rows
  State _ := Word
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Word
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena.{0, 0, 0, 0, 0} where
  signature := signature
  Law M := ∀ (R : Rows) (x : Fin 7) (v : Word), projected R →
    centered R x = M.readout () R v → ∀ y a, R y a = v a + ∑ j, R y j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h : projected (fun _ => 0) := by
    intro x y ne t
    revert t
    exact (by decide +kernel : ∀ i j : Fin 7, i ≠ j → ∀ z : Fin 3,
      7 ∣ ∑ a ∈ Finset.univ.filter (fun _ : Fin 7 => (0 : Fin 3) - 0 = z),
        weight i a * weight j a) x y ne
  have eq := law (fun _ => 0) 0 (fun _ => 1) h (by funext a; simp [centered, rejected, realize] <;> rfl) 0 0
  simp at eq

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(fun _ => 0), 0, (fun _ => 1), ?_⟩
  intro eq
  exact (by decide : (0 : Fin 3) ≠ 1) (congrFun eq 0)

def source_registration : Registration arena (type_of% (@projected_balance)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projected_balance, rejected, rejected_law⟩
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
    (@projected_balance) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectedBalance.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectedBalance.source_registration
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
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectedBalance
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","domain","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectedBalance
