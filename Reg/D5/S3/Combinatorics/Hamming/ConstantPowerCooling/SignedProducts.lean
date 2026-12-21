import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SignedProducts
import Reg.Support.DependentFamily

/-! Observe the proposed common row. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.AffineCover

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SignedProducts

noncomputable section

abbrev signature : Signature.{0, 0, 0, 0, 0} where
  Params := Slopes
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
  Law M := ∀ (S : Slopes) (x : Fin 7) (v : Word), covers S →
    centered (shades S) x = M.readout () S v →
    (∀ y a, shades S y a = v a + ∑ j, shades S y j) ∧ signedProducts S

set_option maxHeartbeats 3000000 in
-- The constant unit array uses two copies of every intercept.
private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let S : Slopes := fun _ _ => 1
  let s : Labels := fun _ => 1
  let b : Labels := fun i => ⟨i.val % 7,Nat.mod_lt _ (by decide)⟩
  have h : covers S := by
    refine ⟨by unfold S; decide,?_⟩
    intro x y ne
    refine ⟨s,b,?_,?_⟩
    · unfold doubleCover s b
      decide +kernel
    · revert ne y x
      unfold S s
      decide +kernel
  have z : centered (shades S) 0 = (0 : Word) := by
    funext a
    change centered (shades S) 0 a = 0
    simp [centered,shades,S,shade]
  have eq := (law S 0 (fun _ => 1) h z).1 0 0
  simp [shades,S,shade] at eq

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(fun _ => 0), 0, (fun _ => 1), ?_⟩
  intro eq
  exact (by decide : (0 : Fin 3) ≠ 1) (congrFun eq 0)

def source_registration : Registration arena (type_of% (@signed_products)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_products, rejected, rejected_law⟩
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
    (@signed_products) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SignedProducts.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SignedProducts.source_registration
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
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SignedProducts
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

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SignedProducts
