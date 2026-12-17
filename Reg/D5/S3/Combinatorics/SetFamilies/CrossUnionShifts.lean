import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.SetFamilies.CrossUnionShifts

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamilies.CrossUnionShifts

open LeanInformationAudit Finset
open scoped BigOperators
open _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Fin 3 → CubeFamily n) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ G => productCard G) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

def emptyOnly (n : ℕ) : Fin 3 → CubeFamily n := fun _ => {∅}

theorem emptyOnly_cross {n t : ℕ} (ht : t ≤ n) : CrossOmit t (emptyOnly n) := by
  intro B hB
  have hb (i : Fin 3) : B i = ∅ := mem_singleton.mp (hB i)
  have he : univ.biUnion B = ∅ := by
    ext x
    simp [hb]
  simpa [he] using ht

theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0,(fun _ => (∅ : CubeFamily 0)),emptyOnly 0,?_⟩
  change productCard (fun _ => (∅ : CubeFamily 0)) ≠ productCard (emptyOnly 0)
  simp [productCard, emptyOnly]

def compressedArena : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ} {G : Fin 3 → CubeFamily n}, CrossOmit t G →
    ∃ C : Fin 3 → CubeFamily n, CrossOmit t C ∧ (∀ j, RightClosed (C j)) ∧
      productCard C = (show ℕ from R.readout () n G) ∧
        (∀ j k, ((C j).filter (fun A => A.card = k)).card =
          ((G j).filter (fun A => A.card = k)).card) ∧
        ∀ j, ∀ A ∈ C j, ∃ B ∈ G j, B.card = A.card

private theorem compressed_rejected : ¬ compressedArena.Law rejected := by
  intro h
  obtain ⟨C,_,_,hcard,_⟩ := h (G := emptyOnly 0) (emptyOnly_cross (by decide : 0 ≤ 0))
  have hle (j : Fin 3) : (C j).card ≤ 1 := by
    simpa [Fintype.card_fin] using card_le_univ (C j)
  have hp : productCard C ≤ 1 := by
    rw [productCard,Fin.prod_univ_three]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (hle 0) (hle 1)) (hle 2))
  change productCard C = 2 at hcard
  omega

def compressedFamilyRegistration :
    Registration compressedArena (type_of% (@compress_to_rightClosed)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compress_to_rightClosed,rejected,compressed_rejected⟩
  sensitivity := sensitivity compressedArena.Law actual rejected compressed_rejected
  dependence := actual_dependence

def walkArena : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ} {G : Fin 3 → CubeFamily n}, CrossOmit t G →
    ((show ℕ from R.readout () n G) : ℝ) ≤ (2:ℝ)^(3*n)*((Real.sqrt 5-1)/2)^(3*t) ∧
      (n < t → productCard G = 0) ∧
      (t ≤ n → ∃ g : Fin 3 → ℕ, (∀ j, g j ≤ n) ∧ 3*t ≤ ∑ j, g j ∧
        productCard G ≤ ∏ j, hitCount n (g j)) ∧
      (t = n → productCard G ≤ 1 ∧ (productCard G = 1 ↔ ∀ j, G j = {∅}))

private theorem walk_rejected : ¬ walkArena.Law rejected := by
  intro h
  have hbad := (h (n := 1) (t := 1) (G := emptyOnly 1) (emptyOnly_cross (by decide))).1
  change (2 : ℝ) ≤ (2:ℝ)^(3*1)*((Real.sqrt 5-1)/2)^(3*1) at hbad
  have hs₀ : (1 : ℝ) ≤ Real.sqrt 5 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hs₁ : Real.sqrt 5 ≤ (9/4 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hpow : ((Real.sqrt 5-1)/2)^3 ≤ (5/8:ℝ)^3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hu := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 2^3)
  norm_num at hbad hu
  linarith

def walkFamilyRegistration : Registration walkArena (type_of% (@family_walk_product)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@family_walk_product,rejected,walk_rejected⟩
  sensitivity := sensitivity walkArena.Law actual rejected walk_rejected
  dependence := actual_dependence

noncomputable def compressedRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@compress_to_rightClosed) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.compress_to_rightClosed.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SetFamilies.CrossUnionShifts.compressedFamilyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨compressedArena⟩
  objectArena := .source ⟨compressedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source compressedArena ⟨compressedFamilyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (realize signature (fun _ _ G => productCard G) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamilies.CrossUnionShifts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","arg","body","arg","arg","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def walkRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@family_walk_product) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.family_walk_product.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SetFamilies.CrossUnionShifts.walkFamilyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨walkArena⟩
  objectArena := .source ⟨walkArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source walkArena ⟨walkFamilyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (realize signature (fun _ _ G => productCard G) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamilies.CrossUnionShifts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.CrossUnionShifts
