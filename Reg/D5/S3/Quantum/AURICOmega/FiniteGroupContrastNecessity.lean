import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity
import Mathlib.Algebra.Group.ULift

/-! The signed rational contrast in the unit-overlap branch of the boundary classification. -/

namespace Reg.D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity
  (signed_boundary_of_psd_of_reflected_nonneg)
open LeanInformationAudit Matrix

set_option autoImplicit false

noncomputable section

universe u

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ d => d + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Type u} [Group G] [Finite G]
    (K : Matrix G G ℝ) (_ : K.PosSemidef) (_ : ∀ a, K a a = 1)
    (_ : ∀ c a b, K (c * a) (c * b) = K a b)
    (_ : ∀ c a b, K (a * c) (b * c) = K a b)
    {g h : G} {d : ℚ} (_ : 0 ≤ K h (h⁻¹ * g))
    (_ : (d : ℝ) = K 1 h - K g h) (_ : (d : ℝ) ^ 2 = 1 - K 1 g),
    (K 1 g = 0 ∧ (d = -1 ∨ d = 1)) ∨
    (K 1 g = 3 / 4 ∧ (d = -1 / 2 ∨ d = 1 / 2)) ∨
    (K 1 g = 1 ∧ R.readout () () d = 0)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let G := ULift.{u} Unit
  let K : Matrix G G ℝ := fun _ _ => 1
  have hPSD : K.PosSemidef := by
    convert posSemidef_vecMulVec_self_star (fun _ : G => (1 : ℝ)) using 1
    ext a b
    simp [K, vecMulVec_apply]
  have hfalse := h K hPSD (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (g := 1) (h := 1) (d := 0) (by norm_num [K]) (by norm_num [K]) (by norm_num [K])
  change ((1 : ℝ) = 0 ∧ _) ∨ (1 = 3 / 4 ∧ _) ∨ (1 = 1 ∧ (0 : ℚ) + 1 = 0) at hfalse
  norm_num at hfalse

def family :
    Registration arena.{u} (type_of% @signed_boundary_of_psd_of_reflected_nonneg.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_boundary_of_psd_of_reflected_nonneg.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), 0, 1, by change (0 : ℚ) ≠ 1; norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_boundary_of_psd_of_reflected_nonneg.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity
