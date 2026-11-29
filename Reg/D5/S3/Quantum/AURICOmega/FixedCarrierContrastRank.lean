import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.FixedCarrierContrastRank
import D5.S3.Geometry.FixedCarrierGramRank.Lower
import Mathlib.Tactic.NormNum

/-! Test the rank threshold by overstating the budget on the threshold side of the equivalence. -/

namespace Reg.D5.S3.Quantum.AURICOmega.FixedCarrierContrastRank

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.FixedCarrierContrastRank (covers_all_readings_iff_five_le)
open Omega.Geometry.FixedCarrierGramRank (IsGramKernel impossible_rank_four)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => r) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ r => r.succ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ r : ℕ,
    (∀ t d : ℚ, 0 ≤ t → d ^ 2 ≤ 1 - t →
      ∃ (K : (ZMod 6 × ℤ) → (ZMod 6 × ℤ) → ℚ), IsGramKernel r K ∧ K 0 (3, 0) = 0 ∧
        ∃ g h : ZMod 6 × ℤ, K 0 g = t ∧ K 0 h = (1 + d) / 2 ∧ K g h = (1 - d) / 2) ↔
      5 ≤ R.readout () () r

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  -- Reporting four as five makes the threshold pass while the kernel still has budget four.
  have covers := (law 4).mpr (by decide)
  obtain ⟨K, hK, _, g, h, ht, ha, hb⟩ :=
    covers (8 / 9) (1 / 3) (by norm_num) (by norm_num)
  exact impossible_rank_four hK g h ht (by rw [ha, hb]; norm_num)

def family : Registration arena (type_of% @covers_all_readings_iff_five_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@covers_all_readings_iff_five_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := fun _ => ⟨(), 4, 5, by
    change (4 : ℕ) ≠ 5
    decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covers_all_readings_iff_five_le) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FixedCarrierContrastRank.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FixedCarrierContrastRank.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FixedCarrierContrastRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.FixedCarrierContrastRank
