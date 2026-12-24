import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Compositions.BlecherRealRay
import Reg.Support.SingleDependentReadout

/-! Source-bound readout of the real-lit cell count in the physical proportion limit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Compositions.BlecherRealRay

open LeanInformationAudit Filter
open scoped BigOperators Topology
open _root_.BlecherIllumination
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => totalRealCells n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Tendsto (fun n : ℕ => (R.readout () () n : ℝ) / (totalBargraphCells n : ℝ))
    atTop (𝓝 (3 / 8 : ℝ))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  change Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / (totalBargraphCells n : ℝ))
    atTop (𝓝 (3 / 8 : ℝ)) at h
  simp only [Nat.cast_zero, zero_div] at h
  have heq : (0 : ℝ) = 3 / 8 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at heq

private theorem totalRealCells_zero : totalRealCells 0 = 0 := by
  rw [totalRealCells_eq_totalCells, totalCells]
  apply Finset.sum_eq_zero
  intro c _
  have lengthZero : c.length = 0 := Nat.eq_zero_of_le_zero c.length_le
  simp only [cellCount, lengthZero, Finset.sum_range_zero]

private theorem cellCount_one (c : Composition 1) : cellCount c = 1 := by
  have columnExists : 0 < c.length := (c.length_pos_iff).mpr (by decide)
  have lengthOne : c.length = 1 := le_antisymm c.length_le (Nat.succ_le_of_lt columnExists)
  have heightOne : height c 0 = 1 :=
    le_antisymm (height_le c columnExists) (Nat.succ_le_of_lt (height_pos c columnExists))
  have lowerLeftLit : CornerLit c 0 0 := by
    apply (cornerLit_iff_predecessor_cutoff c 0 0).mpr
    intro i hi
    exact (Nat.not_lt_zero i hi).elim
  have litBottoms : litCellBottoms c 0 = {0} := by
    ext b
    rw [mem_litCellBottoms, Finset.mem_singleton]
    constructor
    · intro h
      have hb : b < 1 := by simpa only [heightOne] using h.1
      exact Nat.lt_one_iff.mp hb
    · rintro rfl
      exact ⟨by simp only [heightOne, Nat.zero_lt_one], Or.inl lowerLeftLit⟩
  simp only [cellCount, lengthOne, Finset.sum_range_one, litBottoms, Finset.card_singleton]

private theorem totalRealCells_one : totalRealCells 1 = 1 := by
  calc
    totalRealCells 1 = totalCells 1 := totalRealCells_eq_totalCells 1
    _ = Fintype.card (Composition 1) * 1 := by
      unfold totalCells
      rw [Finset.sum_const_nat (fun c _ => cellCount_one c), Finset.card_univ]
    _ = 1 := by simp [composition_card]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change totalRealCells 0 ≠ totalRealCells 1
  rw [totalRealCells_zero, totalRealCells_one]
  exact zero_ne_one

def family : Registration arena (type_of% @totalRealCells_proportion_tendsto) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨totalRealCells_proportion_tendsto, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@totalRealCells_proportion_tendsto) (Realization signature) Unit Unit where
  unitName := `BlecherIllumination.totalRealCells_proportion_tendsto.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => totalRealCells n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.BlecherRealRay
    definition := none
    coordinates := #[]
    -- The natural numerator beneath its real cast in the sequence body.
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Compositions.BlecherRealRay
