import D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The upper endpoint controls exact fit in the registered readout family. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport
open ClockReadoutBox ClockOffsetMidpoint ClockOffsetSeparation
open FiniteRateDelayStability (activation)
open LeanInformationAudit Real Set

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ × ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ => upperReadout) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (1, 0), (1, 1), ?_⟩
  change upperReadout (1, 0) ≠ upperReadout (1, 1)
  have hpositive : 0 < upperReadout (1, 1) := by
    unfold upperReadout
    exact lt_min
      (mul_pos (div_pos (sinh_pos_iff.mpr (by norm_num)) (sinh_pos_iff.mpr one_pos)) one_pos)
      (add_pos_of_pos_of_nonneg (mul_pos (cosh_pos 1) one_pos)
        (mul_nonneg (sinh_pos_iff.mpr one_pos).le (sqrt_nonneg _)))
  have hzero : upperReadout (1, 0) = 0 := by
    unfold upperReadout
    simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_add]
    exact min_eq_left (mul_nonneg (sinh_pos_iff.mpr one_pos).le (sqrt_nonneg _))
  rw [hzero]
  exact ne_of_lt hpositive

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (rate : Fin (n + 2) → ℝ) (b xl xh yl yh : ℝ),
    0 < b → 0 < rate 0 → (∀ j ≠ 0, 4 * b ≤ activation rate j - activation rate 0) →
    yl ≤ yh →
    let J := log 2 / sqrt 2
    let d := rate 0 * b
    let a := max 0 xl
    let q := min (J * sinh (3 * d)) xh
    let c := sinh (4 * d) / sinh (3 * d)
    (∃ u, |u| ≤ b ∧ ∃ r : Fin 2 → ℝ,
      r 0 ∈ Icc xl xh ∧ r 1 ∈ Icc yl yh ∧ Fits (firstColumns rate b u) r 0) ↔
    a ≤ q ∧ c * a ≤ yh ∧ yl ≤ R.readout () () (d, q)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let rate : Fin 2 → ℝ := fun j => if j = 0 then log 2 else log 2 / 5
  have hs : 0 < rate 0 := by simpa [rate] using log_pos (by norm_num : (1 : ℝ) < 2)
  have hg : ∀ j ≠ 0, 4 * (1 : ℝ) ≤ activation rate j - activation rate 0 := by
    intro j hj
    have hlog : 0 < log 2 := by positivity
    have h0 : rate 0 = log 2 := ite_eq_left_iff.mpr fun _ => rfl
    have hj' : rate j = log 2 / 5 := ite_eq_right_iff.mpr fun h => (hj h).elim
    unfold activation
    rw [h0, hj']
    field_simp [hlog.ne']
    linarith
  let r := fun i => firstColumns rate 1 0 0 i
  let table : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
  have hm (i : Fin 2) : weightedReadout (firstColumns rate 1 0) table i = r i := by
    simp [weightedReadout, table, r]
  have hfit : Fits (firstColumns rate 1 0) r 0 := by
    refine ⟨table, ?_, ?_, ?_⟩
    · intro j
      unfold table
      split_ifs <;> norm_num
    · norm_num [table, Fin.sum_univ_two]
    · intro i
      rw [hm]
      simp
  have hmodel : ∃ u, |u| ≤ (1 : ℝ) ∧ ∃ observation : Fin 2 → ℝ,
      observation 0 ∈ Icc (r 0) (r 0) ∧ observation 1 ∈ Icc (r 1) (r 1) ∧
      Fits (firstColumns rate 1 u) observation 0 := by
    exact ⟨0, by simp, r, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, hfit⟩
  have hbad := ((h rate 1 (r 0) (r 0) (r 1) (r 1)
    (by norm_num) hs hg le_rfl).1 hmodel).2.2
  change r 1 ≤ 0 at hbad
  have hpos : 0 < r 1 := by
    unfold r
    rw [first_column rate 1 0 (by norm_num) (by simp) hs 1]
    apply mul_pos (div_pos (log_pos (by norm_num)) (sqrt_pos.2 (by norm_num)))
    apply sinh_pos_iff.2
    norm_num
    linarith
  exact (not_lt_of_ge hbad) hpos

def source : Registration arena (type_of% @first_activation_box_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨first_activation_box_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@first_activation_box_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox
