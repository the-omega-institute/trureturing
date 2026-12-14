import D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source registrations for the normalized clock and the slower-leg weight. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs
open _root_.D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs

noncomputable section

universe u

private abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private instance liftInner : InnerProductSpace ℝ (ULift.{u} ℝ) where
  __ := (inferInstance : NormedSpace ℝ (ULift.{u} ℝ))
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℝ) x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

private theorem dependence (f : ℝ → ℝ) (h : f 0 ≠ f 1) :
    ObservationalDependence signature (realize signature (fun _ _ s => f s) (fun e => nomatch e)) :=
  fun _ => ⟨(), 0, 1, h⟩

namespace One

private def actual : Realization signature :=
  realize signature (fun _ _ s => Real.sqrt (1 - s)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : E) (s h : ℝ),
      ((∃ p, p.length = 1 ∧ Realizes m s h p) ↔
        s = ‖m‖ ^ 2 ∧ s ≤ 1 ∧ h = R.readout () () s) ∧
      (s = ‖m‖ ^ 2 → ∀ p, Realizes m s h p → ∀ z ∈ p, z.2 = m)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let m : ULift.{u} ℝ := 0
  have hw := (one_leg_iff m 0 1).1.mpr (by norm_num [m])
  have hb := ((h m 0 1).1.mp hw).2.2
  change (1 : ℝ) = -1 at hb
  norm_num at hb

def source : Registration arena.{u} (type_of% @one_leg_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_leg_iff.{u}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence (fun s => Real.sqrt (1 - s)) (by norm_num)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@one_leg_iff.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs.one_leg_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs.One.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => Real.sqrt (1 - s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "arg",
        "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end One

namespace Two

private def actual : Realization signature :=
  realize signature (fun _ _ s => Real.sqrt (1 - s)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (m : E) (s h : ℝ), ‖m‖ ^ 2 < s →
      ((∃ p, p.length = 2 ∧ Realizes m s h p) ↔
        s ≤ 1 ∧ twoLegLower ‖m‖ s ≤ h ∧ h ≤ R.readout () () s) ∧
      ((∃ p, p.length = 2 ∧ Realizes m s h p) →
        ∃ e : E, ‖e‖ = 1 ∧ ‖m‖ • e = m ∧
          ∃ p, p.length = 2 ∧ Realizes m s h p ∧ Along e p)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let m : ULift.{u} ℝ := 0
  have hm : ‖m‖ ^ 2 < (1 : ℝ) := by norm_num [m]
  have hw := (two_leg_range m 1 0 hm).1.mpr (by norm_num [twoLegLower])
  have hb := ((h m 1 0 hm).1.mp hw).2.2
  change (0 : ℝ) ≤ -1 at hb
  norm_num at hb

def source : Registration arena.{u} (type_of% @two_leg_range.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_leg_range.{u}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence (fun s => Real.sqrt (1 - s)) (by norm_num)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_leg_range.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs.two_leg_range.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs.Two.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => Real.sqrt (1 - s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Two

namespace Three

private def actual : Realization signature :=
  realize signature (fun _ _ s => 1 - s) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (m : E) (s h : ℝ),
    ‖m‖ ^ 2 < s → s ≤ 1 → lower ‖m‖ s ≤ h
    → h < twoLegLower ‖m‖ s →
      ‖m‖ < s ∧ s < 1 ∧ ∃ e : E, ‖e‖ = 1 ∧ ‖m‖ • e = m ∧
        ∃ t : ℝ, 0 ≤ t ∧ t < (s - ‖m‖) / (1 - ‖m‖) ∧
          let w := (R.readout () () s) / (1 - t ^ 2)
          Realizes m s h
            [(w, (-t) • e), ((1 - w + (‖m‖ + w * t)) / 2, e),
              ((1 - w - (‖m‖ + w * t)) / 2, -e)]

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let m : ULift.{u} ℝ := 0
  have hm : ‖m‖ ^ 2 < (1 / 2 : ℝ) := by norm_num [m]
  have hl : lower ‖m‖ (1 / 2) ≤ 1 / 2 := by norm_num [m, lower]
  have hh : (1 / 2 : ℝ) < twoLegLower ‖m‖ (1 / 2) := by
    have hval : twoLegLower ‖m‖ (1 / 2) = Real.sqrt (1 / 3) := by
      norm_num [twoLegLower, m]
    rw [hval]
    have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have hn := Real.sqrt_nonneg (1 / 3)
    nlinarith
  obtain ⟨_, _, e, _, _, t, ht, ht', hw⟩ := h m (1 / 2) (1 / 2) hm (by norm_num) hl hh
  have ht1 : t < 1 / 2 := by simpa [m] using ht'
  have hd : 0 < 1 - t ^ 2 := by nlinarith
  have hb := hw.2.1 _ List.mem_cons_self
  change 0 < (-1 : ℝ) / (1 - t ^ 2) at hb
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd.le)) hb

def source : Registration arena.{u} (type_of% @three_legs_below.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_legs_below.{u}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence (fun s => 1 - s) (by norm_num)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_legs_below.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs.three_legs_below.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs.Three.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => 1 - s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "arg", "body", "arg", "arg", "arg", "body", "arg", "arg",
        "value", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Three

end
end Reg.D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs
