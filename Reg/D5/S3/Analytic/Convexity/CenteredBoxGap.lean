import D5.S3.Analytic.Convexity.CenteredBoxGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Analytic.Convexity.CenteredBoxGap

open _root_.D5.S3.Analytic.Convexity.CenteredBoxGap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)
private def actual := realize sig (fun _ _ t => t) (fun e => nomatch e)
private def erased := realize sig (fun _ _ _ => 1) (fun e => nomatch e)

namespace Lower

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} [Fintype I] [DecidableEq I] {i j : I} (_ : i ≠ j)
    {a b c d r : ℝ} (_ : a ≤ b) (_ : b ≤ c) (_ : c ≤ d),
    let w := b - a
    let g := c - b
    let e := d - c
    ((∀ p ∈ ({g, g + e} : Set ℝ), ∀ L ≤ Fintype.card I - 2,
      ∃ x y z : I → ℝ, InBox i a b c d x ∧ InBox i a b c d y ∧
        InBox j a b c d z ∧ x j = b ∧ gap x y z = candidate (Fintype.card I) w g e p L)) ∧
    ((∀ x y z : I → ℝ, InBox i a b c d x → InBox i a b c d y →
      InBox j a b c d z → R.readout () () r ≤ gap x y z) ↔
      ∀ p ∈ ({g, g + e} : Set ℝ), ∀ L ≤ Fintype.card I - 2,
        r ≤ candidate (Fintype.card I) w g e p L)

private theorem bad : ¬ arena.{u}.Law erased := by
  intro h
  let I := ULift.{u} Bool
  let i : I := ⟨false⟩
  let j : I := ⟨true⟩
  have hij : i ≠ j := by decide
  have h' := h hij (a := 0) (b := 0) (c := 0) (d := 0) (r := 0)
    le_rfl le_rfl le_rfl
  have hc : ∀ p ∈ ({(0 : ℝ), 0 + 0} : Set ℝ), ∀ L ≤ Fintype.card I - 2,
      0 ≤ candidate (Fintype.card I) 0 0 0 p L := by
    intro p hp L _
    have hp' : p = 0 := by simpa using hp
    simp [hp', candidate]
  have hb := h'.2.mpr (by simpa only [sub_self] using hc)
  have hz (t : I) : InBox t 0 0 0 0 (fun _ => 0) := by
    intro k
    split_ifs <;> simp
  have hbad := hb (fun _ => 0) (fun _ => 0) (fun _ => 0) (hz i) (hz i) (hz j)
  change (1 : ℝ) ≤ _ at hbad
  norm_num [gap] at hbad

def source : Registration arena.{u} (type_of% @lower_bound_and_attainment.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lower_bound_and_attainment.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lower_bound_and_attainment.{u}) (Realization sig) Unit Unit where
  unitName := .str ``lower_bound_and_attainment "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Convexity.CenteredBoxGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "fn", "arg", "body", "body", "body", "body", "body", "body", "fn",
        "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lower

namespace Strict

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} [Fintype I] [DecidableEq I] {i j : I} (_ : i ≠ j)
    {a b c d r : ℝ} (_ : a ≤ b) (_ : b ≤ c) (_ : c ≤ d),
    let n := Fintype.card I
    let w := b - a
    let g := c - b
    let e := d - c
    (∃ L H : ℕ, OptimalCount n w e g L ∧ OptimalCount n w e (g + e) H) ∧
    ∀ L H : ℕ, OptimalCount n w e g L → OptimalCount n w e (g + e) H →
      let first := candidate n w g e g L
      let minimum := min first (candidate n w g e (g + e) H)
      (∃ x y z : I → ℝ, InBox i a b c d x ∧ InBox i a b c d y ∧
        InBox j a b c d z ∧ x j = b ∧ gap x y z = minimum) ∧
      (∀ x y z : I → ℝ, InBox i a b c d x → InBox i a b c d y →
        InBox j a b c d z → minimum ≤ gap x y z) ∧
      ((∀ x y z : I → ℝ, InBox i a b c d x → InBox i a b c d y →
        InBox j a b c d z → r < gap x y z) ↔ R.readout () () r < minimum) ∧
      (0 < minimum ↔ 0 < first)

private theorem bad : ¬ arena.{u}.Law erased := by
  intro h
  let I := ULift.{u} Bool
  let i : I := ⟨false⟩
  let j : I := ⟨true⟩
  have hij : i ≠ j := by decide
  have h' := h hij (a := 0) (b := 0) (c := 0) (d := 0) (r := -1)
    le_rfl le_rfl le_rfl
  obtain ⟨L, H, hL, hH⟩ := h'.1
  have hz {t : I} {x : I → ℝ} (hx : InBox t 0 0 0 0 x) : x = fun _ => 0 := by
    funext k
    have hv := hx k
    simpa using hv
  have hgood (x y z : I → ℝ) (hx : InBox i 0 0 0 0 x) (hy : InBox i 0 0 0 0 y)
      (hz' : InBox j 0 0 0 0 z) : (-1 : ℝ) < gap x y z := by
    rw [hz hx, hz hy, hz hz']
    norm_num [gap]
  have hbad := (h'.2 L H hL hH).2.2.1.mp hgood
  change (1 : ℝ) < _ at hbad
  norm_num [candidate] at hbad

def source : Registration arena.{u} (type_of% @sharp_minimum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_minimum.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_minimum.{u}) (Realization sig) Unit Unit where
  unitName := .str ``sharp_minimum "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Convexity.CenteredBoxGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Strict

end

end Reg.D5.S3.Analytic.Convexity.CenteredBoxGap
