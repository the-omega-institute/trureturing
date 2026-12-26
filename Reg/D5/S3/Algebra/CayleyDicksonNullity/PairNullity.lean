import D5.S3.Algebra.CayleyDicksonNullity.PairNullity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the symmetry, the opposite halves, the independent pairs, the recursion, the
closed form, the support, the distribution and the total of the nullity integer. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity

open _root_.D5.S3.Algebra.CayleyDicksonNullity.PairNullity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

namespace Symmetry

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p b => nu p.1 p.2 b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ n a b : ℕ, r.readout () ⟨n, a⟩ b = nu n b a

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0 0 0
  change (1 : ℕ) = 0 at h0
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨4, 1⟩, 10, 0, ?_⟩
  change nu 4 1 10 ≠ nu 4 1 0
  decide

def source : Registration arena (type_of% @nu_symm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nu_symm, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nu_symm) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PairNullity.nu_symm.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity.Symmetry.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p b => nu p.1 p.2 b)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PairNullity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Symmetry

namespace OppositeHalves

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p j => nu (p.1 + 1) p.2 (2 ^ p.1 + j)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {n i j : ℕ}, i < 2 ^ n → j < 2 ^ n →
    (Indep i j → r.readout () ⟨n, i⟩ j + 4 + 2 * nu n i j = 2 ^ n) ∧
    (¬ Indep i j → nu (n + 1) i (2 ^ n + j) = 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := (h (n := 2) (i := 1) (j := 2) (by decide) (by decide)).1 (by decide)
  change 1 + 4 + 2 * nu 2 1 2 = 2 ^ 2 at h0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨3, 1⟩, 2, 0, ?_⟩
  change nu 4 1 10 ≠ nu 4 1 8
  decide

def source : Registration arena (type_of% @nu_opposite) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nu_opposite, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nu_opposite) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PairNullity.nu_opposite.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity.OppositeHalves.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p j => nu (p.1 + 1) p.2 (2 ^ p.1 + j))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PairNullity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "fn",
          "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OppositeHalves

namespace IndependentPairs

private abbrev sig : Signature :=
  signature Unit
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ n =>
    ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter fun q => Indep q.1 q.2).card)
      (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ n : ℕ, r.readout () () n = (2 ^ n - 1) * (2 ^ n - 2) ∧
    ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter fun q => ¬ Indep q.1 q.2).card =
      3 * 2 ^ n - 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := (h 0).1
  change (1 : ℕ) = (2 ^ 0 - 1) * (2 ^ 0 - 2) at h0
  norm_num at h0

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), (0 : ℕ), (2 : ℕ), ?_⟩
  exact fun h => absurd (((card_indep 0).1.symm.trans h).trans (card_indep 2).1) (by decide)

def source : Registration arena (type_of% @card_indep) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_indep, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_indep) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PairNullity.card_indep.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity.IndependentPairs.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n =>
    ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter fun q => Indep q.1 q.2).card)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PairNullity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IndependentPairs

namespace Recursion

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p b => nu (p.1 + 1) p.2 b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ n a b : ℕ,
    ((a < 2 ^ n ↔ b < 2 ^ n) → r.readout () ⟨n, a⟩ b = 2 * nu n (a % 2 ^ n) (b % 2 ^ n)) ∧
    (¬ (a < 2 ^ n ↔ b < 2 ^ n) → Indep (a % 2 ^ n) (b % 2 ^ n) →
      (nu (n + 1) a b : ℤ) = 2 ^ n - 4 - 2 * nu n (a % 2 ^ n) (b % 2 ^ n)) ∧
    (¬ (a < 2 ^ n ↔ b < 2 ^ n) → ¬ Indep (a % 2 ^ n) (b % 2 ^ n) → nu (n + 1) a b = 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := (h 0 0 0).1 Iff.rfl
  change (1 : ℕ) = 2 * _ at h0
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨3, 1⟩, 10, 0, ?_⟩
  change nu 4 1 10 ≠ nu 4 1 0
  decide

def source : Registration arena (type_of% @nu_recursion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nu_recursion, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nu_recursion) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PairNullity.nu_recursion.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity.Recursion.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p b => nu (p.1 + 1) p.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PairNullity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recursion

namespace ClosedForm

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p b => nu p.1 p.2 b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {n a b : ℕ},
    (¬ Indep a b → nu n a b = 0) ∧
    (a < 2 ^ n → b < 2 ^ n → Indep a b → ∃ k ≤ n, IsLeast {k | Indep (a % 2 ^ k) (b % 2 ^ k)} k ∧
      r.readout () ⟨n, a⟩ b =
        4 * ∑ s ∈ Finset.Ico 3 n, 2 ^ (n - 1 - s) * digitXor (a ^^^ b) (max s k) n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨k, _, _, h0⟩ :=
    (h (n := 2) (a := 1) (b := 2)).2 (by norm_num) (by norm_num) (by decide)
  change (1 : ℕ) = 4 * _ at h0
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨4, 1⟩, 10, 0, ?_⟩
  change nu 4 1 10 ≠ nu 4 1 0
  decide

def source : Registration arena (type_of% @nu_closed_form) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nu_closed_form, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nu_closed_form) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PairNullity.nu_closed_form.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity.ClosedForm.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p b => nu p.1 p.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PairNullity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "body", "arg", "body", "arg",
          "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClosedForm

namespace Support

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p b => nu p.1 p.2 b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {n a b t : ℕ}, a < 2 ^ n → b < 2 ^ n → a.testBit t ≠ b.testBit t →
    (∀ s, t < s → a.testBit s = b.testBit s) →
    (r.readout () ⟨n, a⟩ b ≠ 0 ↔ 3 ≤ t ∧ Indep (a % 2 ^ t) (b % 2 ^ t))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := (h (n := 1) (a := 0) (b := 1) (t := 0) (by decide) (by decide) (by decide)
    (fun s hs => by
      have h1 : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)])).1 one_ne_zero
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨4, 1⟩, 10, 0, ?_⟩
  change nu 4 1 10 ≠ nu 4 1 0
  decide

def source : Registration arena (type_of% @nu_ne_zero_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nu_ne_zero_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nu_ne_zero_iff) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PairNullity.nu_ne_zero_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity.Support.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p b => nu p.1 p.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PairNullity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
          "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Support

namespace Distribution

private abbrev sig : Signature :=
  signature (ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ n x =>
    {p : ℕ × ℕ | p.1 < 2 ^ n ∧ p.2 < 2 ^ n ∧ p.1 ≠ p.2 ∧ nu n p.1 p.2 = 4 * x}.ncard)
      (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {n : ℕ}, 3 ≤ n →
    {v | ∃ a < 2 ^ n, ∃ b < 2 ^ n, a ≠ b ∧ nu n a b = v} = {v | ∃ x < 2 ^ (n - 3), v = 4 * x} ∧
    (∀ x < 2 ^ (n - 3), r.readout () n x =
      3 * 2 ^ (n - 1) * (2 * initialRun (n - 3) x + 1) + 3 * 2 ^ (n - 1 - initialRun (n - 3) x) +
        if x = 0 then 5 * 2 ^ n - 8 else 0) ∧
    {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < 2 ^ n ∧ nu n p.1 p.2 = 0}.ncard =
      2 ^ (n - 2) * (6 * n - 5) + 2 ∧
    (4 ≤ n → {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < 2 ^ n ∧ nu n p.1 p.2 = 2 ^ (n - 1) - 4}.ncard =
      2 ^ (n - 2) * (6 * n - 15) + 6)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := (h (n := 3) le_rfl).2.1 0 (by norm_num)
  change (0 : ℕ) = _ at h0
  rw [ite_eq_left rfl] at h0
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨4, 0, 1, ?_⟩
  have h := (nu_distribution (n := 4) (by norm_num)).2.1
  exact fun h' => absurd (((h 0 (by norm_num)).symm.trans h').trans (h 1 (by norm_num)))
    (by decide)

def source : Registration arena (type_of% @nu_distribution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nu_distribution, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nu_distribution) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PairNullity.nu_distribution.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity.Distribution.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ n x =>
    {p : ℕ × ℕ | p.1 < 2 ^ n ∧ p.2 < 2 ^ n ∧ p.1 ≠ p.2 ∧ nu n p.1 p.2 = 4 * x}.ncard)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PairNullity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distribution

namespace Total

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p a => nu (p.1 + 1) a p.2) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ n : ℕ,
    ∑ b ∈ Finset.range (2 ^ (n + 1)), ∑ a ∈ Finset.range b, r.readout () ⟨n, b⟩ a =
      (2 ^ n - 1) * (2 ^ n - 2) * (2 ^ n - 4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 3
  change ∑ b ∈ Finset.range (2 ^ (3 + 1)), ∑ _a ∈ Finset.range b, (0 : ℕ) = _ at h0
  simp only [Finset.sum_const_zero] at h0
  norm_num at h0

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨3, 10⟩, 1, 0, ?_⟩
  change nu 4 1 10 ≠ nu 4 0 10
  decide

def source : Registration arena (type_of% @sum_nu) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_nu, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_nu) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PairNullity.sum_nu.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity.Total.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p a => nu (p.1 + 1) a p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PairNullity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Total

end Reg.D5.S3.Algebra.CayleyDicksonNullity.PairNullity
