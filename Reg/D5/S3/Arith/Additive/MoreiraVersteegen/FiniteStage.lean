import D5.S3.Arith.Additive.MoreiraVersteegen.FiniteStage
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.Complex.ExponentialBounds
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Arith.Additive.MoreiraVersteegen.FiniteStage

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.MoreiraVersteegen (cell finite_cell_translates_hit)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun _ => Finset ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p D => (D ∩ cell p.1 p.2).card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (L k : ℕ) (_hL : 2 ≤ L) (_hk : 0 < k)
      (_hsmall : Real.exp 1 * (1 - 1 / (L : ℝ)) ^ k *
        ((L : ℝ) * (k : ℝ) ^ (2 : ℕ) + 1) ≤ 1)
      (J B : Finset ℕ) (_hB : B.card = k)
      (r : ℕ → ℕ) (_hr : ∀ j ∈ J, 1 ≤ r j ∧ r j ≤ L),
    ∃ D : Finset ℕ,
      D ⊆ J.biUnion (cell L) ∧
      (∀ j ∈ J, R.readout () ⟨L, j⟩ D = r j) ∧
      (∀ c : ℕ, B.image (fun b => b + c) ⊆ J.biUnion (cell L) →
        (D ∩ B.image (fun b => b + c)).Nonempty)

private theorem criterion_two_ten :
    Real.exp 1 * (1 - 1 / (2 : ℝ)) ^ (10 : ℕ) *
      ((2 : ℝ) * (10 : ℝ) ^ (2 : ℕ) + 1) ≤ 1 := by
  calc
    _ ≤ (3 : ℝ) * (1 - 1 / (2 : ℝ)) ^ (10 : ℕ) *
        ((2 : ℝ) * (10 : ℝ) ^ (2 : ℕ) + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by norm_num)) (by norm_num)
    _ ≤ 1 := by norm_num

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨D, _, hquota, _⟩ := law 2 10 (by decide) (by decide) criterion_two_ten
    (Finset.range 5) (Finset.range 10) (Finset.card_range 10) (fun _ => 1)
    (fun _ _ => ⟨by decide, by decide⟩)
  have impossible := hquota 0 (by decide)
  change (0 : ℕ) = 1 at impossible
  exact Nat.zero_ne_one impossible

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨2, 0⟩, ∅, {0}, ?_⟩
  change ((∅ : Finset ℕ) ∩ cell 2 0).card ≠ (({0} : Finset ℕ) ∩ cell 2 0).card
  have hmem : 0 ∈ cell 2 0 := by
    change 0 ∈ Finset.Ico (0 * 2) ((0 + 1) * 2)
    decide
  have hsub : ({0} : Finset ℕ) ⊆ cell 2 0 := Finset.singleton_subset_iff.mpr hmem
  simp [Finset.inter_eq_left.mpr hsub]

def family : Registration arena (type_of% @finite_cell_translates_hit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_cell_translates_hit, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@finite_cell_translates_hit) (Realization signature) Unit Unit where
  unitName := `MoreiraVersteegen.finite_cell_translates_hit.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.MoreiraVersteegen.FiniteStage.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.MoreiraVersteegen.FiniteStage
    definition := none
    coordinates := #[0, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Additive.MoreiraVersteegen.FiniteStage
