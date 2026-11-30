import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.ReferenceWeights

/-! Source-bound readouts of the Jacobi weights and reference polynomials. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open Polynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.ReferenceWeights

noncomputable section

private theorem rho_at_zero_varies : rho 0 1 ≠ rho 0 2 := by
  rw [rho_zero_one, show (2 : ℕ) = 0 + 2 from rfl, rho_zero_add_two]
  norm_num

private theorem reference_polynomials_vary :
    referencePolynomial 0 0 ≠ referencePolynomial 0 1 := by
  intro h
  have h' := congrArg (fun p : ℝ[X] => p.coeff 1) h
  rw [referencePolynomial_zero le_rfl, referencePolynomial_one le_rfl] at h'
  simp at h'

namespace ZeroWeight

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ h => rho 0 h) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), 1, 2, rho_at_zero_varies⟩

end ZeroWeight

/-- Expand the common source-registration fields for one theorem and one readout. -/
local macro "registerReadout " target:ident " using " sig:term ","
    readout:term "," coordinates:term "," selector:term : command => do
  let source := `D5.S3.Combinatorics.Hankel.ContinuousNarayana ++ target.getId
  let targetUnit := Lean.quote (source ++ `__information_unit)
  let evidence := Lean.quote
    (`Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.ReferenceWeights ++
      target.getId ++ `sourceRegistration)
  `(command|
    def $(Lean.mkIdent `registration) :
        Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
          (@$target) (Realization $sig) Unit Unit where
      unitName := $targetUnit
      realizationName := $evidence
      realizationSource := none
      generated := false
      arena := .source ⟨$(Lean.mkIdent `arena)⟩
      objectArena := .source ⟨$(Lean.mkIdent `arena)⟩
      catalog := Lean.Name.anonymous
      localNames := false
      realization := .source $(Lean.mkIdent `arena) ⟨$(Lean.mkIdent `sourceRegistration)⟩
      correspondence := { stage := .evidence, objectStage := .evidence }
      bundleNonempty := .absent
      readout := some (realize $sig $readout (fun e => nomatch e))
      variation := .absent
      sensitivity := .absent
      partialSensitivity := none
      escapeFrom := none
      sourceSelection := some {
        owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.ReferenceWeights
        definition := none
        coordinates := $coordinates
        readouts := #[$selector] }
      continuation := .unknown
      familyRecord := none
      options := #[])

namespace rho_zero_one

def arena : Arena where
  signature := ZeroWeight.signature
  Law R := R.readout () () 1 = 2

private theorem rejected_law : ¬ arena.Law ZeroWeight.rejected := by
  intro h
  change (0 : ℝ) = 2 at h
  norm_num at h

def sourceRegistration : Registration arena (type_of% @rho_zero_one) where
  actual := ZeroWeight.actual
  bridge := Iff.rfl
  variation := ⟨@rho_zero_one, ZeroWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ZeroWeight.actual ZeroWeight.rejected rejected_law
  dependence := ZeroWeight.dependence

registerReadout rho_zero_one using ZeroWeight.signature,
  (fun _ _ h => rho 0 h), #[],
  {
    path := #["fn", "arg", "fn"]
    stateBinder := 0
    functionOperand := true
    stateOperand := none
    booleanPredicate := false }

end rho_zero_one

namespace rho_zero_add_two

def arena : Arena where
  signature := ZeroWeight.signature
  Law R := ∀ n : ℕ, R.readout () () (n + 2) = 1

private theorem rejected_law : ¬ arena.Law ZeroWeight.rejected := by
  intro h
  exact zero_ne_one (h 0)

def sourceRegistration : Registration arena (type_of% @rho_zero_add_two) where
  actual := ZeroWeight.actual
  bridge := Iff.rfl
  variation := ⟨@rho_zero_add_two, ZeroWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ZeroWeight.actual ZeroWeight.rejected rejected_law
  dependence := ZeroWeight.dependence

registerReadout rho_zero_add_two using ZeroWeight.signature,
  (fun _ _ h => rho 0 h), #[],
  {
    path := #["body", "fn", "arg", "fn"]
    stateBinder := 0
    functionOperand := true
    stateOperand := none
    booleanPredicate := false }

end rho_zero_add_two

namespace EdgeWeight

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ θ h => rho θ h) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨0, 1, 2, rho_at_zero_varies⟩

end EdgeWeight

namespace SuccessorWeight

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ θ n => rho θ (n + 1)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ n => (n : ℝ)) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨0, 0, 1, rho_at_zero_varies⟩

end SuccessorWeight

namespace rho_succ_of_pos

def arena : Arena where
  signature := SuccessorWeight.signature
  Law R := ∀ {θ : ℝ}, 0 < θ → ∀ n : ℕ,
    R.readout () θ n =
      ((n : ℝ) + 1) * ((n : ℝ) + 2 * θ) / ((θ + n) * (θ + n + 1))

private theorem rejected_law : ¬ arena.Law SuccessorWeight.rejected := by
  intro h
  have h' := @h 1 (by norm_num) 0
  norm_num [SuccessorWeight.rejected, realize] at h'

def sourceRegistration : Registration arena (type_of% @rho_succ_of_pos) where
  actual := SuccessorWeight.actual
  bridge := Iff.rfl
  variation := ⟨@rho_succ_of_pos, SuccessorWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law SuccessorWeight.actual SuccessorWeight.rejected rejected_law
  dependence := SuccessorWeight.dependence

registerReadout rho_succ_of_pos using SuccessorWeight.signature,
  (fun _ θ n => rho θ (n + 1)), #[0],
  {
    path := #["body", "body", "body", "fn", "arg"]
    stateBinder := 2
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end rho_succ_of_pos

namespace rho_pos

def arena : Arena where
  signature := EdgeWeight.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ {h : ℕ}, 0 < h → 0 < R.readout () θ h

private theorem rejected_law : ¬ arena.Law EdgeWeight.rejected := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (@h 0 le_rfl 1 (by decide))

def sourceRegistration : Registration arena (type_of% @rho_pos) where
  actual := EdgeWeight.actual
  bridge := Iff.rfl
  variation := ⟨@rho_pos, EdgeWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law EdgeWeight.actual EdgeWeight.rejected rejected_law
  dependence := EdgeWeight.dependence

registerReadout rho_pos using EdgeWeight.signature,
  (fun _ θ h => rho θ h), #[0],
  {
    path := #["body", "body", "body", "body", "arg"]
    stateBinder := 2
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end rho_pos

namespace rho_antitone_of_le_one

def arena : Arena where
  signature := SuccessorWeight.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 →
    Antitone (fun n : ℕ => R.readout () θ n)

private theorem rejected_law : ¬ arena.Law SuccessorWeight.rejected := by
  intro h
  have h' := (@h 0 le_rfl (by norm_num)) (show (0 : ℕ) ≤ 1 by decide)
  change ((1 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) at h'
  norm_num at h'

def sourceRegistration : Registration arena (type_of% @rho_antitone_of_le_one) where
  actual := SuccessorWeight.actual
  bridge := Iff.rfl
  variation := ⟨@rho_antitone_of_le_one, SuccessorWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law SuccessorWeight.actual SuccessorWeight.rejected rejected_law
  dependence := SuccessorWeight.dependence

registerReadout rho_antitone_of_le_one using SuccessorWeight.signature,
  (fun _ θ n => rho θ (n + 1)), #[0],
  {
    path := #["body", "body", "body", "arg", "body"]
    stateBinder := 3
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end rho_antitone_of_le_one

namespace UpperWeight
abbrev signature := EdgeWeight.signature
abbrev actual := EdgeWeight.actual
def rejected : Realization signature :=
  realize signature (fun _ _ _ => (2 : ℝ)) (fun e => nomatch e)
end UpperWeight

namespace rho_le_one

def arena : Arena where
  signature := UpperWeight.signature
  Law R := ∀ {θ : ℝ}, 1 ≤ θ → ∀ {h : ℕ}, 0 < h → R.readout () θ h ≤ 1

private theorem rejected_law : ¬ arena.Law UpperWeight.rejected := by
  intro h
  have h' := @h 1 le_rfl 1 (by decide)
  change (2 : ℝ) ≤ 1 at h'
  norm_num at h'

def sourceRegistration : Registration arena (type_of% @rho_le_one) where
  actual := UpperWeight.actual
  bridge := Iff.rfl
  variation := ⟨@rho_le_one, UpperWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law UpperWeight.actual UpperWeight.rejected rejected_law
  dependence := EdgeWeight.dependence

registerReadout rho_le_one using UpperWeight.signature,
  (fun _ θ h => rho θ h), #[0],
  {
    path := #["body", "body", "body", "body", "fn", "arg"]
    stateBinder := 2
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end rho_le_one

namespace TailWeight

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℕ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p h => tailRho p.1 p.2 h) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨⟨0, 0⟩, 1, 2, rho_at_zero_varies⟩

end TailWeight

namespace tailRho_pos

def arena : Arena where
  signature := TailWeight.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ r : ℕ, ∀ {h : ℕ}, 0 < h →
    0 < R.readout () ⟨θ, r⟩ h

private theorem rejected_law : ¬ arena.Law TailWeight.rejected := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (@h 0 le_rfl 0 1 (by decide))

def sourceRegistration : Registration arena (type_of% @tailRho_pos) where
  actual := TailWeight.actual
  bridge := Iff.rfl
  variation := ⟨@tailRho_pos, TailWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law TailWeight.actual TailWeight.rejected rejected_law
  dependence := TailWeight.dependence

registerReadout tailRho_pos using TailWeight.signature,
  (fun _ p h => tailRho p.1 p.2 h), #[0, 2],
  {
    path := #["body", "body", "body", "body", "body", "arg"]
    stateBinder := 3
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end tailRho_pos

namespace ReferenceSuccessor

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ θ n => referenceRho θ (n + 1)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ n => (n : ℝ)) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change referenceRho 0 1 ≠ referenceRho 0 2
  simp [referenceRho]

end ReferenceSuccessor

namespace referenceRho_antitone

def arena : Arena where
  signature := ReferenceSuccessor.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ →
    Antitone (fun n : ℕ => R.readout () θ n)

private theorem rejected_law : ¬ arena.Law ReferenceSuccessor.rejected := by
  intro h
  have h' := (@h 0 le_rfl) (show (0 : ℕ) ≤ 1 by decide)
  change ((1 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) at h'
  norm_num at h'

def sourceRegistration : Registration arena (type_of% @referenceRho_antitone) where
  actual := ReferenceSuccessor.actual
  bridge := Iff.rfl
  variation := ⟨@referenceRho_antitone, ReferenceSuccessor.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ReferenceSuccessor.actual
    ReferenceSuccessor.rejected rejected_law
  dependence := ReferenceSuccessor.dependence

registerReadout referenceRho_antitone using ReferenceSuccessor.signature,
  (fun _ θ n => referenceRho θ (n + 1)), #[0],
  {
    path := #["body", "body", "arg", "body"]
    stateBinder := 2
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end referenceRho_antitone

namespace UpperTailWeight
abbrev signature := TailWeight.signature
abbrev actual := TailWeight.actual
def rejected : Realization signature :=
  realize signature (fun _ _ _ => (3 : ℝ)) (fun e => nomatch e)
end UpperTailWeight

namespace tailRho_le_referenceRho

def arena : Arena where
  signature := UpperTailWeight.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ r : ℕ, ∀ {h : ℕ}, 0 < h →
    R.readout () ⟨θ, r⟩ h ≤ referenceRho θ h

private theorem rejected_law : ¬ arena.Law UpperTailWeight.rejected := by
  intro h
  have h' := @h 1 (by norm_num) 0 1 (by decide)
  change (3 : ℝ) ≤ referenceRho 1 1 at h'
  norm_num [referenceRho] at h'

def sourceRegistration : Registration arena (type_of% @tailRho_le_referenceRho) where
  actual := UpperTailWeight.actual
  bridge := Iff.rfl
  variation := ⟨@tailRho_le_referenceRho, UpperTailWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law UpperTailWeight.actual UpperTailWeight.rejected rejected_law
  dependence := TailWeight.dependence

registerReadout tailRho_le_referenceRho using UpperTailWeight.signature,
  (fun _ p h => tailRho p.1 p.2 h), #[0, 2],
  {
    path := #["body", "body", "body", "body", "body", "fn", "arg"]
    stateBinder := 3
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end tailRho_le_referenceRho

namespace tailRho_le_referenceRho_sub

def arena : Arena where
  signature := UpperTailWeight.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ r : ℕ, ∀ {u e : ℕ},
    u < e → R.readout () ⟨θ, r⟩ e ≤ referenceRho θ (e - u)

private theorem rejected_law : ¬ arena.Law UpperTailWeight.rejected := by
  intro h
  have h' := @h 1 (by norm_num) 0 0 1 (by decide)
  change (3 : ℝ) ≤ referenceRho 1 1 at h'
  norm_num [referenceRho] at h'

def sourceRegistration : Registration arena (type_of% @tailRho_le_referenceRho_sub) where
  actual := UpperTailWeight.actual
  bridge := Iff.rfl
  variation := ⟨@tailRho_le_referenceRho_sub, UpperTailWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law UpperTailWeight.actual UpperTailWeight.rejected rejected_law
  dependence := TailWeight.dependence

registerReadout tailRho_le_referenceRho_sub using UpperTailWeight.signature,
  (fun _ p h => tailRho p.1 p.2 h), #[0, 2],
  {
    path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
    stateBinder := 4
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end tailRho_le_referenceRho_sub

namespace referenceRho_sub_tailRho_nonneg

def arena : Arena where
  signature := UpperTailWeight.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ r : ℕ, ∀ {u e : ℕ},
    u < e → 0 ≤ referenceRho θ (e - u) - R.readout () ⟨θ, r⟩ e

private theorem rejected_law : ¬ arena.Law UpperTailWeight.rejected := by
  intro h
  have h' := @h 1 (by norm_num) 0 0 1 (by decide)
  change (0 : ℝ) ≤ referenceRho 1 1 - 3 at h'
  norm_num [referenceRho] at h'

def sourceRegistration : Registration arena (type_of% @referenceRho_sub_tailRho_nonneg) where
  actual := UpperTailWeight.actual
  bridge := Iff.rfl
  variation := ⟨@referenceRho_sub_tailRho_nonneg, UpperTailWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law UpperTailWeight.actual UpperTailWeight.rejected rejected_law
  dependence := TailWeight.dependence

registerReadout referenceRho_sub_tailRho_nonneg using UpperTailWeight.signature,
  (fun _ p h => tailRho p.1 p.2 h), #[0, 2],
  {
    path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
    stateBinder := 4
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end referenceRho_sub_tailRho_nonneg

namespace Coefficient

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℕ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p d => referenceCoeff p.1 p.2 d) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 0⟩, 0, 1, ?_⟩
  change referenceCoeff 0 0 0 ≠ referenceCoeff 0 0 1
  rw [referenceCoeff_const le_rfl, referenceCoeff_of_gt (by decide : 0 < 1)]
  exact one_ne_zero

end Coefficient

namespace referenceCoeff_of_gt

def arena : Arena where
  signature := Coefficient.signature
  Law R := ∀ {θ : ℝ} {n d : ℕ}, n < d → R.readout () ⟨θ, n⟩ d = 0

private theorem rejected_law : ¬ arena.Law Coefficient.rejected := by
  intro h
  have h' := @h 0 0 1 (by decide)
  change (-1 : ℝ) = 0 at h'
  norm_num at h'

def sourceRegistration : Registration arena (type_of% @referenceCoeff_of_gt) where
  actual := Coefficient.actual
  bridge := Iff.rfl
  variation := ⟨@referenceCoeff_of_gt, Coefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law Coefficient.actual Coefficient.rejected rejected_law
  dependence := Coefficient.dependence

registerReadout referenceCoeff_of_gt using Coefficient.signature,
  (fun _ p d => referenceCoeff p.1 p.2 d), #[0, 1],
  {
    path := #["body", "body", "body", "body", "fn", "arg"]
    stateBinder := 2
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end referenceCoeff_of_gt

namespace ZeroCoefficient

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ n d => referenceCoeff 0 n d) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨0, 0, 1, by
    change referenceCoeff 0 0 0 ≠ referenceCoeff 0 0 1
    rw [referenceCoeff_const le_rfl, referenceCoeff_of_gt (by decide : 0 < 1)]
    exact one_ne_zero⟩

end ZeroCoefficient

namespace referenceCoeff_at_zero

def arena : Arena where
  signature := ZeroCoefficient.signature
  Law R := ∀ n d : ℕ,
    R.readout () n d = if d = 0 ∨ d = n then 1 else 0

private theorem rejected_law : ¬ arena.Law ZeroCoefficient.rejected := by
  intro h
  have h' := h 0 0
  simp [ZeroCoefficient.rejected, realize] at h'

def sourceRegistration : Registration arena (type_of% @referenceCoeff_at_zero) where
  actual := ZeroCoefficient.actual
  bridge := Iff.rfl
  variation := ⟨@referenceCoeff_at_zero, ZeroCoefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ZeroCoefficient.actual ZeroCoefficient.rejected rejected_law
  dependence := ZeroCoefficient.dependence

registerReadout referenceCoeff_at_zero using ZeroCoefficient.signature,
  (fun _ n d => referenceCoeff 0 n d), #[0],
  {
    path := #["body", "body", "fn", "arg"]
    stateBinder := 1
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end referenceCoeff_at_zero

namespace referenceCoeff_of_one_le

def arena : Arena where
  signature := Coefficient.signature
  Law R := ∀ {θ : ℝ}, 1 ≤ θ → ∀ n d : ℕ,
    R.readout () ⟨θ, n⟩ d = if d ≤ n then 1 else 0

private theorem rejected_law : ¬ arena.Law Coefficient.rejected := by
  intro h
  have h' := @h 1 le_rfl 0 0
  norm_num [Coefficient.rejected, realize] at h'

def sourceRegistration : Registration arena (type_of% @referenceCoeff_of_one_le) where
  actual := Coefficient.actual
  bridge := Iff.rfl
  variation := ⟨@referenceCoeff_of_one_le, Coefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law Coefficient.actual Coefficient.rejected rejected_law
  dependence := Coefficient.dependence

registerReadout referenceCoeff_of_one_le using Coefficient.signature,
  (fun _ p d => referenceCoeff p.1 p.2 d), #[0, 2],
  {
    path := #["body", "body", "body", "body", "fn", "arg"]
    stateBinder := 3
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end referenceCoeff_of_one_le

namespace referenceCoeff_eq_choose

def arena : Arena where
  signature := Coefficient.signature
  Law R := ∀ {θ : ℝ}, 0 < θ → θ < 1 → ∀ {n d : ℕ}, d ≤ n →
    R.readout () ⟨θ, n⟩ d = (n.choose d : ℝ) * (ascPochhammer ℝ d).eval θ *
      (ascPochhammer ℝ (n - d)).eval θ / (ascPochhammer ℝ n).eval θ

private theorem rejected_law : ¬ arena.Law Coefficient.rejected := by
  intro h
  have h' := @h (1 / 2) (by norm_num) (by norm_num) 0 0 le_rfl
  norm_num [Coefficient.rejected, realize] at h'

def sourceRegistration : Registration arena (type_of% @referenceCoeff_eq_choose) where
  actual := Coefficient.actual
  bridge := Iff.rfl
  variation := ⟨@referenceCoeff_eq_choose, Coefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law Coefficient.actual Coefficient.rejected rejected_law
  dependence := Coefficient.dependence

registerReadout referenceCoeff_eq_choose using Coefficient.signature,
  (fun _ p d => referenceCoeff p.1 p.2 d), #[0, 3],
  {
    path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
    stateBinder := 4
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end referenceCoeff_eq_choose

namespace referenceCoeff_nonneg

def arena : Arena where
  signature := Coefficient.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ n d : ℕ,
    0 ≤ R.readout () ⟨θ, n⟩ d

private theorem rejected_law : ¬ arena.Law Coefficient.rejected := by
  intro h
  have h' := @h 0 le_rfl 0 0
  change (0 : ℝ) ≤ -1 at h'
  norm_num at h'

def sourceRegistration : Registration arena (type_of% @referenceCoeff_nonneg) where
  actual := Coefficient.actual
  bridge := Iff.rfl
  variation := ⟨@referenceCoeff_nonneg, Coefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law Coefficient.actual Coefficient.rejected rejected_law
  dependence := Coefficient.dependence

registerReadout referenceCoeff_nonneg using Coefficient.signature,
  (fun _ p d => referenceCoeff p.1 p.2 d), #[0, 2],
  {
    path := #["body", "body", "body", "body", "arg"]
    stateBinder := 3
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end referenceCoeff_nonneg

namespace referenceCoeff_const

def arena : Arena where
  signature := Coefficient.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ n : ℕ, R.readout () ⟨θ, n⟩ 0 = 1

private theorem rejected_law : ¬ arena.Law Coefficient.rejected := by
  intro h
  have h' := @h 0 le_rfl 0
  change (-1 : ℝ) = 1 at h'
  norm_num at h'

def sourceRegistration : Registration arena (type_of% @referenceCoeff_const) where
  actual := Coefficient.actual
  bridge := Iff.rfl
  variation := ⟨@referenceCoeff_const, Coefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law Coefficient.actual Coefficient.rejected rejected_law
  dependence := Coefficient.dependence

registerReadout referenceCoeff_const using Coefficient.signature,
  (fun _ p d => referenceCoeff p.1 p.2 d), #[0, 2],
  {
    path := #["body", "body", "body", "fn", "arg"]
    stateBinder := 0
    functionOperand := false
    stateOperand := some #["arg"]
    booleanPredicate := false }

end referenceCoeff_const

namespace referenceCoeff_top

def arena : Arena where
  signature := Coefficient.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ n : ℕ, R.readout () ⟨θ, n⟩ n = 1

private theorem rejected_law : ¬ arena.Law Coefficient.rejected := by
  intro h
  have h' := @h 0 le_rfl 0
  change (-1 : ℝ) = 1 at h'
  norm_num at h'

def sourceRegistration : Registration arena (type_of% @referenceCoeff_top) where
  actual := Coefficient.actual
  bridge := Iff.rfl
  variation := ⟨@referenceCoeff_top, Coefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law Coefficient.actual Coefficient.rejected rejected_law
  dependence := Coefficient.dependence

registerReadout referenceCoeff_top using Coefficient.signature,
  (fun _ p d => referenceCoeff p.1 p.2 d), #[0, 2],
  {
    path := #["body", "body", "body", "fn", "arg"]
    stateBinder := 0
    functionOperand := false
    stateOperand := some #["arg"]
    booleanPredicate := false }

end referenceCoeff_top

namespace coeff_referencePolynomial

def arena : Arena where
  signature := Coefficient.signature
  Law R := ∀ (θ : ℝ) (n d : ℕ),
    (referencePolynomial θ n).coeff d = R.readout () ⟨θ, n⟩ d

private theorem rejected_law : ¬ arena.Law Coefficient.rejected := by
  intro h
  have h' := h 0 0 0
  change (referencePolynomial 0 0).coeff 0 = -1 at h'
  norm_num [referencePolynomial_zero (θ := 0) le_rfl] at h'

def sourceRegistration : Registration arena (type_of% @coeff_referencePolynomial) where
  actual := Coefficient.actual
  bridge := Iff.rfl
  variation := ⟨@coeff_referencePolynomial, Coefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law Coefficient.actual Coefficient.rejected rejected_law
  dependence := Coefficient.dependence

registerReadout coeff_referencePolynomial using Coefficient.signature,
  (fun _ p d => referenceCoeff p.1 p.2 d), #[0, 1],
  {
    path := #["body", "body", "body", "arg"]
    stateBinder := 2
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end coeff_referencePolynomial

namespace ReferencePolynomial

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ[X])

def actual : Realization signature :=
  realize signature (fun _ θ n => referencePolynomial θ n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨0, 0, 1, reference_polynomials_vary⟩

end ReferencePolynomial

namespace referencePolynomial_zero

def arena : Arena where
  signature := ReferencePolynomial.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → R.readout () θ 0 = 1

private theorem rejected_law : ¬ arena.Law ReferencePolynomial.rejected := by
  intro h
  have h' := @h 0 le_rfl
  change (0 : ℝ[X]) = 1 at h'
  have hc := congrArg (fun p : ℝ[X] => p.coeff 0) h'
  simp at hc

def sourceRegistration : Registration arena (type_of% @referencePolynomial_zero) where
  actual := ReferencePolynomial.actual
  bridge := Iff.rfl
  variation := ⟨@referencePolynomial_zero, ReferencePolynomial.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ReferencePolynomial.actual
    ReferencePolynomial.rejected rejected_law
  dependence := ReferencePolynomial.dependence

registerReadout referencePolynomial_zero using ReferencePolynomial.signature,
  (fun _ θ n => referencePolynomial θ n), #[0],
  {
    path := #["body", "body", "fn", "arg"]
    stateBinder := 0
    functionOperand := false
    stateOperand := some #["arg"]
    booleanPredicate := false }

end referencePolynomial_zero

namespace referencePolynomial_one

def arena : Arena where
  signature := ReferencePolynomial.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → R.readout () θ 1 = 1 + X

private theorem rejected_law : ¬ arena.Law ReferencePolynomial.rejected := by
  intro h
  have h' := @h 0 le_rfl
  change (0 : ℝ[X]) = 1 + X at h'
  have hc := congrArg (fun p : ℝ[X] => p.coeff 0) h'
  simp at hc

def sourceRegistration : Registration arena (type_of% @referencePolynomial_one) where
  actual := ReferencePolynomial.actual
  bridge := Iff.rfl
  variation := ⟨@referencePolynomial_one, ReferencePolynomial.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ReferencePolynomial.actual
    ReferencePolynomial.rejected rejected_law
  dependence := ReferencePolynomial.dependence

registerReadout referencePolynomial_one using ReferencePolynomial.signature,
  (fun _ θ n => referencePolynomial θ n), #[0],
  {
    path := #["body", "body", "fn", "arg"]
    stateBinder := 0
    functionOperand := false
    stateOperand := some #["arg"]
    booleanPredicate := false }

end referencePolynomial_one

namespace referencePolynomial_add_two

def arena : Arena where
  signature := ReferencePolynomial.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ n : ℕ,
    R.readout () θ (n + 2) = (1 + X) * referencePolynomial θ (n + 1) -
      X * C (referenceRho θ (n + 1)) * referencePolynomial θ n

private theorem rejected_law : ¬ arena.Law ReferencePolynomial.rejected := by
  intro h
  have h' := @h 0 le_rfl 0
  change (0 : ℝ[X]) = _ at h'
  rw [← referencePolynomial_add_two (θ := 0) le_rfl 0] at h'
  have hc := congrArg (fun p : ℝ[X] => p.coeff 0) h'
  simp [referenceCoeff_const (θ := 0) le_rfl] at hc

def sourceRegistration : Registration arena (type_of% @referencePolynomial_add_two) where
  actual := ReferencePolynomial.actual
  bridge := Iff.rfl
  variation := ⟨@referencePolynomial_add_two, ReferencePolynomial.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ReferencePolynomial.actual
    ReferencePolynomial.rejected rejected_law
  dependence := ReferencePolynomial.dependence

registerReadout referencePolynomial_add_two using ReferencePolynomial.signature,
  (fun _ θ n => referencePolynomial θ n), #[0],
  {
    path := #["body", "body", "body", "fn", "arg"]
    stateBinder := 0
    functionOperand := false
    stateOperand := some #["arg"]
    booleanPredicate := false }

end referencePolynomial_add_two

namespace eq_referencePolynomial_of_recurrence

def arena : Arena where
  signature := ReferencePolynomial.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ (p : ℕ → ℝ[X]),
    p 0 = 1 → p 1 = 1 + X →
    (∀ n, p (n + 2) = (1 + X) * p (n + 1) - X * C (referenceRho θ (n + 1)) * p n) →
    ∀ n : ℕ, p n = R.readout () θ n

private theorem rejected_law : ¬ arena.Law ReferencePolynomial.rejected := by
  intro h
  have h' := @h 0 le_rfl (referencePolynomial 0) (referencePolynomial_zero le_rfl)
    (referencePolynomial_one le_rfl) (referencePolynomial_add_two le_rfl) 0
  change referencePolynomial 0 0 = 0 at h'
  rw [referencePolynomial_zero le_rfl] at h'
  exact one_ne_zero h'

def sourceRegistration : Registration arena (type_of% @eq_referencePolynomial_of_recurrence) where
  actual := ReferencePolynomial.actual
  bridge := Iff.rfl
  variation := ⟨@eq_referencePolynomial_of_recurrence, ReferencePolynomial.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ReferencePolynomial.actual
    ReferencePolynomial.rejected rejected_law
  dependence := ReferencePolynomial.dependence

registerReadout eq_referencePolynomial_of_recurrence using ReferencePolynomial.signature,
  (fun _ θ n => referencePolynomial θ n), #[0],
  {
    path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
    stateBinder := 6
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

end eq_referencePolynomial_of_recurrence

end

end Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.ReferenceWeights
