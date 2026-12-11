import D5.S3.Quantum.Analysis.NullConeGravity.FiniteProductSampling
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Product observations distinguish samples of a positive-gap array. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.FiniteProductSampling

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.FiniteProductSampling
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => productMagnitude x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let observe := R.readout () ()
    ∀ (P N : ℕ → ℕ → ℝ) (Lx Ly B θx θy ε : ℝ),
      0 < Lx → 0 < Ly → 0 < B →
      (∀ i j : Fin 3, N i j = N i 1 + N 1 j - N 1 1) →
      (∀ j : Fin 3, |N 3 j - N 1 j| ≤ θx) →
      (∀ i : Fin 3, |N i 3 - N i 1| ≤ θy) →
      (∀ j : Fin 2, Lx ≤
        (P 3 (j.val + 1) - P 1 (j.val + 1)) - (P 3 j - P 1 j)) →
      (∀ i : Fin 2, Ly ≤
        (P (i.val + 1) 3 - P (i.val + 1) 1) - (P i 3 - P i 1)) →
      (∀ i i' j j' : Fin 3, i < i' → j < j' →
        B ≤ P i' j' - P i' j - P i j' + P i j) →
      (∀ i j : ℕ, i < 4 → j < 4 → (i < 3 ∨ j < 3) →
        observe (P i j, N i j) ≤ ε) →
      max 0 (|N 1 1| - θx - θy) / (4 / B + 4 / Lx + 4 / Ly) ≤ ε

private noncomputable def coordinate (i : ℕ) : ℝ := if i = 3 then 1 / 2 else (i : ℝ) - 1

private noncomputable def sampleSum (i j : ℕ) : ℝ := coordinate i * coordinate j

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hgapX (j : Fin 2) : (1 / 2 : ℝ) ≤
      (sampleSum 3 (j.val + 1) - sampleSum 1 (j.val + 1)) -
        (sampleSum 3 j - sampleSum 1 j) := by
    fin_cases j <;> norm_num [sampleSum, coordinate]
  have hgapY (i : Fin 2) : (1 / 2 : ℝ) ≤
      (sampleSum (i.val + 1) 3 - sampleSum (i.val + 1) 1) -
        (sampleSum i 3 - sampleSum i 1) := by
    fin_cases i <;> norm_num [sampleSum, coordinate]
  have hwide (i i' j j' : Fin 3) (hi : i < i') (hj : j < j') :
      1 ≤ sampleSum i' j' - sampleSum i' j - sampleSum i j' + sampleSum i j := by
    have hcoord (k : Fin 3) : coordinate k = (k.val : ℝ) - 1 :=
      ite_eq_right (Nat.ne_of_lt k.isLt)
    have hx : (1 : ℝ) ≤ (i'.val : ℝ) - (i.val : ℝ) := by
      have hn : i.val + 1 ≤ i'.val := hi
      have hcast : (i.val : ℝ) + 1 ≤ (i'.val : ℝ) := by exact_mod_cast hn
      linarith
    have hy : (1 : ℝ) ≤ (j'.val : ℝ) - (j.val : ℝ) := by
      have hn : j.val + 1 ≤ j'.val := hj
      have hcast : (j.val : ℝ) + 1 ≤ (j'.val : ℝ) := by exact_mod_cast hn
      linarith
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ ((i'.val : ℝ) - (i.val : ℝ)) * ((j'.val : ℝ) - (j.val : ℝ)) :=
        mul_le_mul hx hy (by norm_num) (by linarith)
      _ = _ := by simp only [sampleSum, hcoord]; ring
  have h := law sampleSum (fun _ _ => 1) (1 / 2) (1 / 2) 1 0 0 0
    (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by simp) hgapX hgapY hwide (fun _ _ _ _ _ => le_rfl)
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (sampleSum 1 1, 1), (sampleSum 0 0, 1), ?_⟩
  change productMagnitude (sampleSum 1 1, 1) ≠ productMagnitude (sampleSum 0 0, 1)
  norm_num [productMagnitude, sampleSum, coordinate]

def source : Registration arena (type_of% @finite_product_noise_lower_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finite_product_noise_lower_bound, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_product_noise_lower_bound) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.FiniteProductSampling.finite_product_noise_lower_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.FiniteProductSampling.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => productMagnitude x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.FiniteProductSampling
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.FiniteProductSampling
