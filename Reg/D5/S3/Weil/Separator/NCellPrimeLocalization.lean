import Reg.Support.SingleDependentReadout
import D5.S3.Weil.Separator.NCellPrimeLocalization

/-! Source laws and a dependent support-family intervention for dyadic localization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Separator.NCellPrimeLocalization

open Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.PrimePoleTerms
open _root_.D5.S3.Weil.Separator.NCellPrimeLocalization

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ × ℝ) (fun _ => Set ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ p => nCellSupport p.1 p.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {N : ℕ} {ε : ℝ},
    2 * ε < 1 / (((2 ^ (N - 1) : ℕ) : ℝ) + 1) →
      ∀ {x : ℝ} {n : ℕ}, 2 ≤ n →
        x ∈ R.readout () () (N, ε) →
          x - Real.log n ∈ R.readout () () (N, ε) → n ∈ dyadicAddresses N

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (N := 0) (ε := 0) (by norm_num) (x := 0) (n := 2)
    (by norm_num) (by trivial) (by trivial)
  simpa [dyadicAddresses] using hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (0, 0), (1, 0), ?_⟩
  intro he
  have hmem : (0 : ℝ) ∈ nCellSupport 1 0 := by
    refine mem_iUnion.mpr ⟨⟨0, by decide⟩, ?_⟩
    norm_num
  have hempty : (0 : ℝ) ∉ nCellSupport 0 0 := by
    simp [nCellSupport]
  apply hempty
  change nCellSupport 0 0 = nCellSupport 1 0 at he
  exact he.symm ▸ hmem

def overlapFamily : Registration arena (type_of% @dyadic_of_n_cell_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dyadic_of_n_cell_support, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

abbrev primeArena : Arena where
  signature := signature
  Law R := ∀ (f : WeilTestFunction) {N : ℕ} {ε : ℝ},
    2 * ε < 1 / (((2 ^ (N - 1) : ℕ) : ℝ) + 1) →
      tsupport (f : ℝ → ℂ) ⊆ R.readout () () (N, ε) →
        primeTerm (convolutionSquare f) =
          ∑ n ∈ dyadicAddresses N, primeSummand (convolutionSquare f) n

theorem prime_source_bridge :
    (type_of% @prime_term_eq_dyadic_addresses) ↔ primeArena.Law actual := Iff.rfl

theorem prime_actual_law : primeArena.Law actual := prime_term_eq_dyadic_addresses

example : ∃ (ε x : ℝ) (n : ℕ),
    2 * ε < 1 / (((2 ^ (2 - 1) : ℕ) : ℝ) + 1) ∧ 2 ≤ n ∧
      x ∈ nCellSupport 2 ε ∧ x - Real.log n ∈ nCellSupport 2 ε := by
  refine ⟨0, Real.log 2 / 2, 2, by norm_num, by norm_num, ?_, ?_⟩
  · refine mem_iUnion.mpr ⟨⟨1, by decide⟩, ?_⟩
    constructor <;> norm_num <;> linarith
  · refine mem_iUnion.mpr ⟨⟨0, by decide⟩, ?_⟩
    constructor <;> norm_num <;> linarith

example : Nonempty WeilTestFunction := ⟨standardTestFunction⟩

example : ∃ f : WeilTestFunction,
    2 * (0 : ℝ) < 1 / (((2 ^ (2 - 1) : ℕ) : ℝ) + 1) ∧
      tsupport (f : ℝ → ℂ) ⊆ nCellSupport 2 0 := by
  let f : WeilTestFunction := {
    toFun := fun _ => 0
    contDiff' := contDiff_const
    hasCompactSupport' := by simp [HasCompactSupport]
    even' := fun _ => rfl }
  refine ⟨f, by norm_num, ?_⟩
  change tsupport (fun _ : ℝ => (0 : ℂ)) ⊆ nCellSupport 2 0
  simp

#print axioms overlapFamily
#print axioms prime_actual_law

end Reg.D5.S3.Weil.Separator.NCellPrimeLocalization
