import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Weil.Separator.SparseCorrelationFibers

/-! The complete common-profile correlation law with its actual function-valued readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Separator.SparseCorrelationFibers

open LeanInformationAudit Set MeasureTheory
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.Separator.SparsePrimeLocalization
open _root_.D5.S3.Weil.Separator.SparseCorrelationFibers
open scoped ComplexConjugate BigOperators

abbrev signature : Signature where
  Params := Unit
  State _ := WeilTestFunction
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ → ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

def sourceCorrelations : Realization signature :=
  realize signature (fun _ _ f k => convolutionSquare f ((k : ℝ) * Real.log 2))
    (fun e => nomatch e)

abbrev sourceArena : Arena where
  signature := signature
  Law R := ∀ (f : WeilTestFunction) (ε : ℝ), 2 * ε < Real.log 2 →
    tsupport (f : ℝ → ℂ) ⊆ fiveClusterSupport ε → ∀ k : ℤ,
      R.readout () () f k =
        ∫ t in Icc (-ε) ε, ∑ i : Fin 5, ∑ j : Fin 5,
          if (i.val : ℤ) - j.val = k then
            f (t + ((i.val : ℝ) - 2) * Real.log 2) *
              conj (f (t + ((j.val : ℝ) - 2) * Real.log 2)) else 0

theorem source_bridge :
    (type_of% @correlation_eq_five_fiber_pairs) ↔ sourceArena.Law sourceCorrelations := Iff.rfl

theorem actual_law : sourceArena.Law sourceCorrelations := correlation_eq_five_fiber_pairs

end Reg.D5.S3.Weil.Separator.SparseCorrelationFibers
