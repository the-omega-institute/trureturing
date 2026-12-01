import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Weil.Separator.SparsePrimeLocalization

/-! A function-valued source law for localization of the native prime functional. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Separator.SparsePrimeLocalization

open LeanInformationAudit Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.PrimePoleTerms
open _root_.D5.S3.Weil.Separator.SparsePrimeLocalization

abbrev signature : Signature where
  Params := Unit
  State _ := WeilTestFunction
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := WeilTestFunction
  Anchor := Empty
  finiteAnchor := inferInstance

def sourceSquare : Realization signature :=
  realize signature (fun _ _ f => convolutionSquare f) (fun e => nomatch e)

abbrev sourceArena : Arena where
  signature := signature
  Law R := ∀ (f : WeilTestFunction) (ε : ℝ), ε < 1 / 34 →
    tsupport (f : ℝ → ℂ) ⊆ fiveClusterSupport ε →
      primeTerm (R.readout () () f) =
        ∑ n ∈ ({2, 4, 8, 16} : Finset ℕ), primeSummand (R.readout () () f) n

theorem source_bridge :
    (type_of% @primeTerm_eq_four_dyadic) ↔ sourceArena.Law sourceSquare := Iff.rfl

theorem actual_law : sourceArena.Law sourceSquare := primeTerm_eq_four_dyadic

end Reg.D5.S3.Weil.Separator.SparsePrimeLocalization
