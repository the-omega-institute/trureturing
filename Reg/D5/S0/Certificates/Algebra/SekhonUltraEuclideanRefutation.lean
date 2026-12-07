import LeanInformationAuditInterface.Contract.Registration
import D5.S0.Certificates.Algebra.SekhonUltraEuclideanRefutation
import Reg.Support.DependentFamily

/-! Dependence of the least centered support width on the Laurent polynomial. -/

namespace Reg.D5.S0.Certificates.Algebra.SekhonUltraEuclideanRefutation

open _root_.D5.S0.Certificates.Algebra.SekhonUltraEuclideanRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LaurentPolynomial

abbrev signature : Signature where
  Params := Unit
  State _ := Nonzero Laurent
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ p => windowValue p) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ p : Nonzero Laurent,
    IsLeast {n : ℕ | InWindow p.val n} (r.readout () () p)

private theorem variable_not_zero_window : ¬ InWindow variableTerm.val 0 := by
  intro h
  have hm : (1 : ℤ) ∈ (T 1 : Laurent).coeff.support := by
    rw [T, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self 1
  have hu := (h 1 hm).2
  have hzero : upper 0 = 0 := by decide
  rw [hzero] at hu
  omega

private theorem one_window : windowValue oneTerm = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (windowValue_isLeast oneTerm).2
  intro i hi
  change i ∈ (1 : Laurent).coeff.support at hi
  rw [← T_zero, T, AddMonoidAlgebra.coeff_single,
    Finsupp.support_single _ one_ne_zero] at hi
  rw [Finset.mem_singleton.mp hi]
  decide

private theorem erased_law : ¬ arena.Law erased := by
  intro h
  exact variable_not_zero_window (h variableTerm).1

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), oneTerm, variableTerm, ?_⟩
  intro he
  change windowValue oneTerm = windowValue variableTerm at he
  exact variable_not_zero_window ((one_window ▸ he).symm ▸ (windowValue_isLeast variableTerm).1)

noncomputable def source_registration :
    Registration arena (type_of% @windowValue_isLeast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨windowValue_isLeast, erased, erased_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erased, fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@windowValue_isLeast) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S0.Certificates.Algebra.SekhonUltraEuclideanRefutation.unit
  realizationName := `Reg.D5.S0.Certificates.Algebra.SekhonUltraEuclideanRefutation.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => windowValue p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Certificates.Algebra.SekhonUltraEuclideanRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S0.Certificates.Algebra.SekhonUltraEuclideanRefutation
