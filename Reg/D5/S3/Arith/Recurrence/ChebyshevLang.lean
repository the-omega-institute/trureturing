import D5.S3.Arith.Recurrence.ChebyshevLang
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Recurrence.ChebyshevLang

open _root_.D5.S3.Arith.Recurrence.ChebyshevLang (lang_fifth_power)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset Polynomial

abbrev K := FractionRing ℤ[X]
abbrev ι : ℤ[X] →+* K := algebraMap ℤ[X] K

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := K
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev endpoint (n : ℕ) : K := (-1) ^ n * ι (Chebyshev.S ℤ (2 * (n : ℤ)))

def actual : Realization signature :=
  realize signature (fun _ _ n => endpoint n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ), 0 < n →
    let x : K := ι X
    let z := R.readout () () n
    let p := (1 - z) / x ^ 2
    let f := (x ^ 2 - 3) * (x ^ 4 - 5 * x ^ 2 + 5)
    let total := ∑ k ∈ range (n + 1),
      (-1) ^ k * (ι (Chebyshev.S ℤ (2 * (k : ℤ) - 1)) / x) ^ 5
    p ≠ 0 ∧ ∃ H h : ℤ[X],
      H.natDegree = 3 * n ∧ h.natDegree = 3 * n ∧ h.eval (-1) = -14 ∧
      ι (H.comp (X ^ 2)) = f * total / p ^ 2 ∧
      ι (h.comp (X ^ 2)) = f * total / p ^ 2 + 3 * z - 8 * z ^ 2 - 4 * z ^ 3

private theorem rejected_law : ¬ arena.Law rejected := by
  intro hr
  exact (hr 1 Nat.one_pos).1 (by simp [rejected, realize])

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, 2, ?_⟩
  intro he
  change endpoint 1 = endpoint 2 at he
  have hs : Chebyshev.S ℤ 4 = X^4 - 3*X^2 + 1 := by
    have h3 : Chebyshev.S ℤ 3 = X * Chebyshev.S ℤ 2 - Chebyshev.S ℤ 1 :=
      Chebyshev.S_add_two ℤ 1
    have h4 : Chebyshev.S ℤ 4 = X * Chebyshev.S ℤ 3 - Chebyshev.S ℤ 2 :=
      Chebyshev.S_add_two ℤ 2
    rw [h4, h3, Chebyshev.S_two, Chebyshev.S_one]
    ring
  have hs2 : Chebyshev.S ℤ (2 * ((2:ℕ):ℤ)) = X^4 - 3*X^2 + 1 := hs
  have hs1 : Chebyshev.S ℤ (2 * ((1:ℕ):ℤ)) = X^2 - 1 := Chebyshev.S_two ℤ
  simp only [endpoint, hs1, hs2, pow_one, neg_one_mul, neg_one_sq, one_mul, ← map_neg] at he
  have he' := IsFractionRing.injective ℤ[X] K he
  have coeff := congrArg (fun p : ℤ[X] => p.coeff 4) he'
  norm_num [coeff_neg, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul] at coeff

def source_registration : Registration arena (type_of% (@lang_fifth_power)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lang_fifth_power, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@lang_fifth_power) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Recurrence.ChebyshevLang.lang_fifth_power.__information_unit
  realizationName := `Reg.D5.S3.Arith.Recurrence.ChebyshevLang.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => (-1)^n * ι (Chebyshev.S ℤ (2 * (n : ℤ)))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Recurrence.ChebyshevLang
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Recurrence.ChebyshevLang
