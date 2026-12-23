import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilEndpointFinite67To71
import D5.S3.Analytic.Polynomial.DencilLagAbel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Reg.Support.SingleDependentReadout

/-! Source-bound registration for the 67--71 endpoint certificate theorem. -/

namespace Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite67To71

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit _root_.Polynomial

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => (Q p.2 p.1).eval x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => (Q p.2 p.1).eval (-1) - 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (α x : ℝ), Odd n → 67 ≤ n → n ≤ 71 →
    1 < α → α ≤ 2 → -1 ≤ x → x ≤ 1 → (Q α n).eval (-1) ≤ R.readout () ⟨n, α⟩ x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (n := 67) (α := 2) (x := 1)
    (by decide) (by decide) (by decide) (by norm_num) le_rfl (by norm_num) le_rfl
  change (Q 2 67).eval (-1) ≤ (Q 2 67).eval (-1) - 1 at hbad
  linarith

private theorem last_lag_ne_zero : beta (3 / 2) 67 66 ≠ 0 := by
  simp only [beta, show (67 - 66 : ℕ) = 1 by decide, Finset.sum_range_one,
    Nat.zero_add, show (1 + 66 : ℕ) = 67 by decide, neg_ne_zero]
  apply mul_ne_zero
  · rw [coeff_one]
    norm_num
  · exact ne_of_gt (coeff_pos (by norm_num) (by norm_num) (by decide) le_rfl)

private theorem top_coefficient_ne_zero {α : ℝ} {n k lag : ℕ}
    (hsize : n - 1 = k + 1) (hlag : k + 1 = lag) (hbeta : beta α n lag ≠ 0) :
    (Q α n).coeff k ≠ 0 := by
  rw [Q, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem k]
  · rw [Polynomial.coeff_C_mul]
    have hU : (Chebyshev.U ℝ (k : ℤ)).coeff k = (2 : ℝ) ^ k := by
      simpa only [Polynomial.leadingCoeff, Chebyshev.natDegree_U_natCast] using
        (Chebyshev.leadingCoeff_U_natCast ℝ k)
    rw [hU, hlag]
    exact mul_ne_zero (mul_ne_zero (by positivity) hbeta) (pow_ne_zero _ two_ne_zero)
  · rw [Finset.mem_range, hsize]
    exact Nat.lt_succ_self k
  · intro j hj hjne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [Chebyshev.natDegree_U_natCast]
    have hj' := Finset.mem_range.mp hj
    omega

private theorem eval_ne_on_Ioo (p : ℝ[X]) (k : ℕ) (hk : k ≠ 0) (hp : p.coeff k ≠ 0) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, p.eval x ≠ p.eval (-1) := by
  by_contra! h
  have hconst : p = C (p.eval (-1)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
    intro x hx
    simpa only [Set.mem_ofPred_eq, Polynomial.eval_C] using h x hx
  apply hp
  rw [hconst, Polynomial.coeff_C_of_ne_zero hk]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  -- Both states lie in the interval of the law at degree 67 and parameter 3/2.
  have htop : (Q (3 / 2) 67).coeff 65 ≠ 0 :=
    top_coefficient_ne_zero (by decide) (by decide) last_lag_ne_zero
  obtain ⟨x, _, hx⟩ := eval_ne_on_Ioo (Q (3 / 2) 67) 65 (by decide) htop
  exact ⟨⟨67, (3 / 2 : ℝ)⟩, x, -1, hx⟩

def family : Registration arena (type_of% @odd_endpoint_minimum_67_to_71) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_endpoint_minimum_67_to_71, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@odd_endpoint_minimum_67_to_71) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite67To71.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite67To71.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (Q p.2 p.1).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilEndpointFinite67To71
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite67To71
