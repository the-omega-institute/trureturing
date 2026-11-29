import D5.S3.Midline.Cayley.StationaryResolventInterpolation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Degree readout of stationary interpolation
-/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Midline.Cayley.StationaryResolventInterpolation
open _root_.D5.S3.Midline.Cayley.StationaryResolventInterpolation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial
open scoped BigOperators

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Finset ℝ) (fun _ => ℕ)
def actual : Realization signature :=
  realize signature (fun _ _ s => s.card) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (P : ℝ[X]) (b : ℝ) (s : Finset ℝ),
    (∀ k ≤ s.card + 1, ∀ x : ℝ, b < x →
      0 < ((Polynomial.derivative^[k]) P).eval x) →
    (∀ x ∈ s, b < x) →
    ∃! H : ℝ[X], H.Monic ∧ H.natDegree = R.readout () () s ∧
      ∀ x : ℝ, b < x →
        ((H.derivative * P - H * P.derivative).eval x = 0 ↔ x ∈ s)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let P : ℝ[X] := (X + 1)^2
  have hp : ∀ k ≤ ({1} : Finset ℝ).card + 1, ∀ x : ℝ, (-1 / 2 : ℝ) < x →
      0 < ((Polynomial.derivative^[k]) P).eval x := by
    intro k hk x hx
    have hk' : k ≤ 2 := by simpa using hk
    interval_cases k <;>
      norm_num [P, Function.iterate_succ_apply, derivative_pow, derivative_add] <;>
      nlinarith [sq_nonneg (x + 1)]
  obtain ⟨H, hH, _⟩ := h P (-1 / 2) {1} hp (by norm_num)
  have hd : H.natDegree = 0 := hH.2.1
  have hconst : H = 1 := by
    rw [eq_C_of_natDegree_eq_zero hd]
    have hc : H.coeff 0 = 1 := by simpa [leadingCoeff, hd] using hH.1.leadingCoeff
    simp [hc]
  have hz := (hH.2.2 1 (by norm_num)).mpr (by simp)
  norm_num [hconst, P, derivative_pow, derivative_add] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), ∅, {0}, ?_⟩
  change (∅ : Finset ℝ).card ≠ ({0} : Finset ℝ).card
  norm_num

def family : Registration arena (type_of% (@exists_unique_monic_stationary_interpolant)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_unique_monic_stationary_interpolant, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_unique_monic_stationary_interpolant) (Realization signature) Unit Unit := {
  unitName := .str
    (.str `D5.S3.Midline.Cayley.StationaryResolventInterpolation
      "exists_unique_monic_stationary_interpolant")
    "__information_unit"
  realizationName := `Reg.D5.S3.Midline.Cayley.StationaryResolventInterpolation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Midline.Cayley.StationaryResolventInterpolation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[] }


namespace Spectral

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (P : ℝ[X]) (n : ℕ) (b : ℝ) (s : Finset ℝ)
    (u v : Fin n → ℝ), P.Monic → P.natDegree = n → b < 0 →
    R.readout () () s + 2 ≤ n →
    (∀ k ≤ s.card + 1, ∀ x : ℝ, b < x →
      0 < ((Polynomial.derivative^[k]) P).eval x) →
    (∀ x ∈ s, 0 < x) → (∀ j, u j < v j) → (∀ j, v j ≤ 0) →
    (∀ i j, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
    (∀ j, P.eval (u j) * P.eval (v j) < 0) →
    ∃ (Q : ℝ[X]) (mu : Fin n → ℝ),
      Q.Monic ∧ Q.natDegree = n ∧ Q ≠ P ∧
      Q.coeff (n - 1) = P.coeff (n - 1) ∧
      (∀ j, 0 < mu j ∧ -v j < mu j ∧ mu j < -u j) ∧
      Function.Injective mu ∧ Q = ∏ j, (X + C (mu j)) ∧
      ∀ x : ℝ, 0 ≤ x →
        (Q.derivative.eval x / Q.eval x = P.derivative.eval x / P.eval x ↔ x ∈ s)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let P : ℝ[X] := (X + 1) * (X + 2)
  let u : Fin 2 → ℝ := ![-5/4, -9/4]
  let v : Fin 2 → ℝ := ![-3/4, -7/4]
  have hpmonic : P.Monic := by
    dsimp [P]
    exact (monic_X_add_C (1 : ℝ)).mul (monic_X_add_C (2 : ℝ))
  have hpdeg : P.natDegree = 2 := by dsimp [P]; compute_degree <;> norm_num
  have hp : ∀ k ≤ ({1} : Finset ℝ).card + 1, ∀ x : ℝ, (-1/2 : ℝ) < x →
      0 < ((Polynomial.derivative^[k]) P).eval x := by
    intro k hk x hx
    have hk' : k ≤ 2 := by simpa using hk
    have h1 : 0 < x + 1 := by linarith
    have h2 : 0 < x + 2 := by linarith
    interval_cases k <;>
      norm_num [P, Function.iterate_succ_apply, derivative_mul, derivative_add] <;>
      nlinarith [mul_pos h1 h2]
  have hsep : ∀ i j, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · apply Set.disjoint_left.mpr
      intro x hx hy
      norm_num [u, v, Set.mem_Ioo] at hx hy
      linarith [hx.1, hy.2]
    · apply Set.disjoint_left.mpr
      intro x hx hy
      norm_num [u, v, Set.mem_Ioo] at hx hy
      linarith [hx.2, hy.1]
    · exact (hij rfl).elim
  have _nonvacuous := exists_positive_spectral_twin P 2 (-1/2) ∅ u v hpmonic hpdeg
    (by norm_num) (by simp)
    (by intro k hk x hx; exact hp k (by norm_num at hk ⊢; omega) x hx)
    (by simp)
    (by intro j; fin_cases j <;> norm_num [u,v])
    (by intro j; fin_cases j <;> norm_num [v]) hsep
    (by intro j; fin_cases j <;> norm_num [P,u,v])
  obtain ⟨Q, mu, hQmonic, hQdeg, hQne, htrace, _, _, _, hmatch⟩ :=
    h P 2 (-1/2) {1} u v hpmonic hpdeg (by norm_num)
      (by norm_num [rejected, realize]) hp (by simp)
      (by intro j; fin_cases j <;> norm_num [u,v])
      (by intro j; fin_cases j <;> norm_num [v]) hsep
      (by intro j; fin_cases j <;> norm_num [P,u,v])
  have htop : P.coeff 2 = Q.coeff 2 := by
    calc
      P.coeff 2 = P.leadingCoeff := by rw [leadingCoeff, hpdeg]
      _ = 1 := hpmonic.leadingCoeff
      _ = Q.leadingCoeff := hQmonic.leadingCoeff.symm
      _ = Q.coeff 2 := by rw [leadingCoeff, hQdeg]
  have hread : ∀ x ∈ ({1} : Finset ℝ),
      P.derivative.eval x / P.eval x = Q.derivative.eval x / Q.eval x := by
    intro x hx
    have hx1 : x = 1 := by simpa using hx
    subst x
    exact ((hmatch 1 (by norm_num)).mpr (by simp)).symm
  have heq := _root_.D5.S3.Midline.Cayley.ResolventTraceZeroCount.eq_of_log_derivative_samples
    P Q 2 {1} (by norm_num) hpdeg.le hQdeg.le htop (by simpa using htrace.symm)
    (by intro k hk x hx; exact hp k (by norm_num at hk ⊢; omega) x (by linarith))
    (by simp) (by norm_num) hread
  exact hQne heq.symm

def family : Registration arena (type_of% (@exists_positive_spectral_twin)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_positive_spectral_twin, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_positive_spectral_twin) (Realization signature) Unit Unit := {
  unitName := .str
    (.str `D5.S3.Midline.Cayley.StationaryResolventInterpolation
      "exists_positive_spectral_twin")
    "__information_unit"
  realizationName := `Reg.D5.S3.Midline.Cayley.StationaryResolventInterpolation.Spectral.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Midline.Cayley.StationaryResolventInterpolation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Spectral

end Reg.D5.S3.Midline.Cayley.StationaryResolventInterpolation
