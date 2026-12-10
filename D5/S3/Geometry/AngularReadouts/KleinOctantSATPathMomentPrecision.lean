/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathMomentPrecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathMomentPrecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational coefficients used for path moment recovery admit a common positive denominator. Numerators and denominator have explicit polynomial bit bounds in the number of paths. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentRecovery

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentPrecision
open Finset Polynomial KleinOctantSATPathMomentRecovery KleinOctantSATPathMultiplicityNodes
set_option autoImplicit false

def denominator (m : ℕ) : ℕ := ∏ r ∈ nodes m, r
noncomputable def factors (s : Finset ℕ) : ℤ[X] := ∏ r ∈ s, (C (r:ℤ) - X)
def bitBudget (m : ℕ) := (3*m+1)*(m+1)^2

private theorem bound_factors (s : Finset ℕ) (t : ℕ) :
    |(factors s).coeff t| ≤ ∏ r ∈ s, ((r:ℤ)+1) := by
  induction s using Finset.induction_on generalizing t with
  | empty => cases t <;> simp [factors, coeff_one]
  | @insert r s hr ih =>
    rw [show factors (insert r s) = (C (r:ℤ)-X)*factors s by simp [factors,hr]]
    rw [prod_insert hr, sub_mul, coeff_sub, coeff_C_mul]
    have left (k : ℕ) := mul_le_mul_of_nonneg_left (ih k) (Int.natCast_nonneg r)
    cases t with
    | zero =>
      rw [coeff_X_mul_zero,sub_zero,abs_mul,abs_of_nonneg (Int.natCast_nonneg r)]
      have h := left 0
      have hn := (abs_nonneg ((factors s).coeff 0)).trans (ih 0)
      linarith
    | succ k =>
      rw [coeff_X_mul]
      apply (abs_sub ..).trans
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg r)]
      have h := add_le_add (left (k+1)) (ih k)
      linarith

theorem denominator_pos (m : ℕ) : 0 < denominator m :=
  Finset.prod_pos fun _ h => (node_bounds h).1

private theorem budget_product (m : ℕ) : (∏ r ∈ nodes m, (r+1)) ≤ 2^bitBudget m := by
  have unit : 6^m+1 ≤ 2^(3*m+1) := by
    have h : 6^m ≤ (2^3)^m := Nat.pow_le_pow_left (by decide) m
    rw [←pow_mul] at h
    rw [pow_succ]
    have hp : 0 < 2^(3*m) := by positivity
    omega
  calc
    _ ≤ ∏ _r ∈ nodes m, 2^(3*m+1) := Finset.prod_le_prod fun r h => (Nat.succ_le_succ (node_bounds h).2).trans unit
    _ = (2^(3*m+1))^(nodes m).card := by simp
    _ ≤ (2^(3*m+1))^((m+1)^2) := Nat.pow_le_pow_right (by positivity) (card_nodes m)
    _ = _ := by rw [←pow_mul, bitBudget]

theorem denominator_le (m : ℕ) : denominator m ≤ 2^bitBudget m :=
  (Finset.prod_le_prod (s := nodes m) (fun r _ => Nat.le_succ r)).trans (budget_product m)

private theorem clear (m : ℕ) :
    C (denominator m : ℚ) * selector m =
      C (denominator m : ℚ) - (factors (nodes m)).map (Int.castRingHom ℚ) := by
  rw [selector, mul_sub, mul_one]
  congr 1
  simp only [denominator, Nat.cast_prod, map_prod, factors, Polynomial.map_prod, Polynomial.map_sub,
    map_C, Int.coe_castRingHom, Int.cast_natCast, map_X]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro r hr
  have ne : (r:ℚ) ≠ 0 := by exact_mod_cast (node_bounds hr).1.ne'
  rw [mul_sub, mul_one, ←mul_assoc, ←map_mul, mul_inv_cancel₀ ne, map_one, one_mul]

theorem coefficient_code (m t : ℕ) :
    ∃ z : ℤ, |z| ≤ (2:ℤ)^bitBudget m ∧ (selector m).coeff t = (z:ℚ) / denominator m := by
  have den : (denominator m : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos m).ne'
  cases t with
  | zero =>
    refine ⟨0,by simp,?_⟩
    simpa [coeff_zero_eq_eval_zero] using at_zero m
  | succ k =>
    let b := (factors (nodes m)).coeff (k+1)
    refine ⟨-b,?_,?_⟩
    · rw [abs_neg]
      have lim : (∏ r ∈ nodes m, ((r:ℤ)+1)) ≤ (2:ℤ)^bitBudget m := by exact_mod_cast budget_product m
      exact (bound_factors _ _).trans lim
    · have h := congrArg (fun P : ℚ[X] => P.coeff (k+1)) (clear m)
      simp only [coeff_C_mul,coeff_sub,coeff_C_succ,zero_sub,coeff_map,Int.coe_castRingHom] at h
      rw [eq_div_iff den,mul_comm,Int.cast_neg]
      exact h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentPrecision
