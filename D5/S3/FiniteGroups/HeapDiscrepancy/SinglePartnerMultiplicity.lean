/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/SinglePartnerMultiplicity
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/SinglePartnerMultiplicity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: At base three an adjacent one-partner carry ratio admits arbitrarily many distinct positive distances from the exponent. -/

import Mathlib.Tactic

namespace D5.S3.FiniteGroups.HeapDiscrepancy.SinglePartnerMultiplicity

/-- One-partner count after an adjacent depth increase divided by the count before it.
The initial depth is `t` and its distance from the exponent is `n`. -/
def reading (n t : ℕ) : ℚ :=
  1 + 2 * ((3 : ℚ) ^ n - 1) / ((3 : ℚ) ^ n * (4 + 2 * t) - 1)

private theorem even_power_residue (i : ℕ) : 3 ^ (2*i) % 4 = 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

private theorem depth_witness (e i : ℕ) :
    ∃ t : ℕ, 4*t + 6 = 3^(2*(e+1)) * (3^(2*i+1) - 1) := by
  let x := 3^(2*i+1)
  let y := 3^(2*(e+1))
  have hx : x % 4 = 3 := by
    dsimp [x]
    rw [pow_succ, Nat.mul_mod, even_power_residue]
  have hy : y % 4 = 1 := even_power_residue (e+1)
  have hxpos : 3 ≤ x := hx ▸ Nat.mod_le x 4
  have hybig : 9 ≤ y := by
    dsimp [y]
    rw [Nat.mul_succ, pow_add]
    have h : 0 < (3:ℕ)^(2*e) := by positivity
    omega
  have hz : (y * (x-1)) % 4 = 2 := by
    rw [Nat.mul_mod, hy]
    omega
  have hbig : 6 ≤ y * (x-1) := by
    have h := Nat.mul_le_mul hybig (show 2 ≤ x-1 by omega)
    omega
  exact ⟨(y*(x-1)-6)/4, by change 4*((y*(x-1)-6)/4)+6 = y*(x-1); omega⟩

/-- For any requested number of different positive distances, one value occurs at all the
odd distances `2*i+1` indexed by `i < m`, at suitable initial depths. -/
theorem arbitrarily_many_distances (m : ℕ) :
    ∃ z : ℚ, ∀ i : ℕ, i < m → ∃ t : ℕ, reading (2*i+1) t = z := by
  refine ⟨1 + 4 / (2 + (3:ℚ)^(2*m+3)), ?_⟩
  intro i hi
  obtain ⟨t, ht⟩ := depth_witness (m-i) i
  refine ⟨t, ?_⟩
  let x : ℚ := 3^(2*i+1)
  let y : ℚ := 3^(2*(m-i+1))
  have hx : 3 ≤ x := by
    dsimp [x]
    rw [pow_succ]
    have h := one_le_pow₀ (show (1:ℚ) ≤ 3 by decide) (n := 2*i)
    linarith
  have hy : 0 < y := by dsimp [y]; positivity
  have hnat : (1:ℕ) ≤ 3^(2*i+1) :=
    Nat.succ_le_of_lt (by positivity : 0 < (3:ℕ)^(2*i+1))
  have hcast : 4*(t:ℚ) + 6 = y*(x-1) := by
    dsimp [x,y]
    exact_mod_cast (show 4*t + 6 = 3^(2*(m-i+1)) * (3^(2*i+1)-1) from ht)
  have hexp : (3:ℚ)^(2*m+3) = x*y := by
    dsimp [x,y]
    rw [← pow_add]
    congr 1
    omega
  rw [hexp]
  change 1 + 2*(x-1)/(x*(4+2*(t:ℚ))-1) = 1 + 4/(2+x*y)
  have hleft : 0 < x*(4+2*(t:ℚ))-1 := by
    have ht0 : (0:ℚ) ≤ t := Nat.cast_nonneg _
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) ht0]
  have hright : 0 < 2+x*y := by positivity
  apply congrArg (fun w : ℚ => 1+w)
  apply (div_eq_div_iff hleft.ne' hright.ne').2
  linear_combination -2*x*hcast

end D5.S3.FiniteGroups.HeapDiscrepancy.SinglePartnerMultiplicity
