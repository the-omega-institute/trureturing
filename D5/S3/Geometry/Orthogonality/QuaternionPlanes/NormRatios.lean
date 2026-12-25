/- GID: D5/S3/Geometry/Orthogonality/QuaternionPlanes/NormRatios
   generality: G
   mirror-B: D5/B/S3/Geometry/Orthogonality/QuaternionPlanes/NormRatios
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Quaternion, mathlib/module/Mathlib.Data.Nat.Factorization.Basic]
   utility: none
   digest: Three prescribed norm-ratio square classes force a rational quaternion subspace to have dimension at least three. -/
import D5.S3.Geometry.Orthogonality.QuaternionPlanes.Closure
import D5.S3.QuadraticForms.LegendreThreeSquares
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A rational norm-ratio obstruction for quaternion planes

On a ternary-closed subspace each realized norm-ratio square class acts by
scaling the norm of every member. An orthogonal nonzero quaternion then turns
the scaled norms into sums of three squares. The three indicated classes
allow a forbidden Legendre class, ruling out dimension at most two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Quaternion
open Quaternion

namespace D5.S3.Geometry.Orthogonality.QuaternionPlanes

/-- A square class of norm ratios of nonzero members of a quaternion subspace. -/
def HasNormRatio (U : Submodule ℚ ℍ[ℚ]) (c : ℚ) : Prop :=
  ∃ a ∈ U, ∃ b ∈ U, ∃ s : ℚ,
    a ≠ 0 ∧ b ≠ 0 ∧ s ≠ 0 ∧ normSq a = c * s^2 * normSq b

private def Scales (U : Submodule ℚ ℍ[ℚ]) (c : ℚ) : Prop :=
  ∀ x ∈ U, ∃ y ∈ U, normSq y = c * normSq x

private theorem scales_ratio {U : Submodule ℚ ℍ[ℚ]} (hd : Module.finrank ℚ U ≤ 2)
    {c : ℚ} (hc : HasNormRatio U c) : Scales U c := by
  obtain ⟨a, ha, b, hb, s, _, hb0, hs, he⟩ := hc
  intro x hx
  let factor := s * normSq b
  have hn : normSq b ≠ 0 := normSq_ne_zero.mpr hb0
  refine ⟨factor⁻¹ • (a * star b * x), U.smul_mem _ (triple_mem_of_finrank_le_two U hd ha hb hx), ?_⟩
  simp only [normSq_smul, map_mul, normSq_star, he, factor]
  field_simp

private theorem scales_one (U : Submodule ℚ ℍ[ℚ]) : Scales U 1 :=
  fun x hx => ⟨x,hx,(one_mul _).symm⟩

private theorem scales_mul {U : Submodule ℚ ℍ[ℚ]} {c d : ℚ} (hc : Scales U c)
    (hd : Scales U d) : Scales U (c * d) := by
  intro x hx
  obtain ⟨y,hy,ey⟩ := hd x hx
  obtain ⟨z,hz,ez⟩ := hc y hy
  exact ⟨z,hz,by rw [ez,ey,mul_assoc]⟩

private theorem scales_pow {U : Submodule ℚ ℍ[ℚ]} {c : ℚ} (hc : Scales U c)
    (n : ℕ) : Scales U (c ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using scales_one U
  | succ n ih => rw [pow_succ]; exact scales_mul ih hc

private theorem choose_odd_multiplier (m : ℕ) (hm : Odd m) :
    ∃ a b : ℕ, (m * (3 ^ a * 5 ^ b)) % 8 = 7 := by
  have h : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
    obtain ⟨k,hk⟩ := hm
    omega
  rcases h with h | h | h | h
  · exact ⟨1,1,by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨0,1,by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨1,0,by rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨0,0,by rw [Nat.mul_mod, h]; decide⟩

private theorem forbidden_multiple {n : ℕ} (hn : n ≠ 0) :
    ∃ i j k a b : ℕ, (2 ^ i * 3 ^ j * 5 ^ k) * n = 4 ^ a * (8 * b + 7) := by
  obtain ⟨e,m,hm,hen⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨j,k,h⟩ := choose_odd_multiplier m hm
  let oddFactor := m * (3 ^ j * 5 ^ k)
  have hodd : oddFactor % 8 = 7 := h
  have he : e % 2 + e = 2 * ((e+1)/2) := by omega
  have hb : oddFactor = 8 * (oddFactor / 8) + 7 := by omega
  refine ⟨e%2,j,k,(e+1)/2,oddFactor/8,?_⟩
  calc
    _ = 2 ^ (e % 2 + e) * oddFactor := by rw [hen,pow_add]; unfold oddFactor; ac_rfl
    _ = 4 ^ ((e+1)/2) * (8 * (oddFactor/8) + 7) := by rw [he,pow_mul]; exact congrArg (4 ^ ((e+1)/2) * ·) hb

private theorem denominator_square (x : ℚ) (hx : 0 < x) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : ℚ) = x * (x.den : ℚ)^2 := by
  let n := x.num.natAbs * x.den
  have hnum := Rat.num_pos.mpr hx
  have hnum' : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  refine ⟨n,Nat.mul_ne_zero (by simpa using hnum.ne') x.den_ne_zero,?_⟩
  calc
    (n : ℚ) = (x.num : ℚ) * x.den := by rw [show n = _ from rfl, Nat.cast_mul, hnum']
    _ = ((x.num : ℚ) / x.den) * (x.den : ℚ)^2 := by field_simp
    _ = x * (x.den : ℚ)^2 := by rw [Rat.num_div_den]

/-- The three specified norm-ratio square classes force dimension at least three. -/
theorem finrank_ge_three_of_norm_ratios (U : Submodule ℚ ℍ[ℚ])
    (h2 : HasNormRatio U 2) (h3 : HasNormRatio U 3) (h5 : HasNormRatio U 5) :
    3 ≤ Module.finrank ℚ U := by
  by_contra! hdim
  have hu : Module.finrank ℚ U ≤ 2 := by omega
  let P : Submodule ℚ ℍ[ℚ] := pairing.orthogonal U
  have hp : 0 < Module.finrank ℚ P := by
    change 0 < Module.finrank ℚ (pairing.orthogonal U)
    rw [finrank_orthogonal]
    omega
  let : Nontrivial P := Module.finrank_pos_iff.mp hp
  obtain ⟨q,hq⟩ := exists_ne (0 : P)
  have hq' : (q : ℍ[ℚ]) ≠ 0 := fun he => hq (Subtype.ext he)
  have hs2 := scales_ratio hu h2
  obtain ⟨x, hx, _, _, _, hx', _, _, _⟩ := h2
  let value := normSq (star (q : ℍ[ℚ]) * x)
  have hvalue : 0 < value := by
    apply lt_of_le_of_ne normSq_nonneg
    exact (normSq_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr hq') hx')).symm
  obtain ⟨n, hn, eqn⟩ := denominator_square value hvalue
  obtain ⟨i, j, k, a, b, he⟩ := forbidden_multiple hn
  have mult := scales_mul (scales_mul (scales_pow hs2 i)
    (scales_pow (scales_ratio hu h3) j)) (scales_pow (scales_ratio hu h5) k)
  obtain ⟨y,hy,hey⟩ := mult x hx
  let w := star (q : ℍ[ℚ]) * y
  have hqy : pairing y (q : ℍ[ℚ]) = 0 := q.2 y hy
  have hqstar := congrArg (fun v : ℍ[ℚ] => v.re) (star_mul (star y) (q : ℍ[ℚ]))
  simp only [re_star,star_star] at hqstar
  have hw : w.re = 0 := hqstar.symm.trans hqy
  have hwN : normSq w = ((2 : ℚ)^i * 3^j * 5^k) * value := by
    simp only [w,value,map_mul,normSq_star,hey]
    ring
  let forbidden := (2 ^ i * 3 ^ j * 5 ^ k) * n
  have hforbidden : (forbidden : ℚ) = normSq w * (value.den : ℚ)^2 := by
    simp only [forbidden,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hwN]
    rw [eqn]
    ring
  have hsquares : (w.imI * value.den)^2 + (w.imJ * value.den)^2 + (w.imK * value.den)^2 =
      (forbidden : ℚ) := by
    rw [hforbidden,normSq_def',hw]
    ring
  exact (D5.S3.QuadraticForms.LegendreThreeSquares.rational_ternary_iff forbidden).mp
    ⟨_, _, _, hsquares⟩ ⟨a, b, he⟩

end D5.S3.Geometry.Orthogonality.QuaternionPlanes
