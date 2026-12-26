/- GID: D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/PadicTree/HurwitzSplitting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral matrix splittings of the Hurwitz order read off divisibility by p. -/

import D5.S0.Computability.SinglePrimeQuaternion.Machine
import D5.S3.Arith.Lattices.PadicTree.LatticeTree
import Mathlib.Algebra.QuaternionBasis
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Integral splittings of the Hurwitz order

A splitting is a ring homomorphism from the rational quaternions to the `2 × 2` matrices over `ℚ_p`.
It is integral if it maps the Hurwitz order `H` to matrices over `ℤ_p`.

* `trace_det`: every splitting carries the reduced trace and norm to the trace and determinant.
* `isLeast_content`: for an integral splitting the largest power of `p` that can be divided out of a
  quaternion inside `H` is the least valuation of an entry of its matrix.
* `exists_integralSplitting`: explicit integral splittings for every odd prime, and none for `2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting

open Matrix
open scoped Quaternion
open Quaternion (normSq)
open D5.S0.Computability.SinglePrimeQuaternion.Machine
open LatticeTree

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Splittings of the quaternion algebra -/

/-- A ring homomorphism from the rational quaternions to the `2 × 2` matrices over `ℚ_p` that maps
the Hurwitz order to matrices with entries in `ℤ_p`. -/
def IsIntegralSplitting (φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]) : Prop :=
  ∀ x ∈ hurwitz, ∀ i j, ‖φ x i j‖ ≤ 1

private def qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
private def qj : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
private def qk : ℍ[ℚ] := ⟨0, 0, 0, 1⟩
private def qω : ℍ[ℚ] := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

private theorem qi_mem : qi ∈ hurwitz := mem_hurwitz_iff.2 ⟨0, 1, 0, 0, by ext <;> simp [qi]⟩
private theorem qj_mem : qj ∈ hurwitz := mem_hurwitz_iff.2 ⟨0, 0, 1, 0, by ext <;> simp [qj]⟩
private theorem qk_mem : qk ∈ hurwitz := mem_hurwitz_iff.2 ⟨0, 0, 0, 1, by ext <;> simp [qk]⟩

section Splitting

variable (φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p])

private theorem map_ratSmul (c : ℚ) (x : ℍ[ℚ]) : φ (c • x) = (c : ℚ_[p]) • φ x := by
  rw [Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap, ← Algebra.smul_def]
  ext i j
  simp only [Matrix.smul_apply, Rat.smul_def, smul_eq_mul]

private theorem sq_eq (x : ℍ[ℚ]) : x * x = (2 * x.re) • x - normSq x • (1 : ℍ[ℚ]) := by
  ext <;> simp [Quaternion.normSq_def'] <;> ring

private theorem cayley (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private theorem eq_smul_one_of_comm {x : ℍ[ℚ]} (hi : x * qi = qi * x) (hj : x * qj = qj * x) :
    x = x.re • (1 : ℍ[ℚ]) := by
  have h1 := congrArg QuaternionAlgebra.imK hi
  have h2 := congrArg QuaternionAlgebra.imJ hi
  have h3 := congrArg QuaternionAlgebra.imK hj
  simp [qi, qj] at h1 h2 h3
  ext <;> simp <;> linarith

private theorem injective_of_splitting : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h
  have h1 : φ (x * x⁻¹) = 1 := by rw [mul_inv_cancel₀ h, map_one]
  rw [map_mul, hx, zero_mul] at h1
  have h00 := congrFun (congrFun h1 0) 0
  simp at h00

/-- Every ring homomorphism from the rational quaternions to the `2 × 2` matrices over `ℚ_p` turns
the reduced trace into the trace and the reduced norm into the determinant. -/
theorem trace_det (x : ℍ[ℚ]) :
    (φ x).trace = ((2 * x.re : ℚ) : ℚ_[p]) ∧ (φ x).det = ((normSq x : ℚ) : ℚ_[p]) := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = φ x := ⟨_, rfl⟩
  rw [← hMdef]
  have hM : M * M = ((2 * x.re : ℚ) : ℚ_[p]) • M -
      ((normSq x : ℚ) : ℚ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    rw [hMdef, ← map_mul, sq_eq, map_sub, map_ratSmul, map_ratSmul, map_one]
  have key : (M.trace - ((2 * x.re : ℚ) : ℚ_[p])) • M =
      (M.det - ((normSq x : ℚ) : ℚ_[p])) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    rw [sub_smul, sub_smul]
    have := (cayley M).symm.trans hM
    rwa [sub_eq_sub_iff_sub_eq_sub] at this
  by_cases ht : M.trace = ((2 * x.re : ℚ) : ℚ_[p])
  · refine ⟨ht, ?_⟩
    rw [ht, sub_self, zero_smul] at key
    have h00 := congrFun (congrFun key 0) 0
    rw [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact sub_eq_zero.1 h00.symm
  · exfalso
    have h0 : M.trace - ((2 * x.re : ℚ) : ℚ_[p]) ≠ 0 := sub_ne_zero.2 ht
    have hs : M = ((M.det - ((normSq x : ℚ) : ℚ_[p])) / (M.trace - ((2 * x.re : ℚ) : ℚ_[p]))) •
        (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
      rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ h0, one_smul]
    have hcomm : ∀ y, x * y = y * x := by
      intro y
      apply injective_of_splitting φ
      rw [map_mul, map_mul, ← hMdef, hs, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    have hx := eq_smul_one_of_comm (hcomm qi) (hcomm qj)
    apply ht
    have h1 : M = (x.re : ℚ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
      rw [hMdef]
      conv_lhs => rw [hx]
      rw [map_ratSmul, map_one]
    rw [h1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring

private theorem ne_zero_of_ne_zero {x : ℍ[ℚ]} (hx : x ≠ 0) : φ x ≠ 0 := fun h =>
  hx (injective_of_splitting φ (by rw [h, map_zero]))

/-! ### Integrality and content -/

private theorem norm_mul_apply_le {M N : Matrix (Fin 2) (Fin 2) ℚ_[p]} (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (hN : ∀ i j, ‖N i j‖ ≤ 1) (i j : Fin 2) : ‖(M * N) i j‖ ≤ 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
    exact (mul_le_of_le_one_left (norm_nonneg _) (hM _ _)).trans (hN _ _)

private theorem norm_trace_le {M : Matrix (Fin 2) (Fin 2) ℚ_[p]} (hM : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.trace‖ ≤ 1 := by
  rw [Matrix.trace_fin_two]
  exact (Padic.nonarchimedean _ _).trans (max_le (hM 0 0) (hM 1 1))

private theorem exists_int_of_norm_le {r : ℚ} {s : ℕ} {m : ℤ} (h : (p : ℚ) ^ s * r = m)
    (hr : ‖(r : ℚ_[p])‖ ≤ 1) : ∃ k : ℤ, r = k := by
  have h1 : ‖(m : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(s : ℤ)) := by
    have e : ((m : ℚ) : ℚ_[p]) = (p : ℚ_[p]) ^ s * (r : ℚ_[p]) := by
      rw [← h, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    rw [← Rat.cast_intCast, e, norm_mul, norm_pow, Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
    exact mul_le_of_le_one_right (by positivity) hr
  obtain ⟨k, hk⟩ := (Padic.norm_int_le_pow_iff_dvd m s).1 h1
  refine ⟨k, ?_⟩
  have hp0 : (p : ℚ) ^ s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  apply mul_left_cancel₀ hp0
  rw [h, hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

private theorem even_of_odd_mul {u X a : ℤ} (hu : Odd u) (h : u * X = 2 * a) : Even X := by
  by_contra hX
  rw [Int.not_even_iff_odd] at hX
  have := hu.mul hX
  rw [h] at this
  exact (Int.not_even_iff_odd.2 this) ⟨a, by ring⟩

/-- A coordinate argument for odd `p`: if `p ^ s (2 r) = m` and `2 r` is `p`-integral, then `2 r` is
an integer `k` with `p ^ s k = m`. -/
private theorem coord_int {r : ℚ} {s : ℕ} {m : ℤ} (h : (p : ℚ) ^ s * (2 * r) = m)
    (hr : ‖((2 * r : ℚ) : ℚ_[p])‖ ≤ 1) : ∃ k : ℤ, 2 * r = k ∧ (p : ℤ) ^ s * k = m := by
  obtain ⟨k, hk⟩ := exists_int_of_norm_le h hr
  refine ⟨k, hk, ?_⟩
  have : (((p : ℤ) ^ s * k : ℤ) : ℚ) = (m : ℚ) := by
    rw [← h, hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact_mod_cast this

/-- At `2` there is no integral splitting: modulo `4` no two matrices of trace zero and determinant
one have a product of trace zero, while the images of `i` and `j` would be such a pair. -/
private theorem ne_two_of_isIntegralSplitting (hφ : IsIntegralSplitting φ) : p ≠ 2 := by
  rintro rfl
  have key : ∀ a b c : ZMod (2 ^ 2), a * -a - b * c = 1 → ∀ d e f : ZMod (2 ^ 2),
      d * -d - e * f = 1 → a * d + b * f + (c * e + -a * -d) ≠ 0 := by decide
  have unitary : ∀ x (hx : x ∈ hurwitz), x.re = 0 → normSq x = 1 →
      ∃ a b c : ℤ_[2], φ x = !![(a : ℚ_[2]), b; c, -a] ∧ a * -a - b * c = 1 := by
    intro x hx hr hn
    obtain ⟨ht, hd⟩ := trace_det φ x
    rw [Matrix.trace_fin_two, hr, mul_zero, Rat.cast_zero] at ht
    rw [Matrix.det_fin_two, hn, Rat.cast_one, eq_neg_of_add_eq_zero_right ht] at hd
    refine ⟨⟨_, hφ x hx 0 0⟩, ⟨_, hφ x hx 0 1⟩, ⟨_, hφ x hx 1 0⟩, ?_, Subtype.ext hd⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eq_neg_of_add_eq_zero_right ht]
  obtain ⟨a, b, c, hI, h1⟩ := unitary qi qi_mem rfl (by simp [Quaternion.normSq_def', qi])
  obtain ⟨d, e, f, hJ, h2⟩ := unitary qj qj_mem rfl (by simp [Quaternion.normSq_def', qj])
  have h3 : a * d + b * f + (c * e + -a * -d) = 0 := by
    have h := (trace_det φ (qi * qj)).1
    have hr : (qi * qj).re = 0 := by simp [qi, qj]
    rw [map_mul, hI, hJ, hr, mul_zero, Rat.cast_zero, Matrix.trace_fin_two, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    exact Subtype.ext (by simpa using h)
  have g1 := congrArg (PadicInt.toZModPow (p := 2) 2) h1
  have g2 := congrArg (PadicInt.toZModPow (p := 2) 2) h2
  have g3 := congrArg (PadicInt.toZModPow (p := 2) 2) h3
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero] at g1 g2 g3
  exact key _ _ _ g1 _ _ _ g2 g3

private theorem mem_hurwitz_of_norm_le (hφ : IsIntegralSplitting φ) {y : ℍ[ℚ]}
    (hy : y ∈ hurwitzAway p) (hint : ∀ i j, ‖φ y i j‖ ≤ 1) : y ∈ hurwitz := by
  have hodd := hp.out.odd_of_ne_two (ne_two_of_isIntegralSplitting φ hφ)
  have htr : ∀ z ∈ hurwitz, ‖((2 * (y * z).re : ℚ) : ℚ_[p])‖ ≤ 1 := by
    intro z hz
    rw [← (trace_det φ _).1, map_mul]
    exact norm_trace_le (norm_mul_apply_le hint (hφ z hz))
  have h0 := htr 1 hurwitz.one_mem
  have h1 := htr qi qi_mem
  have h2 := htr qj qj_mem
  have h3 := htr qk qk_mem
  have r1 : (y * qi).re = -y.imI := by simp [qi]
  have r2 : (y * qj).re = -y.imJ := by simp [qj]
  have r3 : (y * qk).re = -y.imK := by simp [qk]
  rw [mul_one] at h0
  rw [r1, mul_neg, Rat.cast_neg, norm_neg] at h1
  rw [r2, mul_neg, Rat.cast_neg, norm_neg] at h2
  rw [r3, mul_neg, Rat.cast_neg, norm_neg] at h3
  obtain ⟨s, hs⟩ := hy
  obtain ⟨n, a, b, c, he⟩ := mem_hurwitz_iff.1 hs
  have c0 : (p : ℚ) ^ s * y.re = n / 2 := congrArg QuaternionAlgebra.re he
  have c1 : (p : ℚ) ^ s * y.imI = n / 2 + a := congrArg QuaternionAlgebra.imI he
  have c2 : (p : ℚ) ^ s * y.imJ = n / 2 + b := congrArg QuaternionAlgebra.imJ he
  have c3 : (p : ℚ) ^ s * y.imK = n / 2 + c := congrArg QuaternionAlgebra.imK he
  obtain ⟨A, hA, eA⟩ := coord_int (r := y.re) (s := s) (m := n) (by rw [mul_left_comm, c0]; ring)
    h0
  obtain ⟨B, hB, eB⟩ := coord_int (r := y.imI) (s := s) (m := n + 2 * a)
    (by rw [mul_left_comm, c1]; push_cast; ring) h1
  obtain ⟨C, hC, eC⟩ := coord_int (r := y.imJ) (s := s) (m := n + 2 * b)
    (by rw [mul_left_comm, c2]; push_cast; ring) h2
  obtain ⟨D, hD, eD⟩ := coord_int (r := y.imK) (s := s) (m := n + 2 * c)
    (by rw [mul_left_comm, c3]; push_cast; ring) h3
  have hu : Odd ((p : ℤ) ^ s) := (Odd.natCast (R := ℤ) hodd).pow
  obtain ⟨a', ha'⟩ := even_of_odd_mul hu (X := B - A) (a := a) (by rw [mul_sub, eA, eB]; ring)
  obtain ⟨b', hb'⟩ := even_of_odd_mul hu (X := C - A) (a := b) (by rw [mul_sub, eA, eC]; ring)
  obtain ⟨c', hc'⟩ := even_of_odd_mul hu (X := D - A) (a := c) (by rw [mul_sub, eA, eD]; ring)
  refine mem_hurwitz_iff.2 ⟨A, a', b', c', ?_⟩
  have qa : (B : ℚ) = A + 2 * a' := by
    have : ((B - A : ℤ) : ℚ) = ((a' + a' : ℤ) : ℚ) := by rw [ha']
    push_cast at this
    linarith
  have qb : (C : ℚ) = A + 2 * b' := by
    have : ((C - A : ℤ) : ℚ) = ((b' + b' : ℤ) : ℚ) := by rw [hb']
    push_cast at this
    linarith
  have qc : (D : ℚ) = A + 2 * c' := by
    have : ((D - A : ℤ) : ℚ) = ((c' + c' : ℤ) : ℚ) := by rw [hc']
    push_cast at this
    linarith
  ext <;> (try dsimp only) <;> linarith

private theorem natCast_smul_mem {n : ℕ} {h : ℍ[ℚ]} (hh : h ∈ hurwitz) : (n : ℚ) • h ∈ hurwitz := by
  rw [Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul]
  exact hurwitz.mul_mem (natCast_mem hurwitz n) hh

private theorem zpow_smul_mem_hurwitzAway {x : ℍ[ℚ]} (hx : x ∈ hurwitzAway p) (c : ℤ) :
    (p : ℚ) ^ (-c) • x ∈ hurwitzAway p := by
  obtain ⟨s, hs⟩ := hx
  refine ⟨s + c.toNat, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have key : (p : ℚ) ^ (((s + c.toNat : ℕ) : ℤ)) * (p : ℚ) ^ (-c) =
      (p : ℚ) ^ (((-c).toNat : ℕ) : ℤ) * (p : ℚ) ^ ((s : ℕ) : ℤ) := by
    rw [← zpow_add₀ hp0, ← zpow_add₀ hp0]
    congr 1
    have := Int.toNat_sub_toNat_neg c
    rw [Nat.cast_add]
    linarith
  simp only [zpow_natCast] at key
  rw [smul_smul, key, ← smul_smul, ← Nat.cast_pow p (-c).toNat]
  exact natCast_smul_mem hs

/-- The content `c(x) = max {c : p ^ (-c) x ∈ H}`. -/
noncomputable def content (p : ℕ) (x : ℍ[ℚ]) : ℤ :=
  sSup {c : ℤ | (p : ℚ) ^ (-c) • x ∈ hurwitz}

variable {φ}

private theorem zpow_smul_mem_iff (hφ : IsIntegralSplitting φ) {x : ℍ[ℚ]} (hx : x ∈ hurwitzAway p)
    (hx0 : x ≠ 0) (c : ℤ) : (p : ℚ) ^ (-c) • x ∈ hurwitz ↔ c ≤ matContent (φ x) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpc : (0 : ℝ) < (p : ℝ) ^ c := zpow_pos (by linarith) _
  have hφx : φ ((p : ℚ) ^ (-c) • x) = (p : ℚ_[p]) ^ (-c) • φ x := by
    rw [map_ratSmul, Rat.cast_zpow, Rat.cast_natCast]
  have key : ∀ i j, ‖φ ((p : ℚ) ^ (-c) • x) i j‖ ≤ 1 ↔ ‖φ x i j‖ ≤ (p : ℝ) ^ (-c) := by
    intro i j
    rw [hφx, Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_neg, zpow_neg,
      ← one_div, le_div_iff₀' hpc]
  rw [(isLeast_matContent (ne_zero_of_ne_zero φ hx0)).2]
  constructor
  · intro h i j
    exact (key i j).1 (hφ _ h i j)
  · intro h
    exact mem_hurwitz_of_norm_le φ hφ (zpow_smul_mem_hurwitzAway hx c)
      fun i j => (key i j).2 (h i j)

/-- **The content is the least valuation of a matrix entry.** For a nonzero `x` in `H[1/p]`, the
quaternion `p ^ (-c) x` lies in the Hurwitz order exactly when `c` is at most the content `c(x)`,
and `c(x)` is the least `p`-adic valuation of a nonzero entry of `φ(x)`, for every integral
splitting `φ`. -/
theorem isLeast_content (hφ : IsIntegralSplitting φ) {x : ℍ[ℚ]} (hx : x ∈ hurwitzAway p)
    (hx0 : x ≠ 0) :
    (∀ c : ℤ, (p : ℚ) ^ (-c) • x ∈ hurwitz ↔ c ≤ content p x) ∧
      IsLeast {v : ℤ | ∃ i j, φ x i j ≠ 0 ∧ (φ x i j).valuation = v} (content p x) := by
  have h := zpow_smul_mem_iff hφ hx hx0
  have hc : content p x = matContent (φ x) := by
    have : {c : ℤ | (p : ℚ) ^ (-c) • x ∈ hurwitz} = Set.Iic (matContent (φ x)) := Set.ext h
    rw [content, this, csSup_Iic]
  rw [hc]
  exact ⟨h, (isLeast_matContent (ne_zero_of_ne_zero φ hx0)).1⟩

end Splitting

/-! ### An explicit splitting -/

section Explicit

private theorem ne_two_of_sq_add_sq {α β : ℤ_[p]} (h : α ^ 2 + β ^ 2 = -1) : p ≠ 2 := by
  rintro rfl
  have h1 := congrArg (PadicInt.toZModPow (p := 2) 2) h
  simp only [map_add, map_pow, map_neg, map_one] at h1
  have key : ∀ a b : ZMod (2 ^ 2), a ^ 2 + b ^ 2 ≠ -1 := by decide
  exact key _ _ h1

/-- The quaternion basis `i ↦ [[0, 1], [-1, 0]]`, `j ↦ [[α, β], [β, -α]]` of `M₂(ℚ_p)`. -/
private noncomputable def splitBasis (α β : ℤ_[p]) (h : α ^ 2 + β ^ 2 = -1) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) ℚ_[p]) (-1 : ℚ) 0 (-1) where
  i := !![0, 1; -1, 0]
  j := !![(α : ℚ_[p]), β; β, -α]
  k := !![0, 1; -1, 0] * !![(α : ℚ_[p]), β; β, -α]
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    have h' : (α : ℚ_[p]) ^ 2 + (β : ℚ_[p]) ^ 2 = -1 := by
      have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) h
      push_cast at this
      exact this
    have h1 : (α : ℚ_[p]) * α + β * β = -1 := by linear_combination h'
    have h2 : (α : ℚ_[p]) * β + β * -α = 0 := by ring
    have h3 : (β : ℚ_[p]) * α + -α * β = 0 := by ring
    have h4 : (β : ℚ_[p]) * β + -α * -α = -1 := by linear_combination h'
    rw [Matrix.mul_fin_two, h1, h2, h3, h4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  i_mul_j := rfl
  j_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def splitting (α β : ℤ_[p]) (h : α ^ 2 + β ^ 2 = -1) :
    ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  (splitBasis α β h).liftHom.toRingHom

private theorem splitting_i (α β : ℤ_[p]) (h : α ^ 2 + β ^ 2 = -1) :
    splitting α β h ⟨0, 1, 0, 0⟩ = !![0, 1; -1, 0] := by
  simp [splitting, splitBasis, QuaternionAlgebra.Basis.lift]

private theorem splitting_j (α β : ℤ_[p]) (h : α ^ 2 + β ^ 2 = -1) :
    splitting α β h ⟨0, 0, 1, 0⟩ = !![(α : ℚ_[p]), β; β, -α] := by
  simp [splitting, splitBasis, QuaternionAlgebra.Basis.lift]

private def intMat (p : ℕ) [Fact p.Prime] : Subring (Matrix (Fin 2) (Fin 2) ℚ_[p]) where
  carrier := {M | ∀ i j, ‖M i j‖ ≤ 1}
  one_mem' := by
    change ∀ i j, ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  zero_mem' := by
    change ∀ i j, ‖(0 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1
    intro i j
    simp
  neg_mem' := by
    intro M hM
    change ∀ i j, ‖(-M) i j‖ ≤ 1
    intro i j
    rw [Matrix.neg_apply, norm_neg]
    exact hM i j
  add_mem' := by
    intro M N hM hN
    change ∀ i j, ‖(M + N) i j‖ ≤ 1
    intro i j
    exact (Padic.nonarchimedean _ _).trans (max_le (hM i j) (hN i j))
  mul_mem' := by
    intro M N hM hN
    exact norm_mul_apply_le hM hN

private theorem mem_intMat {M : Matrix (Fin 2) (Fin 2) ℚ_[p]} :
    M ∈ intMat p ↔ ∀ i j, ‖M i j‖ ≤ 1 := Iff.rfl

private theorem isIntegralSplitting_splitting (α β : ℤ_[p]) (h : α ^ 2 + β ^ 2 = -1) :
    IsIntegralSplitting (splitting α β h) := by
  have hp2 := ne_two_of_sq_add_sq h
  have hI : !![(0 : ℚ_[p]), 1; -1, 0] ∈ intMat p := by
    rw [mem_intMat]
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hJ : !![(α : ℚ_[p]), β; β, -α] ∈ intMat p := by
    rw [mem_intMat]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [PadicInt.norm_le_one]
  have hhalf : ‖((1 / 2 : ℚ) : ℚ_[p])‖ = 1 := by
    have : ‖((2 : ℕ) : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 hp2)
    rw [one_div, Rat.cast_inv, norm_inv, show ((2 : ℚ) : ℚ_[p]) = ((2 : ℕ) : ℚ_[p]) by norm_num,
      this, inv_one]
  have hω : splitting α β h qω ∈ intMat p := by
    have e : splitting α β h qω = ((1 / 2 : ℚ) : ℚ_[p]) • (1 + !![(0 : ℚ_[p]), 1; -1, 0] +
        !![(α : ℚ_[p]), β; β, -α] + !![(0 : ℚ_[p]), 1; -1, 0] * !![(α : ℚ_[p]), β; β, -α]) := by
      have : qω = (1 / 2 : ℚ) • ((1 : ℍ[ℚ]) + ⟨0, 1, 0, 0⟩ + ⟨0, 0, 1, 0⟩ + ⟨0, 0, 0, 1⟩) := by
        ext <;> simp [qω]
      rw [this, map_ratSmul, map_add, map_add, map_add, map_one, splitting_i, splitting_j]
      congr 2
      have hk : (⟨0, 0, 0, 1⟩ : ℍ[ℚ]) = ⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ := by ext <;> simp
      rw [hk, map_mul, splitting_i, splitting_j]
    have hN := (intMat p).add_mem ((intMat p).add_mem ((intMat p).add_mem (intMat p).one_mem hI) hJ)
      ((intMat p).mul_mem hI hJ)
    rw [mem_intMat]
    intro i j
    rw [e, Matrix.smul_apply, smul_eq_mul, norm_mul, hhalf, one_mul]
    exact mem_intMat.1 hN i j
  intro x hx
  obtain ⟨n, a, b, c, rfl⟩ := mem_hurwitz_iff.1 hx
  have e : (⟨n / 2, n / 2 + a, n / 2 + b, n / 2 + c⟩ : ℍ[ℚ]) = (n : ℍ[ℚ]) * qω +
      (a : ℍ[ℚ]) * ⟨0, 1, 0, 0⟩ + (b : ℍ[ℚ]) * ⟨0, 0, 1, 0⟩ + (c : ℍ[ℚ]) * ⟨0, 0, 0, 1⟩ := by
    ext <;> simp [qω] <;> ring
  have hk : (⟨0, 0, 0, 1⟩ : ℍ[ℚ]) = ⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ := by ext <;> simp
  have : splitting α β h ⟨n / 2, n / 2 + a, n / 2 + b, n / 2 + c⟩ ∈ intMat p := by
    rw [e, hk]
    simp only [map_add, map_mul, map_intCast, splitting_i, splitting_j]
    have hz : ∀ m : ℤ, (m : Matrix (Fin 2) (Fin 2) ℚ_[p]) ∈ intMat p := fun m => intCast_mem _ m
    exact add_mem (add_mem (add_mem ((intMat p).mul_mem (hz n) hω) ((intMat p).mul_mem (hz a) hI))
      ((intMat p).mul_mem (hz b) hJ)) ((intMat p).mul_mem (hz c) ((intMat p).mul_mem hI hJ))
  exact mem_intMat.1 this

private theorem norm_lt_one_of_toZMod {x : ℤ_[p]} (hx : PadicInt.toZMod x = 0) : ‖x‖ < 1 := by
  have : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hx
  exact PadicInt.mem_nonunits.1 this

private theorem norm_eq_one_of_toZMod {x : ℤ_[p]} (hx : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 := by
  by_contra h
  have h' : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) h
  apply hx
  have : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.mem_nonunits.2 h'
  rwa [← PadicInt.ker_toZMod, RingHom.mem_ker] at this

private theorem exists_sq_add_sq_eq_neg_one (hp2 : p ≠ 2) : ∃ α β : ℤ_[p], α ^ 2 + β ^ 2 = -1 := by
  have key : ∀ a b : ZMod p, a ≠ 0 → a ^ 2 + b ^ 2 = -1 → ∃ α β : ℤ_[p], α ^ 2 + β ^ 2 = -1 := by
    intro a b ha hab
    have hA : PadicInt.toZMod (a.val : ℤ_[p]) = a := by simp
    have hB : PadicInt.toZMod (b.val : ℤ_[p]) = b := by simp
    set A : ℤ_[p] := (a.val : ℤ_[p])
    set B : ℤ_[p] := (b.val : ℤ_[p])
    obtain ⟨e, he⟩ : ∃ e : ℤ_[p], e = B ^ 2 + 1 := ⟨_, rfl⟩
    let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 + Polynomial.C e
    have hF : ∀ z, F.aeval z = z ^ 2 + e := fun z => by simp [F]
    have hF' : F.derivative.aeval A = 2 * A := by norm_num [F]
    have h1 : ‖F.aeval A‖ < 1 := by
      apply norm_lt_one_of_toZMod
      rw [hF, he]
      simp only [map_add, map_pow, map_one, hA, hB]
      linear_combination hab
    have h2 : ‖F.derivative.aeval A‖ = 1 := by
      apply norm_eq_one_of_toZMod
      rw [hF']
      simp only [map_mul, map_ofNat, hA]
      have h20 : (2 : ZMod p) ≠ 0 := by
        intro h0
        have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
        rw [ZMod.natCast_eq_zero_iff] at this
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
      exact mul_ne_zero h20 ha
    obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := A) (by rw [h2, one_pow]; exact h1)
    rw [hF, he] at hz
    exact ⟨z, B, by linear_combination hz⟩
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      subst ha
      have : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
      exact this (by rw [← hab]; ring)
    exact key b a hb (by rw [add_comm]; exact hab)
  · exact key a b ha hab

/-- **Explicit integral splittings.** Let `α, β ∈ ℤ_p` satisfy `α² + β² = -1`. There is exactly one
ring homomorphism from the rational quaternions to the `2 × 2` matrices over `ℚ_p` with
`i ↦ [[0, 1], [-1, 0]]` and `j ↦ [[α, β], [β, -α]]`, and it is an integral splitting. Such `α` and
`β` exist exactly when `p` is odd, and so do integral splittings of any form. -/
theorem exists_integralSplitting :
    ((∃ α β : ℤ_[p], α ^ 2 + β ^ 2 = -1) ↔ p ≠ 2) ∧
      (∀ α β : ℤ_[p], α ^ 2 + β ^ 2 = -1 →
        ∃ φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p], IsIntegralSplitting φ ∧
          ∀ ψ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p],
            (ψ ⟨0, 1, 0, 0⟩ = !![0, 1; -1, 0] ∧ ψ ⟨0, 0, 1, 0⟩ = !![(α : ℚ_[p]), β; β, -α]) ↔
              ψ = φ) ∧
      ((∃ φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p], IsIntegralSplitting φ) ↔ p ≠ 2) := by
  refine ⟨⟨fun ⟨_, _, h⟩ => ne_two_of_sq_add_sq h, exists_sq_add_sq_eq_neg_one⟩, fun α β h => ?_,
    fun ⟨φ, hφ⟩ => ne_two_of_isIntegralSplitting φ hφ, fun h2 => ?_⟩
  swap
  · obtain ⟨α, β, h⟩ := exists_sq_add_sq_eq_neg_one h2
    exact ⟨splitting α β h, isIntegralSplitting_splitting α β h⟩
  refine ⟨splitting α β h, isIntegralSplitting_splitting α β h, fun ψ => ⟨fun hψ => ?_, ?_⟩⟩
  · refine RingHom.ext fun x => ?_
    have hx : x = x.re • (1 : ℍ[ℚ]) + x.imI • ⟨0, 1, 0, 0⟩ + x.imJ • ⟨0, 0, 1, 0⟩ +
        x.imK • (⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ : ℍ[ℚ]) := by
      ext <;> simp
    rw [hx]
    simp only [map_add, map_ratSmul, map_mul, map_one, hψ.1, hψ.2, splitting_i, splitting_j]
  · rintro rfl
    exact ⟨splitting_i α β h, splitting_j α β h⟩

end Explicit

end D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting
