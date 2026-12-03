/- GID: D5/S3/Factorization/Galois/OddCyclicTwistedProduct
   generality: G
   mirror-B: D5/B/S3/Factorization/Galois/OddCyclicTwistedProduct
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Odd cyclic twisted products have exactly the fixed-square norm obstruction. -/

import Mathlib.Algebra.Group.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The image and kernel of `d ↦ d * τ d` in a commutative group, when an
odd power of the automorphism is the identity. The odd period need not be
the exact order. The inverse construction uses only finite products and division.
-/

open scoped BigOperators

namespace D5.S3.Factorization.Galois.OddCyclicTwistedProduct

variable {G : Type*} [CommGroup G]

/-- The product over a finite orbit segment. -/
def orbitNorm (τ : G ≃* G) (n : ℕ) (w : G) : G :=
  ∏ i ∈ Finset.range n, (τ ^ i) w

/-- The odd-index factors strictly before the last index of an odd period. -/
def oddProduct (τ : G ≃* G) (m : ℕ) (w : G) : G :=
  ∏ i ∈ Finset.range m, (τ ^ (2 * i + 1)) w

private theorem power_commutes (τ : G ≃* G) (i : ℕ) (w : G) :
    (τ ^ i) (τ w) = τ ((τ ^ i) w) := by
  rw [← MulAut.mul_apply, ← pow_succ, pow_succ', MulAut.mul_apply]

private theorem norm_twisted (τ : G ≃* G) (n : ℕ) (d : G) :
    orbitNorm τ n (d * τ d) = orbitNorm τ n d * τ (orbitNorm τ n d) := by
  simp only [orbitNorm, map_mul, Finset.prod_mul_distrib, map_prod, power_commutes]

private theorem norm_fixed (τ : G ≃* G) (m : ℕ)
    (hτ : τ ^ (2 * m + 1) = 1) (w : G) :
    τ (orbitNorm τ (2 * m + 1) w) = orbitNorm τ (2 * m + 1) w := by
  have h := Finset.prod_range_succ' (fun i => (τ ^ i) w) (2 * m + 1)
  rw [Finset.prod_range_succ, hτ] at h
  simpa only [orbitNorm, map_prod, pow_succ', MulAut.mul_apply,
    pow_zero, MulAut.one_apply, mul_comm] using mul_right_cancel h.symm

private theorem oddProduct_pair (τ : G ≃* G) (m : ℕ) (w : G) :
    oddProduct τ m w * τ (oddProduct τ m w) * w =
      orbitNorm τ (2 * m + 1) w := by
  induction m with
  | zero => simp [oddProduct, orbitNorm]
  | succ m ih =>
    have ho : oddProduct τ (m + 1) w =
        oddProduct τ m w * (τ ^ (2 * m + 1)) w :=
      Finset.prod_range_succ _ _
    have hn : orbitNorm τ (2 * (m + 1) + 1) w =
        orbitNorm τ (2 * m + 1) w * (τ ^ (2 * m + 1)) w *
          (τ ^ (2 * m + 2)) w := by
      simp only [orbitNorm, Nat.mul_succ, Nat.add_assoc, Finset.prod_range_succ]
    rw [ho, map_mul, hn, ← ih]
    simp only [pow_succ', MulAut.mul_apply, mul_comm, mul_left_comm]

/-- A fixed square root of the norm gives the explicit preimage `r / O(w)`. -/
theorem explicit_preimage (τ : G ≃* G) (m : ℕ) (w r : G)
    (hr : τ r = r) (hr₂ : r ^ 2 = orbitNorm τ (2 * m + 1) w) :
    (r / oddProduct τ m w) * τ (r / oddProduct τ m w) = w := by
  rw [map_div, hr, div_mul_div_comm, ← pow_two, hr₂,
    ← oddProduct_pair τ m w, mul_div_cancel_left]

/-- Solvability is equivalent to a fixed square root of the odd-period norm. -/
theorem exists_twisted_product_iff (τ : G ≃* G) (m : ℕ)
    (hτ : τ ^ (2 * m + 1) = 1) (w : G) :
    (∃ d : G, d * τ d = w) ↔
      ∃ r : G, τ r = r ∧ r ^ 2 = orbitNorm τ (2 * m + 1) w := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨orbitNorm τ (2 * m + 1) d, norm_fixed τ m hτ d, ?_⟩
    rw [norm_twisted, norm_fixed τ m hτ, pow_two]
  · rintro ⟨r, hr, hr₂⟩
    exact ⟨r / oddProduct τ m w, explicit_preimage τ m w r hr hr₂⟩

/-- The kernel is exactly the fixed elements whose square is one. -/
theorem twisted_product_eq_one_iff (τ : G ≃* G) (m : ℕ)
    (hτ : τ ^ (2 * m + 1) = 1) (d : G) :
    d * τ d = 1 ↔ τ d = d ∧ d ^ 2 = 1 := by
  constructor
  · intro hd
    have hO : oddProduct τ m d * τ (oddProduct τ m d) = 1 := by
      simpa only [oddProduct, map_mul, Finset.prod_mul_distrib, map_prod,
        power_commutes, map_one, Finset.prod_const_one] using
        congrArg (oddProduct τ m) hd
    have hn : orbitNorm τ (2 * m + 1) d = d := by
      rw [← oddProduct_pair, hO, one_mul]
    have hf : τ d = d := hn ▸ norm_fixed τ m hτ d
    exact ⟨hf, by simpa only [hf, pow_two] using hd⟩
  · rintro ⟨hf, hs⟩
    simpa only [hf, pow_two] using hs

/-- Bijective squaring makes the twisted product bijective, without finiteness. -/
theorem bijective_twisted_product_of_bijective_square (τ : G ≃* G) (m : ℕ)
    (hτ : τ ^ (2 * m + 1) = 1)
    (hs : Function.Bijective (fun x : G => x ^ 2)) :
    Function.Bijective (fun d : G => d * τ d) := by
  constructor
  · intro d e hde
    change d * τ d = e * τ e at hde
    have hk : (d / e) * τ (d / e) = 1 := by
      rw [map_div, div_mul_div_comm, hde, div_self']
    have hsq := ((twisted_product_eq_one_iff τ m hτ (d / e)).mp hk).2
    have hd : d / e = 1 := hs.1 (hsq.trans (one_pow 2).symm)
    exact div_eq_one.mp hd
  · intro w
    obtain ⟨r, hr⟩ := hs.2 (orbitNorm τ (2 * m + 1) w)
    change r ^ 2 = orbitNorm τ (2 * m + 1) w at hr
    have hf : τ r = r := by
      apply hs.1
      change (τ r) ^ 2 = r ^ 2
      rw [← map_pow, hr, norm_fixed τ m hτ]
    exact (exists_twisted_product_iff τ m hτ w).mpr ⟨r, hf, hr⟩

end D5.S3.Factorization.Galois.OddCyclicTwistedProduct
