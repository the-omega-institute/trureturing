/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSchurExpansion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSchurExpansion
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Schur Expansion for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerContinuants
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticFold
import Mathlib.Algebra.Polynomial.Expand

section

/-! Polynomial continuant expansion for the anti-fold Schur blocks. Edge
weights in `interval` are the negatives of adjacent matrix products. -/

namespace BlattnerSchurMod16

noncomputable section

open Polynomial BlattnerContinuants
open scoped BigOperators

section Linearization

variable {R : Type*} [CommRing R]

/-- First diagonal variation of the continuant, expressed using vertex deletions. -/
def diagonalVariation (d w v : ℕ → R) (a n : ℕ) : R :=
  ∑ j ∈ Finset.range n, v (a + j) * interval d w a j *
    interval d w (a + j + 1) (n - (j + 1))

theorem diagonalVariation_right (d w v : ℕ → R) (a n : ℕ) :
    diagonalVariation d w v a (n + 2) =
      d (a + n + 1) * diagonalVariation d w v a (n + 1) +
      w (a + n) * diagonalVariation d w v a n +
      v (a + n + 1) * interval d w a (n + 1) := by
  unfold diagonalVariation
  rw [Finset.sum_range_succ _ (n + 1)]
  rw [Finset.sum_range_succ _ n, Finset.sum_range_succ _ n]
  simp only [show n + 2 - (n + 1 + 1) = 0 by omega,
    show n + 2 - (n + 1) = 1 by omega, Nat.sub_self, interval.eq_1, interval_one,
    mul_one, mul_add]
  have hsum : ∑ j ∈ Finset.range n, v (a + j) * interval d w a j *
      interval d w (a + j + 1) (n + 2 - (j + 1)) =
    ∑ j ∈ Finset.range n,
      (d (a + n + 1) * (v (a + j) * interval d w a j *
        interval d w (a + j + 1) (n + 1 - (j + 1))) +
      w (a + n) * (v (a + j) * interval d w a j *
        interval d w (a + j + 1) (n - (j + 1)))) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show n + 2 - (j + 1) = (n - (j + 1)) + 2 by omega, interval_right,
      show a + j + 1 + (n - (j + 1)) + 1 = a + n + 1 by omega,
      show a + j + 1 + (n - (j + 1)) = a + n by omega,
      show n - (j + 1) + 1 = n + 1 - (j + 1) by omega]
    ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Nat.add_assoc]
  ring

/-- The diagonal perturbation is exact to first order for a square-zero scalar. -/
theorem interval_squareZero_diagonal (d w v : ℕ → R) (t : R)
    (ht : t ^ 2 = 0) (a n : ℕ) :
    interval (fun i => d i + t * v i) w a n =
      interval d w a n + t * diagonalVariation d w v a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [diagonalVariation]
  | one => simp [diagonalVariation]
  | more n ih₀ ih₁ =>
      rw [interval_right, ih₀, ih₁, interval_right, diagonalVariation_right]
      linear_combination v (a + n + 1) * diagonalVariation d w v a (n + 1) * ht

/-- Multiplying the reflected blocks and expanding at their common center,
with the right data indexed in reverse order. This is the continuant form of
equation (7), before introducing particular Schur entries. -/
theorem reflected_center_expansion (d w dr wr : ℕ → R) (m : ℕ)
    (hd : ∀ i ≤ m, d (m + 2 + i) = dr (m - i))
    (hw : ∀ i < m, w (m + 2 + i) = wr (m - 1 - i)) :
    interval d w 0 (m + 2 + (m + 1)) =
      d (m + 1) * interval d w 0 (m + 1) * interval dr wr 0 (m + 1) +
      w m * interval d w 0 m * interval dr wr 0 (m + 1) +
      w (m + 1) * interval d w 0 (m + 1) * interval dr wr 0 m := by
  have hfull : interval d w (m + 2) (m + 1) = interval dr wr 0 (m + 1) :=
    interval_reverse (fun i hi => by simpa using hd i (by omega))
      (fun i hi => by simpa [show m + 1 - 2 = m - 1 by omega] using hw i (by omega))
  have htrim : interval d w (m + 3) m = interval dr wr 0 m :=
    interval_reverse
      (fun i hi => by
        rw [show m + 3 + i = m + 2 + (i + 1) by omega,
          hd _ (by omega), show m - (i + 1) = m - 1 - i by omega, Nat.zero_add])
      (fun i hi => by
        rw [show m + 3 + i = m + 2 + (i + 1) by omega,
          hw _ (by omega), show m - 1 - (i + 1) = m - 2 - i by omega, Nat.zero_add])
  simpa only [Nat.zero_add, hfull, htrim] using interval_center d w 0 m m

end Linearization

section Degrees

variable {S : Type*} [CommRing S]

/-- The nonzero coefficients have degrees satisfying `s`. -/
def Supported (s : ℕ → Prop) (P : S[X]) : Prop :=
  ∀ k, ¬ s k → P.coeff k = 0

theorem Supported.mono {s t : ℕ → Prop} {P : S[X]}
    (hP : Supported s P) (h : ∀ k, s k → t k) : Supported t P :=
  fun k hk => hP k (fun hs => hk (h k hs))

theorem Supported.zero (s : ℕ → Prop) : Supported s (0 : S[X]) := by
  intro k hk
  simp

theorem Supported.add {s : ℕ → Prop} {P Q : S[X]}
    (hP : Supported s P) (hQ : Supported s Q) : Supported s (P + Q) := by
  intro k hk
  rw [coeff_add, hP k hk, hQ k hk, add_zero]

theorem Supported.C_mul {s : ℕ → Prop} {P : S[X]}
    (hP : Supported s P) (b : S) : Supported s (C b * P) := by
  intro k hk
  rw [coeff_C_mul, hP k hk, mul_zero]

theorem Supported.mul {s t u : ℕ → Prop} {P Q : S[X]}
    (hP : Supported s P) (hQ : Supported t Q)
    (h : ∀ a b, s a → t b → u (a + b)) : Supported u (P * Q) := by
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ⟨a, b⟩ hab
  have hab' := Finset.mem_antidiagonal.mp hab
  by_cases ha : s a
  · rw [hQ b (fun hb => hk (hab' ▸ h a b ha hb)), mul_zero]
  · rw [hP a ha, zero_mul]

theorem supported_constant {s : ℕ → Prop} (h : s 0) (b : S) :
    Supported s (C b) := by
  intro k hk
  rw [coeff_C, ite_eq_right]
  rintro rfl
  exact hk h

theorem supported_X_pow {s : ℕ → Prop} {j : ℕ} (hj : s j) :
    Supported s (X ^ j : S[X]) := by
  intro k hk
  rw [coeff_X_pow, ite_eq_right]
  rintro rfl
  exact hk hj

private theorem interval_supported (w : ℕ → S[X]) (a n : ℕ)
    (hw : ∀ i, Supported (fun k => k % 4 = 0) (w i)) :
    Supported (fun k => k % 4 = 0) (interval (fun _ => 1) w a n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using supported_constant (s := fun k => k % 4 = 0) rfl (1 : S)
  | one => simpa using supported_constant (s := fun k => k % 4 = 0) rfl (1 : S)
  | more n ih₀ ih₁ =>
      rw [interval_right, one_mul]
      exact ih₁.add ((hw _).mul ih₀ (by omega))

private theorem diagonalVariation_supported (w v : ℕ → S[X]) (a n : ℕ)
    (hw : ∀ i, Supported (fun k => k % 4 = 0) (w i))
    (hv : ∀ i, Supported (fun k => k % 2 = 1) (v i)) :
    Supported (fun k => k % 2 = 1) (diagonalVariation (fun _ => 1) w v a n) := by
  classical
  intro k hk
  unfold diagonalVariation
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have hleft := (hv (a + j)).mul (interval_supported w a j hw)
    (u := fun k => k % 2 = 1) (by omega)
  exact (hleft.mul (interval_supported w (a + j + 1) (n - (j + 1)) hw)
    (u := fun j => j % 2 = 1) (by omega)) k hk

end Degrees

section QuadraticRemainder

variable {S : Type*} [CommRing S]

private theorem scaled_mul_truncated (c t A B E D V H : S) (h : c * t ^ 3 = 0) :
    (D + t * V + t ^ 2 * H) * (c * (A + t * B + t ^ 2 * E)) =
      c * (D * A + t * (D * B + V * A) + t ^ 2 * (D * E + V * B + H * A)) := by
  linear_combination (V * E + H * B + t * H * E) * h

/-- After scaling kills third-order terms, the quadratic remainder has zero
coefficients in degree class 3. The first-order diagonal perturbation is odd.
The second-order diagonal and edge perturbations may use any classes except 3. -/
theorem interval_odd_linearization (w v h q : ℕ → S[X]) (a n : ℕ) (c t : S)
    (hct : c * t ^ 3 = 0)
    (hw : ∀ i, Supported (fun k => k % 4 = 0) (w i))
    (hv : ∀ i, Supported (fun k => k % 2 = 1) (v i))
    (hh : ∀ i, Supported (fun k => k % 4 ≠ 3) (h i))
    (hq : ∀ i, Supported (fun k => k % 4 ≠ 3) (q i)) :
    ∃ E : S[X], Supported (fun k => k % 4 ≠ 3) E ∧
      C c * interval (fun i => 1 + C t * v i + C t ^ 2 * h i)
        (fun i => w i + C t ^ 2 * q i) a n =
      C c * (interval (fun _ => 1) w a n +
        C t * diagonalVariation (fun _ => 1) w v a n + C t ^ 2 * E) := by
  have hc : (C c : S[X]) * C t ^ 3 = 0 := by rw [← map_pow, ← map_mul, hct, map_zero]
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, Supported.zero _, by simp [diagonalVariation]⟩
  | one => exact ⟨h a, hh a, by simp [diagonalVariation]⟩
  | more n ih₀ ih₁ =>
      obtain ⟨E₀, he₀, hi₀⟩ := ih₀
      obtain ⟨E₁, he₁, hi₁⟩ := ih₁
      let I := interval (fun _ => 1) w a
      let V := diagonalVariation (fun _ => 1) w v a
      let i := a + n + 1
      let j := a + n
      refine ⟨E₁ + v i * V (n + 1) + h i * I (n + 1) + (w j * E₀ + q j * I n), ?_, ?_⟩
      · exact ((he₁.add ((hv i).mul (diagonalVariation_supported w v a _ hw hv)
          (by omega))).add ((hh i).mul (interval_supported w a _ hw) (by omega))).add
          (((hw j).mul he₀ (by omega)).add
            ((hq j).mul (interval_supported w a _ hw) (by omega)))
      · rw [interval_right, mul_add, mul_left_comm (C c), mul_left_comm (C c), hi₀, hi₁]
        have hdiag := scaled_mul_truncated (C c) (C t) (I (n + 1)) (V (n + 1))
          E₁ 1 (v i) (h i) hc
        have hedge := scaled_mul_truncated (C c) (C t) (I n) (V n) E₀ (w j) 0 (q j) hc
        simp only [mul_zero, zero_mul, add_zero] at hedge
        change (_ + _) = _
        rw [hdiag, hedge, interval_right, diagonalVariation_right]
        simp only [i, j, I, V]
        ring

end QuadraticRemainder

section SchurCoefficient

open BlattnerMod16

local notation "A" => Polynomial (ZMod 16)

def baseEdge (p : ℕ → ℤ) (i : ℕ) : A :=
  -C (p i : ZMod 16) * X ^ 4

def diagonalTerm (a ξ : ℕ → ℤ) (i : ℕ) : A :=
  -(C (a i : ZMod 16) * X) - C (ξ i : ZMod 16) * X ^ 3

private theorem baseEdge_supported (p : ℕ → ℤ) (i : ℕ) :
    Supported (fun k => k % 4 = 0) (baseEdge p i) := by
  rw [baseEdge, ← map_neg]
  exact (supported_X_pow (by decide)).C_mul _

private theorem diagonalTerm_supported (a ξ : ℕ → ℤ) (i : ℕ) :
    Supported (fun k => k % 2 = 1) (diagonalTerm a ξ i) := by
  have h₁ := supported_X_pow (S := ZMod 16) (s := fun k => k % 2 = 1) (j := 1) (by decide)
  have h₃ := supported_X_pow (S := ZMod 16) (s := fun k => k % 2 = 1) (j := 3) (by decide)
  simpa [diagonalTerm, sub_eq_add_neg] using
    (h₁.C_mul (-(a i : ZMod 16))).add (h₃.C_mul (-(ξ i : ZMod 16)))

private theorem base_interval_eq_path (p : ℕ → ℤ) (a m : ℕ) :
    interval (fun _ => 1) (baseEdge p) a m =
      expand (ZMod 16) 4 ((path p a m).map (Int.castRingHom (ZMod 16))) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih₀ ih₁ =>
      rw [interval_right, path_step, one_mul, ih₀, ih₁]
      simp [baseEdge, edge, expand_X, sub_eq_add_neg, mul_assoc]

private theorem diagonalVariation_coefficient (p a ξ : ℕ → ℤ) (m d : ℕ) :
    (diagonalVariation (fun _ => 1) (baseEdge p) (diagonalTerm a ξ) 0 m).coeff
      (4 * d + 3) =
    -(((∑ j ∈ Finset.range m, C (ξ j) * deletion p m j :
         Polynomial ℤ).coeff d : ℤ) : ZMod 16) := by
  rw [diagonalVariation, finsetSum_coeff, finsetSum_coeff, Int.cast_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.zero_add, base_interval_eq_path, mul_assoc, ← map_mul]
  rw [diagonalTerm, sub_mul, neg_mul, coeff_sub, coeff_neg]
  simp only [← Polynomial.map_mul]
  rw [show (C (a j : ZMod 16) * X) *
      expand (ZMod 16) 4 ((path p 0 j * path p (j + 1) (m - (j + 1))).map
        (Int.castRingHom (ZMod 16))) =
      C (a j : ZMod 16) * (X ^ 1 *
        expand (ZMod 16) 4 ((path p 0 j * path p (j + 1) (m - (j + 1))).map
          (Int.castRingHom (ZMod 16)))) by rw [pow_one, mul_assoc], mul_assoc]
  simp only [coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega : 1 ≤ 4 * d + 3),
    ite_eq_left (by omega : 3 ≤ 4 * d + 3)]
  rw [show 4 * d + 3 - 1 = 4 * d + 2 by omega, show 4 * d + 3 - 3 = 4 * d by omega,
    coeff_expand (by decide : 0 < 4), mul_comm 4 d, coeff_expand_mul (by decide : 0 < 4)]
  have hnd : ¬ 4 ∣ d * 4 + 2 := by omega
  rw [ite_eq_right hnd, coeff_map]
  simp [deletion, Int.cast_mul]

/-- The (3\bmod4) coefficients of twice the left block. The functions
`h` and `q` are the order-four diagonal and signed edge remainders in (6).
They have no coefficients in class 3. -/
theorem twice_left_coefficient (p a ξ : ℕ → ℤ) (h q : ℕ → A) (m d : ℕ)
    (hh : ∀ i, Supported (fun k => k % 4 ≠ 3) (h i))
    (hq : ∀ i, Supported (fun k => k % 4 ≠ 3) (q i)) :
    (2 : ZMod 16) *
      (interval (fun i => 1 + C 2 * diagonalTerm a ξ i + C 2 ^ 2 * h i)
        (fun i => baseEdge p i + C 2 ^ 2 * q i) 0 m).coeff (4 * d + 3) =
    -4 * (((∑ j ∈ Finset.range m, C (ξ j) * deletion p m j :
         Polynomial ℤ).coeff d : ℤ) : ZMod 16) := by
  obtain ⟨E, hE, he⟩ := interval_odd_linearization (baseEdge p) (diagonalTerm a ξ) h q
    0 m (2 : ZMod 16) 2 (by decide) (baseEdge_supported p)
    (diagonalTerm_supported a ξ) hh hq
  have hk := congrArg (fun P : A => P.coeff (4 * d + 3)) he
  simp only [coeff_C_mul, coeff_add, ← map_pow] at hk
  rw [interval_supported _ _ _ (baseEdge_supported p) _ (by omega),
    hE _ (by omega), diagonalVariation_coefficient, zero_add, mul_zero, add_zero] at hk
  convert hk using 1
  · simp only [map_pow]
  · ring

end SchurCoefficient

section Assemble

local notation "A" => Polynomial (ZMod 16)

/-- Equation (8) from (7). The reflected blocks may differ by eight times
polynomials supported in classes 0 and 1. The same condition applies to
the difference of the two inverse squares at the center. -/
theorem center_coefficient_eq (D F cen J Jtrim JR JRtrim J₀ J₀trim u v : A)
    (g : ZMod 16) (k : ℕ) (hk : k % 4 = 3)
    (hD : D = F * (cen * J * JR - C g * X ^ 4 * (u * Jtrim * JR - v * J * JRtrim)))
    (hF : C 8 * F = C 8) (hcen : C 8 * cen = C 8) (hu : C 8 * u = C 8)
    (hJ : C 8 * J = C 8 * J₀) (htrim : C 8 * Jtrim = C 8 * J₀trim)
    (hbase : Supported (fun j => j % 4 = 0) J₀)
    (hbaseTrim : Supported (fun j => j % 4 = 0) J₀trim)
    (hR : ∃ E, Supported (fun j => j % 4 ≤ 1) E ∧ JR = J + C 8 * E)
    (hRtrim : ∃ E, Supported (fun j => j % 4 ≤ 1) E ∧ JRtrim = Jtrim + C 8 * E)
    (huv : ∃ E, Supported (fun j => j % 4 ≤ 1) E ∧ u = v + C 8 * E) :
    D.coeff k = (F * cen * J ^ 2).coeff k := by
  obtain ⟨E, he, hR⟩ := hR
  obtain ⟨Etrim, ht, hRtrim⟩ := hRtrim
  obtain ⟨Euv, huvSupport, huv⟩ := huv
  have hv : (C 8 : A) * v = C 8 := by
    rw [huv, mul_add, ← mul_assoc, ← map_mul,
      show (8 : ZMod 16) * 8 = 0 by decide, map_zero, zero_mul, add_zero] at hu
    exact hu
  let B := J₀ * E - C g * X ^ 4 *
    (J₀trim * E + Euv * J₀trim * J₀ - J₀ * Etrim)
  have hb : Supported (fun j => j % 4 ≤ 1) B := by
    have hg : Supported (fun j => j % 4 = 0) (C g * X ^ 4 : A) :=
      (supported_X_pow (by decide)).C_mul _
    have hn {P : A} (hP : Supported (fun j => j % 4 ≤ 1) P) :
        Supported (fun j => j % 4 ≤ 1) (-P) := by
      intro j hj
      rw [coeff_neg, hP j hj, neg_zero]
    unfold B
    simp only [sub_eq_add_neg]
    exact (hbase.mul he (by omega)).add (hn (hg.mul
      (((hbaseTrim.mul he (by omega)).add
        ((huvSupport.mul hbaseTrim (u := fun j => j % 4 ≤ 1) (by omega)).mul hbase (by omega))).add
        (hn (hbase.mul ht (by omega)))) (by omega)))
  have heq : D = F * cen * J ^ 2 + C 8 * B := by
    have h₁ : (C 8 : A) * (F * cen * J) = C 8 * J₀ := by
      rw [← mul_assoc, ← mul_assoc, hF, hcen, hJ]
    have h₂ : (C 8 : A) * (F * u * Jtrim) = C 8 * J₀trim := by
      rw [← mul_assoc, ← mul_assoc, hF, hu, htrim]
    have h₃ : (C 8 : A) * (F * Jtrim * J) = C 8 * (J₀trim * J₀) := by
      rw [← mul_assoc, ← mul_assoc, hF, htrim, mul_assoc, mul_left_comm, hJ, mul_left_comm]
    have h₄ : (C 8 : A) * (F * v * J) = C 8 * J₀ := by
      rw [← mul_assoc, ← mul_assoc, hF, hv, hJ]
    rw [hD, hR, hRtrim]
    unfold B
    linear_combination E * h₁ - C g * X ^ 4 *
      (E * h₂ + Euv * h₃ - Etrim * h₄ + F * Jtrim * J * huv)
  rw [heq, coeff_add, coeff_C_mul, hb _ (by omega), mul_zero, add_zero]

/-- Square reduction following (9). The even multiplier has the form
`1 + b X² + 4 tail` with `b` even, as does the product `FC` in (7).
The square is controlled by twice the left block in degrees `4d+3`, `d>0`. -/
theorem square_coefficient_eq (J tail : A) (b e : ZMod 16) (d : ℕ) (hd : 0 < d)
    (htail : Supported (fun k => k % 2 = 0) tail)
    (hJ : ∃ R : A, J = 1 + C (2 * e) * X + C 4 * R) :
    ((1 + C (2 * b) * X ^ 2 + C 4 * tail) * J ^ 2).coeff (4 * d + 3) =
      2 * J.coeff (4 * d + 3) := by
  obtain ⟨R, rfl⟩ := hJ
  let L : A := 1 + C (2 * e) * X
  let H : A := 1 + C (2 * b) * X ^ 2 + C 4 * tail
  change (H * (L + C 4 * R) ^ 2).coeff _ = _
  have h16 : (16 : A) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C : ZMod 16 →+* A) (show (16 : ZMod 16) = 0 by decide)
  have hsq : (L + C 4 * R) ^ 2 = L ^ 2 + C 8 * R := by
    simp only [L, map_mul, map_ofNat]
    linear_combination (R ^ 2 + C e * X * R) * h16
  have hscale : H * (C 8 * R) = C 8 * R := by
    simp only [H, map_mul, map_ofNat]
    linear_combination (C b * X ^ 2 * R + 2 * tail * R) * h16
  have hHL : H * (L + C 4 * R) ^ 2 = H * L ^ 2 + C 8 * R := by
    rw [hsq, mul_add, hscale]
  have hlow : Supported (fun k => k ≤ 4) ((1 + C (2 * b) * X ^ 2) * L ^ 2) := by
    have h1 : Supported (fun k => k ≤ 0) (1 : A) := by
      simpa using supported_constant (s := fun k => k ≤ 0) (by decide) (1 : ZMod 16)
    have hl : Supported (fun k => k ≤ 1) L :=
      (h1.mono (by omega)).add (by
        simpa using (supported_X_pow (s := fun k => k ≤ 1) (j := 1) (by decide)).C_mul (2 * e))
    have hh : Supported (fun k => k ≤ 2) (1 + C (2 * b) * X ^ 2 : A) :=
      (h1.mono (by omega)).add ((supported_X_pow (by decide)).C_mul _)
    rw [pow_two L]
    exact hh.mul (hl.mul hl (u := fun j => j ≤ 2) (by omega)) (by omega)
  have hpart : C 4 * tail * L ^ 2 = C 4 * tail := by
    simp only [L, map_mul, map_ofNat]
    linear_combination (tail * C e * X + tail * C e ^ 2 * X ^ 2) * h16
  have hodd : (H * L ^ 2).coeff (4 * d + 3) = 0 := by
    rw [show H * L ^ 2 = (1 + C (2 * b) * X ^ 2) * L ^ 2 + C 4 * tail * L ^ 2 by
      unfold H
      ring, hpart, coeff_add, hlow _ (by omega), coeff_C_mul, htail _ (by omega),
      mul_zero, add_zero]
  have hL : L.coeff (4 * d + 3) = 0 := by
    simp [L, coeff_one]
  change (H * (L + C 4 * R) ^ 2).coeff _ = 2 * (L + C 4 * R).coeff _
  rw [hHL, coeff_add, hodd, zero_add, coeff_add, hL, zero_add, coeff_C_mul, coeff_C_mul]
  ring

end Assemble

section CenterParity

open BlattnerMod16

local notation "A" => Polynomial (ZMod 16)

private def reduce2 : ZMod 16 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)
private def reduce4 : ZMod 16 →+* ZMod 4 := ZMod.castHom (by decide) (ZMod 4)

theorem interval_congr_local {R : Type*} [CommSemiring R] (u v w z : ℕ → R)
    (a m : ℕ) (hd : ∀ i < m, u (a + i) = v (a + i))
    (he : ∀ i, i + 1 < m → w (a + i) = z (a + i)) :
    interval u w a m = interval v z a m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hd 0 (by omega)
  | more m ih₀ ih₁ =>
      rw [interval_right, interval_right v z]
      simp only [Nat.add_assoc]
      rw [hd (m + 1) (by omega), he m (by omega),
        ih₀ (fun i hi => hd i (by omega)) (fun i hi => he i (by omega)),
        ih₁ (fun i hi => hd i (by omega)) (fun i hi => he i (by omega))]

private theorem centered_sign (p : ℕ → ℤ) (b : ℤ) (n : ℕ)
    (hp : ∀ i, i + 1 < n → p i = 1 ∨ p i = -1) (hb : b = 1 ∨ b = -1)
    (i : ℕ) (hi : i < 2 * n) :
    centered p b n i = 1 ∨ centered p b n i = -1 := by
  unfold centered
  split_ifs with h₁ h₂ h₃
  · exact hp i h₁
  · exact hb
  · rcases hb with h | h <;> simp [h]
  · exact hp _ (by omega)

private theorem baseEdge_reduce2 (p : ℕ → ℤ) (i : ℕ)
    (hp : p i = 1 ∨ p i = -1) :
    (baseEdge p i).map reduce2 = X ^ 4 := by
  rw [baseEdge, ← map_neg, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  have h : reduce2 (-(p i : ZMod 16)) = 1 := by
    rcases hp with h | h <;> simp [h, show -(1 : ZMod 2) = 1 by decide]
  rw [h, C_1, one_mul]

private theorem uniform_shift (a m : ℕ) :
    interval (fun _ => 1) (fun _ => X ^ 4 : ℕ → Polynomial (ZMod 2)) a m =
    interval (fun _ => 1) (fun _ => X ^ 4 : ℕ → Polynomial (ZMod 2)) 0 m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m i₀ i₁ => rw [interval_right, interval_right _ _ 0, i₀, i₁]

private theorem uniform_dyadic (n e : ℕ) (hn : n + 1 = 2 ^ e) :
    interval (fun _ => 1) (fun _ => X ^ 4 : ℕ → Polynomial (ZMod 2)) 0 n = 1 := by
  have h := congrArg (expand (ZMod 2) 4).toRingHom (BlattnerContinuants.unsigned_dyadic
    (R := ZMod 2) 0 e (by decide))
  rw [signed_eq_interval, ← show n = 2 ^ e - 1 by omega,
    interval_map] at h
  simpa using h

private theorem base_half_reduce2 (p : ℕ → ℤ) (start length : ℕ)
    (hp : ∀ i, i + 1 < length → p (start + i) = 1 ∨ p (start + i) = -1) :
    (interval (fun _ => 1) (baseEdge p) start length).map reduce2 =
      interval (fun _ => 1) (fun _ => X ^ 4 : ℕ → Polynomial (ZMod 2)) 0 length := by
  change mapRingHom reduce2 (interval _ _ _ _) = _
  rw [interval_map, ← uniform_shift start]
  exact interval_congr_local _ _ _ _ start length (by simp)
    (fun i hi => baseEdge_reduce2 p _ (hp i hi))

private theorem centered_base_square (p : ℕ → ℤ) (b : ℤ) (n : ℕ) :
    interval (fun _ => 1) (baseEdge (centered p b n)) 0 (2 * n + 1) =
      interval (fun _ => 1) (baseEdge p) 0 n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
      have hc : baseEdge (centered p b (n + 1)) (0 + n) +
          baseEdge (centered p b (n + 1)) (0 + n + 1) = 0 := by
        simp [baseEdge, centered]
      have hfold := interval_fold_square (fun _ : ℕ => (1 : A))
        (baseEdge (centered p b (n + 1))) 0 n (fun _ _ => rfl) (fun i hi => by
          have h₁ : i + 1 < n + 1 := by omega
          have h₂ : ¬ (0 + n + 2 + (n - 1 - i)) + 1 < n + 1 := by omega
          have h₃ : ¬ (0 + n + 2 + (n - 1 - i)) + 1 = n + 1 := by omega
          have h₄ : ¬ 0 + n + 2 + (n - 1 - i) = n + 1 := by omega
          have h₅ : 2 * (n + 1) - 1 - (0 + n + 2 + (n - 1 - i)) = i := by omega
          simp only [baseEdge, centered, Nat.zero_add] at *
          rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄, h₅]) hc
      rw [show 2 * (n + 1) + 1 = n + 2 + (n + 1) by omega,
        hfold, one_mul]
      congr 1
      apply interval_congr_local
      · intro i hi
        rfl
      · intro i hi
        simp [baseEdge, centered, show i + 1 < n + 1 by omega]

private theorem polynomial_dvd_four_of_mod4_zero {P : A} (hP : P.map reduce4 = 0) :
    ∃ R : A, P = C 4 * R := by
  apply (C_dvd_iff_dvd_coeff 4 P).mpr
  intro j
  have h := congrArg (fun Q : Polynomial (ZMod 4) => Q.coeff j) hP
  simp only [coeff_map, coeff_zero] at h
  exact (show ∀ a : ZMod 16, reduce4 a = 0 → ∃ r : ZMod 16, a = 4 * r by decide) _ h

private theorem even_square_mod4 {P : A} (hP : P.map reduce2 = 1) :
    (P ^ 2).map reduce4 = 1 := by
  have hd : (C 2 : A) ∣ P - 1 := by
    apply (C_dvd_iff_dvd_coeff 2 _).mpr
    intro j
    apply (show ∀ a : ZMod 16, reduce2 a = 0 → ∃ r : ZMod 16, a = 2 * r by decide)
    rw [← coeff_map, Polynomial.map_sub, hP, Polynomial.map_one, sub_self, coeff_zero]
  obtain ⟨R, hR⟩ := hd
  have h : P = 1 + C 2 * R := by linear_combination hR
  rw [h, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, map_C]
  have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C : ZMod 4 →+* Polynomial (ZMod 4)) (show (4 : ZMod 4) = 0 by decide)
  change (1 + C (2 : ZMod 4) * _) ^ 2 = _
  simp only [map_ofNat]
  linear_combination ((R.map reduce4) + (R.map reduce4) ^ 2) * h4

/-- Opposite central products give the exact square. The power-of-two
dimension and the signed internal edges give the half determinant (1)
modulo two, so the square is (1) modulo four. -/
theorem dyadic_base_mod4 (p : ℕ → ℤ) (b : ℤ) (n e : ℕ)
    (hn : n + 1 = 2 ^ e) (hp : ∀ i, i + 1 < n → p i = 1 ∨ p i = -1) :
    (interval (fun _ => 1) (baseEdge (centered p b n)) 0 (2 * n + 1)).map reduce4 = 1 := by
  rw [centered_base_square]
  apply even_square_mod4
  rw [base_half_reduce2 p 0 n (by simpa using hp), uniform_dyadic n e hn]

private theorem diagonalTerm_map_reduce2 (a ξ : ℕ → ℤ) (i : ℕ) :
    (diagonalTerm a ξ i).map reduce2 =
      -(C (a i : ZMod 2) * X) - C (ξ i : ZMod 2) * X ^ 3 := by
  simp [diagonalTerm]

private theorem centered_variation_reduce2 (p a ξ : ℕ → ℤ) (b : ℤ) (n e : ℕ)
    (hn : n + 1 = 2 ^ e) (hp : ∀ i, i + 1 < n → p i = 1 ∨ p i = -1)
    (hb : b = 1 ∨ b = -1)
    (ha : ∀ j < n, a (2 * n - j) = -a j)
    (hξ : ∀ j < n, ξ (2 * n - j) = -ξ j) (hc : (ξ n : ZMod 2) = 0) :
    (diagonalVariation (fun _ => 1) (baseEdge (centered p b n))
      (diagonalTerm a ξ) 0 (2 * n + 1)).map reduce2 =
      (-(C (a n : ZMod 16) * X)).map reduce2 := by
  let U (m : ℕ) := interval (fun _ => 1) (fun _ => X ^ 4 : ℕ → Polynomial (ZMod 2)) 0 m
  let v (j : ℕ) : Polynomial (ZMod 2) :=
    -(C (a j : ZMod 2) * X) - C (ξ j : ZMod 2) * X ^ 3
  let f (j : ℕ) := v j * U j * U (2 * n - j)
  have hsum : (diagonalVariation (fun _ => 1) (baseEdge (centered p b n))
      (diagonalTerm a ξ) 0 (2 * n + 1)).map reduce2 = ∑ j ∈ Finset.range (2 * n + 1), f j := by
    unfold diagonalVariation
    change mapRingHom reduce2 (∑ j ∈ Finset.range (2 * n + 1), _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [Nat.zero_add, coe_mapRingHom, Polynomial.map_mul, diagonalTerm_map_reduce2]
    rw [base_half_reduce2 _ 0 j (fun i hi => centered_sign p b n hp hb _ (by omega)),
      base_half_reduce2 _ (j + 1) _ (fun i hi => centered_sign p b n hp hb _ (by omega)),
      show 2 * n + 1 - (j + 1) = 2 * n - j by omega]
  have href (j : ℕ) (hj : j < n) : f (2 * n - j) = -f j := by
    have h : v (2 * n - j) = -v j := by
      simp only [v, ha j hj, hξ j hj, Int.cast_neg, map_neg]
      ring
    simp only [f, h, show 2 * n - (2 * n - j) = j by omega]
    ring
  have hpaired : ∑ j ∈ Finset.range (2 * n + 1), f j = f n := by
    rw [show 2 * n + 1 = n + 1 + n by omega, Finset.sum_range_add, Finset.sum_range_succ,
      ← Finset.sum_range_reflect f n, add_right_comm, ← Finset.sum_add_distrib]
    have hzero : ∑ i ∈ Finset.range n, (f (n - 1 - i) + f (n + 1 + i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show n + 1 + i = 2 * n - (n - 1 - i) by omega, href _ (by omega), add_neg_cancel]
    rw [hzero, zero_add]
  rw [hsum, hpaired]
  have hU : U n = 1 := uniform_dyadic n e hn
  simp only [f, v, show 2 * n - n = n by omega, hU, hc, C_0, zero_mul, sub_zero, mul_one]
  simp

private theorem twice_reduce4_eq_of_reduce2_eq {P Q : A} (h : P.map reduce2 = Q.map reduce2) :
    C 2 * P.map reduce4 = C 2 * Q.map reduce4 := by
  ext j
  have h' := congrArg (fun R : Polynomial (ZMod 2) => R.coeff j) h
  simp only [coeff_map] at h'
  simp only [coeff_C_mul, coeff_map]
  exact (show ∀ a b : ZMod 16, reduce2 a = reduce2 b →
    (2 : ZMod 4) * reduce4 a = 2 * reduce4 b by decide) _ _ h'

/-- Equation (9) with zero-based Schur sites. The exceptional central linear
coefficient survives. The reflected linear terms cancel and the central cubic
perturbation has even coefficient before multiplication by two. -/
theorem left_block_mod4 (p a ξ : ℕ → ℤ) (b : ℤ) (h q : ℕ → A) (n e : ℕ)
    (hn : n + 1 = 2 ^ e) (hp : ∀ i, i + 1 < n → p i = 1 ∨ p i = -1)
    (hb : b = 1 ∨ b = -1)
    (ha : ∀ j < n, a (2 * n - j) = -a j)
    (hξ : ∀ j < n, ξ (2 * n - j) = -ξ j) (hc : (ξ n : ZMod 2) = 0) :
    ∃ R : A, interval (fun i => 1 + C 2 * diagonalTerm a ξ i + C 2 ^ 2 * h i)
        (fun i => baseEdge (centered p b n) i + C 2 ^ 2 * q i) 0 (2 * n + 1) =
      1 + C (-2 * (a n : ZMod 16)) * X + C 4 * R := by
  let J := interval (fun i => 1 + C 2 * diagonalTerm a ξ i + C 2 ^ 2 * h i)
    (fun i => baseEdge (centered p b n) i + C 2 ^ 2 * q i) 0 (2 * n + 1)
  let L : A := 1 + C (-2 * (a n : ZMod 16)) * X
  have hmap : J.map reduce4 = L.map reduce4 := by
    change mapRingHom reduce4 (interval _ _ _ _) = _
    rw [interval_map]
    have hsq : (C (2 : ZMod 4) : Polynomial (ZMod 4)) ^ 2 = 0 := by
      rw [← map_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, map_zero]
    simp only [map_add, map_mul, map_one, map_pow, coe_mapRingHom, map_ofNat]
    have hsq' : (2 : Polynomial (ZMod 4)) ^ 2 = 0 := by simpa only [map_ofNat] using hsq
    simp only [hsq', zero_mul, add_zero]
    rw [interval_squareZero_diagonal _ _
      (fun i => (diagonalTerm a ξ i).map reduce4) 2 hsq']
    have hbase := dyadic_base_mod4 p b n e hn hp
    change mapRingHom reduce4 (interval _ _ _ _) = _ at hbase
    rw [interval_map] at hbase
    simp only [map_one, coe_mapRingHom] at hbase
    rw [hbase]
    have hvar := twice_reduce4_eq_of_reduce2_eq (centered_variation_reduce2 p a ξ b n e hn hp hb ha hξ hc)
    unfold diagonalVariation at hvar ⊢
    change C 2 * mapRingHom reduce4 (∑ j ∈ Finset.range (2 * n + 1), _) = _ at hvar
    rw [map_sum] at hvar
    simp only [map_mul, interval_map, map_one, coe_mapRingHom] at hvar
    simp only [map_ofNat] at hvar
    rw [hvar]
    simp [L, map_mul, mul_assoc, map_ofNat]
  have hzero : (J - L).map reduce4 = 0 := by rw [Polynomial.map_sub, hmap, sub_self]
  obtain ⟨R, hR⟩ := polynomial_dvd_four_of_mod4_zero hzero
  exact ⟨R, by change J = L + C 4 * R; linear_combination hR⟩

end CenterParity

section ReflectedSchur

open BlattnerMod16

local notation "A" => Polynomial (ZMod 16)
local notation "K₀" => fun j : ℕ => j % 4 = 0
local notation "K₀₁" => fun j : ℕ => j % 4 ≤ 1

theorem sixteen_zero : (16 : A) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (C : ZMod 16 →+* A) (show (16 : ZMod 16) = 0 by decide)

private theorem eight_base (v h q w : ℕ → A) (l : ℕ) :
    C 8 * interval (fun i => 1 + C 2 * v i + C 2 ^ 2 * h i)
      (fun i => w i + C 2 ^ 2 * q i) 0 l =
      C 8 * interval (fun _ => 1) w 0 l := by
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one =>
      simp only [interval_one, map_ofNat]
      linear_combination (v 0 + 2 * h 0) * sixteen_zero
  | more l h₀ h₁ =>
      rw [interval_right, interval_right (fun _ => 1), mul_add, mul_add,
        mul_left_comm (C 8), mul_left_comm (C 8), h₀, h₁]
      simp only [map_ofNat]
      linear_combination ((v (0 + l + 1) + 2 * h (0 + l + 1)) *
        interval (fun _ => 1) w 0 (l + 1) + 2 * q (0 + l) * interval (fun _ => 1) w 0 l) *
        sixteen_zero

/-- The right-minus-left continuant is eight times a polynomial in
classes 0 and 1 if each changed diagonal and signed edge has this form. -/
theorem reflected_interval_error (w v h q Δd Δw : ℕ → A) (l : ℕ)
    (hw : ∀ i, Supported K₀ (w i))
    (hd : ∀ i, Supported K₀₁ (Δd i)) (he : ∀ i, Supported K₀₁ (Δw i)) :
    ∃ E : A, Supported K₀₁ E ∧
      interval (fun i => (1 + C 2 * v i + C 2 ^ 2 * h i) + C 8 * Δd i)
        (fun i => (w i + C 2 ^ 2 * q i) + C 8 * Δw i) 0 l =
      interval (fun i => 1 + C 2 * v i + C 2 ^ 2 * h i)
        (fun i => w i + C 2 ^ 2 * q i) 0 l + C 8 * E := by
  let d (i : ℕ) := (1 : A) + C 2 * v i + C 2 ^ 2 * h i
  let z (i : ℕ) := w i + C 2 ^ 2 * q i
  let I := interval d z 0
  let U := interval (fun _ => 1) w 0
  induction l using Nat.twoStepInduction with
  | zero => exact ⟨0, Supported.zero _, by simp⟩
  | one => exact ⟨Δd 0, hd 0, rfl⟩
  | more l ih₀ ih₁ =>
    obtain ⟨E₀, he₀, hi₀⟩ := ih₀
    obtain ⟨E₁, he₁, hi₁⟩ := ih₁
    let i := 0 + l + 1
    let j := 0 + l
    refine ⟨E₁ + Δd i * U (l + 1) + (w j * E₀ + Δw j * U l), ?_, ?_⟩
    · exact (he₁.add ((hd i).mul (interval_supported _ _ _ hw) (by omega))).add
        (((hw j).mul he₀ (by omega)).add ((he j).mul (interval_supported _ _ _ hw) (by omega)))
    · change interval (fun k => d k + C 8 * Δd k) (fun k => z k + C 8 * Δw k) 0 (l + 2) = _
      rw [interval_right, hi₀, hi₁]
      change (d i + C 8 * Δd i) * (I (l + 1) + C 8 * E₁) +
        (z j + C 8 * Δw j) * (I l + C 8 * E₀) =
        I (l + 2) + C 8 * _
      have hs₀ : C 8 * I l = C 8 * U l := eight_base v h q w l
      have hs₁ : C 8 * I (l + 1) = C 8 * U (l + 1) := eight_base v h q w (l + 1)
      unfold I at ⊢
      conv_rhs => rw [interval_right]
      simp only [d, z, map_ofNat]
      simp only [I, d, z, map_ofNat] at hs₀ hs₁
      linear_combination Δd i * hs₁ + Δw j * hs₀ +
        ((v i + 2 * h i + 4 * Δd i) * E₁ + (2 * q j + 4 * Δw j) * E₀) * sixteen_zero

/-- Equation (10) for reflected Schur blocks given by their exact entry
expansions in characteristic 16. The representation of `D` is (7).
It can be obtained from a single centered continuant by
`reflected_center_expansion`. -/
theorem coefficient_expansion
    (D : ℤ[X]) (p a ξ : ℕ → ℤ) (b : ℤ)
    (n e : ℕ) (h q Δd Δw : ℕ → A) (F cen u v tail : A) (g β : ZMod 16)
    (hn : n + 1 = 2 ^ e) (hp : ∀ i, i + 1 < n → p i = 1 ∨ p i = -1)
    (hb : b = 1 ∨ b = -1)
    (ha : ∀ j < n, a (2 * n - j) = -a j)
    (hξ : ∀ j < n, ξ (2 * n - j) = -ξ j) (hc : (ξ n : ZMod 2) = 0)
    (hh : ∀ i, Supported (fun k => k % 4 ≠ 3) (h i))
    (hq : ∀ i, Supported (fun k => k % 4 ≠ 3) (q i))
    (hd : ∀ i, Supported K₀₁ (Δd i)) (he : ∀ i, Supported K₀₁ (Δw i))
    (hF : C 8 * F = C 8) (hcen : C 8 * cen = C 8) (hu : C 8 * u = C 8)
    (huv : ∃ E, Supported K₀₁ E ∧ u = v + C 8 * E)
    (hFC : F * cen = 1 + C (2 * β) * X ^ 2 + C 4 * tail)
    (htail : Supported (fun k => k % 2 = 0) tail)
    (hD : let w := baseEdge (centered p b n)
          let d := fun i => 1 + C 2 * diagonalTerm a ξ i + C 2 ^ 2 * h i
          let z := fun i => w i + C 2 ^ 2 * q i
          let J := interval d z 0
          let JR := interval (fun i => d i + C 8 * Δd i) (fun i => z i + C 8 * Δw i) 0
          let m := 2 * n
          D.map (Int.castRingHom (ZMod 16)) = F * (cen * J (m + 1) * JR (m + 1) -
            C g * X ^ 4 * (u * J m * JR (m + 1) - v * J (m + 1) * JR m))) :
    ∀ d, 0 < d →
      (D.coeff (4 * d + 3) : ZMod 16) =
        -4 * ((schurDeletionSum p b n ξ).coeff d : ZMod 16) := by
  intro d hpos
  let w := baseEdge (centered p b n)
  let t := diagonalTerm a ξ
  let J := interval (fun i => 1 + C 2 * t i + C 2 ^ 2 * h i)
    (fun i => w i + C 2 ^ 2 * q i) 0
  let JR := interval (fun i => (1 + C 2 * t i + C 2 ^ 2 * h i) + C 8 * Δd i)
    (fun i => (w i + C 2 ^ 2 * q i) + C 8 * Δw i) 0
  let J₀ := interval (fun _ => 1) w 0
  have hs (l : ℕ) : Supported K₀ (J₀ l) := interval_supported _ _ _ (baseEdge_supported _)
  have hR (l : ℕ) : ∃ E, Supported K₀₁ E ∧ JR l = J l + C 8 * E :=
    reflected_interval_error w t h q Δd Δw l (baseEdge_supported _) hd he
  have hcenter := center_coefficient_eq (D.map (Int.castRingHom (ZMod 16))) F cen
    (J (2 * n + 1)) (J (2 * n)) (JR (2 * n + 1)) (JR (2 * n))
    (J₀ (2 * n + 1)) (J₀ (2 * n)) u v g (4 * d + 3) (by omega) hD hF hcen hu
    (eight_base t h q w _) (eight_base t h q w _) (hs _) (hs _) (hR _) (hR _) huv
  have hl : ∃ R : A, J (2 * n + 1) = 1 + C (2 * -(a n : ZMod 16)) * X + C 4 * R := by
    simpa only [mul_neg, neg_mul] using left_block_mod4 p a ξ b h q n e hn hp hb ha hξ hc
  rw [coeff_map, hFC,
    square_coefficient_eq (J (2 * n + 1)) tail β (-(a n : ZMod 16)) d hpos htail hl] at hcenter
  exact hcenter.trans (twice_left_coefficient (centered p b n) a ξ h q (2 * n + 1) d hh hq)

end ReflectedSchur

end
end BlattnerSchurMod16

end
