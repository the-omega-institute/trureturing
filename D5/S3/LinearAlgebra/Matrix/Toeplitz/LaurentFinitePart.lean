/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/LaurentFinitePart
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/LaurentFinitePart
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Finite-part polynomials for Laurent-weighted families of exponential modes. -/

import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.LaurentSeries
import D5.S3.LinearAlgebra.Matrix.Toeplitz.VandermondeConfluence
import D5.S3.LinearAlgebra.Matrix.Toeplitz.SignedSelections

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open scoped BigOperators Nat
open PowerSeries

namespace LaurentLeadingPolynomial

variable {K : Type*} [Field K]

/-- For a weight of the form `t⁻ᵈ W(t)`, regard the finite part after
multiplying by `exp(n L(t))` as a polynomial in `n`. -/
noncomputable def finitePart (d : ℕ) (W L : PowerSeries K) : Polynomial K :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.monomial j (coeff d (W * L ^ j) * (↑(j !) : K)⁻¹)

private theorem coeff_finitePart_above (d h : ℕ) (W L : PowerSeries K) (hdh : d < h) :
    (finitePart d W L).coeff h = 0 := by
  unfold finitePart
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  have hjh : j ≠ h := by
    have := Finset.mem_range.mp hj
    omega
  simp [Polynomial.coeff_monomial, hjh]

private theorem coeff_finitePart_top (d : ℕ) (W L : PowerSeries K) (hL : constantCoeff L = 0) :
    (finitePart d W L).coeff d = constantCoeff W * (coeff 1 L)^d * (↑(d !) : K)⁻¹ := by
  unfold finitePart
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
  · rw [Polynomial.coeff_monomial, ite_eq_left rfl]
    obtain ⟨U, rfl⟩ := X_dvd_iff.mpr hL
    have hlin : coeff 1 (X * U) = constantCoeff U := by
      simpa only [zero_add, pow_one, coeff_zero_eq_constantCoeff] using coeff_X_pow_mul U 1 0
    rw [hlin, mul_pow, mul_left_comm W, coeff_X_pow_mul', Nat.sub_self, ite_eq_left le_rfl,
      coeff_zero_eq_constantCoeff, map_mul, map_pow]
  · intro j _ hj
    simp [Polynomial.coeff_monomial, hj]

variable [CharZero K]

private theorem coeff_exp_subst_truncated (d h : ℕ) (L : PowerSeries K)
    (hL : constantCoeff L = 0) (hd : h ≤ d) (n : K) :
    coeff h ((exp K).subst (C n * L)) =
      coeff h (∑ j ∈ Finset.range (d + 1), C ((↑(j !) : K)⁻¹ * n^j) * L^j) := by
  have hz : constantCoeff (C n * L) = 0 := by simp [hL]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hz), finsum_eq_sum_of_support_subset]
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_exp, mul_pow, ← map_pow, coeff_C_mul, coeff_C_mul]
    simp [smul_eq_mul, div_eq_mul_inv, mul_assoc]
  · intro j hj
    apply Finset.mem_range.mpr
    by_contra! hj'
    apply hj
    change coeff j (exp K) • coeff h ((C n * L)^j) = 0
    rw [coeff_of_lt_order h (lt_of_lt_of_le (by exact_mod_cast (show h < j by omega))
      (le_order_pow_of_constantCoeff_eq_zero j hz)), smul_zero]

/-- The finite polynomial evaluates to the exact coefficient of the formal exponential
product, for every scalar value of the recurrence index. -/
private theorem eval_finitePart (d : ℕ) (W L : PowerSeries K) (hL : constantCoeff L = 0) (n : K) :
    (finitePart d W L).eval n = coeff d (W * (exp K).subst (C n * L)) := by
  let E := ∑ j ∈ Finset.range (d + 1), C ((↑(j !) : K)⁻¹ * n^j) * L^j
  have hE : coeff d (W * (exp K).subst (C n * L)) = coeff d (W * E) := by
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_exp_subst_truncated d p.2 L hL (by omega) n]
  rw [hE]
  simp only [finitePart, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    E, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm W, coeff_C_mul]
  ac_rfl

end LaurentLeadingPolynomial

end

section

open scoped BigOperators Nat
open PowerSeries

namespace LaurentLeadingPolynomial

variable {K : Type*} [Field K]

/-- The nonnegative coefficients of `t^d A`. If `A` has poles of order at most
`d`, this is the entire shifted series. -/
def clearedWeight (d : ℕ) (A : LaurentSeries K) : PowerSeries K :=
  PowerSeries.mk fun j => A.coeff ((j : ℤ) - (d : ℤ))

@[simp] private theorem constantCoeff_clearedWeight (d : ℕ) (A : LaurentSeries K) :
    constantCoeff (clearedWeight d A) = A.coeff (-(d : ℤ)) := by
  simp [clearedWeight]

private theorem eq_shift_clearedWeight (d : ℕ) (A : LaurentSeries K)
    (hA : ∀ j : ℤ, j < -(d : ℤ) → A.coeff j = 0) :
    A = HahnSeries.single (-(d : ℤ)) 1 * (clearedWeight d A : LaurentSeries K) := by
  ext j
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  by_cases h : j < -(d : ℤ)
  · rw [hA j h, ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), clearedWeight, coeff_mk]
    congr 1
    omega

private theorem coeff_zero_mul_of_clearedWeight (d : ℕ) (A : LaurentSeries K)
    (hA : ∀ j : ℤ, j < -(d : ℤ) → A.coeff j = 0) (E : PowerSeries K) :
    (A * (E : LaurentSeries K)).coeff 0 = coeff d (clearedWeight d A * E) := by
  conv_lhs => rw [eq_shift_clearedWeight d A hA]
  rw [mul_assoc, ← PowerSeries.coe_mul, HahnSeries.coeff_single_mul, one_mul,
    zero_sub, neg_neg, LaurentSeries.coeff_coe_powerSeries]

variable {ι : Type*}

/-- The finite part for a finite family of pole-bounded weights, with a separate
zero-constant logarithm for each weight. -/
noncomputable def familyFinitePart (d : ℕ) (I : Finset ι)
    (A : ι → LaurentSeries K) (L : ι → PowerSeries K) : Polynomial K :=
  ∑ i ∈ I, finitePart d (clearedWeight d (A i)) (L i)

private theorem coeff_familyFinitePart_top (d : ℕ) (I : Finset ι) (A : ι → LaurentSeries K)
    (L : ι → PowerSeries K) (hL : ∀ i ∈ I, constantCoeff (L i) = 0) :
    (familyFinitePart d I A L).coeff d =
      ∑ i ∈ I, (A i).coeff (-(d : ℤ)) * (coeff 1 (L i))^d * (↑(d !) : K)⁻¹ := by
  rw [familyFinitePart, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_finitePart_top d _ _ (hL i hi), constantCoeff_clearedWeight]

private theorem natDegree_familyFinitePart_le (d : ℕ) (I : Finset ι)
    (A : ι → LaurentSeries K) (L : ι → PowerSeries K) :
    (familyFinitePart d I A L).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro h hdh
  rw [familyFinitePart, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => coeff_finitePart_above d h _ _ hdh

variable [CharZero K]

/-- The polynomial gives the constant term of the original Laurent product,
at every scalar `n`. The bound excludes all powers below `-d`. -/
theorem eval_familyFinitePart (d : ℕ) (I : Finset ι) (A : ι → LaurentSeries K)
    (L : ι → PowerSeries K)
    (hA : ∀ i ∈ I, ∀ j : ℤ, j < -(d : ℤ) → (A i).coeff j = 0)
    (hL : ∀ i ∈ I, constantCoeff (L i) = 0) (n : K) :
    (familyFinitePart d I A L).eval n =
      (∑ i ∈ I, A i * (((exp K).subst (C n * L i)) : LaurentSeries K)).coeff 0 := by
  rw [familyFinitePart, Polynomial.eval_finsetSum, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_finitePart d _ _ (hL i hi), coeff_zero_mul_of_clearedWeight d _ (hA i hi)]

end LaurentLeadingPolynomial

end

section

open scoped BigOperators Nat
open Finset PowerSeries ConfluentVandermonde

namespace LaurentLeadingPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- For a fixed far-root selection, the Laurent constant terms over all
near-root selections form a polynomial of exact degree `s*k`.
Here `B` and `g` are the common prefactor and common drift. -/
private theorem fixedFarSelection_finitePart {s k : ℕ} (y : Fin (s+k) → K)
    (hy : Function.Injective y) (g B : K) (hB : B ≠ 0)
    (A : Finset (Fin (s+k)) → LaurentSeries K)
    (L : Finset (Fin (s+k)) → PowerSeries K)
    (hA : ∀ T ∈ (univ : Finset (Fin (s+k))).powersetCard k, ∀ j : ℤ,
      j < -((s*k : ℕ) : ℤ) → (A T).coeff j = 0)
    (hW : ∀ T ∈ (univ : Finset (Fin (s+k))).powersetCard k,
      (A T).coeff (-((s*k : ℕ) : ℤ)) = B / (∏ i ∈ T, ∏ j ∈ Tᶜ, (y i - y j)))
    (hL : ∀ T ∈ (univ : Finset (Fin (s+k))).powersetCard k, constantCoeff (L T) = 0)
    (hlin : ∀ T ∈ (univ : Finset (Fin (s+k))).powersetCard k,
      coeff 1 (L T) = g + ∑ i ∈ T, y i) :
    let I := (univ : Finset (Fin (s+k))).powersetCard k
    let P := familyFinitePart (s*k) I A L
    (∀ n : K, P.eval n =
      (∑ T ∈ I, A T * (((exp K).subst (C n * L T)) : LaurentSeries K)).coeff 0) ∧
    P.coeff (s*k) = B * (∏ j : Fin k, ((↑(j.val !) : K) / ↑((s + j.val)!))) ∧
    P.coeff (s*k) ≠ 0 ∧ P.natDegree = s*k := by
  let I := (univ : Finset (Fin (s+k))).powersetCard k
  let P := familyFinitePart (s*k) I A L
  change (∀ n : K, P.eval n =
      (∑ T ∈ I, A T * (((exp K).subst (C n * L T)) : LaurentSeries K)).coeff 0) ∧
    P.coeff (s*k) = B * (∏ j : Fin k, ((↑(j.val !) : K) / ↑((s + j.val)!))) ∧
    P.coeff (s*k) ≠ 0 ∧ P.natDegree = s*k
  have htop : P.coeff (s*k) = B * ∑ T ∈ I,
      (g + ∑ i ∈ T, y i)^(s*k) * (↑((s*k) !) : K)⁻¹ /
        (∏ i ∈ T, ∏ j ∈ Tᶜ, (y i - y j)) := by
    change (familyFinitePart (s*k) I A L).coeff (s*k) = _
    rw [coeff_familyFinitePart_top _ _ _ _ hL, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [hW T hT, hlin T hT, div_eq_mul_inv, div_eq_mul_inv]
    ac_rfl
  have hmoment := leading_weighted_moment y hy g B hB
  have hne : P.coeff (s*k) ≠ 0 := htop.trans_ne hmoment.2
  refine ⟨eval_familyFinitePart _ I _ _ hA hL, ?_, hne, ?_⟩
  · rw [htop, hmoment.1, det_reciprocalFactorial_eq_prod]
  · exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_familyFinitePart_le _ I _ _) hne

end LaurentLeadingPolynomial

end

section

open Finset Polynomial
open scoped Nat

namespace ReciprocalSelection

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [CharZero L]

omit [LinearOrder K] [IsStrictOrderedRing K] [CharZero L] in
private theorem map_factorialRatio (ι : K →+* L) (s h : ℕ) :
    ι (factorialRatio s h) =
      ∏ i : Fin h, ((i.val.factorial : L) / ((s+i.val).factorial : L)) := by
  rw [factorialRatio, map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_div₀, map_natCast, map_natCast]

/-- Exact handoff from the checked fixed-selection Laurent formula.
The coefficient of order zero of the normalized log is part of this handoff.
The actual branch data and their Laurent identities supply the hypotheses. -/
theorem signedMode_laurent_degree (ι : K →+* L)
    {m : ℕ} {A B : Finset (Fin m)} (hab : Disjoint A B)
    {q : Fin (m+m) → K} (hq : StrictMono q) (hneg : ∀ i, q i < 0)
    (y : ∀ S : Finset (Fin (m+m)), Fin (S.card+(2*m-S.card)) → L)
    (hy : ∀ S, Function.Injective (y S))
    (g : Finset (Fin (m+m)) → L)
    (weight : ∀ S : Finset (Fin (m+m)),
      Finset (Fin (S.card+(2*m-S.card))) → LaurentSeries L)
    (logBase : ∀ S : Finset (Fin (m+m)),
      Finset (Fin (S.card+(2*m-S.card))) → PowerSeries L)
    (hPole : ∀ S, ∀ T ∈ univ.powersetCard (2*m-S.card), ∀ j : ℤ,
      j < -((S.card*(2*m-S.card) : ℕ) : ℤ) → (weight S T).coeff j = 0)
    (hWeight : ∀ S, ∀ T ∈ univ.powersetCard (2*m-S.card),
      (weight S T).coeff (-((S.card*(2*m-S.card) : ℕ) : ℤ)) =
        ι (farWeight q S) / (∏ i ∈ T, ∏ j ∈ Tᶜ, (y S i-y S j)))
    (hLog : ∀ S, ∀ T ∈ univ.powersetCard (2*m-S.card),
      PowerSeries.constantCoeff (logBase S T) = 0)
    (hLin : ∀ S, ∀ T ∈ univ.powersetCard (2*m-S.card),
      PowerSeries.coeff 1 (logBase S T) = g S + ∑ i ∈ T, y S i) :
    let P := fun S => LaurentLeadingPolynomial.familyFinitePart (S.card*(2*m-S.card))
      (univ.powersetCard (2*m-S.card)) (weight S) (logBase S)
    let d := maxDegree m (A.card+B.card)
    let I := ((A ∪ B)ᶜ).powerset
    let Q := ∑ F ∈ I, P (selection A B F)
    let W := ∑ F ∈ I with poleDegree m (2*m-(selection A B F).card) = d,
      farWeight q (selection A B F) *
        factorialRatio (selection A B F).card (2*m-(selection A B F).card)
    Q.coeff d = ι W ∧
      0 < (-1 : K)^crossings (selection A B ∅) * W ∧ Q.natDegree = d := by
  dsimp only
  let P := fun S => LaurentLeadingPolynomial.familyFinitePart (S.card*(2*m-S.card))
    (univ.powersetCard (2*m-S.card)) (weight S) (logBase S)
  have hchecked (S : Finset (Fin (m+m))) :
      (P S).coeff (S.card*(2*m-S.card)) =
        ι (farWeight q S * factorialRatio S.card (2*m-S.card)) ∧
      (P S).natDegree = S.card*(2*m-S.card) := by
    have hn : farWeight q S ≠ 0 := by
      have hp := farWeight_signed_pos hq hneg S
      intro hz
      simp [hz] at hp
    have hres := LaurentLeadingPolynomial.fixedFarSelection_finitePart (y S) (hy S)
      (g S) (ι (farWeight q S)) (fun h => hn (ι.injective (h.trans ι.map_zero.symm)))
      (weight S) (logBase S) (hPole S) (hWeight S) (hLog S) (hLin S)
    refine ⟨?_, hres.2.2.2⟩
    rw [ι.map_mul, map_factorialRatio]
    exact hres.2.1
  exact signedMode_exact_degree ι hab hq hneg P (fun S => (hchecked S).2.le)
    (fun S => (hchecked S).1)

end ReciprocalSelection

end
