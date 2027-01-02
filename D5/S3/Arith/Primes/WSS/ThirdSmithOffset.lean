/- GID: D5/S3/Arith/Primes/WSS/ThirdSmithOffset
   generality: G
   mirror-B: none(waiver:algebraically-proved)
   mirror-E: none(waiver:exact-finite-matrix)
   anchors: []
   utility: none
   digest: Divided-difference offset matrices, exact one-coordinate zero weights, and finite residual rank. -/
import D5.S3.Arith.Primes.WSS.ComplementaryFieldRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
set_option autoImplicit false
open scoped BigOperators
open Matrix

namespace D5.S3.Arith.Primes.WSS.ThirdSmithOffset

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal leading offset array: the pole difference and signed diagonal. -/
def offsetMatrix (t u w : ι → K) : Matrix ι ι K :=
  fun i j => if i = j then w i else (u i - u j) / (t j - t i)

def moment0 (z : ι → K) : K := ∑ i, z i
def moment1 (u z : ι → K) : K := ∑ i, u i * z i
def weighted (t z : ι → K) : ι → K := fun i => t i * z i
def contact (u z : ι → K) : ι → K :=
  fun i => moment1 u z - moment0 z * u i

def energy (A : Matrix ι ι K) (z : ι → K) : K := z ⬝ᵥ (A *ᵥ z)

omit [Fintype ι] in
theorem offsetMatrix_symmetric (t u w : ι → K) :
    (offsetMatrix t u w).transpose = offsetMatrix t u w := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [offsetMatrix]
  · simp [offsetMatrix, h, Ne.symm h]
    rw [← neg_sub, ← neg_sub (t j), neg_div_neg_eq]

omit [Fintype ι] in
theorem offset_contact_entry (t u w : ι → K) (ht : Function.Injective t) (i j : ι) :
    offsetMatrix t u w i j * (t j - t i) = u i - u j := by
  by_cases h : i = j
  · subst j
    simp [offsetMatrix]
  · rw [offsetMatrix, ite_eq_right h, div_mul_cancel₀ _ (sub_ne_zero.mpr (fun hh => h (ht hh.symm)))]

theorem weighted_row_identity (t u w z : ι → K) (ht : Function.Injective t) (i : ι) :
    (offsetMatrix t u w *ᵥ weighted t z) i =
      t i * (offsetMatrix t u w *ᵥ z) i - contact u z i := by
  unfold Matrix.mulVec dotProduct
  simp only [weighted, contact, moment0, moment1]
  calc
    _ = ∑ j, (t i * (offsetMatrix t u w i j * z j) + (u i-u j)*z j) := by
      apply Finset.sum_congr rfl
      intro j _
      have hh := offset_contact_entry t u w ht i j
      calc
        offsetMatrix t u w i j * (t j * z j) =
            t i * (offsetMatrix t u w i j * z j) +
            (offsetMatrix t u w i j * (t j-t i))*z j := by ring
        _ = _ := by rw [hh]
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sub_mul,
        Finset.sum_sub_distrib]
      rw [← Finset.mul_sum]
      ring

omit [DecidableEq ι] in
theorem reflection_energy_zero (A : Matrix ι ι K) (ρ : ι ≃ ι)
    (x : ι → K) (hA : ∀ i j, A (ρ i) (ρ j) = -A i j)
    (hx : ∀ i, x (ρ i) = -x i) (h2 : (2 : K) ≠ 0) :
    energy A x = 0 := by
  classical
  have hneg : energy A x = -energy A x := by
    unfold energy Matrix.mulVec dotProduct
    calc
      (∑ i, x i * ∑ j, A i j * x j) =
          ∑ i, x (ρ i) * ∑ j, A (ρ i) j * x j := by
        exact (Equiv.sum_comp ρ (fun i => x i * ∑ j, A i j * x j)).symm
      _ = ∑ i, x (ρ i) * ∑ j, A (ρ i) (ρ j) * x (ρ j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun a => x (ρ i) * a) ((Equiv.sum_comp ρ (fun j => A (ρ i) j * x j)).symm)
      _ = -(∑ i, x i * ∑ j, A i j * x j) := by
        simp only [hx, hA, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have hh : (2 : K) * energy A x = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp hh).resolve_left h2

omit [Fintype ι] in
theorem offset_reversal (t u w : ι → K) (ρ : ι ≃ ι)
    (ht : ∀ i, t (ρ i) = -t i) (hu : ∀ i, u (ρ i) = u i)
    (hw : ∀ i, w (ρ i) = -w i) (i j : ι) :
    offsetMatrix t u w (ρ i) (ρ j) = -offsetMatrix t u w i j := by
  by_cases h : i=j
  · subst j
    simp [offsetMatrix, hw]
  · have hn : ρ i ≠ ρ j := fun hh => h (ρ.injective hh)
    simp [offsetMatrix, h, hn, ht, hu]
    rw [show -t j + t i = -(t j-t i) by ring, div_neg]

theorem weighted_reflection_energy_zero (t u w z : ι → K) (ρ : ι ≃ ι)
    (ht : ∀ i, t (ρ i) = -t i) (hu : ∀ i, u (ρ i) = u i)
    (hw : ∀ i, w (ρ i) = -w i) (hz : ∀ i, z (ρ i) = z i)
    (h2 : (2:K) ≠ 0) :
    energy (offsetMatrix t u w) (weighted t z) = 0 := by
  apply reflection_energy_zero _ ρ _ (offset_reversal t u w ρ ht hu hw) _ h2
  intro i
  simp [weighted, ht, hz]

omit [DecidableEq ι] in
theorem energy_null_shift (A : Matrix ι ι K) (z x : ι → K) (c : K)
    (hs : A.transpose = A) (hz : A *ᵥ z = 0) :
    energy A (c • z - x) = energy A x := by
  have hc : z ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, hz]
    simp
  unfold energy
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hz, smul_zero, zero_sub,
    sub_dotProduct, dotProduct_neg, smul_dotProduct, hc, smul_zero,
    dotProduct_neg]
  ring

/-- One added coordinate: solve the actual new divided-difference matrix with
    the explicit old null lift. The residual weight is exactly zero. -/
theorem added_coordinate_zero
    (t u w : Option ι → K) (z : ι → K)
    (ht : Function.Injective t)
    (hz : offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some) *ᵥ z = 0)
    (he : energy (offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some))
      (weighted (t ∘ Option.some) z) = 0) :
    ∃ x : Option ι → K,
      offsetMatrix t u w *ᵥ x = contact u (fun i => i.elim 0 z) ∧
      energy (offsetMatrix t u w) x = 0 := by
  let A := offsetMatrix t u w
  let z' : Option ι → K := fun i => i.elim 0 z
  let x : Option ι → K := fun i => (t none - t i) * z' i
  have hx : x = t none • z' - weighted t z' := by
    funext i
    change (t none-t i)*z' i = t none*z' i-t i*z' i
    ring
  have hHz : ∀ i : ι, (A *ᵥ z') (some i) = 0 := by
    intro i
    have hi := congrArg (fun v : ι → K => v i) hz
    simp only [A,z',Matrix.mulVec,dotProduct,Fintype.sum_option,Option.elim,
      offsetMatrix,Option.some.injEq,Function.comp_apply,mul_zero,zero_add] at *
    exact hi
  refine ⟨x, ?_, ?_⟩
  · funext i
    have hh := weighted_row_identity t u w z' ht i
    rw [hx, Matrix.mulVec_sub, Matrix.mulVec_smul]
    change t none * (A *ᵥ z') i - (A *ᵥ weighted t z') i = contact u z' i
    change (A *ᵥ weighted t z') i = t i*(A *ᵥ z') i-contact u z' i at hh
    rw [hh]
    cases i with
    | none => ring
    | some j => rw [hHz j]; ring
  · have hx0 : x none = 0 := by simp [x]
    have henergy : energy A x =
      energy (offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some))
        (fun i => x (some i)) := by
      unfold energy Matrix.mulVec dotProduct
      simp only [Fintype.sum_option,hx0,mul_zero,zero_mul,zero_add,
        A,offsetMatrix,Option.some.injEq,Function.comp_apply]
    rw [henergy]
    have hxs : (fun i : ι => x (some i)) =
        t none • z - weighted (t ∘ Option.some) z := by
      funext i
      change (t none-t (some i))*z i = t none*z i-t (some i)*z i
      ring
    rw [hxs, energy_null_shift _ z _ _ (offsetMatrix_symmetric _ _ _) hz, he]

/-- One deleted coordinate: the old reflected null supplies a solution
    supported on the remaining coordinates; its exact energy is zero. -/
theorem deleted_coordinate_zero
    (t u w z : Option ι → K) (ht : Function.Injective t)
    (hz : offsetMatrix t u w *ᵥ z = 0)
    (he : energy (offsetMatrix t u w) (weighted t z) = 0) :
    ∃ x : ι → K,
      offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some) *ᵥ x =
        (contact u z) ∘ Option.some ∧
      energy (offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some)) x = 0 := by
  let A := offsetMatrix t u w
  let x : Option ι → K := fun i => (t none-t i)*z i
  have hx : x = t none • z - weighted t z := by
    funext i
    change (t none-t i)*z i = t none*z i-t i*z i
    ring
  have hx0 : x none = 0 := by simp [x]
  have hsol : A *ᵥ x = contact u z := by
    funext i
    rw [hx, Matrix.mulVec_sub, Matrix.mulVec_smul]
    change t none * (A *ᵥ z) i - (A *ᵥ weighted t z) i = contact u z i
    have hh := weighted_row_identity t u w z ht i
    change (A *ᵥ weighted t z) i = t i*(A *ᵥ z) i-contact u z i at hh
    rw [hh]
    change A *ᵥ z = 0 at hz
    rw [hz]
    simp
  refine ⟨fun i => x (some i), ?_, ?_⟩
  · funext i
    have hi := congrArg (fun v : Option ι → K => v (some i)) hsol
    simpa only [A,Matrix.mulVec,dotProduct,Fintype.sum_option,hx0,mul_zero,zero_add,
      offsetMatrix,Option.some.injEq,Function.comp_apply] using hi
  · have henergy : energy A x =
      energy (offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some))
        (fun i => x (some i)) := by
      unfold energy Matrix.mulVec dotProduct
      simp only [Fintype.sum_option,hx0,mul_zero,zero_mul,zero_add,
        A,offsetMatrix,Option.some.injEq,Function.comp_apply]
    rw [← henergy, hx, energy_null_shift _ z _ _ (offsetMatrix_symmetric _ _ _) hz, he]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- Full-row evaluation pulls back a nondegenerate diagonal form with its
    exact rank, including in a finite field. -/
theorem residual_diagonal_rank (C : Matrix κ ι K) (v : κ → K)
    (hC : C.rank = Fintype.card κ) (hv : ∀ b, v b ≠ 0) :
    (C.transpose * Matrix.diagonal v * C).rank = Fintype.card κ := by
  classical
  have hD : (Matrix.diagonal v).rank = Fintype.card κ := by
    simp [Matrix.rank_diagonal, hv]
  have ht : C.transpose.rank = Fintype.card κ := by rwa [Matrix.rank_transpose]
  have h1 := Matrix.rank_mul_ge C.transpose (Matrix.diagonal v)
  have h2 := Matrix.rank_mul_le_left C.transpose (Matrix.diagonal v)
  have he : (C.transpose * Matrix.diagonal v).rank = Fintype.card κ := by
    rw [ht,hD] at h1
    rw [ht] at h2
    omega
  have h3 := Matrix.rank_mul_ge (C.transpose * Matrix.diagonal v) C
  have h4 := Matrix.rank_mul_le_right (C.transpose * Matrix.diagonal v) C
  rw [he,hC] at h3
  rw [hC] at h4
  omega

/-- A literal left inverse turns the zero-energy solution into the claimed
    inverse quadratic weight, with no choice of inverse solution. -/
theorem inverse_weight_zero (A B : Matrix ι ι K) (v x : ι → K)
    (hBA : B*A = 1) (hx : A *ᵥ x = v) (he : energy A x = 0) :
    v ⬝ᵥ (B *ᵥ v) = 0 := by
  have h : B *ᵥ v = x := by rw [← hx, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  rw [h, dotProduct_comm, ← hx]
  exact he

theorem added_inverse_weight_zero
    (t u w : Option ι → K) (z : ι → K)
    (ht : Function.Injective t)
    (hz : offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some) *ᵥ z = 0)
    (he : energy (offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some))
      (weighted (t ∘ Option.some) z) = 0)
    (hdet : (offsetMatrix t u w).det ≠ 0) :
    contact u (fun i => i.elim 0 z) ⬝ᵥ
      ((offsetMatrix t u w)⁻¹ *ᵥ contact u (fun i => i.elim 0 z)) = 0 := by
  obtain ⟨x,hx,he'⟩ := added_coordinate_zero t u w z ht hz he
  exact inverse_weight_zero _ _ _ x (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)) hx he'

theorem deleted_inverse_weight_zero
    (t u w z : Option ι → K) (ht : Function.Injective t)
    (hz : offsetMatrix t u w *ᵥ z = 0)
    (he : energy (offsetMatrix t u w) (weighted t z) = 0)
    (hdet : (offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some)).det ≠ 0) :
    ((contact u z) ∘ Option.some) ⬝ᵥ
      ((offsetMatrix (t ∘ Option.some) (u ∘ Option.some) (w ∘ Option.some))⁻¹ *ᵥ
        ((contact u z) ∘ Option.some)) = 0 := by
  obtain ⟨x,hx,he'⟩ := deleted_coordinate_zero t u w z ht hz he
  exact inverse_weight_zero _ _ _ x (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)) hx he'

section ActualPoleAndSchur
open D5.S3.Arith.Primes.WSS.ComplementaryDeterminant
open D5.S3.Arith.Primes.WSS.ComplementaryFieldRank
variable (p : ℕ) [Fact p.Prime]

/-- Actual literal harmonic term after multiplying its denominator by the
    prime-clearing factor, using the protected denominator and index set. -/
def scaledHarmonicTerm (d c j : ℤ) (ell : ℕ) : ℚ :=
  ((p:ℚ) * ((d:ℚ) * ((mag d c j : ℤ):ℚ)⁻¹))^ell

def literalPole (a : ℕ) (d c opp : ℤ) (ell : ℕ) : ℚ :=
  ∑ j ∈ (J a opp).filter (fun j => (mag d c j : ZMod p) = 0),
    scaledHarmonicTerm p d c j ell

def literalRegular (a : ℕ) (d c opp : ℤ) (ell : ℕ) : ℚ :=
  ∑ j ∈ (J a opp).filter (fun j => (mag d c j : ZMod p) ≠ 0),
    scaledHarmonicTerm p d c j ell

theorem literal_split (a : ℕ) (d c opp : ℤ) (ell : ℕ) (hd : 0<d) :
    (p:ℚ)^ell * S a ((c:ℚ)/d) opp ell =
      literalPole p a d c opp ell + literalRegular p a d c opp ell := by
  classical
  calc
    (p:ℚ)^ell * S a ((c:ℚ)/d) opp ell =
        ∑ j ∈ J a opp, scaledHarmonicTerm p d c j ell := by
      unfold S
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [sum_term_eq d c j hd]
      simp [scaledHarmonicTerm, mul_pow]
    _ = _ := by
      unfold literalPole literalRegular
      exact (Finset.sum_filter_add_sum_filter_not (J a opp)
        (fun j => (mag d c j : ZMod p) = 0) (fun j => scaledHarmonicTerm p d c j ell)).symm

theorem literalPole_good_of_bound (a : ℕ) (d c opp : ℤ) (ell : ℕ)
    (hd : 0<d) (hc : 0<c ∧ c<d) (hbound : d*(a:ℤ) ≤ (p:ℤ)^2) :
    good p (literalPole p a d c opp ell) := by
  classical
  unfold literalPole
  apply good_sum p
  intro j hj
  have hmem := (Finset.mem_filter.mp hj).1
  have hz := (Finset.mem_filter.mp hj).2
  obtain ⟨q,hq,hqeq,hqbd⟩ := mag_divisor_quotient p d c a j opp hd hc hmem hz
  have hpZ : 0 < (p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hqp : q < (p:ℤ) := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h hpZ.le
    nlinarith
  have hqu : (q:ZMod p) ≠ 0 :=
    int_unit_small p q (Fact.out : p.Prime).pos (by omega) hqp (ne_of_gt hq)
  have hpQ : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hqQ : (q:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hrewrite : (p:ℚ)*((d:ℚ)*((mag d c j : ℤ):ℚ)⁻¹) =
      (d:ℚ)*(q:ℚ)⁻¹ := by
    rw [hqeq]
    push_cast
    field_simp [hpQ,hqQ]
  unfold scaledHarmonicTerm
  rw [hrewrite]
  exact good_pow p (good_mul p (good_int p d) (good_inv_int p q hqu)) ell

theorem literalRegular_good (a : ℕ) (d c opp : ℤ) (ell : ℕ) :
    good p (literalRegular p a d c opp ell) := by
  classical
  unfold literalRegular
  apply good_sum p
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  apply good_pow p
  exact good_mul p (good_nat p _) (good_mul p (good_int p _) (good_inv_int p _ h))

theorem literalRegular_cast_zero (a : ℕ) (d c opp : ℤ) {ell : ℕ} (he : ell ≠ 0) :
    (literalRegular p a d c opp ell : ZMod p) = 0 := by
  classical
  unfold literalRegular
  rw [cast_sum p]
  · apply Finset.sum_eq_zero
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    unfold scaledHarmonicTerm
    rw [Rat.cast_pow, Rat.cast_mul_of_ne_zero (good_nat p _)
      (good_mul p (good_int p _) (good_inv_int p _ h))]
    simp [he]
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    apply good_pow p
    exact good_mul p (good_nat p _) (good_mul p (good_int p _) (good_inv_int p _ h))

theorem literal_scaled_cast (a : ℕ) (d c opp : ℤ) {ell : ℕ} (hd : 0<d)
    (he : ell ≠ 0) (hP : good p (literalPole p a d c opp ell)) :
    (((p:ℚ)^ell * S a ((c:ℚ)/d) opp ell : ℚ) : ZMod p) =
      (literalPole p a d c opp ell : ZMod p) := by
  rw [literal_split p a d c opp ell hd,
    Rat.cast_add_of_ne_zero hP (literalRegular_good p a d c opp ell),
    literalRegular_cast_zero p a d c opp he, add_zero]

/-- The actual complementary harmonic pole difference at exponent ell. -/
def complementaryPole (a ell : ℕ) : ℚ :=
  literalPole p a 3 1 0 ell - literalPole p a 5 2 1 ell

theorem complementary_scaled_cast (a : ℕ) {ell : ℕ} (he : ell ≠ 0)
    (h3 : good p (literalPole p a 3 1 0 ell))
    (h5 : good p (literalPole p a 5 2 1 ell)) :
    (((p:ℚ)^ell * D a ell : ℚ) : ZMod p) = (complementaryPole p a ell : ZMod p) := by
  unfold D complementaryPole
  rw [mul_sub]
  have g3 : good p ((p:ℚ)^ell * S a (1/3) 0 ell) := by
    have h : (p:ℚ)^ell * S a (1/3) 0 ell = literalPole p a 3 1 0 ell + literalRegular p a 3 1 0 ell := by simpa using literal_split p a 3 1 0 ell (by decide)
    rw [h]
    exact good_add p h3 (literalRegular_good p a 3 1 0 ell)
  have g5 : good p ((p:ℚ)^ell * S a (2/5) 1 ell) := by
    have h : (p:ℚ)^ell * S a (2/5) 1 ell = literalPole p a 5 2 1 ell + literalRegular p a 5 2 1 ell := by simpa using literal_split p a 5 2 1 ell (by decide)
    rw [h]
    exact good_add p h5 (literalRegular_good p a 5 2 1 ell)
  have k3 : (((p:ℚ)^ell * S a (1/3) 0 ell : ℚ) : ZMod p) = (literalPole p a 3 1 0 ell : ZMod p) := by simpa using literal_scaled_cast p a 3 1 0 (by decide) he h3
  have k5 : (((p:ℚ)^ell * S a (2/5) 1 ell : ℚ) : ZMod p) = (literalPole p a 5 2 1 ell : ZMod p) := by simpa using literal_scaled_cast p a 5 2 1 (by decide) he h5
  rw [Rat.cast_sub_of_ne_zero g3 g5,k3,k5,Rat.cast_sub_of_ne_zero h3 h5]

theorem complementaryPole_good_of_bound (a ell : ℕ) (hb : (5:ℤ)*(a:ℤ) ≤ (p:ℤ)^2) :
    good p (complementaryPole p a ell) := by
  unfold complementaryPole
  apply good_sub p
  · exact literalPole_good_of_bound p a 3 1 0 ell (by decide) (by decide) (by omega)
  · exact literalPole_good_of_bound p a 5 2 1 ell (by decide) (by decide) hb

theorem complementary_scaled_cast_of_bound (a : ℕ) {ell : ℕ} (he : ell ≠ 0)
    (hb : (5:ℤ)*(a:ℤ) ≤ (p:ℤ)^2) :
    (((p:ℚ)^ell * D a ell : ℚ) : ZMod p) = (complementaryPole p a ell : ZMod p) := by
  exact complementary_scaled_cast p a he
    (literalPole_good_of_bound p a 3 1 0 ell (by decide) (by decide) (by omega))
    (literalPole_good_of_bound p a 5 2 1 ell (by decide) (by decide) hb)

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

def matrixGood (A : Matrix m n ℚ) : Prop := ∀ i j, good p (A i j)
def reduceMatrix (A : Matrix m n ℚ) : Matrix m n (ZMod p) := fun i j => (A i j : ZMod p)

omit [Fintype m] [Fintype n] in
theorem matrixGood_mul (A : Matrix m k ℚ) (B : Matrix k n ℚ)
    (hA : matrixGood p A) (hB : matrixGood p B) : matrixGood p (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply good_sum p
  intro l _
  exact good_mul p (hA i l) (hB l j)

omit [Fintype m] [Fintype n] in
theorem reduceMatrix_mul (A : Matrix m k ℚ) (B : Matrix k n ℚ)
    (hA : matrixGood p A) (hB : matrixGood p B) :
    reduceMatrix p (A*B) = reduceMatrix p A * reduceMatrix p B := by
  ext i j
  change (((A*B) i j : ℚ) : ZMod p) = _
  rw [Matrix.mul_apply, cast_sum p, Matrix.mul_apply]
  · apply Finset.sum_congr rfl
    intro l _
    exact Rat.cast_mul_of_ne_zero (hA i l) (hB l j)
  · intro l _
    exact good_mul p (hA i l) (hB l j)

omit [Fintype m] [Fintype n] in
theorem reduceMatrix_sub (A B : Matrix m n ℚ)
    (hA : matrixGood p A) (hB : matrixGood p B) :
    reduceMatrix p (A-B) = reduceMatrix p A - reduceMatrix p B := by
  ext i j
  exact Rat.cast_sub_of_ne_zero (hA i j) (hB i j)

omit [Fintype m] [Fintype n] in
theorem reduceMatrix_prime_smul (A : Matrix m n ℚ) (hA : matrixGood p A) :
    reduceMatrix p ((p:ℚ) • A) = 0 := by
  ext i j
  change (((p:ℚ) * A i j : ℚ) : ZMod p) = 0
  rw [Rat.cast_mul_of_ne_zero (good_nat p p) (hA i j)]
  simp

omit [Fintype m] [Fintype n] in
theorem matrixGood_sub (A B : Matrix m n ℚ)
    (hA : matrixGood p A) (hB : matrixGood p B) : matrixGood p (A-B) := by
  intro i j
  exact good_sub p (hA i j) (hB i j)

omit [Fintype m] [Fintype n] in
theorem matrixGood_prime_smul (A : Matrix m n ℚ) (hA : matrixGood p A) :
    matrixGood p ((p:ℚ) • A) := by
  intro i j
  exact good_mul p (good_nat p p) (hA i j)

variable {s t : Type*} [Fintype s] [Fintype t]

/-- The two Schur removals at orders zero and one, with actual normalized
    contact blocks. X and Q are the inverse unit pivots, supplied separately. -/
def twoSchurNormalized (D : Matrix n n ℚ) (C : Matrix n s ℚ) (X : Matrix s s ℚ)
    (B : Matrix s n ℚ) (E : Matrix n t ℚ) (Q : Matrix t t ℚ) (F : Matrix t n ℚ) :
    Matrix n n ℚ :=
  ((p:ℚ)^2)⁻¹ •
    (((p:ℚ)^2 • D) - (((p:ℚ) • C) * X * ((p:ℚ) • B)) -
      (((p:ℚ)^2 • E) * ((p:ℚ)⁻¹ • Q) * ((p:ℚ)^2 • F)))

omit [Fintype n] in
theorem twoSchur_exact (D : Matrix n n ℚ) (C : Matrix n s ℚ) (X : Matrix s s ℚ)
    (B : Matrix s n ℚ) (E : Matrix n t ℚ) (Q : Matrix t t ℚ) (F : Matrix t n ℚ) :
    twoSchurNormalized p D C X B E Q F = D-C*X*B-(p:ℚ) • (E*Q*F) := by
  have hp : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold twoSchurNormalized
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  have h1 : ((p:ℚ)^2)⁻¹ * (p:ℚ)^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hp)
  have h2 : ((p:ℚ)^2)⁻¹ * ((p:ℚ)*(p:ℚ)) = 1 := by simpa [pow_two] using h1
  have h3 : ((p:ℚ)^2)⁻¹ * ((p:ℚ)^2 * ((p:ℚ)⁻¹ * (p:ℚ)^2)) = p := by
    field_simp
  rw [h1,h2,h3,one_smul,one_smul]

omit [Fintype n] in
theorem twoSchur_reduction (D : Matrix n n ℚ) (C : Matrix n s ℚ) (X : Matrix s s ℚ)
    (B : Matrix s n ℚ) (E : Matrix n t ℚ) (Q : Matrix t t ℚ) (F : Matrix t n ℚ)
    (hD : matrixGood p D) (hC : matrixGood p C) (hX : matrixGood p X)
    (hB : matrixGood p B) (hE : matrixGood p E) (hQ : matrixGood p Q) (hF : matrixGood p F) :
    reduceMatrix p (twoSchurNormalized p D C X B E Q F) =
      reduceMatrix p D - reduceMatrix p C * reduceMatrix p X * reduceMatrix p B := by
  rw [twoSchur_exact]
  have hCX := matrixGood_mul p C X hC hX
  have hCXB := matrixGood_mul p (C*X) B hCX hB
  have hEQF := matrixGood_mul p (E*Q) F (matrixGood_mul p E Q hE hQ) hF
  rw [reduceMatrix_sub p _ _ (matrixGood_sub p D (C*X*B) hD hCXB)
      (matrixGood_prime_smul p _ hEQF), reduceMatrix_prime_smul p _ hEQF, sub_zero,
    reduceMatrix_sub p D _ hD hCXB, reduceMatrix_mul p (C*X) B hCX hB,
    reduceMatrix_mul p C X hC hX]

end ActualPoleAndSchur

open D5.S3.Arith.Primes.WSS.ComplementaryFieldRank
section LiteralAttachedOffset
variable (p : ℕ) [Fact p.Prime] {α : Type*} [Fintype α] [DecidableEq α]

/-- The rational offset matrix attached to actual complementary pole sums.
    Each x i is the absolute signed node; orient i is its prescribed sign. -/
def actualCompanionPoleOffset (t : α → ℤ) (x : α → ℕ) (orient : α → ℤ) :
    Matrix α α ℚ :=
  offsetMatrix (fun i => (t i:ℚ))
    (fun i => complementaryPole p (x i) 1)
    (fun i => (orient i:ℚ) * complementaryPole p (x i) 2)

omit [Fintype α] in
theorem actualCompanionPoleOffset_reduce (t : α → ℤ) (x : α → ℕ) (orient : α → ℤ)
    (ht : ∀ i j, i ≠ j → ((t j-t i : ℤ) : ZMod p) ≠ 0)
    (h1 : ∀ i, good p (complementaryPole p (x i) 1))
    (h2 : ∀ i, good p (complementaryPole p (x i) 2)) :
    reduceMatrix p (actualCompanionPoleOffset p t x orient) =
      offsetMatrix (fun i => (t i:ZMod p))
        (fun i => (complementaryPole p (x i) 1 : ZMod p))
        (fun i => (orient i:ZMod p) * (complementaryPole p (x i) 2 : ZMod p)) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [reduceMatrix,actualCompanionPoleOffset,offsetMatrix,ite_true]
    rw [Rat.cast_mul_of_ne_zero (good_int p _) (h2 i)]
    simp
  · simp only [reduceMatrix,actualCompanionPoleOffset,offsetMatrix,h,ite_false]
    have hq : (t j:ℚ)-(t i:ℚ) = ((t j-t i : ℤ):ℚ) := by push_cast; rfl
    rw [hq,div_eq_mul_inv,Rat.cast_mul_of_ne_zero (good_sub p (h1 i) (h1 j))
      (good_inv_int p _ (ht i j h)),Rat.cast_sub_of_ne_zero (h1 i) (h1 j)]
    rw [Rat.cast_inv_int]
    simp [div_eq_mul_inv]

end LiteralAttachedOffset

end D5.S3.Arith.Primes.WSS.ThirdSmithOffset
