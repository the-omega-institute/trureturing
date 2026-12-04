/- GID: D5/S3/Geometry/Orthogonality/RationalHalfFidelity
   generality: G
   mirror-B: D5/B/S3/Geometry/Orthogonality/RationalHalfFidelity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Characterize rational matrices of uniform half fidelity by finite coordinate probes. -/

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! Finite rational coordinate probes recover the structure of matrices of uniform half fidelity. -/

namespace D5.S3.Geometry.Orthogonality.RationalHalfFidelity

open Matrix
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The signed overlap and the squared output norm under the ordinary rational dot product. -/
def quadraticProbe (A : Matrix ι ι ℚ) (x : ι → ℚ) : ℚ × ℚ :=
  (x ⬝ᵥ (A *ᵥ x), (A *ᵥ x) ⬝ᵥ (A *ᵥ x))

/-- The denominator-cleared equation for squared overlap one half. -/
def HalfAt (read : (ι → ℚ) → ℚ × ℚ) (x : ι → ℚ) : Prop :=
  2 * (read x).1 ^ 2 = (x ⬝ᵥ x) * (read x).2

/-- The all-input classification, finite probe criterion, power laws, and parity criterion. -/
def HalfFidelityLaw (read : Matrix ι ι ℚ → (ι → ℚ) → ℚ × ℚ) : Prop :=
  (∀ (A : Matrix ι ι ℚ) (_origin : ι), IsUnit A →
    ((∀ x : ι → ℚ, HalfAt (read A) x) ↔
      ∃ (l : ℚ) (J : Matrix ι ι ℚ),
        l ≠ 0 ∧ A = l • (1 + J) ∧ J.transpose = -J ∧ J * J = -1)) ∧
  (∀ (A : Matrix ι ι ℚ) (origin : ι) (order : ι ≃ Fin (Fintype.card ι)),
    ((∀ i : ι, HalfAt (read A) (Pi.single i 1)) ∧
      (∀ i j : ι, order i < order j → ∀ t : ℚ, t = 1 ∨ t = -1 ∨ t = 2 →
        HalfAt (read A) (Pi.single i 1 + Pi.single j t))) ↔
    A + A.transpose = (2 * A origin origin) • (1 : Matrix ι ι ℚ) ∧
      A.transpose * A = (2 * (A origin origin) ^ 2) • (1 : Matrix ι ι ℚ) ∧
      (∀ x : ι → ℚ, read A x =
        (A origin origin * (x ⬝ᵥ x), (2 * (A origin origin) ^ 2) * (x ⬝ᵥ x)))) ∧
  (∀ (A : Matrix ι ι ℚ) (origin : ι), IsUnit A →
    (∀ x : ι → ℚ, HalfAt (read A) x) →
    (∀ x : ι → ℚ, x ⬝ᵥ (A ^ 2 *ᵥ x) = 0) ∧
      A ^ 4 = (-4 * (A origin origin) ^ 4) • (1 : Matrix ι ι ℚ)) ∧
  (∀ _origin : ι,
    (∃ A : Matrix ι ι ℚ, IsUnit A ∧ ∀ x : ι → ℚ, HalfAt (read A) x) ↔
      Even (Fintype.card ι))

-- The two axis readings remove the constant and quartic coefficients.
private theorem detectPlane (a b s u v w : ℚ)
    (axis₀ : 2 * a ^ 2 = u) (axis₁ : 2 * b ^ 2 = w)
    (plus : 2 * (a + 2 * s + b) ^ 2 = 2 * (u + 2 * v + w))
    (minus : 2 * (a - 2 * s + b) ^ 2 = 2 * (u - 2 * v + w))
    (double : 2 * (a + 4 * s + 4 * b) ^ 2 = 5 * (u + 4 * v + 4 * w)) :
    a = b ∧ s = 0 ∧ v = 0 := by
  let c₁ := 8 * a * s - 2 * v
  let c₂ := 4 * a * b + 8 * s ^ 2 - u - w
  let c₃ := 8 * b * s - 2 * v
  have hp : c₁ + c₂ + c₃ = 0 := by
    dsimp [c₁, c₂, c₃]
    linear_combination plus - axis₀ - axis₁
  have hm : -c₁ + c₂ - c₃ = 0 := by
    dsimp [c₁, c₂, c₃]
    linear_combination minus - axis₀ - axis₁
  have hd : 2 * c₁ + 4 * c₂ + 8 * c₃ = 0 := by
    dsimp [c₁, c₂, c₃]
    linear_combination double - axis₀ - 16 * axis₁
  have equalProducts : (a - b) * s = 0 := by
    have hc : c₁ - c₃ = 0 := by linarith only [hp, hm, hd]
    dsimp [c₁, c₃] at hc
    linear_combination hc / 8
  have equalSquares : (a - b) ^ 2 = 4 * s ^ 2 := by
    have hc : c₂ = 0 := by linarith only [hp, hm]
    dsimp [c₂] at hc
    linear_combination (axis₀ + axis₁ - hc) / 2
  have hs : s = 0 := (mul_eq_zero.mp equalProducts).elim
    (fun h => by rw [h] at equalSquares; nlinarith only [equalSquares]) id
  have hab : a = b := by
    rw [hs] at equalSquares
    nlinarith only [equalSquares, sq_nonneg (a - b)]
  have hc : c₁ = 0 := by linarith only [hp, hm, hd]
  dsimp [c₁] at hc
  exact ⟨hab, hs, by rw [hs] at hc; linarith only [hc]⟩

omit [DecidableEq ι] in
private theorem gramReading (A : Matrix ι ι ℚ) (x : ι → ℚ) :
    x ⬝ᵥ ((A.transpose * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]

private theorem planeReading (A : Matrix ι ι ℚ) (i j : ι) (t : ℚ) :
    let x : ι → ℚ := Pi.single i 1 + Pi.single j t
    x ⬝ᵥ (A *ᵥ x) = A i i + (A i j + A j i) * t + A j j * t ^ 2 := by
  dsimp
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [single_dotProduct, mulVec_single, Pi.smul_apply, one_mul]
  change A i i * 1 + A i j * t + (t * (A j i * 1) + t * (A j j * t)) = _
  ring

private theorem gram_of_probes (A : Matrix ι ι ℚ) (origin : ι)
    (order : ι ≃ Fin (Fintype.card ι))
    (axis : ∀ i : ι, HalfAt (quadraticProbe A) (Pi.single i 1))
    (mixed : ∀ i j : ι, order i < order j → ∀ t : ℚ, t = 1 ∨ t = -1 ∨ t = 2 →
      HalfAt (quadraticProbe A) (Pi.single i 1 + Pi.single j t)) :
    A + A.transpose = (2 * A origin origin) • (1 : Matrix ι ι ℚ) ∧
      A.transpose * A = (2 * (A origin origin) ^ 2) • (1 : Matrix ι ι ℚ) := by
  let G := A.transpose * A
  have diagonal (i : ι) : 2 * (A i i) ^ 2 = G i i := by
    have h := axis i
    unfold HalfAt quadraticProbe at h
    dsimp only at h
    rw [← gramReading] at h
    simpa [G, single_dotProduct, mulVec_single_one] using h
  have orderedPair (i j : ι) (hij : order i < order j) :
      A i i = A j j ∧ (A i j + A j i)/2 = 0 ∧ G i j = 0 := by
    let s := (A i j + A j i)/2
    have symmetry : G j i = G i j := by
      have h : G.transpose = G := by simp [G]
      exact congrArg (fun B : Matrix ι ι ℚ => B i j) h
    have evaluate (t : ℚ) (ht : t = 1 ∨ t = -1 ∨ t = 2) :
        2 * (A i i + 2 * s * t + A j j * t ^ 2) ^ 2 =
          (1 + t ^ 2) * (G i i + 2 * G i j * t + G j j * t ^ 2) := by
      have h := mixed i j hij t ht
      unfold HalfAt quadraticProbe at h
      dsimp only at h
      rw [← gramReading] at h
      change _ = _ * (_ ⬝ᵥ (G *ᵥ _)) at h
      have distinct : i ≠ j := fun h => (ne_of_lt hij) (congrArg order h)
      have length : (Pi.single i 1 + Pi.single j t : ι → ℚ) ⬝ᵥ
          (Pi.single i 1 + Pi.single j t) = 1 + t ^ 2 := by
        simpa [one_mulVec, one_apply, distinct, Ne.symm distinct] using
          planeReading (1 : Matrix ι ι ℚ) i j t
      rw [length, planeReading, planeReading, symmetry] at h
      dsimp only [s]
      linear_combination h
    apply detectPlane _ _ _ _ _ _ (diagonal i) (diagonal j)
    · linear_combination evaluate 1 (Or.inl rfl)
    · linear_combination evaluate (-1) (Or.inr (Or.inl rfl))
    · linear_combination evaluate 2 (Or.inr (Or.inr rfl))
  have pair (i j : ι) (hij : i ≠ j) :
      A i i = A j j ∧ (A i j + A j i)/2 = 0 ∧ G i j = 0 := by
    rcases lt_or_gt_of_ne (fun h => hij (order.injective h)) with h | h
    · exact orderedPair i j h
    · obtain ⟨hd, hs, hg⟩ := orderedPair j i h
      have symmetry : G.transpose = G := by simp [G]
      have hji : G i j = G j i := congrArg (fun B : Matrix ι ι ℚ => B j i) symmetry
      exact ⟨hd.symm, by simpa [add_comm] using hs, hji.trans hg⟩
  have common (i : ι) : A i i = A origin origin := by
    by_cases h : i = origin
    · subst i
      rfl
    · exact (pair i origin h).1
  constructor
  · ext i j
    by_cases h : i = j
    · subst j
      simp [common i, two_mul]
    · have hs := (pair i j h).2.1
      have hz : A i j + A j i = 0 := by linarith only [hs]
      simpa [Matrix.one_apply, h] using hz
  · ext i j
    by_cases h : i = j
    · subst j
      simpa [common i, G] using (diagonal i).symm
    · simpa [Matrix.one_apply, h, G] using (pair i j h).2.2

private theorem readings_of_gram (A : Matrix ι ι ℚ) (l : ℚ)
    (sum : A + A.transpose = (2 * l) • (1 : Matrix ι ι ℚ))
    (gram : A.transpose * A = (2 * l ^ 2) • (1 : Matrix ι ι ℚ)) (x : ι → ℚ) :
    quadraticProbe A x = (l * (x ⬝ᵥ x), (2 * l ^ 2) * (x ⬝ᵥ x)) := by
  have h := congrArg (fun M : Matrix ι ι ℚ => x ⬝ᵥ (M *ᵥ x)) sum
  change x ⬝ᵥ ((A + A.transpose) *ᵥ x) = x ⬝ᵥ (((2 * l) • (1 : Matrix ι ι ℚ)) *ᵥ x) at h
  rw [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul] at h
  unfold quadraticProbe
  rw [← gramReading, gram, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  linarith only [h]

private theorem half_of_gram (A : Matrix ι ι ℚ) (l : ℚ)
    (sum : A + A.transpose = (2 * l) • (1 : Matrix ι ι ℚ))
    (gram : A.transpose * A = (2 * l ^ 2) • (1 : Matrix ι ι ℚ)) (x : ι → ℚ) :
    HalfAt (quadraticProbe A) x := by
  unfold HalfAt
  rw [readings_of_gram A l sum gram]
  dsimp
  ring

private theorem scaled_iff (A : Matrix ι ι ℚ) (l : ℚ) (hl : l ≠ 0) :
    (A + A.transpose = (2 * l) • (1 : Matrix ι ι ℚ) ∧
      A.transpose * A = (2 * l ^ 2) • (1 : Matrix ι ι ℚ)) ↔
    ∃ J : Matrix ι ι ℚ, A = l • (1 + J) ∧ J.transpose = -J ∧ J * J = -1 := by
  have two : (2 : ℚ) • (1 : Matrix ι ι ℚ) = 1 + 1 := by
    rw [two_smul]
  constructor
  · rintro ⟨hs, hg⟩
    let B := l⁻¹ • A
    have hsum : B + B.transpose = 1 + 1 := by
      dsimp [B]
      rw [← smul_add, hs, smul_smul, show l⁻¹ * (2 * l) = 2 by field_simp, two]
    have hgram : B.transpose * B = 1 + 1 := by
      dsimp [B]
      rw [smul_mul_assoc, Matrix.mul_smul, smul_smul, hg, smul_smul,
        show l⁻¹ * l⁻¹ * (2 * l ^ 2) = 2 by field_simp, two]
    have ht : B.transpose = 1 + 1 - B := eq_sub_of_add_eq (by rwa [add_comm])
    refine ⟨B - 1, ?_, ?_, ?_⟩
    · rw [show 1 + (B - 1) = B by abel]
      dsimp [B]
      rw [smul_smul, mul_inv_cancel₀ hl, one_smul]
    · rw [transpose_sub, transpose_one, ht]
      abel
    · calc
        (B - 1) * (B - 1) = 1 - ((1 + 1 - B) * B) := by noncomm_ring
        _ = -1 := by rw [← ht, hgram]; abel
  · rintro ⟨J, rfl, ht, hsq⟩
    have sum : (1 + J) + (1 + -J) = (1 : Matrix ι ι ℚ) + 1 := by abel
    have prod : (1 + -J) * (1 + J) = (1 : Matrix ι ι ℚ) + 1 := by
      calc
        _ = 1 - J * J := by noncomm_ring
        _ = _ := by rw [hsq, sub_neg_eq_add]
    rw [transpose_smul, transpose_add, transpose_one, ht]
    constructor
    · rw [← smul_add, sum, ← two, smul_smul, mul_comm]
    · rw [smul_mul_assoc, Matrix.mul_smul, smul_smul, prod, ← two, smul_smul]
      congr 1
      ring

private theorem unit_has_scale (A : Matrix ι ι ℚ) (origin : ι) (hu : IsUnit A)
    (gram : A.transpose * A = (2 * (A origin origin) ^ 2) • (1 : Matrix ι ι ℚ)) :
    A origin origin ≠ 0 := by
  intro hz
  let _ : Nonempty ι := ⟨origin⟩
  have zero : A.transpose * A = 0 := by simpa [hz] using gram
  have d := congrArg Matrix.det zero
  rw [det_mul, det_transpose, det_zero] at d
  have hn : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
  exact (mul_ne_zero hn hn) d

private theorem from_gram {A : Matrix ι ι ℚ} {origin : ι} (hu : IsUnit A)
    (sum : A + A.transpose = (2 * A origin origin) • (1 : Matrix ι ι ℚ))
    (gram : A.transpose * A = (2 * (A origin origin) ^ 2) • (1 : Matrix ι ι ℚ)) :
    ∃ J : Matrix ι ι ℚ, A = A origin origin • (1 + J) ∧ J.transpose = -J ∧ J * J = -1 :=
  (scaled_iff A _ (unit_has_scale A origin hu gram)).mp ⟨sum, gram⟩

private theorem square_of_structure (l : ℚ) (J : Matrix ι ι ℚ) (hsq : J * J = -1) :
    (l • (1 + J)) ^ 2 = (2 * l ^ 2) • J := by
  have h : (1 + J) ^ 2 = (2 : ℚ) • J := by
    rw [two_smul, pow_two, add_mul, one_mul, mul_add, mul_one, hsq]
    abel
  rw [smul_pow, h, smul_smul, mul_comm]

private theorem even_of_square (J : Matrix ι ι ℚ) (hsq : J * J = -1) :
    Even (Fintype.card ι) := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have d := congrArg Matrix.det hsq
  rw [det_mul, det_neg, det_one, ho.neg_one_pow, mul_one] at d
  nlinarith only [sq_nonneg (det J), d]

private theorem structure_of_even (he : Even (Fintype.card ι)) :
    ∃ J : Matrix ι ι ℚ, J.transpose = -J ∧ J * J = -1 := by
  obtain ⟨n, hn⟩ := he
  let e : (Fin n ⊕ Fin n) ≃ ι :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_sum, Fintype.card_fin] using hn.symm)
  let B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℚ := fromBlocks 0 (-1) 1 0
  have ht : B.transpose = -B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [B, transpose_apply, Matrix.one_apply, eq_comm]
  have hs : B * B = -1 := by
    dsimp only [B]
    rw [fromBlocks_multiply]
    simp only [zero_mul, zero_add, neg_mul, one_mul, add_zero, mul_zero, mul_neg]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  let f := reindexAlgEquiv ℚ ℚ e
  refine ⟨f B, ?_, ?_⟩
  · change (reindex e e B).transpose = -(reindex e e B)
    rw [transpose_reindex, ht]
    rfl
  · rw [← map_mul, hs, map_neg, map_one]

private theorem gram_of_all (A : Matrix ι ι ℚ) (origin : ι)
    (h : ∀ x : ι → ℚ, HalfAt (quadraticProbe A) x) :
    A + A.transpose = (2 * A origin origin) • (1 : Matrix ι ι ℚ) ∧
      A.transpose * A = (2 * (A origin origin) ^ 2) • (1 : Matrix ι ι ℚ) := by
  apply gram_of_probes A origin (Fintype.equivFin ι)
  · intro i
    exact h (Pi.single i 1)
  · intro i j _ t _
    exact h (Pi.single i 1 + Pi.single j t)

/-- Uniform half fidelity is equivalent to a nonzero scalar times a rational complex turn.
The same law supplies the finite probe criterion, powers, and even-dimensional existence. -/
theorem characterization : HalfFidelityLaw (quadraticProbe (ι := ι)) := by
  unfold HalfFidelityLaw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A origin hu
    constructor
    · intro h
      obtain ⟨sum, gram⟩ := gram_of_all A origin h
      obtain ⟨J, hA, ht, hsq⟩ := from_gram (origin := origin) hu sum gram
      exact ⟨A origin origin, J, unit_has_scale A origin hu gram, hA, ht, hsq⟩
    · rintro ⟨l, J, hl, hA, ht, hsq⟩
      obtain ⟨sum, gram⟩ := (scaled_iff A l hl).mpr ⟨J, hA, ht, hsq⟩
      exact half_of_gram A l sum gram
  · intro A origin order
    constructor
    · rintro ⟨diag, plane⟩
      obtain ⟨sum, gram⟩ := gram_of_probes A origin order diag plane
      exact ⟨sum, gram, readings_of_gram A _ sum gram⟩
    · rintro ⟨sum, gram, _⟩
      constructor
      · intro i
        exact half_of_gram A _ sum gram _
      · intro i j _ t _
        exact half_of_gram A _ sum gram _
  · intro A origin hu h
    obtain ⟨sum, gram⟩ := gram_of_all A origin h
    obtain ⟨J, hA, ht, hsq⟩ := from_gram (origin := origin) hu sum gram
    have hpow : A ^ 2 = (2 * (A origin origin) ^ 2) • J :=
      (congrArg (fun M : Matrix ι ι ℚ => M ^ 2) hA).trans (square_of_structure _ J hsq)
    constructor
    · intro x
      have hskew : (A ^ 2).transpose = -(A ^ 2) := by
        rw [hpow, transpose_smul, ht, smul_neg]
      have hdot := dotProduct_transpose_mulVec (A ^ 2) x x
      rw [hskew, neg_mulVec, dotProduct_neg] at hdot
      linarith only [hdot]
    · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hpow, smul_pow, pow_two J, hsq,
        smul_neg, ← neg_smul]
      congr 1
      ring
  · intro origin
    constructor
    · rintro ⟨A, hu, h⟩
      obtain ⟨sum, gram⟩ := gram_of_all A origin h
      obtain ⟨J, _, _, hs⟩ := from_gram (origin := origin) hu sum gram
      exact even_of_square J hs
    · intro he
      obtain ⟨J, ht, hs⟩ := structure_of_even he
      have hinv : (1 + J) * ((1/2 : ℚ) • (1 - J)) = 1 := by
        rw [Matrix.mul_smul, show (1 + J) * (1 - J) = 1 - J * J by noncomm_ring,
          hs, sub_neg_eq_add, ← two_smul ℚ, smul_smul]
        norm_num
      obtain ⟨sum, gram⟩ := (scaled_iff (1 + J) 1 one_ne_zero).mpr
        ⟨J, by rw [one_smul], ht, hs⟩
      have hunit := (Matrix.isUnit_iff_isUnit_det (1 + J)).mpr (isUnit_det_of_right_inverse hinv)
      exact ⟨1 + J, hunit, half_of_gram _ 1 sum gram⟩

end D5.S3.Geometry.Orthogonality.RationalHalfFidelity
