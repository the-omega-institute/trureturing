/- GID: D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.claim; result=D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result; claim=D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.claim
   digest: The doubly circulant unistochastic set fails closure under squaring. -/
import D5.S3.Quantum.Matrix.CirculantUnitaryLiftRefutation
import OmegaBuild.Commands

/-! # Failure of doubly circulant unistochastic closure -/

compile_only_with_mathlib

noncomputable section

open scoped BigOperators ComplexConjugate Fin.NatCast
open D5.S3.Quantum.Matrix.CirculantUnitaryLiftRefutation (HasCirculantLift)

namespace D5.S3.Quantum.Matrix.Unistochastic.DoublyCirculantMonoid

def claim : Prop :=
  ∀ d : ℕ, 0 < d →
    HasCirculantLift (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      HasCirculantLift A → HasCirculantLift B → HasCirculantLift (A * B)

private abbrev Cycle (n : ℕ) := Fin (2 * (n + 5))

private def offset (n : ℕ) (upper : Bool) (i : ℕ) : Cycle n :=
  (if upper then ((n + 5 : ℕ) : Cycle n) else 0) + (i : Cycle n)

private theorem offset_val (n : ℕ) (b : Bool) {i : ℕ} (hi : i < 5) :
    (offset n b i).val = (if b then n + 5 else 0) + i := by
  have hn : n + 5 < 2 * (n + 5) := by omega
  have hi' : i < 2 * (n + 5) := by omega
  have hni : n + 5 + i < 2 * (n + 5) := by omega
  cases b <;> simp [offset, Fin.val_add, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hi',
    Nat.mod_eq_of_lt hni]

private theorem offset_eq (n : ℕ) {a b : Bool} {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    offset n a i = offset n b j ↔ a = b ∧ i = j := by
  rw [Fin.ext_iff, offset_val n a hi, offset_val n b hj]
  cases a <;> cases b <;> simp <;> omega

private theorem offset_add (n : ℕ) (a b : Bool) (i j : ℕ) :
    offset n a i + offset n b j = offset n (xor a b) (i + j) := by
  have hq : ((n + 5 : ℕ) : Cycle n) + ((n + 5 : ℕ) : Cycle n) = 0 := by
    simp [← Nat.cast_add, ← two_mul]
  cases a <;> cases b <;>
    simp only [offset, show xor false false = false from rfl,
      show xor false true = true from rfl, show xor true false = true from rfl,
      show xor true true = false from rfl, Bool.false_eq_true, ↓reduceIte, zero_add,
      Nat.cast_add i j]
  · abel
  · abel
  · calc
      _ = (((n + 5 : ℕ) : Cycle n) + ((n + 5 : ℕ) : Cycle n)) +
          ((i : Cycle n) + (j : Cycle n)) := by abel
      _ = _ := by rw [hq, zero_add]

private def sixOffsets (n : ℕ) : Bool × Fin 3 ↪ Cycle n where
  toFun p := offset n p.1 p.2.val
  inj' := by
    intro p q h
    obtain ⟨h₁, h₂⟩ := (offset_eq n (by have := p.2.isLt; omega)
      (by have := q.2.isLt; omega)).mp h
    exact Prod.ext h₁ (Fin.ext h₂)

private theorem sixOffsets_apply (n : ℕ) (b : Bool) (i : Fin 3) :
    sixOffsets n (b, i) = offset n b i.val := rfl

private theorem lag_sum (n : ℕ) (z : Cycle n → ℂ)
    (hz : ∀ k, (¬ ∃ p, sixOffsets n p = k) → z k = 0)
    (hu : Matrix.circulant z ∈ Matrix.unitaryGroup (Cycle n) ℂ)
    (k : Cycle n) (hk : k ≠ 0) :
    (∑ p : Bool × Fin 3, z (k + sixOffsets n p) * conj (z (sixOffsets n p))) = 0 := by
  classical
  have hrow := congrArg (fun M : Matrix (Cycle n) (Cycle n) ℂ => M k 0)
    (Unitary.mul_star_self_of_mem hu)
  have hfull : (∑ j : Cycle n, z (k - j) * conj (z (0 - j))) = 0 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.circulant_apply, hk] using hrow
  -- Reindex by negation and restrict the second factor to the six occupied offsets.
  calc
    _ = ∑ j ∈ Finset.univ.map (sixOffsets n), z (k + j) * conj (z j) :=
      (Finset.sum_map Finset.univ (sixOffsets n) (fun j => z (k + j) * conj (z j))).symm
    _ = ∑ j : Cycle n, z (k + j) * conj (z j) := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      rw [hz j (by simpa using hj), map_zero, mul_zero]
    _ = 0 := by
      rw [← hfull]
      exact Fintype.sum_equiv (Equiv.neg (Cycle n)) _ _ (by intro j; simp)

private theorem sector_sparse (a b c : ℂ) (h₁ : b * conj a + c * conj b = 0)
    (h₂ : c * conj a = 0) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) := by
  have hconj (x : ℂ) (hx : conj x = 0) : x = 0 := by
    simpa using congrArg conj hx
  rcases mul_eq_zero.mp h₂ with hc | ha
  · rw [hc, zero_mul, add_zero] at h₁
    rcases mul_eq_zero.mp h₁ with hb | ha
    · exact Or.inr (Or.inr ⟨hb, hc⟩)
    · exact Or.inr (Or.inl ⟨hconj a ha, hc⟩)
  · have ha' := hconj a ha
    rw [ha, mul_zero, zero_add] at h₁
    rcases mul_eq_zero.mp h₁ with hc | hb
    · exact Or.inr (Or.inl ⟨ha', hc⟩)
    · exact Or.inl ⟨ha', hconj b hb⟩

private theorem no_six_offset_unitary (n : ℕ) (z : Cycle n → ℂ)
    (hz : ∀ k, (¬ ∃ p, sixOffsets n p = k) → z k = 0)
    (h₀ : z (offset n false 0) ≠ 0) (h₁ : z (offset n false 1) ≠ 0)
    (h₂ : z (offset n false 2) ≠ 0) :
    Matrix.circulant z ∉ Matrix.unitaryGroup (Cycle n) ℂ := by
  intro hu
  have houtside (b : Bool) (i : ℕ) (hi : 3 ≤ i) (hi' : i < 5) : z (offset n b i) = 0 := by
    apply hz
    rintro ⟨⟨a, j⟩, hj⟩
    have he := (offset_eq n (i := j.val) (j := i) (a := a) (b := b)
      (by have := j.isLt; omega) hi').mp hj
    have := j.isLt
    omega
  have hnonzero (b : Bool) (i : ℕ) (hi : 0 < i) (hi' : i < 5) : offset n b i ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [offset_val n b hi'] at hv
    cases b <;> simp at hv
    omega
  have h3 (b : Bool) := houtside b 3 (by decide) (by decide)
  have h4 (b : Bool) := houtside b 4 (by decide) (by decide)
  have even₁ := lag_sum n z hz hu (offset n false 1) (hnonzero false 1 (by decide) (by decide))
  have odd₁ := lag_sum n z hz hu (offset n true 1) (hnonzero true 1 (by decide) (by decide))
  have even₂ := lag_sum n z hz hu (offset n false 2) (hnonzero false 2 (by decide) (by decide))
  have odd₂ := lag_sum n z hz hu (offset n true 2) (hnonzero true 2 (by decide) (by decide))
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ,
    Fin.sum_univ_zero, sixOffsets_apply, offset_add, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, h3, h4, zero_mul, add_zero]
    at even₁ odd₁ even₂ odd₂
  let a := z (offset n false 0)
  let b := z (offset n false 1)
  let c := z (offset n false 2)
  let A := z (offset n true 0)
  let B := z (offset n true 1)
  let C := z (offset n true 2)
  change B * conj A + C * conj B + (b * conj a + c * conj b) = 0 at even₁
  change b * conj A + c * conj B + (B * conj a + C * conj b) = 0 at odd₁
  change C * conj A + c * conj a = 0 at even₂
  change c * conj A + C * conj a = 0 at odd₂
  -- Adding and subtracting the paired lags gives the equations in the two half-turn sectors.
  have plus := sector_sparse (a + A) (b + B) (c + C)
    (by simp only [map_add]; linear_combination even₁ + odd₁)
    (by simp only [map_add]; linear_combination even₂ + odd₂)
  have minus := sector_sparse (a - A) (b - B) (c - C)
    (by simp only [map_sub]; linear_combination even₁ - odd₁)
    (by simp only [map_sub]; linear_combination even₂ - odd₂)
  have shared {x y : ℂ} (hp : x + y = 0) (hm : x - y = 0) : x = 0 := by
    linear_combination (hp + hm) / 2
  rcases plus with ⟨pa, pb⟩ | ⟨pa, pc⟩ | ⟨pb, pc⟩ <;>
    rcases minus with ⟨ma, mb⟩ | ⟨ma, mc⟩ | ⟨mb, mc⟩ <;>
    first | exact h₀ (shared pa ma) | exact h₁ (shared pb mb) | exact h₂ (shared pc mc)

private def pulse {R : Type*} [Zero R] {n : ℕ} (k : Cycle n) (x : R) :
    Matrix (Cycle n) (Cycle n) R :=
  Matrix.circulant (Pi.single k x)

private theorem pulse_mul {R : Type*} [Semiring R] {n : ℕ} (a b : Cycle n) (x y : R) :
    pulse a x * pulse b y = pulse (a + b) (x * y) := by
  rw [pulse, pulse, Matrix.Fin.circulant_mul]
  congr 1
  funext k
  rw [Matrix.mulVec_single]
  change (Pi.single a x : Cycle n → R) (k - b) * y =
    (Pi.single (a + b) (x * y) : Cycle n → R) k
  simp only [Pi.single_apply, sub_eq_iff_eq_add]
  split_ifs <;> simp_all

private theorem pulse_star {n : ℕ} (a : Cycle n) (x : ℂ) :
    star (pulse a x) = pulse (-a) (conj x) := by
  apply Matrix.ext
  intro i j
  simp only [pulse, Matrix.star_apply, Matrix.circulant_apply, Pi.single_apply]
  have he : j - i = a ↔ i - j = -a := by rw [← neg_sub j i, neg_inj]
  simp only [he]
  split_ifs <;> simp

private theorem offset_zero (n : ℕ) : offset n false 0 = 0 := by simp [offset]

private theorem half_turn (n : ℕ) : -offset n true 0 = offset n true 0 := by
  rw [neg_eq_iff_add_eq_zero, offset_add]
  exact offset_zero n

private def projector (n : ℕ) (x : ℂ) : Matrix (Cycle n) (Cycle n) ℂ :=
  pulse (offset n false 0) (1 / 2) + pulse (offset n true 0) x

private theorem projector_star (n : ℕ) (x : ℂ) (hx : conj x = x) :
    star (projector n x) = projector n x := by
  simp [projector, pulse_star, half_turn, offset_zero, hx, map_ofNat]

private theorem projector_mul (n : ℕ) (x y : ℂ) :
    projector n x * projector n y =
      pulse (offset n false 0) (1 / 4 + x * y) + pulse (offset n true 0) ((x + y) / 2) := by
  simp only [projector, add_mul, mul_add, pulse_mul, offset_add]
  apply Matrix.ext
  intro i j
  simp only [pulse, Matrix.add_apply, Matrix.circulant_apply, Pi.single_apply]
  change ((if i - j = offset n false 0 then 1 / 2 * (1 / 2) else 0) +
      (if i - j = offset n true 0 then x * (1 / 2) else 0)) +
      ((if i - j = offset n true 0 then 1 / 2 * y else 0) +
      (if i - j = offset n false 0 then x * y else 0)) = _
  split_ifs <;> ring

private def factorCoeffs (n : ℕ) : Cycle n → ℂ :=
  Pi.single (offset n false 0) (1 / 2) + Pi.single (offset n true 0) (1 / 2) +
    (Pi.single (offset n false 1) (1 / 2) + Pi.single (offset n true 1) (-(1 / 2)))

private theorem factor_unitary (n : ℕ) :
    Matrix.circulant (factorCoeffs n) ∈ Matrix.unitaryGroup (Cycle n) ℂ := by
  let p := projector n (1 / 2)
  let q := projector n (-(1 / 2))
  let S := pulse (offset n false 1) (1 : ℂ)
  have hfactor : Matrix.circulant (factorCoeffs n) = p + S * q := by
    simp [p, q, S, factorCoeffs, Matrix.circulant_add, projector, mul_add,
      pulse_mul, offset_add]
    rfl
  have hp : star p = p := projector_star n _ (by simp [map_ofNat])
  have hq : star q = q := projector_star n _ (by simp [map_ofNat])
  have hpq : p * q = 0 := by simp [p, q, projector_mul, pulse]; norm_num
  have hqp : q * p = 0 := by simp [p, q, projector_mul, pulse]; norm_num
  have hpp : p * p = p := by
    rw [show p * p = projector n (1 / 2) * projector n (1 / 2) from rfl, projector_mul]
    unfold p projector
    congr 1 <;> congr 1 <;> ring
  have hqq : q * q = q := by
    rw [show q * q = projector n (-(1 / 2)) * projector n (-(1 / 2)) from rfl, projector_mul]
    unfold q projector
    congr 1 <;> congr 1 <;> ring
  have hS : S * star S = 1 := by
    rw [show S = pulse (offset n false 1) (1 : ℂ) from rfl, pulse_star, pulse_mul,
      add_neg_cancel, map_one, mul_one]
    exact Matrix.circulant_single_one ℂ (Cycle n)
  have hcomm : S * q = q * S := by
    simp [S, q, projector, mul_add, add_mul, pulse_mul, add_comm]
  have hsum : p + q = 1 := by
    apply Matrix.ext
    intro i j
    simp only [p, q, projector, pulse, Matrix.add_apply, Matrix.circulant_apply,
      Pi.single_apply, Matrix.one_apply, offset_zero, sub_eq_zero, eq_comm]
    split_ifs <;> norm_num
  rw [Matrix.mem_unitaryGroup_iff, hfactor, star_add, star_mul, hp, hq]
  calc
    _ = p * p + (p * q) * star S + S * (q * p) + (S * (q * q)) * star S := by
      noncomm_ring
    _ = 1 := by rw [hpp, hpq, hqp, hqq, zero_mul, mul_zero, add_zero, add_zero,
      hcomm, mul_assoc, hS, mul_one, hsum]

private def factor (n : ℕ) : Matrix (Cycle n) (Cycle n) ℝ :=
  pulse (offset n false 0) (1 / 4) + pulse (offset n true 0) (1 / 4) +
    (pulse (offset n false 1) (1 / 4) + pulse (offset n true 1) (1 / 4))

private theorem factor_admitted (n : ℕ) : HasCirculantLift (factor n) := by
  refine ⟨factorCoeffs n, factor_unitary n, Matrix.ext fun i j => ?_⟩
  simp only [factor, pulse, Matrix.add_apply, Matrix.circulant_apply, Pi.single_apply,
    RHLinalg.normSqMatrix, Matrix.of_apply, factorCoeffs, Pi.add_apply]
  by_cases h₀ : i - j = offset n false 0
  · norm_num [h₀, offset_eq, Complex.norm_div]
  by_cases h₁ : i - j = offset n true 0
  · norm_num [h₁, offset_eq, Complex.norm_div]
  by_cases h₂ : i - j = offset n false 1
  · norm_num [h₂, offset_eq, Complex.norm_div]
  by_cases h₃ : i - j = offset n true 1
  · norm_num [h₃, offset_eq, Complex.norm_div]
  simp [h₀, h₁, h₂, h₃]

private def squareCoeffs (n : ℕ) : Cycle n → ℝ :=
  Pi.single (offset n false 0) (1 / 8) + Pi.single (offset n true 0) (1 / 8) +
    (Pi.single (offset n false 1) (1 / 4) + Pi.single (offset n true 1) (1 / 4)) +
    (Pi.single (offset n false 2) (1 / 8) + Pi.single (offset n true 2) (1 / 8))

private theorem factor_square (n : ℕ) :
    factor n * factor n = Matrix.circulant (squareCoeffs n) := by
  simp only [factor, add_mul, mul_add, pulse_mul, offset_add]
  apply Matrix.ext
  intro i j
  have single (a k : Cycle n) (x : ℝ) :
      (Pi.single a x : Cycle n → ℝ) k = (if k = a then 1 else 0) * x := by
    by_cases h : k = a <;> simp [h]
  simp only [pulse, Matrix.add_apply, Matrix.circulant_apply,
    squareCoeffs, Pi.add_apply, single, Nat.reduceAdd,
    show xor false false = false from rfl, show xor false true = true from rfl,
    show xor true false = true from rfl, show xor true true = false from rfl]
  ring

private theorem square_not_admitted (n : ℕ) : ¬ HasCirculantLift (factor n * factor n) := by
  rintro ⟨z, hu, h⟩
  rw [factor_square] at h
  have hnorm (k : Cycle n) : squareCoeffs n k = ‖z k‖ ^ 2 := by
    simpa [RHLinalg.normSqMatrix] using
      congrArg (fun M : Matrix (Cycle n) (Cycle n) ℝ => M k 0) h
  have hz (k : Cycle n) (hk : ¬ ∃ p, sixOffsets n p = k) : z k = 0 := by
    have hoff (b : Bool) (i : Fin 3) : k ≠ offset n b i.val :=
      fun h => hk ⟨(b, i), h.symm⟩
    have h₀ : k ≠ offset n false 0 := hoff false 0
    have h₁ : k ≠ offset n true 0 := hoff true 0
    have h₂ : k ≠ offset n false 1 := hoff false 1
    have h₃ : k ≠ offset n true 1 := hoff true 1
    have h₄ : k ≠ offset n false 2 := hoff false 2
    have h₅ : k ≠ offset n true 2 := hoff true 2
    have hzero : squareCoeffs n k = 0 := by
      simp [squareCoeffs, h₀, h₁, h₂, h₃, h₄, h₅]
    simpa [hzero, eq_comm] using hnorm k
  have h₀ : z (offset n false 0) ≠ 0 := by
    intro he
    have ht := hnorm (offset n false 0)
    norm_num [he, squareCoeffs, Pi.single_apply, offset_eq] at ht
  have h₁ : z (offset n false 1) ≠ 0 := by
    intro he
    have ht := hnorm (offset n false 1)
    norm_num [he, squareCoeffs, Pi.single_apply, offset_eq] at ht
  have h₂ : z (offset n false 2) ≠ 0 := by
    intro he
    have ht := hnorm (offset n false 2)
    norm_num [he, squareCoeffs, Pi.single_apply, offset_eq] at ht
  exact no_six_offset_unitary n z hz h₀ h₁ h₂ hu

private theorem square_counterexample (n : ℕ) :
    ∃ B : Matrix (Cycle n) (Cycle n) ℝ,
      HasCirculantLift B ∧ ¬ HasCirculantLift (B * B) :=
  ⟨factor n, factor_admitted n, square_not_admitted n⟩

theorem result : ¬ claim := by
  intro h
  obtain ⟨B, hB, hBB⟩ := square_counterexample 0
  exact hBB ((h 10 (by decide)).2 B B hB hB)

end D5.S3.Quantum.Matrix.Unistochastic.DoublyCirculantMonoid
