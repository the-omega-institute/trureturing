/- GID: D5/S3/Quantum/Analysis/NullConeGravity/SharpCutoffMediator
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/SharpCutoffMediator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single omitted Laurent cosine mode contributes to the sharp cutoff pairing. -/

module

public import D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.SharpCutoffMediator

open scoped BigOperators
open LaurentPolynomial
open WeightedFrozenJacobi (Laurent euler)

/-- The Laurent cosine of a nonnegative integer frequency. -/
noncomputable def cosine (n : ℕ) : Laurent :=
  ((1 : ℂ) / 2) • (T (n : ℤ) + T (-(n : ℤ)))

private theorem euler_coeff (f : Laurent) (j : ℤ) :
    (euler f).coeff j = (j : ℂ) * f.coeff j := rfl

private theorem euler_cosine (n : ℕ) :
    euler (cosine n) =
      ((n : ℂ) / 2) • ((T (n : ℤ) : Laurent) + (-1 : ℂ) • T (-(n : ℤ))) := by
  apply LaurentPolynomial.ext
  intro j
  simp only [cosine, euler_coeff, AddMonoidAlgebra.coeff_smul_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_eq_mul, T_apply]
  by_cases hp : (n : ℤ) = j
  · subst j
    by_cases hn : n = 0
    · subst n
      norm_num
    · have hm : -(n : ℤ) ≠ (n : ℤ) := by omega
      simp [hm]
      ring
  · by_cases hm : -(n : ℤ) = j
    · subst j
      simp [hp]
      ring
    · simp [hp, hm]

/-- The outgoing frequency is the only one that can carry the constant term.
The two sign triples contribute the displayed two coefficients. -/
private theorem signed_overlap (R i n k : ℕ) (a b : ℂ)
    (hi : 0 < i) (hn : 0 < n) (hiR : i ≤ R) (hnR : n ≤ R) (hRk : R < k) :
    (cosine i * ((T (n : ℤ) : Laurent) + a • T (-(n : ℤ))) *
      ((T (k : ℤ) : Laurent) + b • T (-(k : ℤ)))).coeff 0 =
      if k = i + n then (a + b) / 2 else 0 := by
  by_cases hk : k = i + n
  · simp (disch := omega) only [cosine, smul_mul_assoc, mul_add, add_mul,
      mul_smul_comm, smul_smul, ← T_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, T_apply,
      ite_eq_left, ite_eq_right]
    ring
  · simp (disch := omega) only [cosine, smul_mul_assoc, mul_add, add_mul,
      mul_smul_comm, smul_smul, ← T_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, T_apply,
      ite_eq_right]
    ring

/-- The absolute-frequency cutoff leaves just the outgoing sum in the triple cosine. -/
private theorem cosine_overlap (R i n k : ℕ)
    (hi : 0 < i) (hn : 0 < n) (hiR : i ≤ R) (hnR : n ≤ R) (hRk : R < k) :
    (cosine i * cosine n * cosine k).coeff 0 =
      if k = i + n then (1 : ℂ) / 4 else 0 := by
  have hs := signed_overlap R i n k 1 1 hi hn hiR hnR hRk
  simp only [one_smul] at hs
  unfold cosine at ⊢
  simp only [mul_smul_comm, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at ⊢
  unfold cosine at hs
  simp only [smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hs
  by_cases hk : k = i + n
  · simp only [hk, ite_true] at hs ⊢
    linear_combination ((1 : ℂ) / 4) * hs
  · simp only [hk, ite_false] at hs ⊢
    linear_combination ((1 : ℂ) / 4) * hs

/-- Euler differentiation changes the surviving overlap by the signed frequency product. -/
private theorem differentiated_cosine_overlap (R i n k : ℕ)
    (hi : 0 < i) (hn : 0 < n) (hiR : i ≤ R) (hnR : n ≤ R) (hRk : R < k) :
    -(cosine i * euler (cosine n) * euler (cosine k)).coeff 0 =
      if k = i + n then (n : ℂ) * (k : ℂ) / 4 else 0 := by
  have hs := signed_overlap R i n k (-1) (-1) hi hn hiR hnR hRk
  simp only [euler_cosine, mul_smul_comm, smul_mul_assoc,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases hk : k = i + n
  · simp only [hk, ite_true] at hs ⊢
    linear_combination -((n : ℂ) * ((i + n : ℕ) : ℂ) / 4) * hs
  · simp only [hk, ite_false] at hs ⊢
    linear_combination -((n : ℂ) * (k : ℂ) / 4) * hs


noncomputable def cosineOverlap (i n k : ℕ) : ℂ :=
  (cosine i * cosine n * cosine k).coeff 0

noncomputable def derivativeOverlap (i n k : ℕ) : ℂ :=
  -(cosine i * euler (cosine n) * euler (cosine k)).coeff 0

private noncomputable def edgePosition (mass gradient : ℂ) (test mode discarded : ℕ) : ℂ :=
  if discarded = test + mode then
    (mass + gradient * (mode : ℂ) * (discarded : ℂ)) / 4 else 0

private noncomputable def edgeMomentum (kinetic : ℂ) (test mode discarded : ℕ) : ℂ :=
  if discarded = test + mode then kinetic / 4 else 0

private theorem sum_isolated_pair
    (R i j : ℕ) (hi : 0 < i) (hij : i < j) (hj : j ≤ R)
    (mass gradient kinetic : ℂ) :
    (∑ k ∈ Finset.Ioc R (2 * R),
      (edgePosition mass gradient i R k * edgeMomentum kinetic j (R + i - j) k -
       edgeMomentum kinetic i (R + i - j) k * edgePosition mass gradient j R k)) =
      (mass + gradient * (R : ℂ) * ((R + i : ℕ) : ℂ)) * kinetic / 16 := by
  classical
  have hmatch : j + (R + i - j) = R + i := by omega
  have hdisjoint : i + (R + i - j) ≠ j + R := by omega
  have hmem : R + i ∈ Finset.Ioc R (2 * R) := by
    simp only [Finset.mem_Ioc]
    omega
  let result := (mass + gradient * (R : ℂ) * ((R + i : ℕ) : ℂ)) * kinetic / 16
  calc
    _ = ∑ k ∈ Finset.Ioc R (2 * R), if k = R + i then result else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      have hz : edgeMomentum kinetic i (R + i - j) k *
          edgePosition mass gradient j R k = 0 := by
        by_cases h : k = i + (R + i - j)
        · subst k
          simp [edgeMomentum, edgePosition, hdisjoint]
        · simp [edgeMomentum, h]
      rw [hz, sub_zero]
      by_cases hk : k = R + i
      · subst k
        simp only [edgePosition, edgeMomentum, hmatch,
          Nat.add_comm i R, ite_true, result]
        ring
      · have hk' : k ≠ i + R := by omega
        simp [edgePosition, edgeMomentum, hmatch, hk, hk']
    _ = result := by simp [hmem]

/-- The gradient and mass overlaps of a position variation in the discarded mode. -/
noncomputable def positionOverlap (mass gradient : ℂ) (test mode discarded : ℕ) : ℂ :=
  mass * cosineOverlap test mode discarded + gradient * derivativeOverlap test mode discarded

/-- The kinetic overlap of a momentum variation in the discarded mode. -/
noncomputable def momentumOverlap (kinetic : ℂ) (test mode discarded : ℕ) : ℂ :=
  kinetic * cosineOverlap test mode discarded

/-- Sum the two canonical pairings over the discarded positive frequencies. -/
noncomputable def omittedPairing (mass : ℂ) (R i j : ℕ) (gradient kinetic : ℂ) : ℂ :=
  ∑ k ∈ Finset.Ioc R (2 * R),
    (positionOverlap mass gradient i R k * momentumOverlap kinetic j (R + i - j) k -
     momentumOverlap kinetic i (R + i - j) k * positionOverlap mass gradient j R k)

private theorem position_edge (R i n k : ℕ) (hi : 0 < i) (hn : 0 < n)
    (hiR : i ≤ R) (hnR : n ≤ R) (hRk : R < k) (mass gradient : ℂ) :
    positionOverlap mass gradient i n k = edgePosition mass gradient i n k := by
  rw [positionOverlap, cosineOverlap, derivativeOverlap, cosine_overlap R i n k hi hn hiR hnR hRk,
    differentiated_cosine_overlap R i n k hi hn hiR hnR hRk]
  unfold edgePosition
  split <;> ring

private theorem momentum_edge (R i n k : ℕ) (hi : 0 < i) (hn : 0 < n)
    (hiR : i ≤ R) (hnR : n ≤ R) (hRk : R < k) (kinetic : ℂ) :
    momentumOverlap kinetic i n k = edgeMomentum kinetic i n k := by
  rw [momentumOverlap, cosineOverlap, cosine_overlap R i n k hi hn hiR hnR hRk]
  unfold edgeMomentum
  split <;> ring

/-- The only surviving discarded overlap is at cutoff plus the first test frequency.
The formula is for the actual Laurent overlaps, with the normalization of the cosine
basis and the two physical amplitudes factored out. -/
theorem sharp_cutoff_mediator :
    let readout := omittedPairing
    ∀ (mass : ℂ) (R i j : ℕ) (gradient kinetic : ℂ),
      0 < i → i < j → j ≤ R →
      readout mass R i j gradient kinetic =
        (mass + gradient * (R : ℂ) * ((R + i : ℕ) : ℂ)) * kinetic / 16 := by
  dsimp only
  intro mass R i j gradient kinetic hi hij hj
  have hpos : 0 < R + i - j := by omega
  have hle : R + i - j ≤ R := by omega
  unfold omittedPairing
  rw [← sum_isolated_pair R i j hi hij hj mass gradient kinetic]
  apply Finset.sum_congr rfl
  intro k hk
  have hRk := (Finset.mem_Ioc.mp hk).1
  rw [position_edge R i R k hi (by omega) (by omega) le_rfl hRk,
    momentum_edge R j (R + i - j) k (by omega) hpos hj hle hRk,
    momentum_edge R i (R + i - j) k hi hpos (by omega) hle hRk,
    position_edge R j R k (by omega) (by omega) hj le_rfl hRk]

end D5.S3.Quantum.Analysis.NullConeGravity.SharpCutoffMediator
