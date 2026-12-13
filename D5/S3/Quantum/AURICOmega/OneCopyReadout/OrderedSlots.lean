/- GID: D5/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/OneCopyReadout/OrderedSlots
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Readout of pure probes and characterization of stochastic ordered columns. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.OneCopyReadout.KrausPurity

namespace D5.S3.Quantum.AURICOmega.OneCopyReadout

open private matrixPurity matrixPurity_pos from D5.S3.Quantum.AURICOmega.OneCopyReadout.KrausPurity


namespace OrderedSlots
open scoped BigOperators ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

private noncomputable def packet (S : Finset I) : I → ℂ :=
  fun i => if i ∈ S then 1 else 0

private noncomputable def probe (S : Finset I) : Matrix I I ℂ :=
  ((S.card : ℂ)⁻¹) • Matrix.vecMulVec (packet S) (star (packet S))

private theorem probe_entry (S : Finset I) (i j : I) :
    probe S i j = if i ∈ S ∧ j ∈ S then (S.card : ℂ)⁻¹ else 0 := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [probe, packet, Matrix.vecMulVec_apply, hi, hj, Pi.star_apply]

private theorem filtered_univ (S : Finset I) : Finset.univ.filter (· ∈ S) = S := by
  ext i
  simp

theorem probe_density (S : Finset I) (hne : S.Nonempty) :
    (probe S).PosSemidef ∧ (probe S).trace = 1 := by
  have card_nonzero : (S.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  constructor
  · apply (Matrix.posSemidef_vecMulVec_self_star (packet S)).smul
    have hc : (S.card : ℂ) = ((S.card : ℝ) : ℂ) := by norm_cast
    rw [hc, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (by positivity))
  · simp only [Matrix.trace, Matrix.diag, probe_entry, and_self, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, filtered_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ card_nonzero

/-- The normalized ordered-slot probability of a uniform pure probe is uniform
on the square of its support. -/
theorem probe_probabilities (S : Finset I) (hne : S.Nonempty) (i j : I) :
    Complex.normSq (probe S i j) / (∑ a, ∑ b, Complex.normSq (probe S a b)) =
      if i ∈ S ∧ j ∈ S then (S.card : ℝ)⁻¹ ^ 2 else 0 := by
  let n : ℝ := S.card
  have n_ne : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast hne.card_ne_zero
  have mass (a b : I) :
      Complex.normSq (probe S a b) = if a ∈ S ∧ b ∈ S then n⁻¹ ^ 2 else 0 := by
    rw [probe_entry]
    by_cases both : a ∈ S ∧ b ∈ S
    · rw [if_pos both, if_pos both, show (S.card : ℂ) = (n : ℂ) by norm_cast,
        ← Complex.ofReal_inv, Complex.normSq_ofReal, pow_two]
    · simp [both]
  have row (a : I) : (∑ b, Complex.normSq (probe S a b)) =
      if a ∈ S then n * n⁻¹ ^ 2 else 0 := by
    simp only [mass]
    by_cases h : a ∈ S
    · simp [h, Finset.sum_ite, filtered_univ, Finset.sum_const, nsmul_eq_mul, n]
    · simp [h]
  have matrixPurity : (∑ a, ∑ b, Complex.normSq (probe S a b)) = 1 := by
    simp only [row, Finset.sum_ite, filtered_univ, Finset.sum_const, Finset.sum_const_zero,
      mul_zero, add_zero, nsmul_eq_mul]
    change n * (n * n⁻¹^2) = 1
    field_simp
  rw [matrixPurity, div_one, mass]

end OrderedSlots

open scoped BigOperators
namespace SymmetricSlots

variable {I : Type*} [Fintype I]

private theorem sum_swap (f : I → I → ℝ) :
    (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j :=
  Finset.sum_comm

/-- Diagonal columns and reversed-pair column sums determine a stochastic row
on the entire subspace of symmetric ordered-slot readouts. -/
theorem symmetric_slot_rows_agree (a b w : I → I → ℝ)
    (diagonal : ∀ i, a i i = b i i)
    (pairs : ∀ i j, i ≠ j → a i j + a j i = b i j + b j i)
    (symm : ∀ i j, w i j = w j i) :
    (∑ i, ∑ j, a i j * w i j) = (∑ i, ∑ j, b i j * w i j) := by
  have coeff (i j : I) : a i j + a j i = b i j + b j i := by
    by_cases eq : i = j
    · subst j
      rw [diagonal]
    · exact pairs _ _ eq
  have swapped (c : I → I → ℝ) :
      (∑ i, ∑ j, c j i * w i j) = (∑ i, ∑ j, c i j * w i j) := by
    calc
      _ = ∑ i, ∑ j, c j i * w j i := by
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by rw [symm i j]
      _ = _ := sum_swap _
  have joint :
      (∑ i, ∑ j, a i j * w i j) + (∑ i, ∑ j, a j i * w i j) =
      (∑ i, ∑ j, b i j * w i j) + (∑ i, ∑ j, b j i * w i j) := by
    simp only [← Finset.sum_add_distrib, ← add_mul]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [coeff i j]
  rw [swapped a, swapped b] at joint
  linarith

/-- The exact probe laws from a basis state and two-label equal superposition
force the same diagonal and reversed-pair columns. -/
theorem symmetric_slot_coefficients_from_probes (a b : I → I → ℝ)
    (basis : ∀ i, a i i = b i i)
    (superposition : ∀ i j, i ≠ j →
      (a i i + a i j + a j i + a j j) / 4 =
        (b i i + b i j + b j i + b j j) / 4) :
    (∀ i, a i i = b i i) ∧ (∀ i j, i ≠ j → a i j + a j i = b i j + b j i) := by
  refine ⟨basis, fun i j different => ?_⟩
  linarith only [basis i, basis j, superposition i j different]

end SymmetricSlots

namespace OrderedSlots
open scoped BigOperators ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

private noncomputable def slots (X : Matrix I I ℂ) (a b : I) : ℝ :=
  Complex.normSq (X a b) / matrixPurity X

private noncomputable def weighted (K : I → I → ℝ) (X : Matrix I I ℂ) : ℝ :=
  ∑ a, ∑ b, K a b * slots X a b

private theorem slots_symmetric (X : Matrix I I ℂ) (hermitian : X.IsHermitian) (a b : I) :
    slots X a b = slots X b a := by
  have h := congrArg (fun (Y : Matrix I I ℂ) => Y a b) hermitian
  change star (X b a) = X a b at h
  simp [slots, ← h, Complex.normSq_conj]

private theorem weighted_probe (K : I → I → ℝ) (S : Finset I) (nonempty : S.Nonempty) :
    weighted K (probe S) =
      (∑ a ∈ S, ∑ b ∈ S, K a b) * ((S.card : ℝ)⁻¹ ^ 2) := by
  unfold weighted slots matrixPurity
  simp_rw [probe_probabilities S nonempty, mul_ite, mul_zero]
  have row (a : I) :
      (∑ b, if a ∈ S ∧ b ∈ S then K a b * ((S.card : ℝ)⁻¹ ^ 2) else 0) =
        if a ∈ S then (∑ b ∈ S, K a b) * ((S.card : ℝ)⁻¹ ^ 2) else 0 := by
    by_cases ha : a ∈ S
    · simp [ha, Finset.sum_ite, filtered_univ, Finset.sum_mul]
    · simp [ha]
  simp only [row, Finset.sum_ite, filtered_univ, Finset.sum_const_zero, add_zero, Finset.sum_mul]

/-- Two slot rows have identical readout on every state exactly when they
agree on each diagonal column and the sum of each reverse pair of columns. -/
theorem rows_agree_iff (K L : I → I → ℝ) :
    (∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 → weighted K X = weighted L X) ↔
      (∀ a, K a a = L a a) ∧ (∀ a b, a ≠ b → K a b + K b a = L a b + L b a) := by
  constructor
  · intro agree
    apply SymmetricSlots.symmetric_slot_coefficients_from_probes
    · intro a
      have present : ({a} : Finset I).Nonempty := ⟨a, by simp⟩
      obtain ⟨pos, trace⟩ := probe_density {a} present
      have h := agree (probe {a}) pos trace
      rw [weighted_probe K _ present, weighted_probe L _ present] at h
      simpa using h
    · intro a b ne
      have present : ({a,b} : Finset I).Nonempty := ⟨a, by simp⟩
      obtain ⟨pos, trace⟩ := probe_density {a,b} present
      have h := agree (probe {a,b}) pos trace
      rw [weighted_probe K _ present, weighted_probe L _ present] at h
      simpa [Finset.sum_pair ne, Finset.card_pair ne, add_assoc, div_eq_mul_inv, pow_two] using h
  · rintro ⟨diagonal, pairs⟩ X pos _
    exact SymmetricSlots.symmetric_slot_rows_agree K L (slots X)
      diagonal pairs (slots_symmetric X pos.isHermitian)

variable {O : Type*} [Fintype O] [DecidableEq O]

private def probabilityColumns (K : O → I → I → ℝ) : Prop :=
  (∀ o a b, 0 ≤ K o a b) ∧ ∀ a b, ∑ o, K o a b = 1

/-- A column-stochastic matrix agrees with a constant slot reading exactly
when every diagonal column is the reading and every reverse pair sums to twice it. -/
theorem constant_column_conditions (K : O → I → I → ℝ) (v : O → ℝ)
    (probability : ∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 →
      ∑ a, ∑ b, slots X a b = 1) :
    (∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 → ∀ o, weighted (K o) X = v o) ↔
      (∀ o a, K o a a = v o) ∧ (∀ o a b, a ≠ b → K o a b + K o b a = 2 * v o) := by
  have fixed (o : O) (X : Matrix I I ℂ) (pos : X.PosSemidef) (trace : X.trace = 1) :
      weighted (fun _ _ => v o) X = v o := by
    simp only [weighted, ← Finset.mul_sum, probability X pos trace, mul_one]
  have pointwise (o : O) := rows_agree_iff (K o) (fun _ _ => v o)
  constructor
  · intro realizes
    have each (o : O) := (pointwise o).mp (fun X pos trace =>
      (realizes X pos trace o).trans (fixed o X pos trace).symm)
    exact ⟨fun o a => (each o).1 a, fun o a b h => by simpa [two_mul] using (each o).2 a b h⟩
  · rintro ⟨diags, pairs⟩ X pos trace o
    refine ((pointwise o).mpr ⟨diags o, fun a b h => ?_⟩ X pos trace).trans
      (fixed o X pos trace)
    simpa [two_mul] using pairs o a b h

private def identityColumn (o : I × I) (a b : I) : ℝ :=
  if o = (a,b) then 1 else 0

private theorem identity_reads (o : I × I) (X : Matrix I I ℂ) :
    weighted (identityColumn o) X = slots X o.1 o.2 := by
  classical
  obtain ⟨i,j⟩ := o
  unfold weighted identityColumn
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have ne : (i,j) ≠ (i,k) := fun eq => hk (congrArg Prod.snd eq).symm
      simp [ne]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    have ne : (i,j) ≠ (k,l) := fun eq => hk (congrArg Prod.fst eq).symm
    simp [ne]
  · simp

/-- After undoing the monomial permutation, every diagonal slot is fixed.
For each reverse pair the two columns are supported on that pair and form
one symmetric two-by-two stochastic block. -/
theorem identity_column_conditions (K : I × I → I → I → ℝ)
    (probability : probabilityColumns K) :
    (∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 → ∀ o,
      weighted (K o) X = slots X o.1 o.2) ↔
      (∀ o a, K o a a = identityColumn o a a) ∧
      (∀ a b, a ≠ b → ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧
        K (a,b) a b = t ∧ K (a,b) b a = 1-t ∧
        K (b,a) a b = 1-t ∧ K (b,a) b a = t ∧
        ∀ o, o ≠ (a,b) → o ≠ (b,a) → K o a b = 0 ∧ K o b a = 0) := by
  have pointwise (o : I × I) := rows_agree_iff (K o) (identityColumn o)
  constructor
  · intro realizes
    have each (o : I × I) := (pointwise o).mp (fun X pos trace =>
      (realizes X pos trace o).trans (identity_reads o X).symm)
    refine ⟨fun o a => (each o).1 a, fun a b different => ?_⟩
    have distinct : (a,b) ≠ (b,a) := fun h => different (congrArg Prod.fst h)
    have forward := (each (a,b)).2 a b different
    have backward := (each (b,a)).2 a b different
    simp [identityColumn, distinct, Ne.symm distinct] at forward backward
    have outside (o : I × I) (first : o ≠ (a,b)) (second : o ≠ (b,a)) :
        K o a b = 0 ∧ K o b a = 0 := by
      have pair := (each o).2 a b different
      simp [identityColumn, first, second] at pair
      have one := probability.1 o a b
      have two := probability.1 o b a
      exact ⟨by linarith, by linarith⟩
    have total := probability.2 a b
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => o = (a,b) ∨ o = (b,a))] at total
    have keep : (Finset.univ.filter (fun o : I × I => o = (a,b) ∨ o = (b,a))) = {(a,b),(b,a)} := by
      ext o; simp
    have zero_outside :
        (∑ o ∈ Finset.univ.filter (fun o : I × I => ¬ (o = (a,b) ∨ o = (b,a))), K o a b) = 0 := by
      apply Finset.sum_eq_zero
      intro o ho
      have h := (Finset.mem_filter.mp ho).2
      exact (outside o (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))).1
    rw [keep, Finset.sum_pair distinct, zero_outside, add_zero] at total
    refine ⟨K (a,b) a b, ⟨probability.1 _ _ _, ?_⟩, rfl, ?_, ?_, ?_, outside⟩
    · have h := probability.1 (b,a) a b
      linarith
    · linarith only [forward]
    · linarith only [total]
    · linarith only [backward, total]
  · rintro ⟨diagonal, blocks⟩ X pos trace o
    refine ((pointwise o).mpr ⟨diagonal o, ?_⟩ X pos trace).trans (identity_reads o X)
    intro a b different
    obtain ⟨t, _, aa, ab, ba, bb, outside⟩ := blocks a b different
    by_cases first : o = (a,b)
    · subst o
      simp [identityColumn, different, aa, ab]
    by_cases second : o = (b,a)
    · subst o
      simp [identityColumn, different, first, ba, bb]
    simp [identityColumn, first, second, (outside o first second).1, (outside o first second).2]

end OrderedSlots

namespace OrderedSlots
open scoped BigOperators ComplexConjugate ComplexOrder Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The sum of the ordered squared magnitudes is the Hermitian matrixPurity. -/
theorem purity_eq_trace_square (X : Matrix I I ℂ) (h : X.IsHermitian) :
    (matrixPurity X : ℂ) = (X * X).trace := by
  simp only [matrixPurity, Complex.ofReal_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    have adjoint := congrArg (fun M : Matrix I I ℂ => M b a) h
    change conj (X a b) = X b a at adjoint
    rw [← adjoint, Complex.mul_conj]

private theorem slots_sum_eq_one {X : Matrix I I ℂ} (hne : X ≠ 0) :
    (∑ a, ∑ b, slots X a b) = 1 := by
  change (∑ a, ∑ b, Complex.normSq (X a b) / matrixPurity X) = 1
  simp_rw [← Finset.sum_div]
  exact div_self (matrixPurity_pos hne).ne'

private theorem slots_smul (c : ℂ) (nonzero : c ≠ 0) (X : Matrix I I ℂ) (i j : I) :
    slots (c • X) i j = slots X i j := by
  have val (a b : I) : Complex.normSq ((c • X) a b) = Complex.normSq c * Complex.normSq (X a b) := by
    exact Complex.normSq_mul c (X a b)
  have scaled : matrixPurity (c • X) = Complex.normSq c * matrixPurity X := by
    simp only [matrixPurity, val, Finset.mul_sum]
  change Complex.normSq ((c • X) i j) / matrixPurity (c • X) = Complex.normSq (X i j) / matrixPurity X
  rw [val, scaled, mul_div_mul_left _ _ (fun h => nonzero (Complex.normSq_eq_zero.mp h))]

private theorem monomial_entry (p : Equiv.Perm I) (U X : Matrix I I ℂ)
    (support : ∀ a b, a ≠ p b → U a b = 0) (i j : I) :
    (U * X * Uᴴ) (p i) (p j) = U (p i) i * X i j * conj (U (p j) j) := by
  have left : (U * X) (p i) j = U (p i) i * X i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rw [support (p i) k (fun h => hk (p.injective h.symm)), zero_mul]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [left, Matrix.conjTranspose_apply]
    rfl
  · intro k _ hk
    rw [Matrix.conjTranspose_apply, support (p j) k (fun h => hk (p.injective h.symm)),
      star_zero, mul_zero]
  · simp

private theorem monomial_entry_norm (p : Equiv.Perm I) (U : Matrix I I ℂ)
    (unitary : U ∈ Matrix.unitaryGroup I ℂ)
    (support : ∀ a b, a ≠ p b → U a b = 0) (i : I) : Complex.normSq (U (p i) i) = 1 := by
  have product := (Matrix.mem_unitaryGroup_iff'.mp unitary)
  rw [Matrix.star_eq_conjTranspose] at product
  have entry := congrArg (fun X : Matrix I I ℂ => X i i) product
  rw [Matrix.mul_apply, Finset.sum_eq_single (p i)] at entry
  · rw [Matrix.conjTranspose_apply, Matrix.one_apply_eq, mul_comm] at entry
    change U (p i) i * conj (U (p i) i) = 1 at entry
    rw [Complex.mul_conj] at entry
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using entry)
  · intro k _ hk
    rw [support k i hk, mul_zero]
  · simp

/-- Monomial conjugation permutes the entire normalized readout by the
same permutation on both address coordinates. -/
theorem monomial_slots (p : Equiv.Perm I) (U X : Matrix I I ℂ)
    (unitary : U ∈ Matrix.unitaryGroup I ℂ)
    (support : ∀ a b, a ≠ p b → U a b = 0) (i j : I) :
    slots (U * X * Uᴴ) (p i) (p j) = slots X i j := by
  have entry (a b : I) :
      Complex.normSq ((U * X * Uᴴ) (p a) (p b)) = Complex.normSq (X a b) := by
    rw [monomial_entry p U X support, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_conj, monomial_entry_norm p U unitary support a,
      monomial_entry_norm p U unitary support b, one_mul, mul_one]
  have denom : matrixPurity (U * X * Uᴴ) = matrixPurity X := by
    unfold matrixPurity
    rw [← Equiv.sum_comp p (fun a => ∑ b, Complex.normSq ((U * X * Uᴴ) a b))]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Equiv.sum_comp p (fun b => Complex.normSq ((U * X * Uᴴ) (p a) b))]
    simp only [entry]
  change Complex.normSq ((U * X * Uᴴ) (p i) (p j)) / matrixPurity (U * X * Uᴴ) =
    Complex.normSq (X i j) / matrixPurity X
  rw [entry, denom]

end OrderedSlots

end D5.S3.Quantum.AURICOmega.OneCopyReadout
