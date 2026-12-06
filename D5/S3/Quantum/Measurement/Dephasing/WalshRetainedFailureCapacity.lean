/- GID: D5/S3/Quantum/Measurement/Dephasing/WalshRetainedFailureCapacity
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/WalshRetainedFailureCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The joint conclusive threshold from retained pure herald failures. -/

import D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity
import D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
import Mathlib.Data.Nat.Choose.Sum
import D5.S3.Quantum.PureState.PureStateHandshake

/-! Flagged conclusive effects for binomial heralds with pure failure records. -/

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity (zero_trace_mul_eq_zero)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open PetzFilledConditionalResolvent
  (kernelProjection kernelProjection_isHermitian kernelProjection_idempotent
    kernelProjection_mulVec_eq_self_iff filledRight)
open PetzFilledPencilTail (filledRight_posDef)
open D5.S3.Quantum.PureState.PureStateHandshake (rankOneDensity)

namespace D5.S3.Quantum.Measurement.Dephasing.WalshRetainedFailureCapacity

private abbrev Op (d : Type) := Matrix d d ℂ

private lemma zero_trace_any {d : Type} [Fintype d] [DecidableEq d] {B E : Op d}
    (hB : B.PosSemidef) (hE : E.PosSemidef) (hz : (B * E).trace = 0) : B * E = 0 := by
  let e := Fintype.equivFin d
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have htrace (M : Op d) : (R M).trace = M.trace :=
    e.symm.sum_comp fun i => M i i
  apply R.injective
  rw [map_mul, map_zero]
  apply zero_trace_mul_eq_zero (R B) (R E) (hB.submatrix e.symm) (hE.submatrix e.symm)
  rw [← map_mul, htrace, hz]

private lemma projection_complement {d : Type} [Fintype d] [DecidableEq d] {Q : Op d}
    (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) : (1 - Q).PosSemidef := by
  have hprod : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ]
    simp [sub_mul, mul_sub, hQQ]
  rw [← hprod]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - Q)

private lemma effect_le_projection {d : Type} [Fintype d] [DecidableEq d] {B Q E : Op d}
    (hB : B.PosSemidef) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hBQ : B * Q = 0) (hunit : IsUnit (B + Q))
    (hE : E.PosSemidef) (hEF : (1 - E).PosSemidef) (hz : (B * E).trace = 0) :
    (Q - E).PosSemidef := by
  have hb : B * E = 0 := zero_trace_any hB hE hz
  have he : Q * E = E := by
    apply hunit.mul_left_cancel
    simp [add_mul, ← mul_assoc, hBQ, hQQ, hb]
  have he' : E * Q = E := by
    simpa only [Matrix.conjTranspose_mul, hQ, hE.isHermitian.eq] using
      congrArg Matrix.conjTranspose he
  have hpos := hEF.conjTranspose_mul_mul_same Q
  rwa [hQ, Matrix.mul_sub, mul_one, sub_mul, hQQ, he, he'] at hpos

private def read {n : Type} [Fintype n] (A E : Matrix n n ℂ) : ℝ := (A * E).trace.re

private lemma attain_flag {d : Type} [Fintype d] [DecidableEq d] {B Q : Op d}
    (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (hBQ : B * Q = 0) :
    Q.PosSemidef ∧ (1 - Q).PosSemidef ∧ (B * Q).trace = 0 := by
  refine ⟨?_, projection_complement hQ hQQ, by simp [hBQ]⟩
  have hp := Matrix.posSemidef_conjTranspose_mul_self Q
  rwa [hQ, hQQ] at hp

private lemma bound_flag {d : Type} [Fintype d] [DecidableEq d] {A B Q E : Op d}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hBQ : B * Q = 0) (hunit : IsUnit (B + Q))
    (hE : E.PosSemidef) (hEF : (1 - E).PosSemidef) (hz : (B * E).trace = 0) :
    read A E ≤ read A Q := by
  have h := RHLinalg.trace_mul_nonneg_of_posSemidef hA
    (effect_le_projection hB hQ hQQ hBQ hunit hE hEF hz)
  simp only [mul_sub, trace_sub] at h
  exact sub_nonneg.mp h

/-- Read the part of the supplied state in the kernel of the wrong state. -/
private def kernelRead {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : ℝ := by
  classical
  exact if h : B.IsHermitian then read A (kernelProjection h) else 0

private lemma kernel_read_eq {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hB : B.IsHermitian) :
    kernelRead A B = read A (kernelProjection hB) := by
  classical
  simp [kernelRead, hB]

private lemma annihilates_projection {n : Type} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    B * kernelProjection hB = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  apply (kernelProjection_mulVec_eq_self_iff hB _).mp
  rw [Matrix.mulVec_mulVec, kernelProjection_idempotent]

/-- A one-sided effect can depend on the observed flag. -/
def FlaggedConclusive {ι : Type} [Fintype ι] {d : ι → Type}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (A B : (i : ι) → Op (d i)) (w : ι → ℝ) (t : ℝ) : Prop :=
  ∃ E : (i : ι) → Op (d i),
    (∀ i, (E i).PosSemidef ∧ (1 - E i).PosSemidef ∧ (B i * E i).trace = 0) ∧
    (∑ i, w i * read (A i) (E i)) = t

/-- An attained sharp threshold for finite flagged measurements and unequal sector sizes. -/
private theorem flagged_threshold {ι : Type} [Fintype ι] {d : ι → Type}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (A B : (i : ι) → Op (d i)) (w : ι → ℝ) (t : ℝ)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hw : ∀ i, 0 ≤ w i) (ht₀ : 0 ≤ t) :
    FlaggedConclusive A B w t ↔ t ≤ ∑ i, w i * kernelRead (A i) (B i) := by
  let Q (i : ι) := kernelProjection (hB i).isHermitian
  have hQ (i : ι) : (Q i)ᴴ = Q i := (kernelProjection_isHermitian (hB i).isHermitian).eq
  have hQQ (i : ι) : Q i * Q i = Q i := kernelProjection_idempotent (hB i).isHermitian
  have hBQ (i : ι) : B i * Q i = 0 := annihilates_projection (hB i).isHermitian
  have hunit (i : ι) : IsUnit (B i + Q i) := (filledRight_posDef (hB i)).isUnit
  have heq (i : ι) : kernelRead (A i) (B i) = read (A i) (Q i) :=
    kernel_read_eq (A i) (B i) (hB i).isHermitian
  simp only [heq]
  constructor

  · rintro ⟨E, he, ht⟩
    rw [← ht]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left
      (bound_flag (hA i) (hB i) (hQ i) (hQQ i) (hBQ i) (hunit i)
        (he i).1 (he i).2.1 (he i).2.2) (hw i)
  · intro ht
    rcases ht₀.eq_or_lt with htzero | htpos
    · subst t
      refine ⟨fun _ => 0, fun i => ?_, by simp [read]⟩
      exact ⟨Matrix.PosSemidef.zero, by simpa using (Matrix.PosSemidef.one
        (n := d i) (R := ℂ)), by simp⟩
    · let s := ∑ i, w i * read (A i) (Q i)
      have hs : 0 < s := htpos.trans_le ht
      let r := t / s
      have hr₀ : 0 ≤ r := div_nonneg ht₀ hs.le
      have hr₁ : r ≤ 1 := (div_le_one hs).mpr ht
      refine ⟨fun i => r • Q i, fun i => ?_, ?_⟩
      · obtain ⟨hP, hres, _⟩ := attain_flag (hQ i) (hQQ i) (hBQ i)
        have hsplit : 1 - r • Q i = (1 - r) • (1 : Op (d i)) + r • (1 - Q i) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        refine ⟨hP.smul hr₀, hsplit.symm ▸ ?_, by simp [hBQ i]⟩
        exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hr₁)).add (hres.smul hr₀)
      · have hr (i : ι) : read (A i) (r • Q i) = r * read (A i) (Q i) := by
          simp [read]
        simp only [hr, mul_left_comm (w _) r, ← Finset.mul_sum]
        change (t / s) * s = t
        exact div_mul_cancel₀ t hs.ne'

def flagWeight (N : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  (1 - p) ^ m * p ^ (N - m) * (N.choose m : ℝ)

private lemma sum_flag_readings (N : ℕ) (p c : ℝ) :
    (∑ m : Fin (N + 1), flagWeight N p m * (1 - c ^ (m : ℕ))) =
      1 - (p + (1 - p) * c) ^ N := by
  rw [Fin.sum_univ_eq_sum_range (fun m => flagWeight N p m * (1 - c ^ m))]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have hsum : ∑ m ∈ Finset.range (N + 1), flagWeight N p m = 1 := by
    have h := (add_pow (1 - p) p N).symm
    rwa [sub_add_cancel, one_pow] at h
  rw [hsum, add_comm p, add_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [flagWeight, mul_pow]
  ring

/-- Binomial flags give the closed attempt threshold from the per-sector support weights. -/
private theorem heralded_threshold {N : ℕ} {d : Fin (N + 1) → Type}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (A B : (m : Fin (N + 1)) → Op (d m)) (p c t : ℝ)
    (hA : ∀ m, (A m).PosSemidef) (hB : ∀ m, (B m).PosSemidef)
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (ht₀ : 0 ≤ t)
    (hread : ∀ m : Fin (N + 1), kernelRead (A m) (B m) = 1 - c ^ (m : ℕ)) :
    FlaggedConclusive A B (fun m => flagWeight N p m) t ↔
      t ≤ 1 - (p + (1 - p) * c) ^ N := by
  rw [flagged_threshold A B _ t hA hB (by intro m; unfold flagWeight; positivity) ht₀]
  simp only [hread]
  rw [sum_flag_readings]

private lemma unique_kernel_projection {n : Type} [Fintype n] [DecidableEq n]
    {B Q : Matrix n n ℂ} (hB : B.PosSemidef) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hBQ : B * Q = 0) (hunit : IsUnit (B + Q)) :
    kernelProjection hB.isHermitian = Q := by
  let K := kernelProjection hB.isHermitian
  have hK : Kᴴ = K := (kernelProjection_isHermitian hB.isHermitian).eq
  have hBK : B * K = 0 := annihilates_projection hB.isHermitian
  have hQK : Q * K = K := by
    apply hunit.mul_left_cancel
    simp [add_mul, ← mul_assoc, hBQ, hQQ, hBK]
  have hKQ : K * Q = Q := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec]
    apply (kernelProjection_mulVec_eq_self_iff hB.isHermitian _).mpr
    rw [Matrix.mulVec_mulVec, hBQ, Matrix.zero_mulVec]
  have hKQ' : K * Q = K := by
    simpa only [Matrix.conjTranspose_mul, hK, hQ] using
      congrArg Matrix.conjTranspose hQK
  exact hKQ'.symm.trans hKQ

private lemma kron_one_proj {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (T : Matrix a a ℂ) {P : Matrix b b ℂ} (hPP : P * P = P) :
    (T ⊗ₖ P) * (1 - (1 : Matrix a a ℂ) ⊗ₖ P) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPP, sub_self]

private lemma one_proj_kron {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (T : Matrix a a ℂ) {P : Matrix b b ℂ} (hPP : P * P = P) :
    (1 - (1 : Matrix a a ℂ) ⊗ₖ P) * (T ⊗ₖ P) = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPP, sub_self]

/-- A positive definite spectator block does not change the failure-sector kernel weight. -/
private theorem kernelRead_tensor {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A B : Matrix a a ℂ) (F P : Matrix b b ℂ)
    (hB : B.PosDef) (hP : Pᴴ = P) (hPP : P * P = P) (hA : A.trace = 1) :
    kernelRead (A ⊗ₖ F) (B ⊗ₖ P) = F.trace.re - read F P := by
  let S := (1 : Matrix a a ℂ) ⊗ₖ P
  let Q := 1 - S
  have hS : Sᴴ = S := by rw [show S = (1 : Matrix a a ℂ) ⊗ₖ P from rfl,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP]
  have hSS : S * S = S := by
    dsimp [S]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPP]
  have hQ : Qᴴ = Q := by dsimp [Q]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS]
  have hQQ : Q * Q = Q := by dsimp only [Q]; simp [sub_mul, mul_sub, hSS]
  have hPpsd : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP, hPP] at h
  have hBP : (B ⊗ₖ P).PosSemidef := hB.posSemidef.kronecker hPpsd
  have hBQ : (B ⊗ₖ P) * Q = 0 := kron_one_proj B hPP
  have hunit : IsUnit (B ⊗ₖ P + Q) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨B⁻¹ ⊗ₖ P + Q, ?_⟩
    have hBinv := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hBQ, one_proj_kron B⁻¹ hPP, hQQ,
      ← Matrix.mul_kronecker_mul, hBinv, hPP, add_zero, zero_add]
    change S + (1 - S) = 1
    abel
  rw [kernel_read_eq _ _ hBP.isHermitian,
    unique_kernel_projection hBP hQ hQQ hBQ hunit]
  simp [read, Q, S, mul_sub, trace_sub, ← Matrix.mul_kronecker_mul, trace_kronecker, hA]

private lemma pureMatrix_hermitian {n : Type} (x : n → ℂ) : (rankOneDensity x)ᴴ = rankOneDensity x := by
  rw [rankOneDensity, Matrix.conjTranspose_vecMulVec, star_star]

private lemma pureMatrix_square {n : Type} [Fintype n] (x : n → ℂ)
    (hx : star x ⬝ᵥ x = 1) : rankOneDensity x * rankOneDensity x = rankOneDensity x := by
  simp [rankOneDensity, Matrix.vecMulVec_mul_vecMulVec, hx]

private lemma pureMatrix_trace {n : Type} [Fintype n] (x : n → ℂ)
    (hx : star x ⬝ᵥ x = 1) : (rankOneDensity x).trace = 1 := by
  rw [rankOneDensity, Matrix.trace_vecMulVec, dotProduct_comm, hx]

private lemma pureMatrix_overlap {n : Type} [Fintype n] (x y : n → ℂ) :
    read (rankOneDensity x) (rankOneDensity y) = (Complex.normSq (star x ⬝ᵥ y)) := by
  unfold read rankOneDensity
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
    dotProduct_comm x (star y)]
  have hs : star y ⬝ᵥ x = star (star x ⬝ᵥ y) := by
    rw [star_dotProduct]
  rw [hs, smul_eq_mul, mul_comm, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

def repeatedVector {b : Type} (m : ℕ) (f : b → ℂ) (x : Fin m → b) : ℂ :=
  ∏ i, f (x i)

private lemma repeated_overlap {b : Type} [Fintype b] (m : ℕ) (f g : b → ℂ) :
    star (repeatedVector m f) ⬝ᵥ repeatedVector m g = (star f ⬝ᵥ g) ^ m := by
  simp only [dotProduct, Pi.star_apply, repeatedVector, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : b) => star (f x) * g x)]
  simp

/-- The per-flag support reading for full-rank successes and m repeated pure failures. -/
private theorem kernelRead_pureFailures {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A B : Matrix a a ℂ) (f g : b → ℂ) (m : ℕ)
    (hB : B.PosDef) (hA : A.trace = 1) (hf : star f ⬝ᵥ f = 1) (hg : star g ⬝ᵥ g = 1) :
    kernelRead (A ⊗ₖ rankOneDensity (repeatedVector m f)) (B ⊗ₖ rankOneDensity (repeatedVector m g)) =
      1 - (Complex.normSq (star f ⬝ᵥ g)) ^ m := by
  have hf' : star (repeatedVector m f) ⬝ᵥ repeatedVector m f = 1 := by simp [repeated_overlap, hf]
  have hg' : star (repeatedVector m g) ⬝ᵥ repeatedVector m g = 1 := by simp [repeated_overlap, hg]
  rw [kernelRead_tensor _ _ _ _ hB (pureMatrix_hermitian _) (pureMatrix_square _ hg') hA,
    pureMatrix_trace _ hf', Complex.one_re, pureMatrix_overlap, repeated_overlap, map_pow]

/-- Squared overlap of the two normalized failed-clock amplitudes. -/
def failureOverlap {b : Type} [Fintype b] (f g : b → ℂ) : ℝ :=
  Complex.normSq (star f ⬝ᵥ g)

/-- The capacity after N independent herald flags for squared failure overlap c. -/
def jointCapacity (N : ℕ) (p c : ℝ) : ℝ :=
  1 - (p + (1 - p) * c) ^ N

/-- The closed threshold for binomial herald flags and independent pure failure records. -/
theorem retained_failure_threshold {N : ℕ} {a : Fin (N + 1) → Type} {d : ℕ}
    [∀ m, Fintype (a m)] [∀ m, DecidableEq (a m)]
    (A B : (m : Fin (N + 1)) → Matrix (a m) (a m) ℂ) (p t : ℝ) (f g : Fin d → ℂ)
    (hA : ∀ m, (A m).PosSemidef) (hAt : ∀ m, (A m).trace = 1)
    (hB : ∀ m, (B m).PosDef) (hf : star f ⬝ᵥ f = 1) (hg : star g ⬝ᵥ g = 1)
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (ht₀ : 0 ≤ t) :
    FlaggedConclusive
      (fun m => A m ⊗ₖ rankOneDensity (repeatedVector (m : ℕ) f))
      (fun m => B m ⊗ₖ rankOneDensity (repeatedVector (m : ℕ) g))
      (fun m => flagWeight N p m) t ↔
      t ≤ jointCapacity N p (failureOverlap f g) := by
  unfold jointCapacity failureOverlap
  apply heralded_threshold _ _ p _ t
  · intro m
    exact (hA m).kronecker (Matrix.posSemidef_vecMulVec_self_star _)
  · intro m
    exact (hB m).posSemidef.kronecker (Matrix.posSemidef_vecMulVec_self_star _)
  · exact hp
  · exact hp₁
  · exact ht₀
  · intro m
    exact kernelRead_pureFailures (A m) (B m) f g m (hB m) (hAt m) hf hg

end D5.S3.Quantum.Measurement.Dephasing.WalshRetainedFailureCapacity
