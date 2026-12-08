/- GID: D5/S3/Quantum/Dynamics/CompleteDephasingPrefix
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteDephasingPrefix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp finite-environment qubit dephasing prefix and its physical revival. -/

import D5.S3.Quantum.Algebra.GramUnitaryExtension
import D5.S3.Quantum.Information.PartialTraceMutualInformation
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Complete qubit dephasing with a retained finite environment

One fixed joint unitary and one initial environment density realize a prefix of length
`N` precisely when `N + 1 ≤ d * d`. At saturation in dimensions at least two, the
actual joint unitary is controlled and the next reduced map is diagonal conjugation.
-/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteDephasingPrefix

open Matrix
open scoped Matrix Kronecker BigOperators ComplexOrder
open D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceRight)
open D5.S3.Quantum.Algebra.GramUnitaryExtension
  (exists_unitary_mul_eq_of_conjTranspose_mul_eq)

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
abbrev Environment (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev JointIndex (d : ℕ) := Fin 2 × Fin d
abbrev Joint (d : ℕ) := Matrix (JointIndex d) (JointIndex d) ℂ

/-- Complete dephasing in the computational basis. -/
def dephase (X : Qubit) : Qubit := diagonal X.diag

/-- The same retained environment and joint unitary are used at every time. -/
noncomputable def reduced {d : ℕ} (W : Joint d) (σ : Environment d)
    (k : ℕ) (X : Qubit) : Qubit :=
  partialTraceRight (W ^ k * (X ⊗ₖ σ) * (W ^ k)ᴴ)

/-- The two computational-basis branches carry the indicated environment matrices. -/
def controlled {d : ℕ} (A : Fin 2 → Environment d) : Joint d :=
  of fun i j => if i.1 = j.1 then A i.1 i.2 j.2 else 0

private theorem controlled_mul_left {d : ℕ} (A : Fin 2 → Environment d) (X : Joint d)
    (a b : Fin 2) (i j : Fin d) :
    (controlled A * X) (a, i) (b, j) =
      ∑ e, A a i e * X (a, e) (b, j) := by
  simp [controlled, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]

private theorem mul_controlled_adjoint {d : ℕ} (A : Fin 2 → Environment d) (X : Joint d)
    (a b : Fin 2) (i j : Fin d) :
    (X * (controlled A)ᴴ) (a, i) (b, j) =
      ∑ e, X (a, i) (b, e) * (A b)ᴴ e j := by
  simp [controlled, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite]

private theorem controlled_mul {d : ℕ} (A B : Fin 2 → Environment d) :
    controlled A * controlled B = controlled (fun b => A b * B b) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [controlled_mul_left]
  by_cases h : a = b <;> simp [controlled, h, Matrix.mul_apply]

private theorem controlled_one {d : ℕ} :
    controlled (fun _ => (1 : Environment d)) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b <;> simp [controlled, Matrix.one_apply, h]

private theorem controlled_pow {d : ℕ} (A : Fin 2 → Environment d) (k : ℕ) :
    controlled A ^ k = controlled (fun b => A b ^ k) := by
  induction k with
  | zero => simp [controlled_one]
  | succ k ih => simp only [pow_succ, ih, controlled_mul]

private theorem controlled_adjoint {d : ℕ} (A : Fin 2 → Environment d) :
    (controlled A)ᴴ = controlled (fun b => (A b)ᴴ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b
  · subst b
    simp [controlled]
  · simp [controlled, h, Ne.symm h]

private theorem controlled_unitary {d : ℕ} (A : Fin 2 → unitaryGroup (Fin d) ℂ) :
    controlled (fun b => (A b : Environment d)) ∈ unitaryGroup (JointIndex d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.2
  change (controlled (fun b => (A b : Environment d)))ᴴ *
    controlled (fun b => (A b : Environment d)) = 1
  rw [controlled_adjoint, controlled_mul]
  have hu (b : Fin 2) : (A b : Environment d)ᴴ * (A b : Environment d) = 1 :=
    Unitary.star_mul_self_of_mem (A b).property
  simp only [hu, controlled_one]

private theorem controlled_trace {d : ℕ} (A : Fin 2 → Environment d)
    (X : Qubit) (σ : Environment d) (a b : Fin 2) :
    partialTraceRight (controlled A * (X ⊗ₖ σ) * (controlled A)ᴴ) a b =
      X a b * trace (A a * σ * (A b)ᴴ) := by
  unfold partialTraceRight trace
  simp_rw [mul_controlled_adjoint, controlled_mul_left]
  simp only [kronecker_apply, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

open scoped MatrixOrder in
private theorem density_factor {d : ℕ} {σ : Environment d} (hσ : σ.PosSemidef) :
    ∃ C : Environment d, σ = C * Cᴴ := by
  let C := CFC.sqrt σ
  have hC : C.PosSemidef := (CFC.sqrt_nonneg σ).posSemidef
  exact ⟨C, by rw [hC.isHermitian.eq, ← sq]; exact (CFC.sq_sqrt σ).symm⟩

private def embed {d : ℕ} (b : Fin 2) (C : Environment d) :
    Matrix (JointIndex d) (Fin d) ℂ :=
  of fun i j => if i.1 = b then C i.2 j else 0

private def block {d : ℕ} (b : Fin 2) (H : Matrix (JointIndex d) (Fin d) ℂ) :
    Environment d := H.submatrix (Prod.mk b) id

private theorem embed_mul_adjoint {d : ℕ} (b : Fin 2) (C : Environment d) :
    embed b C * (embed b C)ᴴ =
      (single b b 1 : Qubit) ⊗ₖ (C * Cᴴ) := by
  ext ⟨a, i⟩ ⟨a', j⟩
  by_cases ha : a = b <;> by_cases ha' : a' = b <;>
    simp [embed, Matrix.mul_apply, ha, ha',
      show (b = a) = (a = b) from propext eq_comm,
      show (b = a') = (a' = b) from propext eq_comm]

private theorem history_wrong_branch {d N : ℕ} {W : Joint d} {C : Environment d}
    (h : ∀ k, 1 ≤ k → k ≤ N → ∀ X, reduced W (C * Cᴴ) k X = dephase X)
    (k : ℕ) (hk : k ≤ N) (a b : Fin 2) (hab : a ≠ b) :
    block a (W ^ k * embed b C) = 0 := by
  by_cases hk0 : k = 0
  · subst k
    ext i j
    simp [block, embed, hab]
  let H := W ^ k * embed b C
  have hH : trace (block a H * (block a H)ᴴ) = 0 := by
    have he := congrArg (fun X : Qubit => X a a)
      (h k (by omega) hk (single b b 1))
    have hfactor : W ^ k * ((single b b 1 : Qubit) ⊗ₖ (C * Cᴴ)) * (W ^ k)ᴴ =
        H * Hᴴ := by
      rw [← embed_mul_adjoint, conjTranspose_mul]
      simp only [H, Matrix.mul_assoc]
    rw [reduced, hfactor] at he
    simpa [trace, partialTraceRight, block, Matrix.mul_apply, dephase,
      Matrix.single_apply, hab] using he
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp hH

private theorem history_embed {d N : ℕ} {W : Joint d} {C : Environment d}
    (h : ∀ k, 1 ≤ k → k ≤ N → ∀ X, reduced W (C * Cᴴ) k X = dephase X)
    (b : Fin 2) (k : ℕ) (hk : k ≤ N) :
    embed b (block b (W ^ k * embed b C)) = W ^ k * embed b C := by
  ext ⟨a, i⟩ j
  by_cases ha : a = b
  · subst a
    simp [embed, block]
  · have hz := congrArg (fun Y : Environment d => Y i j)
      (history_wrong_branch h k hk a b ha)
    simpa [embed, ha, block] using hz.symm

private theorem embed_gram {d : ℕ} (b : Fin 2) (C D : Environment d) (i j : Fin d) :
    ((embed b C)ᴴ * embed b D) i j = (Cᴴ * D) i j := by
  simp [Matrix.mul_apply, embed, Fintype.sum_prod_type, apply_ite, ite_mul]

private theorem history_extension {d N : ℕ} {W : Joint d} {C : Environment d}
    (hW : W ∈ unitaryGroup (JointIndex d) ℂ)
    (h : ∀ k, 1 ≤ k → k ≤ N → ∀ X, reduced W (C * Cᴴ) k X = dephase X)
    (b : Fin 2) :
    ∃ A : unitaryGroup (Fin d) ℂ, ∀ k, k ≤ N →
      W ^ k * embed b C = embed b ((A : Environment d) ^ k * C) := by
  let H (k : ℕ) := block b (W ^ k * embed b C)
  let P (s : ℕ) : Matrix (Fin d) (Fin N × Fin d) ℂ :=
    of fun i t => H (t.1.val + s) i t.2
  have hgram : (P 1)ᴴ * P 1 = (P 0)ᴴ * P 0 := by
    ext ⟨k, i⟩ ⟨l, j⟩
    have hentry (s : ℕ) :
        ((P s)ᴴ * P s) (k, i) (l, j) =
          ((H (k.val + s))ᴴ * H (l.val + s)) i j := rfl
    rw [hentry, hentry, ← embed_gram b, ← embed_gram b]
    simp only [H]
    rw [history_embed h b _ (by omega), history_embed h b _ (by omega),
      history_embed h b _ (by omega), history_embed h b _ (by omega)]
    simp only [Nat.add_zero]
    have hu : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hW
    have hstep (t : ℕ) : W ^ (t + 1) * embed b C = W * (W ^ t * embed b C) := by
      rw [pow_succ', Matrix.mul_assoc]
    rw [hstep, hstep, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W,
      hu, Matrix.one_mul]
  obtain ⟨A, hA⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq (P 1) (P 0) hgram
  have hstep (k : ℕ) (hk : k < N) : H (k + 1) = (A : Environment d) * H k := by
    ext i j
    simpa [P, Matrix.mul_apply] using
      congrArg (fun Y : Matrix (Fin d) (Fin N × Fin d) ℂ => Y i (⟨k, hk⟩, j)) hA
  have hp (k : ℕ) (hk : k ≤ N) : H k = (A : Environment d) ^ k * C := by
    induction k with
    | zero =>
      ext i j
      simp [H, block, embed]
    | succ k ih =>
      rw [hstep k (by omega), ih (by omega), pow_succ', mul_assoc]
  exact ⟨A, fun k hk => (history_embed h b k hk).symm.trans (congrArg (embed b) (hp k hk))⟩


private theorem history_reduced {d : ℕ} (W : Joint d) (C : Environment d)
    (A : Fin 2 → Environment d) (k : ℕ)
    (hA : ∀ b, W ^ k * embed b C = embed b (A b ^ k * C))
    (X : Qubit) (a b : Fin 2) :
    reduced W (C * Cᴴ) k X a b = X a b * trace (A a ^ k * (C * Cᴴ) * (A b ^ k)ᴴ) := by
  have hctrl : W ^ k * ((1 : Qubit) ⊗ₖ C) = controlled (fun b => A b ^ k * C) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have hc : ((W ^ k * ((1 : Qubit) ⊗ₖ C)) (a, i) (b, j)) =
        (W ^ k * embed b C) (a, i) j := by
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro z _
      rcases z with ⟨z, e⟩
      by_cases hz : z = b <;> simp [embed, hz]
    rw [hc, hA b]
    by_cases hab : a = b <;> simp [embed, controlled, hab]
  have hfactor : X ⊗ₖ (C * Cᴴ) =
      ((1 : Qubit) ⊗ₖ C) * (X ⊗ₖ (1 : Environment d)) * ((1 : Qubit) ⊗ₖ C)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp
  unfold reduced
  rw [hfactor]
  have heq : W ^ k * (((1 : Qubit) ⊗ₖ C) * (X ⊗ₖ (1 : Environment d)) *
        ((1 : Qubit) ⊗ₖ C)ᴴ) * (W ^ k)ᴴ =
      (W ^ k * ((1 : Qubit) ⊗ₖ C)) * (X ⊗ₖ (1 : Environment d)) *
        (W ^ k * ((1 : Qubit) ⊗ₖ C))ᴴ := by
    rw [conjTranspose_mul]
    simp only [mul_assoc]
  rw [heq, hctrl, controlled_trace]
  simp only [mul_one, conjTranspose_mul, mul_assoc]

private def transfer {d : ℕ} (A B : Environment d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  A ⊗ₖ Bᴴᵀ

private def flatten {d : ℕ} (X : Environment d) : Fin d × Fin d → ℂ :=
  fun i => X i.1 i.2

private def diagonalSum {d : ℕ} : (Fin d × Fin d → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v (i, i)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

private theorem transfer_mulVec {d : ℕ} (A B X : Environment d) :
    transfer A B *ᵥ flatten X = flatten (A * X * Bᴴ) := by
  funext ⟨i, j⟩
  simp only [transfer, flatten, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

private theorem transfer_pow_mulVec {d : ℕ} (A B X : Environment d) (k : ℕ) :
    transfer A B ^ k *ᵥ flatten X = flatten (A ^ k * X * (B ^ k)ᴴ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, transfer_mulVec, pow_succ' A, pow_succ' B,
      conjTranspose_mul]
    simp only [mul_assoc]

private theorem transfer_unitary {d : ℕ} (A B : unitaryGroup (Fin d) ℂ) :
    transfer (A : Environment d) (B : Environment d) ∈ unitaryGroup (Fin d × Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change ((A : Environment d) ⊗ₖ (B : Environment d)ᴴᵀ)ᴴ *
    ((A : Environment d) ⊗ₖ (B : Environment d)ᴴᵀ) = 1
  have hA : (A : Environment d)ᴴ * (A : Environment d) = 1 :=
    Unitary.star_mul_self_of_mem A.property
  have hB : (B : Environment d)ᴴ * (B : Environment d) = 1 :=
    Unitary.star_mul_self_of_mem B.property
  rw [conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose,
    ← transpose_mul, hA, hB, transpose_one, one_kronecker_one]

private theorem shifted_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : T ∈ unitaryGroup ι ℂ)
    (j i : ℕ) (hji : j ≤ i) :
    (Tᴴ) ^ j * T ^ i = T ^ (i - j) := by
  have hu : ∀ n : ℕ, (Tᴴ) ^ n * T ^ n = 1 := by
    intro n
    have hh := Unitary.star_mul_self_of_mem (pow_mem hT n)
    change (T ^ n)ᴴ * T ^ n = 1 at hh
    simpa only [conjTranspose_pow] using hh
  calc
    (Tᴴ) ^ j * T ^ i = ((Tᴴ) ^ j * T ^ j) * T ^ (i - j) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hji]
    _ = _ := by rw [hu, one_mul]

private theorem independent_orbit {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (T : Matrix ι ι ℂ) (hT : T ∈ unitaryGroup ι ℂ) (v : ι → ℂ)
    (f : (ι → ℂ) →ₗ[ℂ] ℂ) (h0 : f v = 1)
    (hz : ∀ k, 1 ≤ k → k ≤ N → f (T ^ k *ᵥ v) = 0) :
    LinearIndependent ℂ (fun k : Fin (N + 1) => T ^ k.val *ᵥ v) := by
  classical
  rw [linearIndependent_iff']
  intro s g hs i hi
  by_contra hgi
  let t := s.filter (fun j => g j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  let j := t.min' ht
  have hj := Finset.mem_filter.mp (Finset.min'_mem t ht)
  let probe := f.comp (Matrix.mulVecLin (Tᴴ ^ j.val))
  have hp := congrArg probe hs
  change probe (∑ i ∈ s, g i • (T ^ i.val *ᵥ v)) = probe 0 at hp
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hp
  have hsingle : (∑ i ∈ s, g i * probe (T ^ i.val *ᵥ v)) =
      g j * probe (T ^ j.val *ᵥ v) := by
    apply Finset.sum_eq_single_of_mem j hj.1
    intro l hl hlj
    by_cases hg : g l = 0
    · simp [hg]
    have hjl : j ≤ l := Finset.min'_le t l (Finset.mem_filter.mpr ⟨hl, hg⟩)
    have hjl' : j.val < l.val := lt_of_le_of_ne hjl (fun h => hlj (Fin.ext h.symm))
    change g l * f (Tᴴ ^ j.val *ᵥ (T ^ l.val *ᵥ v)) = 0
    rw [mulVec_mulVec, shifted_power hT _ _ hjl, hz _ (by omega) (by omega), mul_zero]
  rw [hsingle] at hp
  change g j * f (Tᴴ ^ j.val *ᵥ (T ^ j.val *ᵥ v)) = 0 at hp
  rw [mulVec_mulVec, shifted_power hT _ _ le_rfl, Nat.sub_self, pow_zero,
    one_mulVec, h0, mul_one] at hp
  exact hj.2 hp

private theorem orbit_moments_of_prefix {d N : ℕ} {W : Joint d} {C : Environment d}
    (hW : W ∈ unitaryGroup (JointIndex d) ℂ)
    (h : ∀ k, 1 ≤ k → k ≤ N → ∀ X, reduced W (C * Cᴴ) k X = dephase X) :
    ∃ A : Fin 2 → unitaryGroup (Fin d) ℂ,
      (∀ b k, k ≤ N → W ^ k * embed b C = embed b ((A b : Environment d) ^ k * C)) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        diagonalSum (transfer (A 0 : Environment d) (A 1 : Environment d) ^ k *ᵥ
          flatten (C * Cᴴ)) = 0) := by
  choose A hA using history_extension hW h
  refine ⟨A, hA, ?_⟩
  intro k hk hkN
  have he := congrArg (fun X : Qubit => X 0 1) (h k hk hkN (single 0 1 1))
  rw [history_reduced W C (fun b => (A b : Environment d)) k (fun b => hA b k hkN)] at he
  rw [transfer_pow_mulVec]
  simpa [diagonalSum, flatten, trace, dephase, Matrix.single_apply] using he

/-- An exact prefix for an arbitrary initial density and a fixed joint unitary obeys
the environment dimension bound. -/
theorem prefix_bound {d N : ℕ} {σ : Environment d} {W : Joint d}
    (hσ : σ.PosSemidef) (htrace : trace σ = 1)
    (hW : W ∈ unitaryGroup (JointIndex d) ℂ)
    (h : ∀ k, 1 ≤ k → k ≤ N → ∀ X, reduced W σ k X = dephase X) :
    N + 1 ≤ d * d := by
  obtain ⟨C, rfl⟩ := density_factor hσ
  obtain ⟨A, _, hz⟩ := orbit_moments_of_prefix hW h
  have hli := independent_orbit _ (transfer_unitary (A 0) (A 1))
    (flatten (C * Cᴴ)) diagonalSum htrace hz
  simpa [Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank


private theorem charpoly_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) :
    ∑ j ∈ Finset.range (Fintype.card ι), T.charpoly.coeff j • T ^ j +
      T ^ Fintype.card ι = 0 := by
  have hlead : T.charpoly.coeff (Fintype.card ι) = 1 :=
    T.charpoly_natDegree_eq_dim ▸ T.charpoly_monic.coeff_natDegree
  have h := T.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, T.charpoly_natDegree_eq_dim, Finset.sum_range_succ,
    hlead, one_smul] at h
  exact h

private theorem norm_eq_one_of_mul_star {z : ℂ} (h : z * star z = 1) : ‖z‖ = 1 := by
  have hn := congrArg norm h
  change ‖z * (starRingEnd ℂ) z‖ = ‖(1 : ℂ)‖ at hn
  rw [norm_mul, Complex.norm_conj, norm_one, ← pow_two] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hn.trans (by norm_num))

private theorem next_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (hT : T ∈ unitaryGroup ι ℂ) (v : ι → ℂ)
    (f : (ι → ℂ) →ₗ[ℂ] ℂ) (h0 : f v = 1) (hm : 0 < Fintype.card ι)
    (hz : ∀ k, 1 ≤ k → k < Fintype.card ι → f (T ^ k *ᵥ v) = 0) :
    ‖f (T ^ Fintype.card ι *ᵥ v)‖ = 1 := by
  let L := f.comp (Matrix.mulVecBilin ℂ ℂ (m := ι) (n := ι) |>.flip v)
  have hrec := congrArg L (charpoly_recurrence T)
  simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul] at hrec
  change (∑ j ∈ Finset.range (Fintype.card ι),
    T.charpoly.coeff j * f (T ^ j *ᵥ v)) +
    f (T ^ Fintype.card ι *ᵥ v) = 0 at hrec
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)] at hrec
  · rw [pow_zero, one_mulVec, h0, mul_one, add_comm, ← eq_neg_iff_add_eq_zero] at hrec
    rw [hrec, norm_neg]
    have hu : T * Tᴴ = 1 := Unitary.mul_star_self_of_mem hT
    have hdet := congrArg Matrix.det hu
    rw [det_mul, det_conjTranspose, det_one] at hdet
    have hnorm := norm_eq_one_of_mul_star hdet
    rwa [det_eq_sign_charpoly_coeff, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul] at hnorm
  · intro k hk hk0
    rw [hz k (by omega) (Finset.mem_range.mp hk), mul_zero]

private theorem all_power_columns {d : ℕ} (A C : Environment d)
    (S : Submodule ℂ (Fin d → ℂ))
    (hS : ∀ k, k < d → ∀ j, (A ^ k * C).col j ∈ S) (k : ℕ) (j : Fin d) :
    (A ^ k * C).col j ∈ S := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < d
    · exact hS k hk j
    have he : A ^ d = -(∑ t ∈ Finset.range d, A.charpoly.coeff t • A ^ t) := by
      apply eq_neg_of_add_eq_zero_left
      simpa [add_comm] using charpoly_recurrence A
    have hpow : A ^ k = A ^ d * A ^ (k - d) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hmat : A ^ k * C =
        -(∑ t ∈ Finset.range d, A.charpoly.coeff t • (A ^ (t + (k - d)) * C)) := by
      rw [hpow, he, neg_mul, neg_mul]
      simp only [Matrix.sum_mul, Matrix.smul_mul, ← pow_add]
    rw [hmat]
    change -(∑ t ∈ Finset.range d, A.charpoly.coeff t •
      (A ^ (t + (k - d)) * C)).col j ∈ S
    apply S.neg_mem
    let L : Environment d →ₗ[ℂ] (Fin d → ℂ) :=
      { toFun := fun M => M.col j
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    change L (∑ t ∈ Finset.range d, A.charpoly.coeff t •
      (A ^ (t + (k - d)) * C)) ∈ S
    simp only [map_sum, map_smul]
    exact S.sum_mem fun t ht => S.smul_mem _ (ih _ (by
      have := Finset.mem_range.mp ht
      omega))

private theorem first_columns_span {d : ℕ} (A B C : Environment d)
    (htop : Submodule.span ℂ (Set.range fun k : Fin (d * d) =>
      transfer A B ^ k.val *ᵥ flatten (C * Cᴴ)) = ⊤) :
    Submodule.span ℂ (Set.range fun t : Fin d × Fin d => (A ^ t.1.val * C).col t.2) = ⊤ := by
  let S := Submodule.span ℂ (Set.range fun t : Fin d × Fin d => (A ^ t.1.val * C).col t.2)
  have hall (k : ℕ) (j : Fin d) : (A ^ k * C).col j ∈ S :=
    all_power_columns A C S (fun k hk j => Submodule.subset_span ⟨(⟨k, hk⟩, j), rfl⟩) k j
  have hcol (j : Fin d) : (1 : Environment d).col j ∈ S := by
    let L : (Fin d × Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
      { toFun := fun v i => v (i, j)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hs : Submodule.span ℂ (Set.range fun k : Fin (d * d) =>
        transfer A B ^ k.val *ᵥ flatten (C * Cᴴ)) ≤ S.comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change transfer A B ^ k.val *ᵥ flatten (C * Cᴴ) ∈ S.comap L
      rw [transfer_pow_mulVec]
      change (A ^ k.val * (C * Cᴴ) * (B ^ k.val)ᴴ).col j ∈ S
      rw [← mul_assoc (A ^ k.val), mul_assoc (A ^ k.val * C)]
      rw [col_mul_eq_mulVec_col, Matrix.mulVec_eq_sum]
      apply S.sum_mem
      intro i _
      have hterm : ((MulOpposite.op ((Cᴴ * (B ^ k.val)ᴴ).col j i)) •
          (A ^ k.val * C)ᵀ i : Fin d → ℂ) =
          ((Cᴴ * (B ^ k.val)ᴴ).col j i) • (A ^ k.val * C).col i := by
        funext e
        exact mul_comm _ _
      rw [hterm]
      exact S.smul_mem _ (hall k.val i)
    rw [htop] at hs
    exact hs (show flatten (1 : Environment d) ∈ (⊤ : Submodule ℂ _) from trivial)
  exact top_unique (by
    have ht : Submodule.span ℂ (Set.range (1 : Environment d).col) = ⊤ := by
      rw [← Matrix.range_mulVecLin, Matrix.mulVecLin_one, LinearMap.range_id]
    rw [← ht]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hcol))

set_option backward.isDefEq.respectTransparency false in
private theorem embed_one_mul {d : ℕ} (b : Fin 2) (C : Environment d) :
    embed b 1 * C = embed b C := by
  ext ⟨a, i⟩ j
  rw [Matrix.mul_apply]
  by_cases h : a = b <;> simp [embed, h, Matrix.one_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem controlled_of_full_columns {d N : ℕ} (W : Joint d)
    (A : Fin 2 → Environment d) (C : Environment d) (hdN : d ≤ N)
    (hA : ∀ b k, k ≤ N → W ^ k * embed b C = embed b (A b ^ k * C))
    (hspan : ∀ b, Submodule.span ℂ
      (Set.range fun t : Fin d × Fin d => (A b ^ t.1.val * C).col t.2) = ⊤) :
    W = controlled A := by
  have hfull (b : Fin 2) : W * embed b 1 = embed b (A b) := by
    let M := W * embed b 1 - embed b (A b)
    have hk : Submodule.span ℂ (Set.range fun t : Fin d × Fin d =>
        (A b ^ t.1.val * C).col t.2) ≤ LinearMap.ker M.mulVecLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨k, j⟩, rfl⟩
      have hs := hA b (k.val + 1) (by have := k.isLt; omega)
      rw [pow_succ', Matrix.mul_assoc, hA b k.val (by have := k.isLt; omega),
        pow_succ', Matrix.mul_assoc] at hs
      have hM : M * (A b ^ k.val * C) = 0 := by
        dsimp only [M]
        have hmul : embed b (A b) * (A b ^ k.val * C) =
            embed b (A b * (A b ^ k.val * C)) := by
          rw [← embed_one_mul b (A b), Matrix.mul_assoc, embed_one_mul]
        rw [Matrix.sub_mul, Matrix.mul_assoc, embed_one_mul, hs, hmul, sub_self]
      change (A b ^ k.val * C).col j ∈ LinearMap.ker M.mulVecLin
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← col_mul_eq_mulVec_col, hM]
      rfl
    rw [hspan, top_le_iff] at hk
    have hm : M.mulVecLin = 0 := LinearMap.ker_eq_top.mp hk
    have hM : M = 0 := Matrix.toLin'.injective (show M.mulVecLin = (0 : Matrix (JointIndex d) (Fin d) ℂ).mulVecLin by
      rw [Matrix.mulVecLin_zero, hm])
    exact sub_eq_zero.mp hM
  ext ⟨a, i⟩ ⟨b, j⟩
  have he := congrArg (fun M : Matrix (JointIndex d) (Fin d) ℂ => M (a, i) j) (hfull b)
  have hl : ((W * embed b 1 : Matrix (JointIndex d) (Fin d) ℂ)) (a, i) j =
      W (a, i) (b, j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [embed, mul_ite, Matrix.one_apply]
  rw [hl] at he
  rw [he]
  by_cases hab : a = b <;> simp [embed, controlled, hab]

private theorem diagonal_moment {d : ℕ} (A : unitaryGroup (Fin d) ℂ)
    (σ : Environment d) (hσ : trace σ = 1) (k : ℕ) :
    trace ((A : Environment d) ^ k * σ * ((A : Environment d) ^ k)ᴴ) = 1 := by
  have hu : ((A : Environment d) ^ k)ᴴ * (A : Environment d) ^ k = 1 :=
    Unitary.star_mul_self_of_mem (pow_mem A.property k)
  rw [Matrix.trace_mul_comm, ← mul_assoc, hu, one_mul, hσ]

private theorem diagonal_conjugation (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ D : unitaryGroup (Fin 2) ℂ, ∃ δ : Fin 2 → ℂ, (D : Qubit) = diagonal δ ∧
      ∀ X : Qubit, (D : Qubit) * X * (D : Qubit)ᴴ =
        of fun a b => X a b * (if a = b then 1 else if a = 0 then z else star z) := by
  have hnorm : z * (starRingEnd ℂ) z = 1 := by simp [Complex.mul_conj', hz]
  let δ : Fin 2 → ℂ := ![z, 1]
  have hu : diagonal δ ∈ unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (diagonal δ)ᴴ * diagonal δ = 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [δ, mul_comm, hnorm]
  refine ⟨⟨diagonal δ, hu⟩, δ, rfl, ?_⟩
  intro X
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [δ, diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · rw [mul_comm z, mul_assoc, hnorm, mul_one]
  · exact mul_comm _ _

/-- At a maximal prefix in dimension at least two, the actual joint unitary preserves
both full branches and its next reduced channel is diagonal-unitary conjugation. -/
theorem saturated_prefix_revival {d : ℕ} (hd : 2 ≤ d) {σ : Environment d} {W : Joint d}
    (hσ : σ.PosSemidef) (htrace : trace σ = 1)
    (hW : W ∈ unitaryGroup (JointIndex d) ℂ)
    (h : ∀ k, 1 ≤ k → k < d * d → ∀ X, reduced W σ k X = dephase X) :
    (∃ A : Fin 2 → unitaryGroup (Fin d) ℂ, W = controlled (fun b => (A b : Environment d))) ∧
      ∃ D : unitaryGroup (Fin 2) ℂ, ∃ δ : Fin 2 → ℂ, (D : Qubit) = diagonal δ ∧
        ∀ X : Qubit, reduced W σ (d * d) X = (D : Qubit) * X * (D : Qubit)ᴴ := by
  obtain ⟨C, rfl⟩ := density_factor hσ
  have hm : 0 < d * d := Nat.mul_pos (by omega) (by omega)
  have hm' : d * d - 1 + 1 = d * d := by omega
  obtain ⟨A, hA, hz⟩ := orbit_moments_of_prefix (N := d * d - 1) hW
    (fun k hk hkN => h k hk (by omega))
  let a (b : Fin 2) : Environment d := A b
  let f (u v : Fin 2) (k : ℕ) := trace (a u ^ k * (C * Cᴴ) * (a v ^ k)ᴴ)
  have hf (u v : Fin 2) (k : ℕ) :
      diagonalSum (transfer (a u) (a v) ^ k *ᵥ flatten (C * Cᴴ)) = f u v k := by
    rw [transfer_pow_mulVec]
    rfl
  have hstar (u v : Fin 2) (k : ℕ) : f v u k = star (f u v k) := by
    rw [← trace_conjTranspose]
    simp [f, conjTranspose_mul, mul_assoc]
  have hforward (k : ℕ) (hk : 1 ≤ k) (hkN : k < d * d) : f 0 1 k = 0 :=
    (hf 0 1 k).symm.trans (hz k hk (by omega))
  have hreverse (k : ℕ) (hk : 1 ≤ k) (hkN : k < d * d) : f 1 0 k = 0 := by
    rw [hstar, hforward k hk hkN, star_zero]
  have htop (u v : Fin 2) (hh : ∀ k, 1 ≤ k → k < d * d → f u v k = 0) :
      Submodule.span ℂ (Set.range fun k : Fin (d * d) =>
        transfer (a u) (a v) ^ k.val *ᵥ flatten (C * Cᴴ)) = ⊤ := by
    have hli := independent_orbit (N := d * d - 1) _ (transfer_unitary (A u) (A v))
      (flatten (C * Cᴴ)) diagonalSum htrace
      (fun k hk hkN => (hf u v k).trans (hh k hk (by omega)))
    have hh' := hli.span_eq_top_of_card_eq_finrank' (by
      simp [hm', Module.finrank_fintype_fun_eq_card])
    have transport (m : ℕ) (hmEq : d * d - 1 + 1 = m) :
        Submodule.span ℂ (Set.range fun k : Fin m =>
          transfer (a u) (a v) ^ k.val *ᵥ flatten (C * Cᴴ)) = ⊤ := by
      subst m
      exact hh'
    exact transport _ hm'
  have hspan (b : Fin 2) : Submodule.span ℂ
      (Set.range fun t : Fin d × Fin d => (a b ^ t.1.val * C).col t.2) = ⊤ := by
    fin_cases b
    · exact first_columns_span _ _ _ (htop 0 1 hforward)
    · exact first_columns_span _ _ _ (htop 1 0 hreverse)
  have hdN : d ≤ d * d - 1 := by
    have hmul := Nat.mul_le_mul_left d hd
    omega
  have hctrl := controlled_of_full_columns W a C hdN hA hspan
  refine ⟨⟨A, hctrl⟩, ?_⟩
  have hmod : ‖f 0 1 (d * d)‖ = 1 := by
    have hn : Fintype.card (Fin d × Fin d) = d * d := by simp
    have hnext := next_moment _ (transfer_unitary (A 0) (A 1))
      (flatten (C * Cᴴ)) diagonalSum htrace (hn ▸ hm)
      (fun k hk hkN => (hf 0 1 k).trans (hforward k hk (hn ▸ hkN)))
    rwa [hn, hf] at hnext
  obtain ⟨D, δ, hD, hdchannel⟩ := diagonal_conjugation _ hmod
  refine ⟨D, δ, hD, fun X => ?_⟩
  rw [hdchannel, reduced, hctrl, controlled_pow]
  ext i j
  rw [controlled_trace]
  change X i j * f i j (d * d) = _
  by_cases hij : i = j
  · subst j
    have ht := diagonal_moment (A i) (C * Cᴴ) htrace (d * d)
    change f i i (d * d) = 1 at ht
    simp [ht]
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rfl
    · change X 1 0 * f 1 0 (d * d) = X 1 0 * star (f 0 1 (d * d))
      rw [hstar 0 1]
    · exact (hij rfl).elim


/-- The phase clock for a primitive root of order `d * d`. -/
def phaseClock {d : ℕ} (ζ : ℂ) : Environment d :=
  diagonal fun j => ζ ^ j.val

/-- The permutation matrix carrying basis vector `j` to `j + 1` modulo `d`. -/
def cyclicShift (d : ℕ) : Environment d := permMatrixHom (R := ℂ) (finRotate d)

/-- The density with equal weight on all environment basis vectors. -/
noncomputable def mixed (d : ℕ) : Environment d := (d : ℂ)⁻¹ • 1

/-- The phase clock in branch zero and the cyclic shift in branch one. -/
def clockStep (d : ℕ) (ζ : ℂ) : Joint d :=
  controlled ![phaseClock ζ, cyclicShift d]

private theorem mixed_density {d : ℕ} (hd : 0 < d) :
    (mixed d).PosSemidef ∧ trace (mixed d) = 1 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · rw [mixed, ← diagonal_one, ← diagonal_smul]
    apply posSemidef_diagonal_iff.mpr
    intro i
    change 0 ≤ (d : ℂ)⁻¹ * 1
    rw [mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact_mod_cast (inv_nonneg.mpr (Nat.cast_nonneg d : (0 : ℝ) ≤ d))
  · simp [mixed, trace_smul, smul_eq_mul, hd']

private theorem phaseClock_unitary {d : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (phaseClock ζ : Environment d) ∈ unitaryGroup (Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (phaseClock ζ : Environment d)ᴴ * phaseClock ζ = 1
  rw [phaseClock, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have h : ‖ζ ^ i.val‖ = 1 := by simp [hζ]
  change (starRingEnd ℂ) (ζ ^ i.val) * ζ ^ i.val = 1
  rw [mul_comm, Complex.mul_conj', h]
  norm_num

private theorem cyclicShift_unitary (d : ℕ) : cyclicShift d ∈ unitaryGroup (Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (cyclicShift d)ᴴ * cyclicShift d = 1
  simp [cyclicShift, ← permMatrix_mul]

open Fin.NatCast in
private theorem rotate_pow_apply {d : ℕ} [NeZero d] (k : ℕ) (j : Fin d) :
    (finRotate d ^ k) j = j + (k : Fin d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

open Fin.NatCast in
private theorem rotate_pow_fixed {d : ℕ} [NeZero d] (k : ℕ) (j : Fin d) :
    (finRotate d ^ k) j = j ↔ d ∣ k := by
  rw [rotate_pow_apply]
  have hz : j + (k : Fin d) = j ↔ (k : Fin d) = 0 :=
    ⟨fun h => add_left_cancel (h.trans (add_zero j).symm), fun h => by rw [h, add_zero]⟩
  rw [hz, ← Fin.val_inj, Fin.val_natCast, Fin.val_zero, Nat.dvd_iff_mod_eq_zero]

private theorem clock_moment {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (d * d)) (k : ℕ) :
    trace ((phaseClock ζ : Environment d) ^ k * mixed d * (cyclicShift d ^ k)ᴴ) =
      if d * d ∣ k then 1 else 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  have hdiag (j : Fin d) : (cyclicShift d ^ k)ᴴ j j = if d ∣ k then 1 else 0 := by
    have hp : (cyclicShift d ^ k)ᴴ = (finRotate d ^ k).permMatrix ℂ := by
      rw [cyclicShift, ← map_pow]
      simp
    rw [hp]
    simp [PEquiv.toMatrix_apply, rotate_pow_fixed k j]
  have he :
      trace ((phaseClock ζ : Environment d) ^ k * mixed d * (cyclicShift d ^ k)ᴴ) =
        (d : ℂ)⁻¹ * ∑ j : Fin d, (ζ ^ k) ^ j.val * (if d ∣ k then 1 else 0) := by
    rw [mixed, Matrix.mul_smul, mul_one, Matrix.smul_mul, trace_smul, smul_eq_mul]
    congr 1
    unfold trace
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.diag_apply, phaseClock, diagonal_pow, Matrix.diagonal_mul, hdiag]
    simp only [Pi.pow_apply, ← pow_mul, Nat.mul_comm]
  rw [he]
  by_cases hdk : d ∣ k
  · simp only [hdk, ite_true, mul_one]
    have hpow : (ζ ^ k) ^ d = 1 := by
      rcases hdk with ⟨q, rfl⟩
      have heq : (d * q) * d = (d * d) * q := by ac_rfl
      rw [← pow_mul, heq, pow_mul, hζ.pow_eq_one, one_pow]
    by_cases hdd : d * d ∣ k
    · have hz := (hζ.pow_eq_one_iff_dvd k).mpr hdd
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      simp [hdd, hz, hd']
    · have hz : ζ ^ k ≠ 1 := fun h => hdd ((hζ.pow_eq_one_iff_dvd k).mp h)
      have hs : ∑ j : Fin d, (ζ ^ k) ^ j.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range]
        have hgeom := geom_sum_mul (ζ ^ k) d
        rw [hpow, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz)
      simp [hdd, hs]
  · have hdd : ¬ (d * d ∣ k) := fun hh => hdk (dvd_trans (dvd_mul_right d d) hh)
    simp [hdk, hdd]

/-- The clock and shift give one unitary and one density at each positive dimension.
The entire reduced map is the identity at multiples of `d * d` and complete
dephasing at every other time. -/
theorem clock_step_periodic {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (d * d)) :
    (mixed d).PosSemidef ∧ trace (mixed d) = 1 ∧
      clockStep d ζ ∈ unitaryGroup (JointIndex d) ℂ ∧
      ∀ k X, reduced (clockStep d ζ) (mixed d) k X =
        if d * d ∣ k then X else dephase X := by
  have hζnorm := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (Nat.mul_pos hd hd).ne'
  let A : Fin 2 → unitaryGroup (Fin d) ℂ :=
    ![⟨phaseClock ζ, phaseClock_unitary hζnorm⟩, ⟨cyclicShift d, cyclicShift_unitary d⟩]
  have hA : (fun b => (A b : Environment d)) = ![phaseClock ζ, cyclicShift d] := by
    funext b
    fin_cases b <;> rfl
  obtain ⟨hpsd, htrace⟩ := mixed_density hd
  refine ⟨hpsd, htrace, ?_, fun k X => ?_⟩
  · rw [clockStep, ← hA]
    exact controlled_unitary A
  rw [clockStep, ← hA, reduced, controlled_pow]
  ext i j
  rw [controlled_trace]
  by_cases hk : d * d ∣ k
  · rw [ite_eq_left hk]
    by_cases hij : i = j
    · subst j
      rw [diagonal_moment (A i) _ htrace, mul_one]
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [A, hk] using congrArg (fun z : ℂ => X 0 1 * z) (clock_moment hd hζ k)
      · have ht := clock_moment hd hζ k
        rw [ite_eq_left hk] at ht
        have hc := congrArg star ht
        rw [← trace_conjTranspose] at hc
        simpa [A, conjTranspose_mul, mul_assoc, mixed, smul_eq_mul] using
          congrArg (fun z : ℂ => X 1 0 * z) hc
      · exact (hij rfl).elim
  · rw [ite_eq_right hk]
    by_cases hij : i = j
    · subst j
      rw [diagonal_moment (A i) _ htrace, mul_one]
      simp [dephase]
    · have ht := clock_moment hd hζ k
      rw [ite_eq_right hk] at ht
      have hc := congrArg star ht
      rw [← trace_conjTranspose] at hc
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [A, dephase] using congrArg (fun z : ℂ => X 0 1 * z) ht
      · simpa [A, dephase, conjTranspose_mul, mul_assoc, mixed, smul_eq_mul] using
          congrArg (fun z : ℂ => X 1 0 * z) hc
      · exact (hij rfl).elim

/-- A physical dephasing prefix of length `N` is realizable exactly at the
dimension threshold `N + 1 ≤ d * d`. -/
theorem prefix_iff {d N : ℕ} (hd : 0 < d) :
    (∃ (σ : Environment d) (W : Joint d),
      σ.PosSemidef ∧ trace σ = 1 ∧ W ∈ unitaryGroup (JointIndex d) ℂ ∧
      ∀ k, 1 ≤ k → k ≤ N → ∀ X, reduced W σ k X = dephase X) ↔ N + 1 ≤ d * d := by
  constructor
  · rintro ⟨σ, W, hσ, ht, hW, h⟩
    exact prefix_bound hσ ht hW h
  · intro hn
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (d * d : ℕ))
    have hζ : IsPrimitiveRoot ζ (d * d) :=
      Complex.isPrimitiveRoot_exp _ (Nat.mul_pos hd hd).ne'
    obtain ⟨hσ, ht, hW, h⟩ := clock_step_periodic hd hζ
    refine ⟨mixed d, clockStep d ζ, hσ, ht, hW, fun k hk hkN X => ?_⟩
    rw [h, ite_eq_right]
    exact fun hdiv => (not_le_of_gt (show k < d * d by omega)) (Nat.le_of_dvd hk hdiv)


/-- With a one-dimensional environment, the set of actual next reduced maps
is the set of all qubit unitary conjugations. The length-zero prefix is vacuous. -/
theorem dimension_one_next_channel (σ : Environment 1) (hσ : trace σ = 1)
    (F : Qubit → Qubit) :
    (∃ W : unitaryGroup (JointIndex 1) ℂ, ∀ X,
      reduced (W : Joint 1) σ 1 X = F X) ↔
      ∃ U : unitaryGroup (Fin 2) ℂ, ∀ X, (U : Qubit) * X * (U : Qubit)ᴴ = F X := by
  have hs : σ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simpa [trace] using hσ
  subst σ
  let e := Matrix.reindexRingEquiv ℂ (Equiv.prodUnique (Fin 2) (Fin 1))
  have he (U : Qubit) : e.symm U = U ⊗ₖ (1 : Environment 1) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases i
    fin_cases j
    simp [e, Matrix.reindexRingEquiv, Matrix.reindex, Matrix.submatrix]
  have hu (U : Qubit) : e.symm U ∈ unitaryGroup (JointIndex 1) ℂ ↔
      U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.mem_unitaryGroup_iff']
    change (e.symm U)ᴴ * e.symm U = 1 ↔ Uᴴ * U = 1
    rw [he, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, mul_one,
      ← he, ← map_one e.symm, e.symm.injective.eq_iff]
  have hc (U X : Qubit) : reduced (e.symm U) 1 1 X = U * X * Uᴴ := by
    rw [reduced, pow_one, he, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one]
    change partialTraceRight ((U * X * Uᴴ) ⊗ₖ (1 : Environment 1)) = _
    exact (D5.S3.Quantum.Information.PartialTraceMutualInformation.partialTraceRight_kronecker
      (U * X * Uᴴ) (1 : Environment 1)).trans (by simp)
  constructor
  · rintro ⟨W, hW⟩
    let U := e (W : Joint 1)
    have heq : e.symm U = (W : Joint 1) := e.symm_apply_apply _
    have hU := (hu U).mp (heq.symm ▸ W.property)
    exact ⟨⟨U, hU⟩, fun X => (hc U X).symm.trans (heq.symm ▸ hW X)⟩
  · rintro ⟨U, hU⟩
    exact ⟨⟨e.symm (U : Qubit), (hu _).mpr U.property⟩, fun X => (hc _ X).trans (hU X)⟩

end D5.S3.Quantum.Dynamics.CompleteDephasingPrefix
