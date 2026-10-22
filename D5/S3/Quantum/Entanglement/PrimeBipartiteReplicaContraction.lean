/- GID: D5/S3/Quantum/Entanglement/PrimeBipartiteReplicaContraction
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/PrimeBipartiteReplicaContraction
   mirror-E: none(waiver:generic-identity)
   anchors: []
   utility: none
   digest: The rectangular bilinear form obtained from actual bipartite replica amplitudes. -/

import D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
import Mathlib.FieldTheory.Finiteness

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Entanglement.PrimeBipartiteReplica

open Matrix
open scoped BigOperators Classical

variable {L R : Type*} [Fintype L] [Fintype R]

private theorem bilinear_sum {p : ℕ} [Fact p.Prime] {I J : Type*}
    [Fintype I] [Fintype J] (A : Matrix I J (ZMod p)) :
    (∑ y : I → ZMod p, ∑ z : J → ZMod p, ZMod.stdAddChar (y ⬝ᵥ (A *ᵥ z))) =
      (p : ℂ) ^ (Fintype.card I + Fintype.card J - A.rank) := by
  classical
  have orth (v : I → ZMod p) :
      (∑ y : I → ZMod p, ZMod.stdAddChar (y ⬝ᵥ v)) =
        if v = 0 then (p : ℂ) ^ Fintype.card I else 0 := by
    let χ : AddChar (I → ZMod p) ℂ :=
      { toFun := fun y => ZMod.stdAddChar (y ⬝ᵥ v)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun y z => by rw [add_dotProduct, AddChar.map_add_eq_mul] }
    by_cases hv : v = 0
    · rw [if_pos hv]
      have hχ : χ = 1 := by ext y; simp [χ, hv]
      simpa [χ, Fintype.card_fun, ZMod.card] using AddChar.sum_eq_card_of_eq_one hχ
    · rw [if_neg hv]
      apply AddChar.sum_eq_zero_of_ne_one (ψ := χ)
      intro hχ
      apply hv
      ext i
      have h := congrArg (fun f : AddChar (I → ZMod p) ℂ => f (Pi.single i 1)) hχ
      have hi : ZMod.stdAddChar (v i) = ZMod.stdAddChar (0 : ZMod p) := by
        simpa [χ] using h
      exact ZMod.injective_stdAddChar hi
  rw [Finset.sum_comm]
  simp_rw [orth]
  let K := LinearMap.ker A.mulVecLin
  have hcard : Fintype.card K = p ^ (Fintype.card J - A.rank) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    congr 1
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    have h' : A.rank + Module.finrank (ZMod p) K = Fintype.card J := by
      simpa only [Module.finrank_fintype_fun_eq_card, rank] using h
    omega
  have hsum : (∑ z : J → ZMod p, if A *ᵥ z = 0 then (p : ℂ) ^ Fintype.card I else 0) =
      (Fintype.card K : ℂ) * (p : ℂ) ^ Fintype.card I := by
    simp [Finset.sum_ite, Fintype.card_subtype, K]
  rw [hsum, hcard, Nat.cast_pow, ← pow_add]
  congr 1
  have hr := A.rank_le_card_width
  omega

/-- Flattening keeps every replica coordinate and every left and right vertex. -/
def splitReplicas {p n k : ℕ} :
    (Replica n k → L ⊕ R → ZMod p) ≃
      ((L × Replica n k → ZMod p) × (R × Replica n k → ZMod p)) where
  toFun x := (fun ur => x ur.2 (.inl ur.1), fun vr => x vr.2 (.inr vr.1))
  invFun yz r := Sum.elim (fun u => yz.1 (u, r)) (fun v => yz.2 (v, r))
  left_inv x := by funext r u; cases u <;> rfl
  right_inv yz := by cases yz; rfl

private lemma replicaMatrix_mulVec {p n k : ℕ} [NeZero n]
    (A : Matrix L R (ZMod p)) (c : L ⊕ R → Fin k)
    (z : R × Replica n k → ZMod p) (u : L) (r : Replica n k) :
    (replicaMatrix n k A c *ᵥ z) (u, r) =
      ∑ v, A u v * (z (v, r) -
        z (v, r + delta n k (c (.inr v)) - delta n k (c (.inl u)))) := by
  classical
  simp [Matrix.mulVec, dotProduct, replicaMatrix, Fintype.sum_prod_type,
    sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Translating the left coordinate makes the actual replica phase rectangular bilinear. -/
theorem phase_sum_eq_matrix {p n k : ℕ} [NeZero n]
    (A : Matrix L R (ZMod p)) (c : L ⊕ R → Fin k)
    (x : Replica n k → L ⊕ R → ZMod p) :
    (∑ r, (phase A (x r) - phase A (fun u => x (r + delta n k (c u)) u))) =
      (splitReplicas x).1 ⬝ᵥ (replicaMatrix n k A c *ᵥ (splitReplicas x).2) := by
  classical
  have hshift (u : L) (v : R) :
      (∑ r : Replica n k, A u v * x (r + delta n k (c (.inl u))) (.inl u) *
        x (r + delta n k (c (.inr v))) (.inr v)) =
      ∑ r : Replica n k, A u v * x r (.inl u) *
        x (r + delta n k (c (.inr v)) - delta n k (c (.inl u))) (.inr v) := by
    apply Fintype.sum_equiv (Equiv.addRight (delta n k (c (.inl u))))
    intro r
    change A u v * x (r + delta n k (c (.inl u))) (.inl u) *
      x (r + delta n k (c (.inr v))) (.inr v) =
      A u v * x (r + delta n k (c (.inl u))) (.inl u) *
        x (r + delta n k (c (.inl u)) + delta n k (c (.inr v)) -
          delta n k (c (.inl u))) (.inr v)
    congr 2
    congr 1
    abel
  simp only [phase, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [dotProduct, Fintype.sum_prod_type, replicaMatrix_mulVec,
    Finset.mul_sum, splitReplicas]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = ∑ v : R, ∑ r : Replica n k,
        (A u v * x r (.inl u) * x r (.inr v) -
          A u v * x (r + delta n k (c (.inl u))) (.inl u) *
            x (r + delta n k (c (.inr v))) (.inr v)) := Finset.sum_comm
    _ = ∑ v : R, ∑ r : Replica n k,
        x r (.inl u) * (A u v *
          (x r (.inr v) - x
            (r + delta n k (c (.inr v)) - delta n k (c (.inl u))) (.inr v))) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_sub_distrib, hshift]
      simp_rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := Finset.sum_comm

private lemma char_sum {p : ℕ} [NeZero p] {I : Type*} [Fintype I] (f : I → ZMod p) :
    ZMod.stdAddChar (∑ i, f i) = ∏ i, ZMod.stdAddChar (f i) := by
  have h := congrArg Additive.toMul
    (map_sum (AddChar.toAddMonoidHom ZMod.stdAddChar) f Finset.univ)
  rw [toMul_sum] at h
  exact h

private lemma char_star {p : ℕ} [NeZero p] (t : ZMod p) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

/-- The actual source contraction of every prime bipartite amplitude is the inverse rank power. -/
theorem sourceZ_rank {p n k : ℕ} [Fact p.Prime] [NeZero n]
    (A : Matrix L R (ZMod p)) (c : L ⊕ R → Fin k) :
    sourceZ p n k c (graphState A) = ((p : ℂ) ^ (replicaMatrix n k A c).rank)⁻¹ := by
  classical
  letI : DecidableEq (L ⊕ R) := Classical.decEq _
  letI : DecidableEq (L × Replica n k) := Classical.decEq _
  letI : DecidableEq (R × Replica n k) := Classical.decEq _
  let m := n ^ (k - 1)
  let N := Fintype.card (L ⊕ R)
  let K := replicaMatrix n k A c
  have hs : amplitudeScale p (L ⊕ R) * star (amplitudeScale p (L ⊕ R)) =
      ((p : ℂ) ^ N)⁻¹ := by
    rw [mul_comm]
    have h := Complex.conj_mul' (amplitudeScale p (L ⊕ R))
    rw [← Complex.ofReal_pow, scale_sq] at h
    simpa only [N, starRingEnd_apply, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast] using h
  have he (x : Replica n k → L ⊕ R → ZMod p) :
      (∏ r : Replica n k, graphState A (x r) *
        star (graphState A (fun u => x (r + delta n k (c u)) u))) =
      (((p : ℂ) ^ N)⁻¹) ^ m *
        ZMod.stdAddChar ((splitReplicas x).1 ⬝ᵥ (K *ᵥ (splitReplicas x).2)) := by
    have hterm (r : Replica n k) :
        graphState A (x r) * star (graphState A (fun u => x (r + delta n k (c u)) u)) =
        (amplitudeScale p (L ⊕ R) * star (amplitudeScale p (L ⊕ R))) *
          ZMod.stdAddChar (phase A (x r) -
            phase A (fun u => x (r + delta n k (c u)) u)) := by
      simp only [graphState, star_mul, char_star, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, hs]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    rw [← char_sum, phase_sum_eq_matrix]
  have hsum : (∑ x : Replica n k → L ⊕ R → ZMod p,
      ZMod.stdAddChar ((splitReplicas x).1 ⬝ᵥ (K *ᵥ (splitReplicas x).2))) =
        (p : ℂ) ^ (Fintype.card (L × Replica n k) +
          Fintype.card (R × Replica n k) - K.rank) := by
    calc
      _ = ∑ yz : (L × Replica n k → ZMod p) × (R × Replica n k → ZMod p),
          ZMod.stdAddChar (yz.1 ⬝ᵥ (K *ᵥ yz.2)) :=
        Fintype.sum_equiv splitReplicas _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        exact bilinear_sum K
  unfold sourceZ
  simp_rw [he]
  rw [← Finset.mul_sum, hsum]
  have hcard : Fintype.card (L × Replica n k) + Fintype.card (R × Replica n k) = N * m := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      N, m, Fintype.card_sum]
    ring
  rw [hcard, inv_pow, ← pow_mul]
  have hr : K.rank ≤ N * m := by
    have h := K.rank_le_card_width
    rw [← hcard]
    omega
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpow : (p : ℂ) ^ (N * m) = (p : ℂ) ^ (N * m - K.rank) * (p : ℂ) ^ K.rank := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [hpow]
  field_simp [hp]
  congr!

/-- The native contraction has the same positive real rank value. -/
theorem nativeZ_rank {p n k : ℕ} [Fact p.Prime] [NeZero n]
    (A : Matrix L R (ZMod p)) (c : L ⊕ R → Fin k) :
    nativeZ p n k c (graphState A) = ((p : ℂ) ^ (replicaMatrix n k A c).rank)⁻¹ := by
  rw [native_eq_conj_source, sourceZ_rank]
  simp

/-- The actual contraction is strictly positive and has zero imaginary part. -/
theorem nativeZ_positive {p n k : ℕ} [Fact p.Prime] [NeZero n]
    (A : Matrix L R (ZMod p)) (c : L ⊕ R → Fin k) :
    0 < (nativeZ p n k c (graphState A)).re ∧ (nativeZ p n k c (graphState A)).im = 0 := by
  rw [nativeZ_rank]
  have hval : ((p : ℂ) ^ (replicaMatrix n k A c).rank)⁻¹ =
      ((((p : ℝ) ^ (replicaMatrix n k A c).rank)⁻¹ : ℝ) : ℂ) := by
    simp
  rw [hval]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) _)

private theorem graphZ_one {p k : ℕ} [NeZero p]
    (A : Matrix L R (ZMod p)) (c : L ⊕ R → Fin k) :
    nativeZ p 1 k c (graphState A) = 1 := by
  rw [nativeZ_one]
  apply Complex.ofReal_eq_one.mpr
  convert graphState_normalized A using 1 <;> congr!

/-- The normalized entropy of the actual amplitude is the rectangular rank times log p. -/
theorem graphState_entropy {p n k : ℕ} [Fact p.Prime] [NeZero n]
    (hn : 2 ≤ n) (hk : 2 ≤ k) (A : Matrix L R (ZMod p)) (c : L ⊕ R → Fin k) :
    SPrime p n k c (graphState A) =
      ((replicaMatrix n k A c).rank : ℝ) * Real.log p /
        (((n : ℝ) - 1) * (n : ℝ) ^ (k - 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact sub_ne_zero.mpr h.ne'
  have hval : ((p : ℂ) ^ (replicaMatrix n k A c).rank)⁻¹ =
      ((((p : ℝ) ^ (replicaMatrix n k A c).rank)⁻¹ : ℝ) : ℂ) := by simp
  simp only [SPrime, if_neg (show k ≠ 1 by omega)]
  have hz : nativeZ p 1 k c (graphState A) = 1 := by
    convert graphZ_one A c using 1 <;> congr!
  rw [hz, one_pow, div_one, nativeZ_rank, hval]
  simp only [Complex.ofReal_re, Real.log_inv, Real.log_pow]
  have hnneg : (1 : ℝ) - n ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hn1))
  field_simp [hn0, hn1, hnneg]
  ring

end D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
