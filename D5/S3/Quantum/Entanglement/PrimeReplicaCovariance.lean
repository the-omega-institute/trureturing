/- GID: D5/S3/Quantum/Entanglement/PrimeReplicaCovariance
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/PrimeReplicaCovariance
   mirror-E: none(waiver:generic-identity)
   anchors: []
   utility: none
   digest: Computational-basis reindexing of actual prime-dimensional replica contractions. -/

import D5.S3.Quantum.Entanglement.PrimeBipartiteReplica

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Entanglement.PrimeBipartiteReplica

open scoped BigOperators Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Pull an actual amplitude back along a vertex equivalence. -/
def reindexState {p : ℕ} (e : V ≃ W) (ψ : (V → ZMod p) → ℂ)
    (x : W → ZMod p) : ℂ := ψ (x ∘ e)

private def reindexConfigurations {p n k : ℕ} (e : V ≃ W) :
    (Replica n k → W → ZMod p) ≃ (Replica n k → V → ZMod p) where
  toFun x r v := x r (e v)
  invFun y r w := y r (e.symm w)
  left_inv x := by funext r w; simp
  right_inv y := by funext r v; simp

/-- Vertex covariance retains the actual amplitude and every allocated local coordinate. -/
theorem nativeZ_reindex {p n k : ℕ} [NeZero p] [NeZero n] (e : V ≃ W)
    (c : W → Fin k) (ψ : (V → ZMod p) → ℂ) :
    nativeZ p n k c (reindexState e ψ) = nativeZ p n k (c ∘ e) ψ := by
  unfold nativeZ reindexState
  apply Fintype.sum_equiv (reindexConfigurations e)
  intro x
  rfl

/-- The source convention obeys the same vertex covariance. -/
theorem sourceZ_reindex {p n k : ℕ} [NeZero p] [NeZero n] (e : V ≃ W)
    (c : W → Fin k) (ψ : (V → ZMod p) → ℂ) :
    sourceZ p n k c (reindexState e ψ) = sourceZ p n k (c ∘ e) ψ := by
  unfold sourceZ reindexState
  apply Fintype.sum_equiv (reindexConfigurations e)
  intro x
  rfl

/-- Normalized replica entropies obey vertex covariance at every index. -/
theorem SPrime_reindex {p n k : ℕ} [NeZero p] [NeZero n] (e : V ≃ W)
    (c : W → Fin k) (ψ : (V → ZMod p) → ℂ) :
    SPrime p n k c (reindexState e ψ) = SPrime p n k (c ∘ e) ψ := by
  simp only [SPrime, nativeZ_reindex]

/-- Reindexing preserves the actual Hilbert norm, including empty vertex types. -/
theorem norm_reindex {p : ℕ} [NeZero p] (e : V ≃ W) (ψ : (V → ZMod p) → ℂ) :
    ∑ x : W → ZMod p, ‖reindexState e ψ x‖ ^ 2 = ∑ x : V → ZMod p, ‖ψ x‖ ^ 2 := by
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (ZMod p)))
  intro x
  rfl

private def barycentric (n q : ℕ) : (Fin q → ZMod n) ≃
    {f : Fin (q + 1) → ZMod n // ∑ j, f j = 0} where
  toFun r := ⟨Fin.lastCases (-∑ i, r i) r, by simp [Fin.sum_univ_castSucc]⟩
  invFun f i := f.1 i.castSucc
  left_inv r := by funext i; simp
  right_inv f := by
    apply Subtype.ext
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have h := f.2
      rw [Fin.sum_univ_castSucc] at h
      simpa only [Fin.lastCases_last] using neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left h)
    · simp

private def zeroSumPerm (n q : ℕ) (σ : Equiv.Perm (Fin (q + 1))) :
    {f : Fin (q + 1) → ZMod n // ∑ j, f j = 0} ≃
      {f : Fin (q + 1) → ZMod n // ∑ j, f j = 0} where
  toFun f := ⟨f.1 ∘ σ.symm, by simpa only [Function.comp_apply, Equiv.sum_comp] using f.2⟩
  invFun f := ⟨f.1 ∘ σ, by simpa only [Function.comp_apply, Equiv.sum_comp] using f.2⟩
  left_inv f := by apply Subtype.ext; funext j; simp
  right_inv f := by apply Subtype.ext; funext j; simp

/-- The replica-coordinate change associated with a permutation of all party labels. -/
def partyReplicaEquiv (n q : ℕ) (σ : Equiv.Perm (Fin (q + 1))) :
    Replica n (q + 1) ≃ Replica n (q + 1) :=
  (barycentric n q).trans ((zeroSumPerm n q σ).trans (barycentric n q).symm)

private lemma lift_delta (n q : ℕ) (j i : Fin (q + 1)) :
    (barycentric n q (delta n (q + 1) j)).1 i =
      (if i = j then 1 else 0) - (if i = Fin.last q then 1 else 0) := by
  refine Fin.lastCases ?_ (fun t => ?_) j
  · have h : delta n (q + 1) (Fin.last q) = 0 := by
      funext a
      simp [delta, show a.val ≠ q by omega]
    rw [h]
    refine Fin.lastCases ?_ (fun a => ?_) i <;> simp [barycentric]
  · have h : delta n (q + 1) t.castSucc = Pi.single t 1 := by
      funext a
      simp [delta, Fin.ext_iff, Pi.single_apply]
    rw [h]
    have hne : Fin.last q ≠ t.castSucc := by
      intro he
      have hv := congrArg Fin.val he
      dsimp at hv
      omega
    refine Fin.lastCases ?_ (fun a => ?_) i <;> simp [barycentric, Pi.single_apply, hne]

private lemma partyReplicaEquiv_translate (n q : ℕ) (σ : Equiv.Perm (Fin (q + 1)))
    (r : Replica n (q + 1)) (j : Fin (q + 1)) :
    partyReplicaEquiv n q σ (r + delta n (q + 1) j) =
      partyReplicaEquiv n q σ r + delta n (q + 1) (σ j) -
        delta n (q + 1) (σ (Fin.last q)) := by
  have ha (a b : Fin q → ZMod n) (i : Fin (q + 1)) :
      (barycentric n q (a + b)).1 i =
        (barycentric n q a).1 i + (barycentric n q b).1 i := by
    refine Fin.lastCases ?_ (fun t => ?_) i <;>
      simp [barycentric, Finset.sum_add_distrib, add_comm]
  funext i
  change (barycentric n q (r + delta n (q + 1) j)).1 (σ.symm i.castSucc) = _
  rw [ha, lift_delta]
  change (barycentric n q r).1 (σ.symm i.castSucc) +
    ((if σ.symm i.castSucc = j then 1 else 0) -
      (if σ.symm i.castSucc = Fin.last q then 1 else 0)) =
    (barycentric n q r).1 (σ.symm i.castSucc) +
      (if i.val = (σ j).val then 1 else 0) -
      (if i.val = (σ (Fin.last q)).val then 1 else 0)
  have h₁ : σ.symm i.castSucc = j ↔ i.val = (σ j).val := by
    rw [Equiv.symm_apply_eq, Fin.ext_iff]
    rfl
  have h₂ : σ.symm i.castSucc = Fin.last q ↔ i.val = (σ (Fin.last q)).val := by
    rw [Equiv.symm_apply_eq, Fin.ext_iff]
    rfl
  simp only [h₁, h₂]
  ring

private def partyConfigurations {p n q : ℕ} (σ : Equiv.Perm (Fin (q + 1))) :
    (Replica n (q + 1) → V → ZMod p) ≃ (Replica n (q + 1) → V → ZMod p) where
  toFun x r := x (partyReplicaEquiv n q σ r)
  invFun y r := y ((partyReplicaEquiv n q σ).symm r)
  left_inv x := by funext r; simp
  right_inv y := by funext r; simp

/-- Permuting party labels preserves the actual contraction, including the reference party. -/
theorem nativeZ_party_permutation {p n q : ℕ} [NeZero p] [NeZero n]
    (σ : Equiv.Perm (Fin (q + 1))) (c : V → Fin (q + 1))
    (ψ : (V → ZMod p) → ℂ) :
    nativeZ p n (q + 1) (σ ∘ c) ψ = nativeZ p n (q + 1) c ψ := by
  unfold nativeZ
  symm
  apply Fintype.sum_equiv (partyConfigurations σ).symm
  intro x
  change (∏ r, star (ψ (x r)) * ψ (fun u => x (r + delta n (q + 1) (c u)) u)) = _
  -- Both products may be reindexed independently; the common reference translation cancels.
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  · apply Fintype.prod_equiv (partyReplicaEquiv n q σ)
    intro r
    simp [partyConfigurations]
  · apply Fintype.prod_equiv ((partyReplicaEquiv n q σ).trans
      (Equiv.addRight (-delta n (q + 1) (σ (Fin.last q)))))
    intro r
    congr 1
    funext u
    simp only [partyConfigurations, Equiv.symm_apply_apply, Equiv.trans_apply,
      Equiv.addRight, Function.comp_apply]
    congr 1
    apply (partyReplicaEquiv n q σ).injective
    rw [partyReplicaEquiv_translate, Equiv.apply_symm_apply]
    change _ = partyReplicaEquiv n q σ r +
      (-delta n (q + 1) (σ (Fin.last q))) + delta n (q + 1) (σ (c u))
    abel

/-- The normalized entropy is independent of the enumeration of party blocks. -/
theorem SPrime_party_permutation {p n q : ℕ} [NeZero p] [NeZero n]
    (σ : Equiv.Perm (Fin (q + 1))) (c : V → Fin (q + 1))
    (ψ : (V → ZMod p) → ℂ) :
    SPrime p n (q + 1) (σ ∘ c) ψ = SPrime p n (q + 1) c ψ := by
  simp only [SPrime, nativeZ_party_permutation]

end D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
