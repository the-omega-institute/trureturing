/- GID: D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaSaturation
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/MultiEntropy/TripartiteReplicaSaturation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Factorization of the merged marginal characterizes replica saturation. -/

import D5.S3.Quantum.Information.MultiEntropy.TripartiteReplicaCoarseGraining
import D5.S3.Quantum.Information.MultiEntropy.TracePowerSaturation
import D5.S3.Quantum.Information.MultiEntropy.ReplicaProductInvariance

/-! Saturation of the finite tripartite replica bound. -/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace D5.S3.Quantum.Information.MultiEntropyPositivityRefutation.ReplicaTorusTransfer

open CQReplica (stateEquiv densityAB densityB mergeAB mergeAC mergeBC)
open CQReplicaRegroupingSupplier (tensorOp)
open CQReplica.GramTracePowerBound

open private tensor_pow tensor_trace from
  D5.S3.Quantum.Information.MultiEntropy.CQReplicaCoarseGraining
open private densityB_posSemidef densityB_swapAB densityB_swapBC amplitudeMatrix
  densityAB_eq_gram from
  D5.S3.Quantum.Information.MultiEntropy.TripartiteReplicaCoarseGraining

variable {L : Fin 3 → Type*}

-- In the namespace of ReplicaTorusTransfer, with its same imports.
-- Local AC entries carry the conjugate convention of V.
private def marginalAC [Fintype (L 1)] (ψ : ((i : Fin 3) → L i) → ℂ) :
    Matrix (L 2 × L 0) (L 2 × L 0) ℂ :=
  fun p q => ∑ b : L 1, star (ψ (stateEquiv.symm ((p.2, b), p.1))) *
    ψ (stateEquiv.symm ((q.2, b), q.1))

private theorem V_mul_conjTranspose_apply [Fintype (L 1)] (n : ℕ)
    (ψ : ((i : Fin 3) → L i) → ℂ)
    (p q : (Fin n → L 2) × (Fin n → L 0)) :
    (V n ψ * (V n ψ)ᴴ) p q =
      ∏ j : Fin n, marginalAC ψ (p.1 j, p.2 j) (q.1 j, q.2 j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
    star_prod, star_star, ← Finset.prod_mul_distrib, marginalAC]
  exact (Fintype.prod_sum fun (j : Fin n) (b : L 1) =>
    star (ψ (stateEquiv.symm ((p.2 j, b), p.1 j))) *
      ψ (stateEquiv.symm ((q.2 j, b), q.1 j))).symm

open Fin.NatCast in
private theorem advanceA_pow_apply (n : ℕ) [NeZero n] (m : ℕ)
    (p : (Fin n → L 2) × (Fin n → L 0)) :
    (advanceA (L := L) n ^ m) p = (p.1, fun j => p.2 (j + (m : Fin n))) := by
  induction m generalizing p with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, add_zero]
  | succ m ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    refine Prod.ext ?_ ?_
    · rfl
    · funext j
      simp [advanceA, Nat.cast_succ, add_assoc]

open Fin.NatCast in
private theorem P_pow_order [Fintype (L 0)] [Fintype (L 2)]
    [DecidableEq (L 0)] [DecidableEq (L 2)] (n : ℕ) [NeZero n] :
    P (L := L) n ^ n = 1 := by
  have hh : advanceA (L := L) n ^ n = 1 := by
    apply Equiv.ext
    intro p
    rw [advanceA_pow_apply]
    simp
  change Matrix.permMatrixHom (R := ℂ) (advanceA (L := L) n) ^ n = 1
  rw [← map_pow, hh, map_one]

private def couplingAC [Fintype (L 1)] (ψ : ((i : Fin 3) → L i) → ℂ)
    (a : L 0 × L 0) (c : L 2 × L 2) : ℂ :=
  marginalAC ψ (c.1, a.1) (c.2, a.2)

private theorem commute_gram_iff_invariant [∀ i, Fintype (L i)]
    [DecidableEq (L 0)] [DecidableEq (L 2)] (n : ℕ) [NeZero n]
    (ψ : ((i : Fin 3) → L i) → ℂ) :
    Commute (P (L := L) n) (V n ψ * (V n ψ)ᴴ) ↔
      ∀ (a : Fin n → L 0 × L 0) (c : Fin n → L 2 × L 2),
        (∏ i, couplingAC ψ (a i) (c i)) =
          ∏ i, couplingAC ψ (a (i + 1)) (c i) := by
  let G := V n ψ * (V n ψ)ᴴ
  let σ := advanceA (L := L) n
  have hmat : Commute (P (L := L) n) G ↔ ∀ p q, G p q = G (σ p) (σ q) := by
    change (σ.symm.toPEquiv.toMatrix * G = G * σ.symm.toPEquiv.toMatrix) ↔ _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    simp only [Equiv.symm_symm]
    constructor
    · intro h p q
      have he := congrArg (fun M => M (σ p) q) h
      simpa only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply] using he
    · intro h
      apply Matrix.ext
      intro p q
      simpa only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply] using h (σ.symm p) q
  rw [hmat]
  constructor
  · intro h a c
    have he := h (fun i => (c i).1, fun i => (a i).1) (fun i => (c i).2, fun i => (a i).2)
    simpa only [G, σ, V_mul_conjTranspose_apply, couplingAC, advanceA, Equiv.coe_fn_mk] using he
  · intro h p q
    have he := h (fun i => (p.2 i, q.2 i)) (fun i => (p.1 i, q.1 i))
    simpa only [G, σ, V_mul_conjTranspose_apply, couplingAC, advanceA, Equiv.coe_fn_mk] using he

private theorem commute_gram_iff_factorization [∀ i, Fintype (L i)]
    [DecidableEq (L 0)] [DecidableEq (L 2)] (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (ψ : ((i : Fin 3) → L i) → ℂ) :
    Commute (P (L := L) n) (V n ψ * (V n ψ)ᴴ) ↔
      ∃ (gA : L 0 × L 0 → ℂ) (gC : L 2 × L 2 → ℂ),
        ∀ a c, couplingAC ψ a c = gA a * gC c := by
  classical
  rw [commute_gram_iff_invariant]
  let σ : Equiv.Perm (Fin n) := Equiv.addRight 1
  have hσ : ∃ i, σ i ≠ i := by
    refine ⟨0, ?_⟩
    change (0 : Fin n) + 1 ≠ 0
    rw [zero_add]
    intro he
    have hv := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega), Fin.val_zero] at hv
    omega
  by_cases h : ∃ a c, couplingAC ψ a c ≠ 0
  · obtain ⟨a, c, h⟩ := h
    exact D5.S3.Quantum.Information.MultiEntropy.ReplicaProductInvariance.factorization_iff
      σ hσ h
  · push Not at h
    constructor
    · intro _
      exact ⟨0, 0, by simp [h]⟩
    · intro _ a c
      simp only [h]

private theorem factorization_iff_product_of_marginals
    {A C : Type*} [Fintype A] [Fintype C] (f : (A × A) → (C × C) → ℂ)
    (hnorm : ∑ a : A, ∑ c : C, f (a, a) (c, c) = 1) :
    (∃ (gA : A × A → ℂ) (gC : C × C → ℂ), ∀ a c, f a c = gA a * gC c) ↔
      ∀ a c, f a c =
        (∑ z : C, f a (z, z)) * (∑ z : A, f (z, z) c) := by
  constructor
  · rintro ⟨gA, gC, hg⟩ a c
    have htr : (∑ a : A, gA (a, a)) * (∑ c : C, gC (c, c)) = 1 := by
      simpa only [hg, ← Finset.mul_sum, ← Finset.sum_mul] using hnorm
    simp only [hg, ← Finset.mul_sum, ← Finset.sum_mul]
    calc
      gA a * gC c = (gA a * gC c) * 1 := by rw [mul_one]
      _ = (gA a * gC c) * ((∑ z : A, gA (z, z)) * (∑ z : C, gC (z, z))) := by
        rw [htr]
      _ = _ := by ac_rfl
  · intro h
    exact ⟨(fun a => ∑ z : C, f a (z, z)), (fun c => ∑ z : A, f (z, z) c), h⟩

private theorem couplingAC_trace [∀ i, Fintype (L i)]
    (ψ : ((i : Fin 3) → L i) → ℂ) (hψ : IsUnitState ψ) :
    ∑ a : L 0, ∑ c : L 2, couplingAC ψ (a, a) (c, c) = 1 := by
  unfold couplingAC marginalAC
  have hsum :
      (∑ x, star (ψ x) * ψ x) =
        ∑ k : (L 0 × L 1) × L 2, star (ψ (stateEquiv.symm k)) * ψ (stateEquiv.symm k) := by
    apply Fintype.sum_equiv (stateEquiv (L := L))
    intro k
    simp only [Equiv.symm_apply_apply]
  simp only [Fintype.sum_prod_type] at hsum
  calc
    _ = ∑ a : L 0, ∑ b : L 1, ∑ c : L 2,
        star (ψ (stateEquiv.symm ((a, b), c))) * ψ (stateEquiv.symm ((a, b), c)) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ x, star (ψ x) * ψ x := hsum.symm
    _ = 1 := by
      unfold IsUnitState at hψ
      simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
        hψ, Complex.ofReal_one]

/-- The reduced state on the first and third parties is a product of its marginals. -/
def mergedACProduct [∀ i, Fintype (L i)] (ψ : ((i : Fin 3) → L i) → ℂ) : Prop :=
  ∀ a c, couplingAC ψ a c =
    (∑ z : L 2, couplingAC ψ a (z, z)) * (∑ z : L 0, couplingAC ψ (z, z) c)

private theorem saturates_mergeAC_iff [∀ i, Fintype (L i)] (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (ψ : ((i : Fin 3) → L i) → ℂ) (hψ : IsUnitState ψ) :
    (E n 3 ψ = E n 2 (mergeAC ψ) ^ n ↔ mergedACProduct ψ) ∧
    (‖E n 3 ψ‖ = (E n 2 (mergeAC ψ)).re ^ n ↔ mergedACProduct ψ) := by
  classical
  have hn' : 0 < n := by omega
  let G := V n ψ * (V n ψ)ᴴ
  have hG : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have hP : (P (L := L) n)ᴴ * P n = 1 := by
    unfold P
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  have hE : E n 3 ψ = ((P (L := L) n * G) ^ n).trace := by
    rw [E_eq_trace_R_pow, R_eq_V_conjTranspose_mul_P_mul_V,
      Matrix.mul_assoc (V n ψ)ᴴ (P (L := L) n) (V n ψ),
      trace_rectangular_mul_pow (V n ψ)ᴴ (P (L := L) n * V n ψ) hn',
      Matrix.mul_assoc]
  have htrace : (G ^ n).trace = E n 2 (mergeAC ψ) ^ n := by
    rw [(E_merge_trace_moments n ψ).2.2]
    unfold G
    rw [trace_rectangular_mul_pow (V n ψ) (V n ψ)ᴴ hn',
      V_conjTranspose_mul_V_eq_tensorOp_densityB, tensor_pow, tensor_trace,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnrm : ‖(G ^ n).trace‖ = (G ^ n).trace.re := by
    simpa only [Complex.ofReal_re] using
      congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hG.pow n).trace_nonneg).symm
  have hreal : (G ^ n).trace.re = (E n 2 (mergeAC ψ)).re ^ n := by
    rw [htrace]
    have hy : 0 ≤ E n 2 (mergeAC ψ) := by
      rw [(E_merge_trace_moments n ψ).2.2]
      exact ((densityB_posSemidef ψ).pow n).trace_nonneg
    rw [Complex.eq_coe_norm_of_nonneg hy, ← Complex.ofReal_pow]
    simp only [Complex.ofReal_re]
  have habs := norm_trace_unitary_mul_pow_eq_iff_commute hG hP hn (P_pow_order n)
  have hproduct : Commute (P (L := L) n) G ↔ mergedACProduct ψ :=
    (commute_gram_iff_factorization n hn ψ).trans
      (factorization_iff_product_of_marginals _ (couplingAC_trace ψ hψ))
  rw [hE, ← htrace, ← hreal]
  refine ⟨?_, habs.trans hproduct⟩
  constructor
  · intro he
    exact hproduct.mp (habs.mp ((congrArg norm he).trans hnrm))
  · intro hp
    rw [(hproduct.mpr hp).mul_pow, P_pow_order, one_mul]

private theorem relabel_isUnitState [localFintype : ∀ i, Fintype (L i)]
    (σ : Equiv.Perm (Fin 3)) {ψ : ((i : Fin 3) → L i) → ℂ} (hψ : IsUnitState ψ) :
    @IsUnitState 3 (fun i => L (σ i)) (fun i => localFintype (σ i)) (relabel σ ψ) := by
  unfold IsUnitState relabel at *
  exact ((Equiv.piCongrLeft L σ).sum_comp (fun x => Complex.normSq (ψ x))).trans hψ

private theorem E_mergeAC_swapAB [localFintype : ∀ i, Fintype (L i)]
    (n : ℕ) [NeZero n] (ψ : ((i : Fin 3) → L i) → ℂ) :
    E n 2 (mergeAC (relabel (Equiv.swap 0 1) ψ)) = E n 2 (mergeBC ψ) := by
  classical
  have h := (E_merge_trace_moments n (relabel (Equiv.swap 0 1) ψ)).2.2
  rw [densityB_swapAB] at h
  exact h.trans (E_merge_trace_moments n ψ).2.1.symm

private theorem E_mergeAC_swapBC [localFintype : ∀ i, Fintype (L i)]
    (n : ℕ) [NeZero n] (hn : 0 < n) (ψ : ((i : Fin 3) → L i) → ℂ) :
    E n 2 (mergeAC (relabel (Equiv.swap 1 2) ψ)) = E n 2 (mergeAB ψ) := by
  classical
  have h := (E_merge_trace_moments n (relabel (Equiv.swap 1 2) ψ)).2.2
  rw [densityB_swapBC] at h
  have htrace : Matrix.trace
      (((amplitudeMatrix ψ)ᴴ * amplitudeMatrix ψ).transpose ^ n) =
      Matrix.trace (densityAB ψ ^ n) := by
    rw [← Matrix.transpose_pow, Matrix.trace_transpose,
      ← trace_rectangular_mul_pow (amplitudeMatrix ψ) (amplitudeMatrix ψ)ᴴ hn,
      ← densityAB_eq_gram]
  exact h.trans (htrace.trans (E_merge_trace_moments n ψ).1.symm)

/-- For every pair merger of a normalized finite tripartite state, saturation
occurs exactly when the reduced state on the two merged parties is a product. -/
theorem E_saturation_iff_all_mergers [localFintype : ∀ i, Fintype (L i)]
    (n : ℕ) [NeZero n] (hn : 2 ≤ n) (ψ : ((i : Fin 3) → L i) → ℂ) (hψ : IsUnitState ψ) :
    ((E n 3 ψ = E n 2 (mergeAB ψ) ^ n ↔ mergedACProduct (relabel (Equiv.swap 1 2) ψ)) ∧
      (‖E n 3 ψ‖ = (E n 2 (mergeAB ψ)).re ^ n ↔ mergedACProduct (relabel (Equiv.swap 1 2) ψ))) ∧
    ((E n 3 ψ = E n 2 (mergeBC ψ) ^ n ↔ mergedACProduct (relabel (Equiv.swap 0 1) ψ)) ∧
      (‖E n 3 ψ‖ = (E n 2 (mergeBC ψ)).re ^ n ↔ mergedACProduct (relabel (Equiv.swap 0 1) ψ))) ∧
    ((E n 3 ψ = E n 2 (mergeAC ψ) ^ n ↔ mergedACProduct ψ) ∧
      (‖E n 3 ψ‖ = (E n 2 (mergeAC ψ)).re ^ n ↔ mergedACProduct ψ)) := by
  have hn' : 0 < n := by omega
  have hab := saturates_mergeAC_iff n hn _ (relabel_isUnitState (Equiv.swap 1 2) hψ)
  have hbc := saturates_mergeAC_iff n hn _ (relabel_isUnitState (Equiv.swap 0 1) hψ)
  rw [E_swap_BC, E_mergeAC_swapBC n hn'] at hab
  rw [E_swap_AB, E_mergeAC_swapAB] at hbc
  exact ⟨hab, hbc, saturates_mergeAC_iff n hn ψ hψ⟩

#print axioms E_saturation_iff_all_mergers

end D5.S3.Quantum.Information.MultiEntropyPositivityRefutation.ReplicaTorusTransfer
