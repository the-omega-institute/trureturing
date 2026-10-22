/- GID: D5/S3/Quantum/Entanglement/PrimeBipartitePauli
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/PrimeBipartitePauli
   mirror-E: none(waiver:generic-identity)
   anchors: []
   utility: none
   digest: Tensor products of native window Weyl operators for prime graph amplitudes. -/

import D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
import D5.S3.Quantum.Entanglement.PrimeReplicaCovariance

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Entanglement.PrimeBipartiteReplica

open Matrix D5.S3.Observer.WindowRegister
open scoped BigOperators Classical

variable {V L R : Type*} [Fintype V] [Fintype L] [Fintype R]
  [DecidableEq V] [DecidableEq L] [DecidableEq R]

/-- Native cyclic shifts followed by native clocks, with a central standard phase. -/
def pauliOp {p : ℕ} [NeZero p] (t : ZMod p) (a b : V → ZMod p) :
    Matrix (V → ZMod p) (V → ZMod p) ℂ :=
  fun x y => ZMod.stdAddChar t *
    ∏ u, (shiftMatrix p ^ (a u).val * clockMatrix p ^ (b u).val) (x u) (y u)

/-- An actual nonzero amplitude spanning a unique common positive Pauli eigenline. -/
def IsPurePrimePauliStabilizer (p : ℕ) [NeZero p] (ψ : (V → ZMod p) → ℂ) : Prop :=
  ψ ≠ 0 ∧ ∃ S : Finset (ZMod p × (V → ZMod p) × (V → ZMod p)),
    ∀ φ : (V → ZMod p) → ℂ,
      (∀ g ∈ S, pauliOp g.1 g.2.1 g.2.2 *ᵥ φ = φ) ↔ ∃ z : ℂ, φ = z • ψ

private lemma shift_pow_entry {p : ℕ} [NeZero p] (n : ℕ) (x y : ZMod p) :
    (shiftMatrix p ^ n) x y = if y = x - (n : ZMod p) then 1 else 0 := by
  induction n generalizing x y with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, ih, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, one_mul, shiftMatrix, Matrix.circulant_apply]
    congr 1
    apply propext
    push_cast
    constructor <;> intro h <;> linear_combination -h

private lemma clock_pow_entry {p : ℕ} [NeZero p] (n : ℕ) (x y : ZMod p) :
    (clockMatrix p ^ n) x y = if x = y then ZMod.stdAddChar ((n : ZMod p) * y) else 0 := by
  have hroot : windowRoot p = ZMod.stdAddChar (1 : ZMod p) := by
    simpa [windowRoot] using (ZMod.stdAddChar_coe (N := p) (1 : ℤ)).symm
  have hc (z : ZMod p) : windowRoot p ^ z.val = ZMod.stdAddChar z := by
    rw [hroot, ← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
  simp only [clockMatrix, Matrix.diagonal_pow, Pi.pow_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst x
    rw [hc, ← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  · rfl

private lemma weyl_entry {p : ℕ} [NeZero p] (a b x y : ZMod p) :
    (shiftMatrix p ^ a.val * clockMatrix p ^ b.val) x y =
      if y = x - a then ZMod.stdAddChar (b * y) else 0 := by
  simp [Matrix.mul_apply, shift_pow_entry, clock_pow_entry, ZMod.natCast_zmod_val]

/-- The tensor Weyl action is the computational-basis shift with its positive clock phase. -/
theorem pauliOp_action {p : ℕ} [NeZero p] (t : ZMod p) (a b : V → ZMod p)
    (ψ : (V → ZMod p) → ℂ) (x : V → ZMod p) :
    (pauliOp t a b *ᵥ ψ) x =
      ZMod.stdAddChar (t + b ⬝ᵥ (x - a)) * ψ (x - a) := by
  have he (y : V → ZMod p) :
      pauliOp t a b x y =
        if y = x - a then ZMod.stdAddChar (t + b ⬝ᵥ y) else 0 := by
    simp only [pauliOp, weyl_entry, Fintype.prod_ite_zero]
    have hy : (∀ u, y u = x u - a u) ↔ y = x - a := by
      exact funext_iff.symm
    simp only [hy]
    split_ifs
    · rw [AddChar.map_add_eq_mul]
      congr 1
      have h := congrArg Additive.toMul
        (map_sum (AddChar.toAddMonoidHom ZMod.stdAddChar)
          (fun u => b u * y u) Finset.univ)
      rw [toMul_sum] at h
      exact h.symm
    · simp
  simp [Matrix.mulVec, dotProduct, he]

/-- The linear part of translating the bipartite phase. -/
def phaseGradient {p : ℕ} (A : Matrix L R (ZMod p)) (a : L ⊕ R → ZMod p) :
    L ⊕ R → ZMod p :=
  Sum.elim (fun u => ∑ v, A u v * a (.inr v)) (fun v => ∑ u, A u v * a (.inl u))

private lemma phase_translate {p : ℕ} (A : Matrix L R (ZMod p))
    (a x : L ⊕ R → ZMod p) :
    phase A a + phaseGradient A a ⬝ᵥ (x - a) + phase A (x - a) = phase A x := by
  have hg : phaseGradient A a ⬝ᵥ (x - a) =
      ∑ u, ∑ v, (A u v * a (.inr v) * (x (.inl u) - a (.inl u)) +
        A u v * a (.inl u) * (x (.inr v) - a (.inr v))) := by
    simp only [dotProduct, Fintype.sum_sum_type, phaseGradient, Sum.elim_inl,
      Sum.elim_inr, Pi.sub_apply, Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hg]
  simp only [phase, Pi.sub_apply]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The normalized amplitude is an actual unique common eigenline of native Pauli tensors. -/
theorem graphState_pauli {p : ℕ} [NeZero p] (A : Matrix L R (ZMod p)) :
    IsPurePrimePauliStabilizer p (graphState A) := by
  have hs : amplitudeScale p (L ⊕ R) ≠ 0 := by
    simp only [amplitudeScale, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact (Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) _)).ne'
  have hfix (a : L ⊕ R → ZMod p) :
      pauliOp (phase A a) a (phaseGradient A a) *ᵥ graphState A = graphState A := by
    funext x
    rw [pauliOp_action, graphState, graphState]
    calc
      ZMod.stdAddChar (phase A a + phaseGradient A a ⬝ᵥ (x - a)) *
        (amplitudeScale p (L ⊕ R) * ZMod.stdAddChar (phase A (x - a))) =
          amplitudeScale p (L ⊕ R) * ZMod.stdAddChar
            (phase A a + phaseGradient A a ⬝ᵥ (x - a) + phase A (x - a)) := by
        simp only [AddChar.map_add_eq_mul]
        ring
      _ = _ := by rw [phase_translate]
  refine ⟨?_, Finset.univ.image (fun a : L ⊕ R → ZMod p =>
    (phase A a, a, phaseGradient A a)), ?_⟩
  · intro hz
    have h := graphState_normalized A
    rw [hz] at h
    simp at h
  · intro φ
    constructor
    · intro hφ
      have he (x : L ⊕ R → ZMod p) :
          φ x = ZMod.stdAddChar (phase A x) * φ 0 := by
        have hx := congrFun (hφ (phase A x, x, phaseGradient A x)
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)) x
        rw [pauliOp_action] at hx
        simpa using hx.symm
      refine ⟨φ 0 / amplitudeScale p (L ⊕ R), ?_⟩
      funext x
      rw [he x, Pi.smul_apply, smul_eq_mul, graphState]
      field_simp
    · rintro ⟨z, rfl⟩ g hg
      rcases Finset.mem_image.mp hg with ⟨a, _, rfl⟩
      rw [Matrix.mulVec_smul, hfix]

/-- Computational-basis vertex equivalences transport the actual native Pauli action. -/
theorem pauliOp_reindex_action {W : Type*} [Fintype W] [DecidableEq W]
    {p : ℕ} [NeZero p] (e : V ≃ W) (t : ZMod p) (a b : V → ZMod p)
    (ψ : (V → ZMod p) → ℂ) (x : W → ZMod p) :
    (pauliOp t (a ∘ e.symm) (b ∘ e.symm) *ᵥ reindexState e ψ) x =
      (pauliOp t a b *ᵥ ψ) (x ∘ e) := by
  rw [pauliOp_action, pauliOp_action]
  have hd : (b ∘ e.symm) ⬝ᵥ (x - a ∘ e.symm) = b ⬝ᵥ (x ∘ e - a) := by
    apply Fintype.sum_equiv e.symm
    intro w
    simp
  rw [hd]
  have hx : (x - a ∘ e.symm) ∘ e = x ∘ e - a := by
    funext v
    simp only [Function.comp_apply, Pi.sub_apply, Equiv.symm_apply_apply]
  exact congrArg (fun y => ZMod.stdAddChar (t + b ⬝ᵥ (x ∘ e - a)) * ψ y) hx

/-- The full common Pauli eigenline property is preserved by vertex equivalences. -/
theorem pauli_reindex {W : Type*} [Fintype W] [DecidableEq W]
    {p : ℕ} [NeZero p] (e : V ≃ W) (ψ : (V → ZMod p) → ℂ)
    (hψ : IsPurePrimePauliStabilizer p ψ) :
    IsPurePrimePauliStabilizer p (reindexState e ψ) := by
  rcases hψ with ⟨hne, S, hS⟩
  let tr : (ZMod p × (V → ZMod p) × (V → ZMod p)) →
      (ZMod p × (W → ZMod p) × (W → ZMod p)) :=
    fun g => (g.1, g.2.1 ∘ e.symm, g.2.2 ∘ e.symm)
  have hi (φ : (W → ZMod p) → ℂ) :
      reindexState e (reindexState e.symm φ) = φ := by
    funext x
    simp [reindexState, Function.comp_def]
  have hb (φ : (W → ZMod p) → ℂ) :
      (∀ g ∈ S.image tr, pauliOp g.1 g.2.1 g.2.2 *ᵥ φ = φ) ↔
      ∀ g ∈ S, pauliOp g.1 g.2.1 g.2.2 *ᵥ reindexState e.symm φ = reindexState e.symm φ := by
    constructor
    · intro h g hg
      funext x
      have ht := congrFun (h (tr g) (Finset.mem_image.mpr ⟨g, hg, rfl⟩)) (x ∘ e.symm)
      have hp := pauliOp_reindex_action e g.1 g.2.1 g.2.2 (reindexState e.symm φ) (x ∘ e.symm)
      rw [hi] at hp
      simp only [Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hp
      simpa [tr, reindexState, Function.comp_def] using hp.symm.trans ht
    · intro h g hg
      rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
      funext x
      have ht := congrFun (h g₀ hg₀) (x ∘ e)
      have hp := pauliOp_reindex_action e g₀.1 g₀.2.1 g₀.2.2 (reindexState e.symm φ) x
      rw [hi] at hp
      simp only [Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hp
      simpa [tr, reindexState, Function.comp_def] using hp.trans ht
  refine ⟨?_, S.image tr, ?_⟩
  · intro hz
    apply hne
    funext x
    have he := congrFun hz (x ∘ e.symm)
    simpa [reindexState, Function.comp_def] using he
  · intro φ
    rw [hb, hS]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      funext x
      have he := congrFun hz (x ∘ e)
      simpa [reindexState, Function.comp_def] using he
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      funext x
      simp [reindexState, Function.comp_def]

end D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
