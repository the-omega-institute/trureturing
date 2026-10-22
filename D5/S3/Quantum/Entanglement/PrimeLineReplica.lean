/- GID: D5/S3/Quantum/Entanglement/PrimeLineReplica
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/PrimeLineReplica
   mirror-E: none(waiver:generic-identity)
   anchors: []
   utility: none
   digest: Actual replica contractions of uniform prime-field line amplitudes. -/

import D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Entanglement.PrimeBipartiteReplica

open Matrix
open scoped BigOperators Classical

def lineState {p : ℕ} [NeZero p] {V : Type*} (o : V) (w : V → ZMod p) (x : V → ZMod p) : ℂ :=
  if ∀ i, x i = w i * x o then (((Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ) else 0

def lineConstraint {p n : ℕ} [NeZero n] {V : Type*} (k : ℕ) (o : V) (c : V → Fin k) (w : V → ZMod p) :
    Matrix (Replica n k × V) (Replica n k) (ZMod p) :=
  fun ri s => w ri.2 * ((if s = ri.1 + delta n k (c ri.2) then 1 else 0) -
    (if s = ri.1 + delta n k (c o) then 1 else 0))

private lemma lineConstraint_mulVec {p n : ℕ} [NeZero n] {V : Type*} (k : ℕ) (o : V) (c : V → Fin k)
    (w : V → ZMod p) (t : Replica n k → ZMod p) (r : Replica n k) (i : V) :
    (lineConstraint (p := p) (n := n) k o c w *ᵥ t) (r, i) =
      w i * (t (r + delta n k (c i)) - t (r + delta n k (c o))) := by
  simp [lineConstraint, Matrix.mulVec, dotProduct, mul_sub, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem lineState_replica {p n : ℕ} [Fact p.Prime] [NeZero n] {V : Type*} [Fintype V]
    (k : ℕ) (o : V) (c : V → Fin k) (w : V → ZMod p) (hw : w o = 1) :
    nativeZ p n k c (lineState o w) =
      ((p : ℂ) ^ (lineConstraint (p := p) (n := n) k o c w).rank)⁻¹ := by
  let P (x : V → ZMod p) := ∀ i, x i = w i * x o
  let Good (x : Replica n k → V → ZMod p) :=
    ∀ r, P (x r) ∧ P (fun i => x (r + delta n k (c i)) i)
  let M := lineConstraint (p := p) (n := n) k o c w
  let K := LinearMap.ker M.mulVecLin
  let e : K ≃ {x : Replica n k → V → ZMod p // Good x} :=
    { toFun := fun t => ⟨fun r i => w i * t.1 r, by
        intro r
        constructor
        · intro i; simp [P, hw]
        · intro i
          have ht0 : M *ᵥ t.1 = 0 := t.2
          have ht := congrFun ht0 (r, i)
          rw [lineConstraint_mulVec] at ht
          simp only [Pi.zero_apply] at ht
          change w i * t.1 (r + delta n k (c i)) =
            w i * (w o * t.1 (r + delta n k (c o)))
          rw [hw, one_mul]
          linear_combination ht⟩
      invFun := fun x => ⟨fun r => x.1 r o, by
        change M *ᵥ (fun r => x.1 r o) = 0
        funext ri
        rcases ri with ⟨r, i⟩
        rw [lineConstraint_mulVec]
        simp only [Pi.zero_apply]
        have h₁ := (x.2 (r + delta n k (c i))).1 i
        have h₂ := (x.2 r).2 i
        change x.1 (r + delta n k (c i)) i =
          w i * x.1 (r + delta n k (c o)) o at h₂
        change x.1 (r + delta n k (c i)) i =
          w i * x.1 (r + delta n k (c i)) o at h₁
        linear_combination h₂ - h₁⟩
      left_inv := by intro t; apply Subtype.ext; funext r; simp [hw]
      right_inv := by
        intro x
        apply Subtype.ext
        funext r i
        exact ((x.2 r).1 i).symm }
  have hc : Fintype.card {x : Replica n k → V → ZMod p // Good x} =
      p ^ (Fintype.card (Replica n k) - M.rank) := by
    rw [← Fintype.card_congr e, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    congr 1
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    have h' : M.rank + Module.finrank (ZMod p) K = Fintype.card (Replica n k) := by
      simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card] using h
    omega
  have hs : star ((((Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ)) *
      ((((Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ)) = (p : ℂ)⁻¹ := by
    have hr : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
      rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    calc
      _ = (((Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ) := by simp
      _ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := congrArg Complex.ofReal hr
      _ = (p : ℂ)⁻¹ := by simp
  have ht (x : Replica n k → V → ZMod p) (r : Replica n k) :
      star (lineState o w (x r)) * lineState o w (fun i => x (r + delta n k (c i)) i) =
      if P (x r) ∧ P (fun i => x (r + delta n k (c i)) i) then (p : ℂ)⁻¹ else 0 := by
    unfold lineState
    by_cases h₁ : P (x r)
    · by_cases h₂ : P (fun i => x (r + delta n k (c i)) i)
      · rw [if_pos h₁, if_pos h₂, if_pos (And.intro h₁ h₂)]
        exact hs
      · have hnot : ¬ (P (x r) ∧ P (fun i => x (r + delta n k (c i)) i)) :=
          fun h => h₂ h.2
        rw [if_pos h₁, if_neg h₂, mul_zero, if_neg hnot]
    · have hnot : ¬ (P (x r) ∧ P (fun i => x (r + delta n k (c i)) i)) :=
        fun h => h₁ h.1
      rw [if_neg h₁, star_zero, zero_mul, if_neg hnot]
  have hp (x : Replica n k → V → ZMod p) :
      (∏ r, star (lineState o w (x r)) *
        lineState o w (fun i => x (r + delta n k (c i)) i)) =
      if Good x then ((p : ℂ)⁻¹) ^ Fintype.card (Replica n k) else 0 := by
    by_cases hg : Good x
    · rw [if_pos hg]
      calc
        _ = ∏ _r : Replica n k, (p : ℂ)⁻¹ := by
          apply Finset.prod_congr rfl
          intro r _
          rw [ht, if_pos (hg r)]
        _ = _ := by simp
    · rw [if_neg hg]
      change ¬ ∀ r, P (x r) ∧ P (fun i => x (r + delta n k (c i)) i) at hg
      obtain ⟨r, hr⟩ := not_forall.mp hg
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [ht, if_neg hr])
  unfold nativeZ
  simp_rw [hp]
  have hsum : (∑ x : Replica n k → V → ZMod p,
      if Good x then ((p : ℂ)⁻¹) ^ Fintype.card (Replica n k) else 0) =
      (Fintype.card {x : Replica n k → V → ZMod p // Good x} : ℂ) *
        ((p : ℂ)⁻¹) ^ Fintype.card (Replica n k) := by
    calc
      _ = ((Finset.univ.filter Good).card : ℂ) *
          ((p : ℂ)⁻¹) ^ Fintype.card (Replica n k) := by
        rw [Finset.sum_ite]
        simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [Fintype.card_subtype]
  rw [hsum, hc, Nat.cast_pow, inv_pow]
  have hr := M.rank_le_card_width
  have hpow : (p : ℂ) ^ Fintype.card (Replica n k) =
      (p : ℂ) ^ (Fintype.card (Replica n k) - M.rank) * (p : ℂ) ^ M.rank := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [hpow]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp [hp]
  congr!

/-- The support is an actual prime-field line, so the square-root scale normalizes it. -/
theorem lineState_normalized {p : ℕ} [NeZero p] {V : Type*} [Fintype V]
    (o : V) (w : V → ZMod p) (hw : w o = 1) :
    ∑ x : V → ZMod p, ‖lineState o w x‖ ^ 2 = 1 := by
  let P (x : V → ZMod p) := ∀ i, x i = w i * x o
  let e : ZMod p ≃ {x : V → ZMod p // P x} :=
    { toFun a := ⟨fun i => w i * a, by intro i; simp [P, hw]⟩
      invFun x := x.1 o
      left_inv a := by simp [hw]
      right_inv x := by
        apply Subtype.ext
        funext i
        exact (x.2 i).symm }
  have hcard : (Finset.univ.filter P).card = p := by
    have h := (Fintype.card_congr e).symm.trans (ZMod.card p)
    simpa only [Fintype.card_subtype] using h
  have hx (x : V → ZMod p) : ‖lineState o w x‖ ^ 2 =
      if P x then (p : ℝ)⁻¹ else 0 := by
    simp only [lineState]
    split_ifs <;> simp_all [P, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      inv_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg p)]
  classical
  calc
    (∑ x : V → ZMod p, ‖lineState o w x‖ ^ 2) =
        ∑ x : V → ZMod p, if P x then (p : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact hx x
    _ = ((Finset.univ.filter P).card : ℝ) * (p : ℝ)⁻¹ := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by
      rw [hcard]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p))

/-- The normalized entropy uses the rank of the actual translation constraints. -/
theorem lineState_entropy {p n k : ℕ} [Fact p.Prime] [NeZero n]
    {V : Type*} [Fintype V] (o : V) (c : V → Fin k) (w : V → ZMod p)
    (hw : w o = 1) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    SPrime p n k c (lineState o w) =
      ((lineConstraint (p := p) (n := n) k o c w).rank : ℝ) * Real.log p /
        (((n : ℝ) - 1) * (n : ℝ) ^ (k - 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact sub_ne_zero.mpr h.ne'
  have hz : nativeZ p 1 k c (lineState o w) = 1 := by
    rw [nativeZ_one]
    apply Complex.ofReal_eq_one.mpr
    exact lineState_normalized o w hw
  have hval : ((p : ℂ) ^ (lineConstraint (p := p) (n := n) k o c w).rank)⁻¹ =
      ((((p : ℝ) ^ (lineConstraint (p := p) (n := n) k o c w).rank)⁻¹ : ℝ) : ℂ) := by simp
  simp only [SPrime, if_neg (show k ≠ 1 by omega)]
  rw [hz, one_pow, div_one, lineState_replica k o c w hw, hval]
  simp only [Complex.ofReal_re, Real.log_inv, Real.log_pow]
  have hnneg : (1 : ℝ) - n ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hn1))
  field_simp [hn0, hn1, hnneg]
  ring

end D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
