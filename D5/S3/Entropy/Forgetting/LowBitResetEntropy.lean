/- GID: D5/S3/Entropy/Forgetting/LowBitResetEntropy
   generality: I
   mirror-B: D5/B/S3/Entropy/Forgetting/LowBitResetEntropy
   mirror-E: none(waiver:finite-low-bit-reset)
   anchors: []
   utility: none
   digest: The exact Shannon loss and equality condition of a deterministic low-bit reset. -/

import D5.S3.Entropy.Forgetting.DeterministicEntropyEquality
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S3.Entropy.Forgetting.LowBitResetEntropy

open scoped BigOperators

open D5.S3.Entropy.MaxEntropy (shannonEntropy)
open D5.S3.Entropy.Forgetting.CapacityMonotone (pushforward)
open D5.S3.Entropy.Forgetting.DeterministicEntropyEquality
  (pushforward_entropy_eq_iff_injective_on_support)

private abbrev pairWord (n : ℕ) : Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv

/-- Replace the low bit by zero while preserving the quotient by two. -/
def lowBitReset {n : ℕ} (x : Fin (n * 2)) : Fin (n * 2) :=
  pairWord n (((pairWord n).symm x).1, 0)

private theorem reset_pair (i : Fin n) (b : Fin 2) :
    lowBitReset (pairWord n (i, b)) = pairWord n (i, 0) := by
  simp [lowBitReset]

private theorem sum_by_pair (p : Fin (n * 2) → ℝ) :
    (∑ w, p w) = ∑ i : Fin n, (p (pairWord n (i, 0)) + p (pairWord n (i, 1))) := by
  rw [← (pairWord n).sum_comp p, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

private theorem pushforward_pair (p : Fin (n * 2) → ℝ) (i : Fin n) (b : Fin 2) :
    pushforward lowBitReset p (pairWord n (i, b)) =
      if b = 0 then p (pairWord n (i, 0)) + p (pairWord n (i, 1)) else 0 := by
  classical
  unfold pushforward
  rw [sum_by_pair]
  simp only [reset_pair, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h : b = 0
  · subst b
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      simp [hij]
    · simp
  · simp [h, Ne.symm h]

/-- Every possible output of a low-bit reset has exactly two preimages.
The output carrier consists of one even word per original pair. -/
theorem reset_carrier_and_fibers (n : ℕ) :
    let erase := lowBitReset (n := n)
    Nat.card (Set.range erase) = n ∧
      ∀ y ∈ Set.range erase, Nat.card {x // erase x = y} = 2 := by
  dsimp
  let out : Fin n ≃ Set.range (lowBitReset (n := n)) :=
    Equiv.ofBijective (fun i => ⟨pairWord n (i, 0), pairWord n (i, (0 : Fin 2)), reset_pair i 0⟩)
      ⟨fun _ _ h => congrArg Prod.fst ((pairWord n).injective (congrArg Subtype.val h)), by
        rintro ⟨y, x, rfl⟩
        obtain ⟨⟨i, b⟩, rfl⟩ := (pairWord n).surjective x
        exact ⟨i, Subtype.ext (reset_pair i b).symm⟩⟩
  refine ⟨(Nat.card_congr out.symm).trans (Nat.card_fin n), ?_⟩
  rintro y ⟨x, rfl⟩
  obtain ⟨⟨i, b⟩, rfl⟩ := (pairWord n).surjective x
  rw [reset_pair]
  let e : {x // lowBitReset x = pairWord n (i, 0)} ≃ Fin 2 :=
    Equiv.ofBijective (fun x => ((pairWord n).symm x.val).2) ⟨by
      rintro ⟨x, hx⟩ ⟨z, hz⟩ h
      apply Subtype.ext
      apply (pairWord n).symm.injective
      exact Prod.ext (congrArg Prod.fst ((pairWord n).injective hx) |>.trans
        (congrArg Prod.fst ((pairWord n).injective hz)).symm) h, by
      intro t
      exact ⟨⟨pairWord n (i, t), reset_pair i t⟩, by simp⟩⟩
  exact (Nat.card_congr e).trans (Nat.card_fin 2)

private theorem log_card_of_uniform {m : ℕ} (hm : 0 < m) :
    shannonEntropy (fun _ : Fin m => (m : ℝ)⁻¹) = Real.log (m : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp [shannonEntropy, Real.negMulLog, Real.log_inv, hm']

/-- Clearing the low bit of a uniform word loses exactly one Shannon bit,
computed by dividing the nats lost by the natural logarithm of two. -/
theorem uniform_reset_shannon_bit (n : ℕ) (hn : 0 < n) :
    let erase := lowBitReset (n := n)
    let mass : Fin (n * 2) → ℝ := fun _ => ((n * 2 : ℕ) : ℝ)⁻¹
    (shannonEntropy mass - shannonEntropy (pushforward erase mass)) / Real.log 2 = 1 := by
  intro erase mass
  have hm' : (n : ℝ) ≠ 0 := by positivity
  have hdouble : (((n * 2 : ℕ) : ℝ)⁻¹ + ((n * 2 : ℕ) : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
    push_cast
    field_simp
    ring
  have hout : shannonEntropy (pushforward lowBitReset mass) = Real.log (n : ℝ) := by
    unfold shannonEntropy
    rw [sum_by_pair]
    simp only [pushforward_pair, mass, hdouble, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
      Real.negMulLog_zero, add_zero]
    exact log_card_of_uniform hn
  rw [hout, log_card_of_uniform (by omega), Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul hm' (by norm_num), add_sub_cancel_left]
  exact div_self (ne_of_gt (Real.log_pos (by norm_num)))

/-- A reset preserves Shannon entropy exactly when at most one state in each
pair carries positive mass. -/
theorem reset_preserves_entropy_iff {n : ℕ} (p : Fin (n * 2) → ℝ)
    (hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) :
    let erase := lowBitReset (n := n)
    shannonEntropy (pushforward erase p) = shannonEntropy p ↔
      ∀ i : Fin n, p (pairWord n (i, 0)) = 0 ∨ p (pairWord n (i, 1)) = 0 := by
  intro erase
  rw [pushforward_entropy_eq_iff_injective_on_support p erase hp]
  constructor
  · intro h i
    by_contra! hz
    have he := h hz.1 hz.2 ((reset_pair i 0).trans (reset_pair i 1).symm)
    exact Fin.zero_ne_one (congrArg Prod.snd ((pairWord n).injective he))
  · intro h x hx y hy hxy
    obtain ⟨⟨i, b⟩, rfl⟩ := (pairWord n).surjective x
    obtain ⟨⟨j, t⟩, rfl⟩ := (pairWord n).surjective y
    have hij : i = j := congrArg Prod.fst ((pairWord n).injective
      ((reset_pair i b).symm.trans (hxy.trans (reset_pair j t))))
    subst j
    fin_cases b <;> fin_cases t
    · rfl
    · exact ((h i).elim hx hy).elim
    · exact ((h i).elim hy hx).elim
    · rfl

end D5.S3.Entropy.Forgetting.LowBitResetEntropy
