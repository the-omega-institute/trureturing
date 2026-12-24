/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticCounting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticCounting
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Quadratic Counting for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerPairCancellation

section

open Polynomial BlattnerAffine BlattnerFoldCount

namespace BlattnerOrdered

def LabelWords (K : ℕ) (a b c : Bool) :=
  {w : OrderedWord K // ModFourLabel (edgeSign w) K a b c ∧ (polynomial w).natDegree = 2}

private def reindex (k : ℕ) : OrderedWord (k+3) ≃ Word (edges (k+2)) :=
  Equiv.arrowCongr (finCongr (edges_eq_pow_sub (k+2)).symm) (Equiv.refl Bool)

private theorem reindex_edgeSign (k : ℕ) (w : OrderedWord (k+3)) :
    edgeSign (reindex k w) = edgeSign w := by
  funext i
  unfold edgeSign
  have he := edges_eq_pow_sub (k+2)
  change edges (k+2) = 2^(k+3)-2 at he
  by_cases h : i < edges (k+2)
  · have h' : i < 2^(k+3)-2 := by omega
    simp [h, h', reindex, Equiv.arrowCongr, finCongr]
  · have h' : ¬i < 2^(k+3)-2 := by omega
    simp [h, h']

theorem card_zero_label (K : ℕ) (hK : 4 ≤ K) :
    Nat.card (LabelWords K false false false) = 2^(K-1) := by
  let k := K-3
  have hk : K = k+3 := by dsimp [k]; omega
  rw [hk, show k+3-1=k+2 by omega]
  refine (Nat.card_congr (Equiv.subtypeEquiv (reindex k) (fun w => ?_))).trans
    (card_matchingPolynomial_zero_residue_degree_two k)
  rw [reindex_edgeSign]
  rfl

theorem degree_one_of_linear_label (K : ℕ) (hK : 4 ≤ K) (w : OrderedWord K)
    (hl : ModFourLabel (edgeSign w) K true false false) (hd : (polynomial w).natDegree ≤ 3) :
    (polynomial w).natDegree = 1 := by
  let k := K-3
  have hk : K = k+3 := by dsimp [k]; omega
  have hk' : 1 ≤ k := by dsimp [k]; omega
  revert w
  rw [hk]
  intro w hl hd
  have hw := reindex_edgeSign k w
  have hmatch : matching (reindex k w) = polynomial w := by
    rw [matching_eq_matchingPolynomial, hw]
    rfl
  rw [← hmatch] at hd ⊢
  exact BlattnerFoldCount.degree_one_of_linear_label k hk' _ (by rw [hw]; exact hl) hd

theorem cubic_bit_false_of_degree_two (K : ℕ) (w : OrderedWord K) (a b c : Bool)
    (hl : ModFourLabel (edgeSign w) K a b c) (hd : (polynomial w).natDegree = 2) : c = false := by
  have hz : (polynomial w).coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  unfold ModFourLabel at hl
  rw [label_form] at hl
  have h := congrArg (fun p : (ZMod 4)[X] => p.coeff 3) hl
  change ((polynomial w).map _).coeff 3 = _ at h
  rw [coeff_map, hz, map_zero] at h
  simp only [coeff_add, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow] at h
  cases c
  · rfl
  · exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) (by simpa [bit] using h))

/-- This premise states the remaining necessity direction for a quadratic label.
Its members are original ordered words and the central pair is excluded. -/
def CancellationComplete (a : Bool) : Prop :=
  ∀ k ≥ 1, ∀ w : LabelWords (k+3) a true false,
    PairCancellation (edgeSign w.1) (edges k+1)

theorem card_label_with_square (K : ℕ) (hK : 4 ≤ K) (a : Bool)
    (complete : CancellationComplete a) :
    Nat.card (LabelWords K a true false) = 2^(K-1) := by
  let k := K-3
  have hk : K = k+3 := by dsimp [k]; omega
  have hk' : 1 ≤ k := by dsimp [k]; omega
  rw [hk, show k+3-1=k+2 by omega]
  refine (Nat.card_congr (Equiv.subtypeEquivRight (fun w => ?_))).trans
    (card_paired_degree_two k a)
  exact ⟨fun hw => ⟨hw.1, hw.2, complete k hk' ⟨w, hw⟩⟩, fun hw => ⟨hw.1, hw.2.1⟩⟩

private def labelA (i : Fin 3) : Bool := decide (i.val = 2)
private def labelB (i : Fin 3) : Bool := decide (i.val ≠ 0)

private theorem degreeTwo_exists_label (K : ℕ) (hK : 4 ≤ K) (w : OrderedWord K)
    (hd : (polynomial w).natDegree = 2) :
    ∃ i : Fin 3, ModFourLabel (edgeSign w) K (labelA i) (labelB i) false := by
  obtain ⟨a, b, c, hl⟩ := exists_mod_four_label (edgeSign w) K
    (fun e _ => edgeSign_sign w e) (by change (polynomial w).natDegree ≤ 3; omega)
  have hc := cubic_bit_false_of_degree_two K w a b c hl hd
  subst c
  cases a <;> cases b
  · exact ⟨0, hl⟩
  · exact ⟨1, hl⟩
  · have h := degree_one_of_linear_label K hK w hl (by omega)
    omega
  · exact ⟨2, hl⟩

private theorem quadratic_label_injective (i j : Fin 3)
    (h₁ : labelA i = labelA j) (h₂ : labelB i = labelB j) : i = j := by
  have h : ∀ i j : Fin 3, labelA i = labelA j → labelB i = labelB j → i = j := by decide
  exact h i j h₁ h₂

theorem card_degree_two (K : ℕ) (hK : 4 ≤ K)
    (complete_square : CancellationComplete false) (complete_linear_square : CancellationComplete true) :
    Nat.card {w : Fin (2^K-2) → Bool // (polynomial w).natDegree = 2} = 3*2^(K-1) := by
  let f : (Σ i : Fin 3, LabelWords K (labelA i) (labelB i) false) →
      {w : OrderedWord K // (polynomial w).natDegree = 2} := fun ⟨_, w⟩ => ⟨w.1, w.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro ⟨i, w⟩ ⟨j, v⟩ h
      have hv : w.1 = v.1 :=
        congrArg (fun y : {w : OrderedWord K // (polynomial w).natDegree = 2} => y.val) h
      have hl : ModFourLabel (edgeSign w.1) K (labelA j) (labelB j) false := hv ▸ v.2.1
      obtain ⟨ha, hb, _⟩ := mod_four_label_unique w.2.1 hl
      have hij := quadratic_label_injective i j ha hb
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hv)
    · rintro ⟨w, hd⟩
      obtain ⟨i, hi⟩ := degreeTwo_exists_label K hK w hd
      exact ⟨⟨i, w, hi, hd⟩, rfl⟩
  let (i : Fin 3) : Finite (LabelWords K (labelA i) (labelB i) false) := by
    unfold LabelWords
    infer_instance
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma, Fin.sum_univ_three]
  change Nat.card (LabelWords K false false false) + Nat.card (LabelWords K false true false) +
    Nat.card (LabelWords K true true false) = _
  rw [card_zero_label K hK, card_label_with_square K hK false complete_square,
    card_label_with_square K hK true complete_linear_square]
  omega


end BlattnerOrdered

end
