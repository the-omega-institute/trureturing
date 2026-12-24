/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Repeating the 2^d - 1 simplex cells q times gives rank 1 + (2^d - 1) 4^(q 2^(d-1)). -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes

/-! Repeated simplex codes and the ranks of their code laws.

The simplex code of dimension `d` has one cell for every nonempty `v ⊆ Fin d` and one word for
every `u ⊆ Fin d`, the set of the cells `v` with `|u ∩ v|` odd. Repeating every cell `q ≥ 1` times
gives `N = q * (2 ^ d - 1)` cells. The code is closed under symmetric difference and covers every
cell, and each of its `2 ^ d - 1` nonempty words has `q * 2 ^ (d - 1)` cells. Hence the uniform
law on the code is fair, has nonnegative flip values, and has rank
`1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))`. This number is the dimension of a feature map of a
nonnegative marginal reading of `N` unit-quaternion cells.

For `q = 3` and `d = p ≥ 2` the number of cells is `N = 3 * 2 ^ p - 3`, and the rank is
`1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)`: it exceeds the general lower bound by
`2 ^ p * 2 ^ (N - 1)`. -/

noncomputable section

open scoped InnerProductSpace Quaternion symmDiff

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes

/-- Repeated simplex code. For `q ≥ 1` and `N = q * (2 ^ d - 1)` there is a family `K` of sets of
cells that contains the empty set, is closed under symmetric difference and covers every cell,
with `∑ S ∈ K, 4 ^ |S| = 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))`. For `d ≥ 1` the condition
`q ≥ 1` is needed: without cells the sum is at most `1`, while the right-hand side is `2 ^ d`. -/
theorem exists_code_rank_eq_repeated {d q N : ℕ} (hq : 1 ≤ q) (hN : N = q * (2 ^ d - 1)) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (∀ a, ∃ S ∈ K, a ∈ S) ∧
        ∑ S ∈ K, 4 ^ S.card = 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : N = 0 := by simpa using hN
    exact ⟨{∅}, by simp, by simp, fun a => a.elim0, by simp⟩
  have hcard : Fintype.card (Fin N) = Fintype.card (Fin q × {v : Finset (Fin d) // v ≠ ∅}) := by
    simp [hN, Fintype.card_subtype_compl]
  let e := Fintype.equivOfCardEq hcard
  obtain ⟨K, h0, hK, hcov, hsum⟩ := exists_code_of_column (fun a => (e a).2.1) (fun a => (e a).2.2)
    (fun i => ⟨e.symm (⟨0, hq⟩, ⟨{i}, Finset.singleton_ne_empty i⟩), by simp⟩)
    (Finset.singleton_ne_empty (⟨0, hd⟩ : Fin d)) (q * 2 ^ (d - 1)) (q * 2 ^ (d - 1))
    fun u hu => by
      have hprod : q * 2 ^ (d - 1) = ((Finset.univ : Finset (Fin q)) ×ˢ
          Finset.univ.filter fun v => Odd (u ∩ v).card).card := by
        rw [Finset.card_product, Finset.card_fin, card_odd_meet hu]
      rw [ite_self, hprod]
      refine Finset.card_bij (fun a _ => ((e a).1, (e a).2.1)) (fun a ha => ?_)
        (fun a _ b _ hab => ?_) (fun x hx => ?_)
      · simpa [word] using ha
      · rw [Prod.mk.injEq] at hab
        exact e.injective (Prod.ext hab.1 (Subtype.ext hab.2))
      · have hx2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
        have hne : x.2 ≠ ∅ := by
          intro h
          simp [h] at hx2
        exact ⟨e.symm (x.1, ⟨x.2, hne⟩), by simpa [word] using hx2, by simp⟩
  refine ⟨K, h0, hK, hcov, hsum.trans ?_⟩
  rw [add_assoc, ← add_mul]
  congr 2
  have := pow_succ 2 (d - 1)
  have := Nat.two_pow_pos (d - 1)
  rw [Nat.sub_add_cancel hd] at *
  omega

/-- The code law of a repeated simplex code. For `q ≥ 1` and `N = q * (2 ^ d - 1)` there is
a family `K` of sets of cells, containing the empty set and closed under symmetric difference,
whose uniform law `codeLaw K` is fair, has nonnegative flip values and has rank
`∑ S with 0 < codeLaw K S, 4 ^ |S| = 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))`. -/
theorem exists_codeLaw_rank_eq_repeated {d q N : ℕ} (hq : 1 ≤ q)
    (hN : N = q * (2 ^ d - 1)) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      IsFairLaw (codeLaw K) ∧ (∀ A, 0 ≤ mixture (codeLaw K) 1 (signFlip A)) ∧
        ∑ S with 0 < codeLaw K S, 4 ^ S.card = 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1)) := by
  obtain ⟨K, hK0, hK, hcov, hrank⟩ := exists_code_rank_eq_repeated hq hN
  refine ⟨K, hK0, hK, (isFairLaw_codeLaw_iff hK).mpr hcov, fun A => ?_,
    (rank_codeLaw K).trans hrank⟩
  rw [mixture_one_flip_codeLaw hK0 hK]
  split_ifs <;> norm_num

/-- For `q ≥ 1` and `N = q * (2 ^ d - 1)` some nonnegative marginal reading of `N` unit-quaternion
cells has a feature map into the real Euclidean space of dimension
`1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))`. -/
theorem exists_feature_dim_eq_repeated {d q N : ℕ} (hq : 1 ≤ q) (hN : N = q * (2 ^ d - 1)) :
    ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
        ∃ φ : (Fin N → unitary ℍ[ℝ]) →
            EuclideanSpace ℝ (Fin (1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1)))),
          ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ := by
  obtain ⟨K, -, -, hc, hf, hrank⟩ := exists_codeLaw_rank_eq_repeated hq hN
  have hκ := hc.isMarginalReading_mixture
  refine ⟨mixture (codeLaw K), hκ, fun x y => (Finset.le_inf' _ _ fun A _ => hf A).trans
    (hκ.isLeast.2 ⟨(x, y), rfl⟩), ?_⟩
  have h := (least_feature_rank hc.nonneg).1
  rw [Set.mem_ofPred_eq, hrank] at h
  exact h

/-- For `p ≥ 2` and `N = 3 * 2 ^ p - 3` cells there is a fair law with nonnegative flip values
whose rank `∑ S with 0 < c S, 4 ^ |S|` is
`1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)`. For `p = 1`, where `N = 3`, the repeated
code has rank `65` while this number is `57`. -/
theorem exists_rank_eq_triple {p N : ℕ} (hp : 2 ≤ p) (hN : N = 3 * 2 ^ p - 3) :
    ∃ c : Finset (Fin N) → ℝ, IsFairLaw c ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
      ∑ S with 0 < c S, 4 ^ S.card =
        1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1) := by
  obtain ⟨K, -, -, hc, hf, hrank⟩ :=
    exists_codeLaw_rank_eq_repeated (d := p) (q := 3) (N := N) (by norm_num) (by omega)
  refine ⟨codeLaw K, hc, hf, hrank.trans ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 2 := ⟨p - 2, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ j = n + 1 := ⟨2 ^ j - 1, by have := Nat.two_pow_pos j; omega⟩
  have h1 : 2 ^ (j + 2 - 1) = 2 * n + 2 := by
    rw [show j + 2 - 1 = j + 1 by omega, pow_succ, hn]
    ring
  have h2 : 2 ^ (j + 2) = 4 * n + 4 := by
    rw [pow_add, hn]
    ring
  have h3 : rankFactor N = 60 * n + 44 := by
    unfold rankFactor
    split_ifs <;> omega
  rw [h1, h3, h2, show N - 1 = 12 * n + 8 by omega, show 4 * n + 4 - 1 = 4 * n + 3 by omega,
    show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
    show 2 * (3 * (2 * n + 2)) = 12 * n + 8 + 4 by ring, pow_add 2 (12 * n + 8)]
  ring

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex
