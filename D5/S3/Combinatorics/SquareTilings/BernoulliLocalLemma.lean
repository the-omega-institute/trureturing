/- GID: D5/S3/Combinatorics/SquareTilings/BernoulliLocalLemma
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop bernoulli local lemma for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.Probability.FiniteLovaszLocalLemma
import D5.S3.Combinatorics.SquareTilings.BernoulliIndependence
import D5.S3.Combinatorics.SquareTilings.BernoulliWeights
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Develop bernoulli local lemma for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Set

noncomputable def gkwBernoulliSetProb {n : ℕ} (p : ℝ) (A : Set (Fin n → Bool)) : ℝ :=
  gkwBernoulliProb p (fun x => x ∈ A)

theorem gkwBernoulliSetProb_mono {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) {n : ℕ} :
    Monotone (gkwBernoulliSetProb (n := n) p) := by
  classical
  intro A B h
  unfold gkwBernoulliSetProb gkwBernoulliProb
  apply gkwBernoulliMean_mono hp hp₁
  intro x
  by_cases hx : x ∈ A
  · simp [hx, h hx]
  · by_cases hxB : x ∈ B <;> simp [hx, hxB]

theorem gkwBernoulliSetProb_univ (p : ℝ) (n : ℕ) :
    gkwBernoulliSetProb (n := n) p univ = 1 := by
  classical
  unfold gkwBernoulliSetProb gkwBernoulliProb
  simp only [mem_univ, ite_true]
  simpa using gkwBernoulliMean_affine p 0 1 (fun _ : Fin n → Bool => 0)

theorem gkwBernoulliSetProb_diff (p : ℝ) {n : ℕ} (A B : Set (Fin n → Bool)) :
    gkwBernoulliSetProb p (A \ B) = gkwBernoulliSetProb p A -
      gkwBernoulliSetProb p (B ∩ A) := by
  classical
  unfold gkwBernoulliSetProb gkwBernoulliProb
  apply eq_sub_iff_add_eq.mpr
  rw [← gkwBernoulliMean_add]
  congr 1
  funext x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

open Classical in
noncomputable def gkwOverlapNeighbors {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (uses : ι → Fin n → Prop) (i : ι) : Finset ι :=
  Finset.univ.filter fun j => j ≠ i ∧ ∃ k, uses i k ∧ uses j k

private theorem bernoulliSetProb_eq_prob {n : ℕ} (p : ℝ) (A : Set (Fin n → Bool)) :
    gkwBernoulliSetProb p A =
      MathlibExt.Probability.Combinatorics.LovaszLocalLemma.prob (gkwBernoulliWeight p) A := by
  classical
  rw [gkwBernoulliSetProb, gkwBernoulliProb_eq_sum, Finset.sum_filter]
  rfl

open MathlibExt.Probability.Combinatorics.LovaszLocalLemma in
theorem gkw_bernoulli_local_lemma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {p x : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hx : 0 ≤ x) (hx₁ : x < 1)
    (uses : ι → Fin n → Prop) (event : ι → Set (Fin n → Bool)) (D : ℕ)
    (hUses : ∀ i a b, (∀ k, uses i k → a k = b k) → (a ∈ event i ↔ b ∈ event i))
    (hDegree : ∀ i, (gkwOverlapNeighbors uses i).card ≤ D)
    (hxD : x * D ≤ 1 / 2)
    (hSmall : ∀ i, gkwBernoulliSetProb p (event i) ≤ x / Real.exp 1)
    (s : Finset ι) : (1 - x) ^ s.card ≤ gkwBernoulliSetProb p (goodSet event s) := by
  classical
  let G : SimpleGraph ι :=
    { Adj := fun i j => i ≠ j ∧ ∃ k, uses i k ∧ uses j k
      symm := ⟨fun _ _ ⟨hij, k, hi, hj⟩ => ⟨hij.symm, k, hj, hi⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let W : (Fin n → Bool) → ℝ := gkwBernoulliWeight p
  have hW (marks : Fin n → Bool) : 0 ≤ W marks := by
    unfold W gkwBernoulliWeight
    exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  have hTotal : ∑ marks, W marks = 1 := by
    simpa [W, bernoulliSetProb_eq_prob, prob] using gkwBernoulliSetProb_univ p n
  have hMax : G.maxDegree ≤ D := by
    apply G.maxDegree_le_of_forall_degree_le
    intro i
    have hNeighbors : G.neighborFinset i = gkwOverlapNeighbors uses i := by
      ext j
      simp [G, gkwOverlapNeighbors, ne_comm]
    rw [SimpleGraph.degree, hNeighbors]
    exact hDegree i
  have hEvent (i : ι) : (∑ marks, if marks ∈ event i then W marks else 0) ≤
      x / Real.exp 1 := by
    simpa only [bernoulliSetProb_eq_prob, prob, W] using hSmall i
  have hIndependent (i : ι) (S : Finset ι)
      (hS : ∀ j ∈ S, j ∉ insert i (G.neighborSet i)) :
      (∑ marks, if marks ∈ event i ∧ ∀ j ∈ S, marks ∈ event j then W marks else 0) =
        (∑ marks, if marks ∈ event i then W marks else 0) *
        (∑ marks, if ∀ j ∈ S, marks ∈ event j then W marks else 0) := by
    have hAnd := gkwBernoulliProb_and_of_disjoint p (uses i) (fun k => ∃ j ∈ S, uses j k)
      (fun marks => marks ∈ event i) (fun marks => ∀ j ∈ S, marks ∈ event j)
      (hUses i)
      (fun a b hab => forall_congr' fun j => forall_congr' fun hj =>
        hUses j a b fun k hk => hab k ⟨j, hj, hk⟩)
      (by
        intro k hk
        rintro ⟨j, hj, hjk⟩
        apply hS j hj
        apply Set.mem_insert_of_mem
        exact ⟨fun e => hS j hj (Set.mem_insert_iff.mpr (Or.inl e.symm)), k, hk, hjk⟩)
    simpa only [gkwBernoulliProb_eq_sum, Finset.sum_filter, W] using hAnd
  have hScale : Real.exp 1 * (x / Real.exp 1) = x := by
    field_simp [Real.exp_ne_zero]
  have hPower : (1 : ℝ) / Real.exp 1 ≤ (1 - x) ^ D := calc
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
    _ ≤ _ := by
      have h := one_add_mul_le_pow (show -2 ≤ -x by linarith) D
      rw [sub_eq_add_neg]
      linarith only [h, hxD]
  rw [bernoulliSetProb_eq_prob]
  have h := (main_induction W hW hTotal event G (x / Real.exp 1) D
    (div_nonneg hx (Real.exp_pos _).le) hMax hEvent hIndependent
    (by rw [hScale]; linarith) (by rwa [hScale]) s.card s le_rfl).1
  rwa [hScale] at h

end GKW
