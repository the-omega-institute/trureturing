/- GID: D5/S3/Combinatorics/SquareTilings/BernoulliLocalLemma
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop bernoulli local lemma for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.BernoulliIndependence
import D5.S3.Combinatorics.SquareTilings.LocalLemmaBound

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

theorem gkwBernoulliSetProb_nonneg {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {n : ℕ} (A : Set (Fin n → Bool)) : 0 ≤ gkwBernoulliSetProb p A := by
  classical
  unfold gkwBernoulliSetProb gkwBernoulliProb
  have h := gkwBernoulliMean_mono hp hp₁ (fun _ : Fin n → Bool => 0)
    (fun x => @ite ℝ (x ∈ A) (Classical.propDecidable _) 1 0) (fun x => by split_ifs <;> norm_num)
  have hZero : gkwBernoulliMean p (fun _ : Fin n → Bool => 0) = 0 := by
    simpa using gkwBernoulliMean_affine p 0 0 (fun _ : Fin n → Bool => 0)
  rwa [hZero] at h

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

theorem gkw_bernoulli_local_lemma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {p x : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hx : 0 ≤ x) (hx₁ : x < 1)
    (uses : ι → Fin n → Prop) (event : ι → Set (Fin n → Bool))
    (hUses : ∀ i a b, (∀ k, uses i k → a k = b k) → (a ∈ event i ↔ b ∈ event i))
    (hSmall : ∀ i, gkwBernoulliSetProb p (event i) ≤
      x * (1 - x) ^ (gkwOverlapNeighbors uses i).card) (s : Finset ι) :
    (1 - x) ^ s.card ≤ gkwBernoulliSetProb p (gkwAvoid event s) := by
  classical
  apply gkw_local_lemma_product event (gkwOverlapNeighbors uses) (gkwBernoulliSetProb p)
    (gkwBernoulliSetProb_mono hp hp₁) (gkwBernoulliSetProb_nonneg hp hp₁)
    (gkwBernoulliSetProb_univ p n) (gkwBernoulliSetProb_diff p)
    hx hx₁ hSmall _ s
  intro i t hi hDis
  apply gkwBernoulliProb_and_of_disjoint p (uses i) (fun k => ∃ j ∈ t, uses j k)
  · exact hUses i
  · intro a b h
    change (∀ j ∈ t, a ∉ event j) ↔ (∀ j ∈ t, b ∉ event j)
    exact forall_congr' fun j => forall_congr' fun hj =>
      not_congr (hUses j a b fun k hk => h k ⟨j, hj, hk⟩)
  · intro k hk
    rintro ⟨j, hj, hjk⟩
    have hn : j ∈ gkwOverlapNeighbors uses i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hi (h ▸ hj), k, hk, hjk⟩
    exact Finset.disjoint_left.mp hDis hj hn

end GKW
