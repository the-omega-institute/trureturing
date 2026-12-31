/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/TripleRigidity
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/TripleRigidity
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Rigidity of split coordinates -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel

/-! Rigidity of split coordinates -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation

/-- Entropy profiles after replacing a single party by three parties. -/
abbrev TripleProfile (α : Type) := Finset α → Finset (Fin 3) → ℝ

/-- Pure profiles have equal values on complementary coalitions. -/
def TriplePure {α : Type} [Fintype α] [DecidableEq α] (f : TripleProfile α) : Prop :=
  ∀ A B, f Aᶜ Bᶜ = f A B

/-- The minority rule for the three new terminal colors. -/
def tripleFormula {α : Type} (r : Finset α → Bool → ℝ) (w : ℝ) : TripleProfile α :=
  fun A B => r A (decide (2 ≤ B.card)) + if B.card = 1 ∨ B.card = 2 then w else 0

private theorem pair_compl (p q r : Fin 3) (h : ({p, q} : Finset (Fin 3))ᶜ = {r})
    {α : Type} [Fintype α] [DecidableEq α] (f : TripleProfile α)
    (hp : TriplePure f) : f ∅ {p, q} = f Finset.univ {r} := by
  have he := hp ∅ ({p, q} : Finset (Fin 3))
  simpa only [Finset.compl_empty, h] using he.symm

/-- Pure tight-SA identities determine all three new singleton entropies.
This calculation is independent of the number of old parties. -/
theorem triple_singletons {α : Type} [Fintype α] [DecidableEq α]
    (f : TripleProfile α) (w : ℝ)
    (hp : TriplePure f)
    (hs : ∀ A p, f A {p} = f A ∅ + f ∅ {p})
    (hpair : ∀ p q : Fin 3, p ≠ q → f ∅ {p, q} = f ∅ {p} + f ∅ {q})
    (hw : f Finset.univ ∅ = w) : ∀ p : Fin 3, f ∅ {p} = w := by
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h12 := hpair 1 2 (by decide)
  rw [pair_compl 0 1 2 (by decide) f hp, hs, hw] at h01
  rw [pair_compl 0 2 1 (by decide) f hp, hs, hw] at h02
  rw [pair_compl 1 2 0 (by decide) f hp, hs, hw] at h12
  intro p
  fin_cases p
  · change f ∅ {0} = w
    linarith only [h01, h02, h12]
  · change f ∅ {1} = w
    linarith only [h01, h02, h12]
  · change f ∅ {2} = w
    linarith only [h01, h02, h12]

private theorem triple_cases (B : Finset (Fin 3)) :
    B = ∅ ∨ B = Finset.univ ∨ (∃ p, B = {p}) ∨ ∃ p, Bᶜ = {p} := by
  have hc := Finset.card_le_univ B
  have hc' : B.card ≤ 3 := by simpa using hc
  interval_cases he : B.card
  · exact Or.inl (Finset.card_eq_zero.mp he)
  · exact Or.inr (Or.inr (Or.inl (Finset.card_eq_one.mp he)))
  · right; right; right
    apply Finset.card_eq_one.mp
    rw [Finset.card_compl, he]
    decide
  · right; left
    apply Finset.eq_univ_of_card
    simpa using he

/-- The exact dimension-independent rigidity calculation underlying a three-leaf lift.
The coarse coordinates and tight subadditivity identities force the full profile. -/
theorem triple_rigidity {α : Type} [Fintype α] [DecidableEq α]
    (f : TripleProfile α) (r : Finset α → Bool → ℝ) (w c : ℝ)
    (hp : TriplePure f)
    (rp : ∀ A b, r Aᶜ (!b) = r A b)
    (runit : r Finset.univ false = w)
    (h0 : ∀ A, f A ∅ = c * r A false)
    (h3 : ∀ A, f A Finset.univ = c * r A true)
    (hs : ∀ A p, f A {p} = f A ∅ + f ∅ {p})
    (hpair : ∀ p q : Fin 3, p ≠ q → f ∅ {p, q} = f ∅ {p} + f ∅ {q}) :
    ∀ A B, f A B = c * tripleFormula r w A B := by
  have hsingle : ∀ p : Fin 3, f ∅ {p} = c * w :=
    triple_singletons f (c * w) hp hs hpair (by rw [h0, runit])
  intro A B
  rcases triple_cases B with rfl | rfl | ⟨p, rfl⟩ | ⟨p, he⟩
  · simpa [tripleFormula] using h0 A
  · simpa [tripleFormula] using h3 A
  · rw [hs, h0, hsingle]
    simp [tripleFormula, mul_add]
  · have hcard : B.card = 2 := by
      have hc := congrArg Finset.card he
      rw [Finset.card_compl] at hc
      have hb : B.card ≤ 3 := by simpa using Finset.card_le_univ B
      simp only [Finset.card_singleton, Fintype.card_fin] at hc
      omega
    have hf := hp A B
    rw [he, hs, h0, hsingle] at hf
    have hr : r Aᶜ false = r A true := rp A true
    simpa only [Bool.not_true] using
      (hf.symm.trans (by rw [hr]; simp [tripleFormula, hcard, mul_add]))

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
