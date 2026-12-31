/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/TripleExtremality
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/TripleExtremality
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: The algebraic extremality calculation for three-leaf splitting. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.TripleRigidity

/-! The algebraic extremality calculation for three-leaf splitting. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation

abbrev CoarseProfile (α : Type) := Finset α → Bool → ℝ

/-- Subadditivity and purity for the old colors and one distinguished color. -/
structure CoarseSAC {α : Type} [Fintype α] [DecidableEq α] (f : CoarseProfile α) : Prop where
  nonneg : ∀ A b, 0 ≤ f A b
  empty : f ∅ false = 0
  pure : ∀ A b, f Aᶜ (!b) = f A b
  subadd : ∀ A B b c, Disjoint A B → (b && c) = false →
    f (A ∪ B) (b || c) ≤ f A b + f B c

/-- Subadditivity and purity after splitting the distinguished color into three. -/
structure TripleSAC {α : Type} [Fintype α] [DecidableEq α] (f : TripleProfile α) : Prop where
  nonneg : ∀ A B, 0 ≤ f A B
  empty : f ∅ ∅ = 0
  pure : TriplePure f
  subadd : ∀ A B C D, Disjoint A B → Disjoint C D →
    f (A ∪ B) (C ∪ D) ≤ f A C + f B D

/-- Identify all three new colors. -/
def coarse {α : Type} (f : TripleProfile α) : CoarseProfile α :=
  fun A b => f A (if b then Finset.univ else ∅)

theorem TripleSAC.coarse {α : Type} [Fintype α] [DecidableEq α]
    {f : TripleProfile α} (hf : TripleSAC f) : CoarseSAC (coarse f) where
  nonneg A b := hf.nonneg A _
  empty := hf.empty
  pure A b := by
    cases b
    · simpa [InfiniteTreeTopologyRefutation.coarse] using hf.pure A ∅
    · simpa [InfiniteTreeTopologyRefutation.coarse] using hf.pure A Finset.univ
  subadd A B b c hd hc := by
    cases b <;> cases c
    · simpa [InfiniteTreeTopologyRefutation.coarse] using hf.subadd A B ∅ ∅ hd (by simp)
    · simpa [InfiniteTreeTopologyRefutation.coarse] using hf.subadd A B ∅ Finset.univ hd (by simp)
    · simpa [InfiniteTreeTopologyRefutation.coarse] using hf.subadd A B Finset.univ ∅ hd (by simp)
    · contradiction

/-- The exact ray uniqueness property, prior to establishing graph realization. -/
def CoarseRigid {α : Type} [Fintype α] [DecidableEq α] (r : CoarseProfile α) : Prop :=
  ∀ f g, CoarseSAC f → CoarseSAC g → (∀ A b, r A b = f A b + g A b) →
    ∃ c ≥ 0, ∃ d ≥ 0, (∀ A b, f A b = c * r A b) ∧ (∀ A b, g A b = d * r A b)

def TripleRigid {α : Type} [Fintype α] [DecidableEq α] (r : TripleProfile α) : Prop :=
  ∀ f g, TripleSAC f → TripleSAC g → (∀ A B, r A B = f A B + g A B) →
    ∃ c ≥ 0, ∃ d ≥ 0, (∀ A B, f A B = c * r A B) ∧ (∀ A B, g A B = d * r A B)

private theorem tight_inherits {α : Type} [Fintype α] [DecidableEq α]
    {r f g : TripleProfile α} (hf : TripleSAC f) (hg : TripleSAC g)
    (he : ∀ A B, r A B = f A B + g A B)
    (A B : Finset α) (C D : Finset (Fin 3)) (hAB : Disjoint A B) (hCD : Disjoint C D)
    (ht : r (A ∪ B) (C ∪ D) = r A C + r B D) :
    f (A ∪ B) (C ∪ D) = f A C + f B D ∧
    g (A ∪ B) (C ∪ D) = g A C + g B D := by
  have h1 := hf.subadd A B C D hAB hCD
  have h2 := hg.subadd A B C D hAB hCD
  simp only [he] at ht
  constructor <;> linarith only [h1, h2, ht]

/-- The majority formula satisfies the complete pure subadditivity constraints. -/
theorem triple_admissible {α : Type} [Fintype α] [DecidableEq α]
    (r : CoarseProfile α) (hr : CoarseSAC r) :
    TripleSAC (tripleFormula r (r ∅ true)) where
  nonneg A B := by
    unfold tripleFormula
    apply add_nonneg (hr.nonneg _ _)
    split
    · exact hr.nonneg _ _
    · exact le_rfl
  empty := by simp [tripleFormula, hr.empty]
  pure A B := by
    have hb : B.card ≤ 3 := by simpa using Finset.card_le_univ B
    have h0 : r Aᶜ true = r A false := hr.pure A false
    have h1 : r Aᶜ false = r A true := hr.pure A true
    interval_cases he : B.card <;>
      simp [tripleFormula, Finset.card_compl, he, h0, h1]
  subadd A B C D hAB hCD := by
    have hcard : (C ∪ D).card = C.card + D.card := Finset.card_union_of_disjoint hCD
    have hbound : C.card + D.card ≤ 3 := by
      rw [← hcard]
      simpa using Finset.card_le_univ (C ∪ D)
    have hc : C.card ≤ 3 := by omega
    have hd : D.card ≤ 3 := by omega
    have h00 := hr.subadd A B false false hAB rfl
    have h01 := hr.subadd A B false true hAB rfl
    have h10 := hr.subadd A B true false hAB rfl
    have hflip : r (A ∪ B) true ≤ r (A ∪ B) false + r ∅ true := by
      simpa using hr.subadd (A ∪ B) ∅ false true (by simp) rfl
    have hw := hr.nonneg ∅ true
    interval_cases heC : C.card <;> interval_cases heD : D.card
    all_goals try omega
    all_goals simp [tripleFormula, hcard, heC, heD]
    all_goals simp only [Bool.false_or, Bool.true_or] at h00 h01 h10
    all_goals linarith only [h00, h01, h10, hflip, hw]

/-- Three-leaf splitting preserves exact ray uniqueness in every finite dimension.
Together with a graph realization of `tripleFormula`, this supplies extremality
against all holographic decompositions, since those satisfy the SAC axioms. -/
theorem triple_preserves_rigidity {α : Type} [Fintype α] [DecidableEq α]
    (r : CoarseProfile α) (hr : CoarseSAC r) (hext : CoarseRigid r) :
    TripleRigid (tripleFormula r (r ∅ true)) := by
  intro f g hf hg he
  have hcoarse : ∀ A b, r A b = coarse f A b + coarse g A b := by
    intro A b
    cases b
    · simpa [InfiniteTreeTopologyRefutation.coarse, tripleFormula] using he A ∅
    · simpa [InfiniteTreeTopologyRefutation.coarse, tripleFormula] using he A Finset.univ
  obtain ⟨c, hc, d, hd, hfc, hgc⟩ := hext (coarse f) (coarse g) hf.coarse hg.coarse hcoarse
  have hs : ∀ A p, f A {p} = f A ∅ + f ∅ {p} ∧
      g A {p} = g A ∅ + g ∅ {p} := by
    intro A p
    simpa only [Finset.union_empty, Finset.empty_union] using
      tight_inherits hf hg he A ∅ ∅ {p} (by simp) (by simp)
        (by simp [tripleFormula, hr.empty])
  have hp : ∀ p q : Fin 3, p ≠ q →
      f ∅ {p, q} = f ∅ {p} + f ∅ {q} ∧ g ∅ {p, q} = g ∅ {p} + g ∅ {q} := by
    intro p q hpq
    have hc2 : ({p, q} : Finset (Fin 3)).card = 2 := by simp [hpq]
    have hdis : Disjoint ({p} : Finset (Fin 3)) {q} := by simpa using hpq
    simpa only [Finset.union_self, Finset.singleton_union] using
      tight_inherits hf hg he ∅ ∅ {p} {q} (by simp) hdis
        (by simp [tripleFormula, hc2, hr.empty])
  have hu : r Finset.univ false = r ∅ true := by simpa using hr.pure ∅ true
  refine ⟨c, hc, d, hd, ?_, ?_⟩
  · exact triple_rigidity f r (r ∅ true) c hf.pure hr.pure hu
      (fun A => hfc A false) (fun A => hfc A true)
      (fun A p => (hs A p).1) (fun p q h => (hp p q h).1)
  · exact triple_rigidity g r (r ∅ true) d hg.pure hr.pure hu
      (fun A => hgc A false) (fun A => hgc A true)
      (fun A p => (hs A p).2) (fun p q h => (hp p q h).2)

/-- The local cut optimization is exactly the majority/minority formula. -/
theorem triple_minimum (x y w : ℝ) (hw : 0 ≤ w)
    (hxy : x ≤ y + w) (hyx : y ≤ x + w) (k : ℕ) (hk : k ≤ 3) :
    min (x + k * w) (y + (3 - k : ℕ) * w) =
      (if 2 ≤ k then y else x) + (if k = 1 ∨ k = 2 then w else 0) := by
  interval_cases k <;> norm_num
  · linarith only [hw, hxy]
  · linarith only [hxy]
  · linarith only [hyx]
  · linarith only [hw, hyx]

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
