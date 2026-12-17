/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/NestedChoices
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Count injective choices under nested capacities and omissions. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.CardEmbedding

open scoped BigOperators
open Function

set_option autoImplicit false

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

/-- Assign each index a distinct element of its allowed set. -/
abbrev Choices {α : Type*} {k : ℕ} (A : Fin k → Finset α) :=
  {f : Fin k ↪ α // ∀ i, f i ∈ A i}

private def used {α : Type*} [DecidableEq α] {k : ℕ} (f : Fin k ↪ α) : Finset α :=
  Finset.univ.image f

@[simp] private theorem mem_used {α : Type*} [DecidableEq α] {k : ℕ}
    {f : Fin k ↪ α} {a : α} : a ∈ used f ↔ a ∈ Set.range f := by
  simp [used]

private theorem card_used {α : Type*} [DecidableEq α] {k : ℕ} (f : Fin k ↪ α) :
    (used f).card = k := by
  simp [used, Finset.card_image_of_injective _ f.injective]

private abbrev ChoiceStep {α : Type*} [DecidableEq α] {k : ℕ}
    (A : Fin (k + 1) → Finset α) :=
  Σ f : Choices (fun i : Fin k => A i.castSucc), ↥(A (Fin.last k) \ used f.val)

private def splitChoice {α : Type*} [DecidableEq α] {k : ℕ}
    {A : Fin (k + 1) → Finset α} (f : Choices A) : ChoiceStep A :=
  ⟨⟨Fin.Embedding.init f.val, fun i => f.property i.castSucc⟩,
    f.val (Fin.last k), Finset.mem_sdiff.mpr ⟨f.property _, by
      rw [mem_used]
      rintro ⟨i, eq⟩
      exact Fin.castSucc_ne_last i (f.val.injective eq)⟩⟩

private def extendChoice {α : Type*} [DecidableEq α] {k : ℕ}
    {A : Fin (k + 1) → Finset α} (p : ChoiceStep A) : Choices A := by
  have ha := Finset.mem_sdiff.mp p.2.property
  have hfresh : p.2.val ∉ Set.range p.1.val := fun h => ha.2 (mem_used.mpr h)
  let f := Fin.Embedding.snoc p.1.val hfresh
  refine ⟨f, ?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (Fin.Embedding.snoc p.1.val hfresh) (Fin.last k) ∈ A (Fin.last k)
    rw [Fin.Embedding.snoc_last]
    exact ha.1
  · change (Fin.Embedding.snoc p.1.val hfresh) j.castSucc ∈ A j.castSucc
    rw [Fin.Embedding.snoc_castSucc]
    exact p.1.property j

/-- Split off the last choice, whose value must avoid every earlier value. -/
private def choicesSuccEquiv {α : Type*} [DecidableEq α] {k : ℕ}
    (A : Fin (k + 1) → Finset α) : Choices A ≃ ChoiceStep A where
  toFun := splitChoice
  invFun := extendChoice
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [extendChoice, Fin.Embedding.snoc_last, splitChoice]
    · simp only [extendChoice, Fin.Embedding.snoc_castSucc, splitChoice]
      rfl
  right_inv p := by
    refine @Sigma.subtype_ext (Choices (fun i : Fin k => A i.castSucc)) α
      (fun f a => a ∈ A (Fin.last k) \ used f.val) (splitChoice (extendChoice p)) p ?_ ?_
    · apply Subtype.ext
      exact Fin.Embedding.init_snoc p.1.val
        (fun h => (Finset.mem_sdiff.mp p.2.property).2 (mem_used.mpr h))
    · simp only [splitChoice, extendChoice, Fin.Embedding.snoc_last]

/-- The exact nested-capacity product. Truncated subtraction makes impossible
prefixes count zero, including when a later row would have too few choices. -/
private theorem card_choices_eq_prod {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (A : Fin k → Finset α) (hA : Monotone A) :
    Fintype.card (Choices A) = ∏ i : Fin k, ((A i).card - i.val) := by
  classical
  induction k with
  | zero =>
    let : Unique (Choices A) :=
      ⟨⟨⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩⟩,
        fun _ => Subtype.ext (Function.Embedding.ext fun i => i.elim0)⟩
    simp
  | succ k ih =>
    let B : Fin k → Finset α := fun i => A i.castSucc
    have hB : Monotone B := fun _ _ hij => hA (Fin.castSucc_le_castSucc_iff.mpr hij)
    rw [Fintype.card_congr (choicesSuccEquiv A), Fintype.card_sigma, Fin.prod_univ_castSucc]
    change (∑ f : Choices B, Fintype.card ↥(A (Fin.last k) \ used f.val)) =
      (∏ i : Fin k, ((B i).card - i.val)) * ((A (Fin.last k)).card - k)
    calc
      _ = ∑ _ : Choices B, ((A (Fin.last k)).card - k) := by
        apply Finset.sum_congr rfl
        intro f _
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset, card_used]
        intro a ha
        obtain ⟨i, rfl⟩ := mem_used.mp ha
        exact hA (Fin.le_last _) (f.property i)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ih B hB]
        rfl

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
