/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/GroupedClones
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Grouped Clones for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.TreeDemands

/-! The singleton filler groups have a unique subset of their prescribed
size, so the fibers only retain subsets of the original labels' copies. -/

set_option autoImplicit false
open Finset MatrixEhrhartZeta ThawinrakSquarefree

namespace ThawinrakLatticeCount

variable {L R : Type*} [Fintype L] [Fintype R]

def fillerWeights (y : L → ℕ) : L ⊕ R → ℕ := Sum.elim y (fun _ => 1)

def copiesWithFillers (y : L → ℕ) : Copies (fillerWeights (R := R) y) ≃ Copies y ⊕ R where
  toFun
    | ⟨.inl i, k⟩ => .inl ⟨i, k⟩
    | ⟨.inr j, _⟩ => .inr j
  invFun
    | .inl ⟨i, k⟩ => ⟨.inl i, k⟩
    | .inr j => ⟨.inr j, (0 : Fin 1)⟩
  left_inv := by
    rintro ⟨(i | j), k⟩
    · rfl
    · change (⟨Sum.inr j, (0 : Fin 1)⟩ : Copies (fillerWeights y)) = ⟨Sum.inr j, k⟩
      rw [show (0 : Fin 1) = k from Subsingleton.elim _ _]
  right_inv := by rintro (⟨i, k⟩ | j) <;> rfl

omit [Fintype L] [Fintype R] in
theorem copiesWithFillers_rel (r : L → R → Prop) (y : L → ℕ)
    (c : Copies (fillerWeights (R := R) y)) (j : R) :
    cloneRel (withFillers r) (fillerWeights y) c j =
      withFillers (cloneRel r y) (copiesWithFillers y c) j := by
  obtain ⟨(i | k), c⟩ := c <;> rfl

variable {A B : Type*} [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
theorem neighbors_reindex (e : A ≃ B) (q : R → B → Prop) (S : Finset A) :
    neighbors (fun j a => q j (e a)) S = neighbors q (S.map e.toEmbedding) := by
  ext j
  simp only [mem_neighbors, mem_map_equiv]
  constructor
  · rintro ⟨a, ha, hq⟩
    exact ⟨e a, by simpa using ha, hq⟩
  · rintro ⟨b, hb, hq⟩
    exact ⟨e.symm b, hb, by simpa using hq⟩

omit [Fintype A] [Fintype B] in
private def hallReindex (e : A ≃ B) (q : R → B → Prop) :
    HallDemands (fun j a => q j (e a)) ≃ HallDemands q :=
  (Equiv.arrowCongr e (Equiv.refl ℕ)).subtypeEquiv fun b => by
    show (∀ S : Finset A, ∑ a ∈ S, b a ≤ _) ↔
      ∀ T : Finset B, ∑ x ∈ T, b (e.symm x) ≤ _
    constructor
    · intro h T
      have hn := neighbors_reindex e q (T.map e.symm.toEmbedding)
      have hmap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
        ext x
        simp
      rw [hmap] at hn
      rw [← hn]
      simpa only [sum_map, Equiv.toEmbedding_apply] using h (T.map e.symm.toEmbedding)
    · intro h S
      rw [neighbors_reindex]
      simpa only [sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
        h (S.map e.toEmbedding)

def squarefreeReindex (e : A ≃ B) (q : R → B → Prop) (total : ℕ) :
    {b : HallDemands (fun j a => q j (e a)) // (∑ a, b.1 a = total) ∧ ∀ a, b.1 a ≤ 1} ≃
      {b : HallDemands q // (∑ x, b.1 x = total) ∧ ∀ x, b.1 x ≤ 1} :=
  (hallReindex e q).subtypeEquiv fun b => by
    change (∑ a, b.1 a = total) ∧ (∀ a, b.1 a ≤ 1) ↔
      (∑ x, b.1 (e.symm x) = total) ∧ (∀ x, b.1 (e.symm x) ≤ 1)
    rw [Fintype.sum_equiv e b.1 (fun x => b.1 (e.symm x)) (by simp)]
    exact and_congr_right' (e.symm.surjective.forall)

def groupedSquarefreeDemands (r : L → R → Prop) (y : L → ℕ) :
    SquarefreeHall (withFillers (cloneRel r y)) ≃
      {b : HallDemands (fun j c => cloneRel (withFillers r) (fillerWeights y) c j) //
        (∑ c, b.1 c = Fintype.card R) ∧ ∀ c, b.1 c ≤ 1} := by
  have hrel : (fun (j : R) c => cloneRel (withFillers r) (fillerWeights y) c j) =
      fun j c => withFillers (cloneRel r y) (copiesWithFillers y c) j := by
    funext j c
    exact copiesWithFillers_rel r y c j
  rw [hrel]
  let e := squarefreeReindex (copiesWithFillers (R := R) y)
    (fun j c => withFillers (cloneRel r y) c j) (Fintype.card R)
  exact (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans e.symm

end ThawinrakLatticeCount
