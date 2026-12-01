/- GID: D5/S3/Combinatorics/Graph/PStability/Join
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PStability/Join
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Fixed-label realization bijection and exact upward ratio under universal padding. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs

/-!
# Universal-vertex padding of the upward perturbation ratio

Realizations are simple graphs on the prescribed labels. The carrier of the padded
graphs is a sum, with the old labels on the left and the new labels on the right.
-/

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PStableJoin

variable {V W : Type*}

noncomputable section

/-- The degree of a fixed vertex in a finite simple graph. -/
def vertexDegree [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact G.degree v

theorem vertexDegree_lt_card [Fintype V] (G : SimpleGraph V) (v : V) :
    vertexDegree G v < Fintype.card V := by
  classical
  exact G.degree_lt_card_verts v

/-- All right-hand vertices are universal. The edges among left-hand vertices are
exactly those of the original graph. -/
def universalJoin (G : SimpleGraph V) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr u, .inr v => u ≠ v
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact G.adj_symm h
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl v => exact G.loopless.irrefl v
    | inr w => exact fun h => h rfl⟩

/-- Delete the prescribed new vertices by restricting the adjacency relation. -/
private def deleteNew (G : SimpleGraph (V ⊕ W)) : SimpleGraph V :=
  G.comap Sum.inl

@[simp] private theorem deleteNew_universalJoin (G : SimpleGraph V) :
    deleteNew (universalJoin (W := W) G) = G := by
  ext u v
  rfl

private theorem universalJoin_deleteNew (H : SimpleGraph (V ⊕ W))
    (h : ∀ w : W, H.IsUniversal (.inr w)) :
    universalJoin (deleteNew H) = H := by
  ext x y
  cases x with
  | inl u =>
    cases y with
    | inl v => rfl
    | inr w =>
      exact iff_of_true trivial (H.adj_symm (h w (by simp)))
  | inr w =>
    cases y with
    | inl v => exact iff_of_true trivial (h w (by simp))
    | inr z =>
      change w ≠ z ↔ H.Adj (Sum.inr w) (Sum.inr z)
      refine ⟨fun hne => h w (fun he => hne (Sum.inr.inj he)), ?_⟩
      rintro hedge rfl
      exact H.loopless.irrefl _ hedge

private theorem universalJoin_isUniversal_inr (G : SimpleGraph V) (w : W) :
    (universalJoin G).IsUniversal (.inr w) := by
  intro x h
  cases x with
  | inl v => trivial
  | inr z => exact fun hwz => h (congrArg Sum.inr hwz)

section Degrees

variable [Fintype V] [Fintype W]

private theorem vertexDegree_universalJoin_inl (G : SimpleGraph V) (v : V) :
    vertexDegree (universalJoin (W := W) G) (.inl v) =
      vertexDegree G v + Fintype.card W := by
  classical
  have neighbors :
      (universalJoin (W := W) G).neighborFinset (.inl v) =
        (G.neighborFinset v).disjSum (Finset.univ : Finset W) := by
    ext x
    cases x <;>
      simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        Finset.mem_univ, SimpleGraph.mem_neighborFinset] <;> rfl
  simpa [vertexDegree, ← SimpleGraph.card_neighborFinset_eq_degree] using
    congrArg Finset.card neighbors

private theorem vertexDegree_universalJoin_inr (G : SimpleGraph V) (w : W) :
    vertexDegree (universalJoin G) (.inr w) = Fintype.card (V ⊕ W) - 1 := by
  classical
  exact ((universalJoin G).degree_eq_card_sub_one (.inr w)).2
    (universalJoin_isUniversal_inr G w)

/-- The prescribed degree vector after adding the right-hand vertices. -/
def paddedDegree (d : V → ℕ) : V ⊕ W → ℕ
  | .inl v => d v + Fintype.card W
  | .inr _ => Fintype.card (V ⊕ W) - 1

end Degrees

/-- A fiber of the degree map on fixed-label simple graphs. -/
def Realization [Fintype V] (d : V → ℕ) :=
  {G : SimpleGraph V // ∀ v, vertexDegree G v = d v}

def Graphic [Fintype V] (d : V → ℕ) : Prop :=
  Nonempty (Realization d)

section Degrees

variable [Fintype V] [Fintype W]

/-- Joining and deleting the new vertices are inverse maps of realization fibers,
including when the fibers are empty. -/
def realizationEquiv (d : V → ℕ) :
    Realization d ≃ Realization (paddedDegree (W := W) d) where
  toFun G := ⟨universalJoin G.val, by
    intro x
    cases x with
    | inl v => rw [vertexDegree_universalJoin_inl, G.property v]; rfl
    | inr w => exact vertexDegree_universalJoin_inr G.val w⟩
  invFun H := ⟨deleteNew H.val, by
    classical
    have hUniversal (w : W) : H.val.IsUniversal (.inr w) :=
      (H.val.degree_eq_card_sub_one (.inr w)).1 (H.property (.inr w))
    have hJoin := universalJoin_deleteNew H.val hUniversal
    intro v
    apply Nat.add_right_cancel (m := Fintype.card W)
    rw [← vertexDegree_universalJoin_inl, hJoin]
    exact H.property (.inl v)⟩
  left_inv G := Subtype.ext (deleteNew_universalJoin G.val)
  right_inv H := by
    classical
    apply Subtype.ext
    exact universalJoin_deleteNew H.val fun w =>
      (H.val.degree_eq_card_sub_one (.inr w)).1 (H.property (.inr w))

end Degrees

section Counting

variable [Fintype V]

/-- Count the actual graphs in the degree fiber. -/
def realizationCount (d : V → ℕ) : ℕ :=
  Nat.card (Realization d)

theorem realizationCount_paddedDegree [Fintype W] (d : V → ℕ) :
    realizationCount (paddedDegree (W := W) d) = realizationCount d :=
  (Nat.card_congr (realizationEquiv (W := W) d)).symm

theorem realizationCount_pos_iff (d : V → ℕ) :
    0 < realizationCount d ↔ Graphic d := by
  classical
  unfold realizationCount Graphic Realization
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff

private theorem realizationCount_eq_zero_of_card_le (d : V → ℕ) {v : V}
    (h : Fintype.card V ≤ d v) : realizationCount d = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨G⟩ := (realizationCount_pos_iff d).1 hpos
  exact (not_lt_of_ge h) (G.property v ▸ vertexDegree_lt_card G.val v)

variable [DecidableEq V]

/-- Each non-diagonal element is one unordered pair of distinct labels. -/
def vertexPairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter fun p => ¬p.IsDiag

/-- Increment the two coordinates of a non-diagonal pair. -/
def raisePair (d : V → ℕ) (p : Sym2 V) (v : V) : ℕ :=
  d v + if v ∈ p then 1 else 0

/-- Sum of the fixed-label realization counts after raising an unordered pair. -/
def upwardSum (d : V → ℕ) : ℕ :=
  ∑ p ∈ vertexPairs V, realizationCount (raisePair d p)

/-- The normalized upward sum. Graphic vectors have a strictly positive denominator. -/
def upwardRatio (d : V → ℕ) : ℚ :=
  (upwardSum d : ℚ) / (realizationCount d : ℚ)

end Counting

/-- Embed an old unordered pair using the left inclusion on both labels. -/
private def oldPairEmbedding : Sym2 V ↪ Sym2 (V ⊕ W) :=
  (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ W).sym2Map

@[simp] private theorem oldPairEmbedding_apply (p : Sym2 V) :
    oldPairEmbedding (W := W) p = p.map Sum.inl := rfl

section Pairs

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private theorem raisePair_paddedDegree_old (d : V → ℕ) (p : Sym2 V) :
    raisePair (paddedDegree (W := W) d) (oldPairEmbedding p) =
      paddedDegree (raisePair d p) := by
  funext x
  cases x with
  | inl v =>
    have h : Sum.inl v ∈ p.map (Sum.inl : V → V ⊕ W) ↔ v ∈ p := by
      simp [Sym2.mem_map]
    simp only [raisePair, paddedDegree, oldPairEmbedding_apply, h]
    omega
  | inr w =>
    have h : Sum.inr w ∉ p.map (Sum.inl : V → V ⊕ W) := by
      simp [Sym2.mem_map]
    simp [raisePair, paddedDegree, h]

/-- Raising two old labels uses the same realization bijection as the denominator. -/
private theorem realizationCount_raisePair_old (d : V → ℕ) (p : Sym2 V) :
    realizationCount (raisePair (paddedDegree (W := W) d) (oldPairEmbedding p)) =
      realizationCount (raisePair d p) := by
  rw [raisePair_paddedDegree_old, realizationCount_paddedDegree]

/-- Raising any new label exceeds its largest possible degree. -/
private theorem realizationCount_raisePair_new (d : V → ℕ) (p : Sym2 (V ⊕ W))
    {w : W} (hw : Sum.inr w ∈ p) :
    realizationCount (raisePair (paddedDegree d) p) = 0 := by
  apply realizationCount_eq_zero_of_card_le (v := Sum.inr w)
  simp only [raisePair, paddedDegree, hw, ite_true]
  omega

private theorem oldPairEmbedding_mem_vertexPairs (p : Sym2 V) :
    oldPairEmbedding (W := W) p ∈ vertexPairs (V ⊕ W) ↔ p ∈ vertexPairs V := by
  induction p using Sym2.ind with
  | _ u v => simp [vertexPairs]

private theorem exists_new_mem_of_not_old {p : Sym2 (V ⊕ W)}
    (hp : p ∈ vertexPairs (V ⊕ W))
    (h : p ∉ (vertexPairs V).map (oldPairEmbedding (W := W))) :
    ∃ w : W, Sum.inr w ∈ p := by
  induction p using Sym2.ind with
  | _ x y =>
    cases x with
    | inr w => exact ⟨w, Sym2.mem_iff.mpr (Or.inl rfl)⟩
    | inl u =>
      cases y with
      | inr w => exact ⟨w, Sym2.mem_iff.mpr (Or.inr rfl)⟩
      | inl v =>
        have hOld : oldPairEmbedding (W := W) s(u, v) = s(Sum.inl u, Sum.inl v) := rfl
        have hPair : s(u, v) ∈ vertexPairs V :=
          (oldPairEmbedding_mem_vertexPairs (W := W) _).1 (hOld.symm ▸ hp)
        exact False.elim (h (Finset.mem_map.mpr ⟨s(u, v), hPair, hOld⟩))

theorem upwardSum_paddedDegree (d : V → ℕ) :
    upwardSum (paddedDegree (W := W) d) = upwardSum d := by
  unfold upwardSum
  calc
    _ = ∑ p ∈ (vertexPairs V).map (oldPairEmbedding (W := W)),
          realizationCount (raisePair (paddedDegree (W := W) d) p) := by
      symm
      apply Finset.sum_subset
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        exact (oldPairEmbedding_mem_vertexPairs (W := W) q).2 hq
      · intro p hp h
        obtain ⟨w, hw⟩ := exists_new_mem_of_not_old hp h
        exact realizationCount_raisePair_new d p hw
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro p _
      exact realizationCount_raisePair_old (W := W) d p

/-- Universal padding preserves the normalized upward ratio and positivity of both
base counts for every graphic vector. -/
theorem upwardRatio_paddedDegree (d : V → ℕ) (hd : Graphic d) :
    upwardRatio (paddedDegree (W := W) d) = upwardRatio d ∧
    0 < realizationCount (paddedDegree (W := W) d) ∧
    0 < realizationCount d := by
  have hpos := (realizationCount_pos_iff d).2 hd
  rw [realizationCount_paddedDegree]
  refine ⟨?_, hpos, hpos⟩
  simp only [upwardRatio, upwardSum_paddedDegree, realizationCount_paddedDegree]

end Pairs


end

end PStableJoin
