/- GID: D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.conjecture73; result=D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.refutation; claim=D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.conjecture73
   digest: One non-simple redundant column leaves the Boolean rank at three under reduction. -/

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Geraci–Kunin–Seceleanu, Conjecture 7.3

The binary matrix formulation of arXiv:2603.10837v1, §§2.3, 6, and 7.3.
Lean's indices start at zero. Redundancy witnesses and deletion steps retain
the original column indices.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.Matrix.GeraciBooleanRankRefutation

private abbrev BinaryMatrix (m n : ℕ) := Matrix (Fin m) (Fin n) Bool

variable {m n p r s : ℕ}

/-- Entrywise OR of the ANDs over the inner index, including the empty OR. -/
private def boolMul (V : BinaryMatrix m r) (H : BinaryMatrix r n) : BinaryMatrix m n :=
  fun i j => decide (∃ a, V i a = true ∧ H a j = true)

private theorem boolMul_apply_eq_true (V : BinaryMatrix m r) (H : BinaryMatrix r n)
    (i : Fin m) (j : Fin n) :
    boolMul V H i j = true ↔ ∃ a, V i a = true ∧ H a j = true :=
  by simp [boolMul]

private def HasFactorization (C : BinaryMatrix m n) (r : ℕ) : Prop :=
  ∃ V : BinaryMatrix m r, ∃ H : BinaryMatrix r n, boolMul V H = C

private def project (C : BinaryMatrix m n) (f : Fin p → Fin n) : BinaryMatrix m p :=
  fun i j => C i (f j)

private theorem factorization_project {C : BinaryMatrix m n} (h : HasFactorization C r)
    (f : Fin p → Fin n) : HasFactorization (project C f) r := by
  obtain ⟨V, H, rfl⟩ := h
  exact ⟨V, project H f, rfl⟩

private theorem factorization_identity (C : BinaryMatrix m n) : HasFactorization C m := by
  let identity : BinaryMatrix m m := fun i a => decide (i = a)
  refine ⟨identity, C, ?_⟩
  ext i j
  apply Bool.eq_iff_iff.mpr
  exact (boolMul_apply_eq_true identity C i j).trans (by simp [identity])

private theorem factorization_pad {C : BinaryMatrix m n} (h : HasFactorization C r)
    (hrs : r ≤ s) : HasFactorization C s := by
  obtain ⟨V, H, rfl⟩ := h
  let paddedV : BinaryMatrix m s :=
    fun i a => if ha : a.val < r then V i ⟨a.val, ha⟩ else false
  let paddedH : BinaryMatrix s n :=
    fun a j => if ha : a.val < r then H ⟨a.val, ha⟩ j else false
  refine ⟨paddedV, paddedH, ?_⟩
  ext i j
  apply Bool.eq_iff_iff.mpr
  simp only [boolMul_apply_eq_true]
  constructor
  · rintro ⟨a, hv, hh⟩
    by_cases ha : a.val < r
    · exact ⟨⟨a.val, ha⟩, by simpa [paddedV, ha] using hv, by simpa [paddedH, ha] using hh⟩
    · simp [paddedV, ha] at hv
  · rintro ⟨a, hv, hh⟩
    exact ⟨Fin.castLE hrs a, by simpa [paddedV, a.isLt] using hv,
      by simpa [paddedH, a.isLt] using hh⟩

/-- The least inner dimension of an exact Boolean factorization (§6). -/
private noncomputable def booleanRank (C : BinaryMatrix m n) : ℕ := by
  classical
  exact Nat.find ⟨m, factorization_identity C⟩

private theorem rank_eq_three {C : BinaryMatrix 3 n} (h : ¬ HasFactorization C 2) :
    booleanRank C = 3 := by
  classical
  have hex : ∃ r, HasFactorization C r := ⟨3, factorization_identity C⟩
  change Nat.find hex = 3
  refine le_antisymm (Nat.find_min' hex (factorization_identity C)) ?_
  by_contra! hlt
  exact h (factorization_pad (Nat.find_spec hex) (by omega))

private def columnSupport (C : BinaryMatrix m n) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => C i j = true)

/-- Definition 2.3 and Lemma 2.5, with the empty product equal to one. -/
private def RedundantTo (C : BinaryMatrix m n) (j : Fin n) (J : Finset (Fin n)) : Prop :=
  j ∉ J ∧ ∀ i, C i j = true ↔ ∀ k ∈ J, C i k = true

private instance (C : BinaryMatrix m n) (j : Fin n) (J : Finset (Fin n)) :
    Decidable (RedundantTo C j J) := by
  unfold RedundantTo
  letI (i : Fin m) : Decidable (∀ k ∈ J, C i k = true) := Finset.decidableDforallFinset
  letI (i : Fin m) : Decidable (C i j = true ↔ ∀ k ∈ J, C i k = true) :=
    decidable_of_iff
      ((C i j = true → ∀ k ∈ J, C i k = true) ∧ ((∀ k ∈ J, C i k = true) → C i j = true))
      ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
  infer_instance

private def RedundantOn (C : BinaryMatrix m n) (active : Finset (Fin n)) (j : Fin n) : Prop :=
  ∃ J ⊆ active, RedundantTo C j J

private instance (C : BinaryMatrix m n) (active : Finset (Fin n)) (j : Fin n) :
    Decidable (RedundantOn C active j) := by
  unfold RedundantOn
  infer_instance

private def SimplyRedundant (C : BinaryMatrix m n) (j : Fin n) : Prop :=
  ∃ J : Finset (Fin n), J.card ≤ 1 ∧ RedundantTo C j J

private instance (C : BinaryMatrix m n) (j : Fin n) : Decidable (SimplyRedundant C j) := by
  unfold SimplyRedundant
  infer_instance

private def redundantIndices (C : BinaryMatrix m n) : Finset (Fin n) :=
  Finset.univ.filter (RedundantOn C Finset.univ)

private def nonSimpleIndices (C : BinaryMatrix m n) : Finset (Fin n) :=
  (redundantIndices C).filter (fun j => ¬ SimplyRedundant C j)

private def Trivial (C : BinaryMatrix m n) (j : Fin n) : Prop :=
  ∀ i, C i j = false

private instance (C : BinaryMatrix m n) (j : Fin n) : Decidable (Trivial C j) := by
  unfold Trivial
  infer_instance

private def nontrivialIndices (C : BinaryMatrix m n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ¬ Trivial C j)

private def ReducedOn (C : BinaryMatrix m n) (active : Finset (Fin n)) : Prop :=
  ∀ j ∈ active, ¬ Trivial C j ∧ ¬ RedundantOn C active j

private instance (C : BinaryMatrix m n) (active : Finset (Fin n)) :
    Decidable (ReducedOn C active) := by
  unfold ReducedOn
  infer_instance

/-- One deletion, testing redundancy against the current set of columns. -/
private def DeleteRedundant (C : BinaryMatrix m n) (active next : Finset (Fin n)) : Prop :=
  ∃ j ∈ active, RedundantOn C active j ∧ next = active.erase j

/-- Remark 2.6's deletion procedure, followed by an enumeration of its survivors. -/
private def IsReduction (C : BinaryMatrix m n) (f : Fin p ↪ Fin n) : Prop :=
  Relation.ReflTransGen (DeleteRedundant C) (nontrivialIndices C) (Finset.univ.map f) ∧
    ReducedOn C (Finset.univ.map f)

private def IsUnionOfTwo {α : Type} [DecidableEq α] (A B S : Finset α) : Prop :=
  S = ∅ ∨ S = A ∨ S = B ∨ S = A ∪ B

/-- Incomparable outputs exclude the empty and full unions, leaving two possibilities. -/
private theorem no_three_incomparable_unions {α : Type} [DecidableEq α]
    {A B X Y Z : Finset α}
    (hx : IsUnionOfTwo A B X) (hy : IsUnionOfTwo A B Y) (hz : IsUnionOfTwo A B Z)
    (hxy : ¬ X ⊆ Y) (hyx : ¬ Y ⊆ X) (hxz : ¬ X ⊆ Z) (hzx : ¬ Z ⊆ X)
    (hyz : ¬ Y ⊆ Z) : False := by
  have inside {S : Finset α} (h : IsUnionOfTwo A B S) : S ⊆ A ∪ B := by
    rcases h with rfl | rfl | rfl | rfl
    · exact Finset.empty_subset _
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
    · exact Finset.Subset.rfl
  have middle {S T : Finset α} (hs : IsUnionOfTwo A B S) (ht : IsUnionOfTwo A B T)
      (hst : ¬ S ⊆ T) (hts : ¬ T ⊆ S) : S = A ∨ S = B := by
    rcases hs with rfl | h | h | rfl
    · exact (hst (Finset.empty_subset _)).elim
    · exact Or.inl h
    · exact Or.inr h
    · exact (hts (inside ht)).elim
  have hx' := middle hx hy hxy hyx
  have hy' := middle hy hx hyx hxy
  have hz' := middle hz hx hzx hxz
  grind [Finset.Subset.rfl]

private theorem support_of_factorization_two (V : BinaryMatrix m 2)
    (H : BinaryMatrix 2 n) (j : Fin n) :
    IsUnionOfTwo (columnSupport V 0) (columnSupport V 1) (columnSupport (boolMul V H) j) := by
  have formula : columnSupport (boolMul V H) j =
      (if H 0 j = true then columnSupport V 0 else ∅) ∪
      (if H 1 j = true then columnSupport V 1 else ∅) := by
    ext i
    cases h0 : H 0 j <;> cases h1 : H 1 j <;>
      simp [columnSupport, boolMul_apply_eq_true, Fin.exists_fin_succ, h0, h1]
  rw [formula]
  cases H 0 j <;> cases H 1 j <;> simp [IsUnionOfTwo]

private def witness : BinaryMatrix 3 4 :=
  ![![true, true, false, true],
    ![true, false, true, false],
    ![false, true, true, false]]

private def reduced : BinaryMatrix 3 3 :=
  ![![true, true, false],
    ![true, false, true],
    ![false, true, true]]

private def keep : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)

private theorem projection_alignment : project witness keep = reduced := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem witness_redundant_indices : redundantIndices witness = {3} := by decide

private theorem witness_nonSimple_indices : nonSimpleIndices witness = {3} := by decide

private theorem witness_counts :
    (redundantIndices witness).card = 1 ∧ (nonSimpleIndices witness).card = 1 := by
  rw [witness_redundant_indices, witness_nonSimple_indices]
  decide

private theorem witness_no_trivial : nontrivialIndices witness = Finset.univ := by decide

private theorem keep_image : Finset.univ.map keep = {0, 1, 2} := by decide

private theorem witness_reduced_on_keep : ReducedOn witness (Finset.univ.map keep) := by
  rw [keep_image]
  decide

/-- Column four is the sole possible first deletion. -/
private theorem witness_delete_iff (next : Finset (Fin 4)) :
    DeleteRedundant witness Finset.univ next ↔ next = Finset.univ.map keep := by
  constructor
  · rintro ⟨j, -, hj, rfl⟩
    have hmem : j ∈ redundantIndices witness := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [witness_redundant_indices, Finset.mem_singleton] at hmem
    subst j
    decide
  · rintro rfl
    exact ⟨3, Finset.mem_univ _, by decide, by decide⟩

private theorem witness_reduction : IsReduction witness keep :=
  ⟨witness_no_trivial ▸ Relation.ReflTransGen.single ((witness_delete_iff _).mpr rfl),
    witness_reduced_on_keep⟩

private theorem reduced_has_no_width_two : ¬ HasFactorization reduced 2 := by
  rintro ⟨V, H, heq⟩
  have output (j : Fin 3) := support_of_factorization_two V H j
  rw [heq] at output
  exact no_three_incomparable_unions (output 0) (output 1) (output 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem reduced_rank : booleanRank reduced = 3 :=
  rank_eq_three reduced_has_no_width_two

private theorem witness_rank : booleanRank witness = 3 := by
  apply rank_eq_three
  intro h
  exact reduced_has_no_width_two (projection_alignment ▸ factorization_project h keep)

/-- The displayed equality with the original-column count and a terminal reduction. -/
def conjecture73 : Prop :=
  ∀ (m n p : ℕ) (C : BinaryMatrix m n) (f : Fin p ↪ Fin n),
    IsReduction C f →
      booleanRank C = booleanRank (project C f) + (nonSimpleIndices C).card

theorem refutation : ¬ conjecture73 := by
  intro h
  have bad := h 3 4 3 witness keep witness_reduction
  rw [projection_alignment, witness_rank, reduced_rank, witness_counts.2] at bad
  exact (by decide : ¬ 3 = 3 + 1) bad

end D5.S3.LinearAlgebra.Matrix.GeraciBooleanRankRefutation
