/- GID: D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.claim; result=D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.result; claim=D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.claim
   digest: Row-stochastic factors refute the fixed-endpoint partition converse in Remark 1.22. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Order.Partition.Finpartition
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Păun, arXiv:2611.41266v1, Definitions 1.2, 1.3, 1.18 and Remark 1.22. -/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

open Finset Matrix
open scoped Matrix

noncomputable section

namespace D5.S3.LinearAlgebra.Matrix.PaunFixedEndpointConverseRefutation

/-- Partitions into nonempty disjoint blocks covering the entire index set. -/
abbrev Partition (m : ℕ) := Finpartition (univ : Finset (Fin m))

/-- The row endpoint of Theorem 1.21. -/
def oneBlock {m : ℕ} (hm : 0 < m) : Partition m :=
  Finpartition.indiscrete (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).ne_empty

/-- Definition 1.2 on the paper's domain of nonnegative matrices. -/
def RowAllowable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∃ j, 0 < M i j

/-- Definition 1.18, with sum-positivity over the chosen row and column blocks. -/
def BracketedPositive {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (rows : Partition m) (cols : Partition n) : Prop :=
  ∀ V ∈ cols.parts, ∃ U ∈ rows.parts, ∀ i ∈ U, 0 < ∑ j ∈ V, M i j

/-- Adjacent dimensions give the row and column sizes of each factor. -/
abbrev Factors {t : ℕ} (d : Fin (t + 1) → ℕ) :=
  (i : Fin t) → Matrix (Fin (d i.castSucc)) (Fin (d i.succ)) ℝ

/-- The factors multiply in their given order, with the identity for the empty chain. -/
def product : {t : ℕ} → (d : Fin (t + 1) → ℕ) → Factors d →
    Matrix (Fin (d 0)) (Fin (d (Fin.last t))) ℝ
  | 0, d, _ => by
      change Matrix (Fin (d 0)) (Fin (d 0)) ℝ
      exact 1
  | t + 1, d, M => M 0 * product (fun i => d i.succ) (fun i => M i.succ)

/-- The partitions at the two ends must equal the prescribed endpoints. -/
def HasPartitionChain {t : ℕ} {d : Fin (t + 1) → ℕ}
    (M : Factors d) (first : Partition (d 0)) (last : Partition (d (Fin.last t))) : Prop :=
  ∃ Δ : (i : Fin (t + 1)) → Partition (d i),
    Δ 0 = first ∧ Δ (Fin.last t) = last ∧
      ∀ i : Fin t, BracketedPositive (M i) (Δ i.castSucc) (Δ i.succ)

/-- The proposed row-allowable necessity of the factor conditions in Theorem 1.21. -/
def claim : Prop :=
  ∀ (t : ℕ), 2 ≤ t → ∀ (d : Fin (t + 1) → ℕ) (hd : ∀ i, 0 < d i) (M : Factors d),
    (∀ i, RowAllowable (M i)) →
    (∀ i j, 0 < product d M i j) →
    HasPartitionChain M (oneBlock (hd 0)) ⊥

private def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]
private def B : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1, 0]

private theorem a_stochastic : A ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A],
    fun i => by fin_cases i <;> norm_num [A, Fin.sum_univ_two]⟩

private theorem b_stochastic : B ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [B],
    fun i => by fin_cases i <;> norm_num [B, Fin.sum_univ_two]⟩

private theorem allowable_of_stochastic {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ rowStochastic ℝ (Fin 2)) : RowAllowable M := by
  rcases mem_rowStochastic_iff_sum.mp hM with ⟨hn, hs⟩
  refine ⟨hn, fun i => ?_⟩
  have hp : 0 < ∑ j, M i j := by rw [hs]; norm_num
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hn i j)).mp hp
  exact ⟨j, hj⟩

private def factors : Factors (t := 2) (fun _ => 2) := Fin.cases A (fun _ => B)

private theorem product_eq : product (fun _ => 2) factors = A * B := by
  change A * (B * 1) = A * B
  rw [Matrix.mul_one]

private theorem mul_apply (i j : Fin 2) : (A * B) i j = 1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]

private theorem no_middle (P : Partition 2) (left : Partition 2)
    (hA : BracketedPositive A left P) :
    ¬ BracketedPositive B P (⊥ : Partition 2) := by
  have first_mem : ∀ V ∈ P.parts, (0 : Fin 2) ∈ V := by
    intro V hV
    obtain ⟨U, hU, hsum⟩ := hA V hV
    obtain ⟨i, hi⟩ := left.nonempty_of_mem_parts hU
    by_contra hzero
    have hz : (∑ j ∈ V, A i j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      fin_cases j
      · exact (hzero hj).elim
      · fin_cases i <;> norm_num [A]
    exact (hsum i hi).ne' hz
  obtain ⟨W, hW, hsecond⟩ := P.exists_mem (a := (1 : Fin 2)) (mem_univ _)
  have onlyBlock : ∀ V ∈ P.parts, V = W := fun V hV =>
    P.eq_of_mem_parts hV hW (first_mem V hV) (first_mem W hW)
  intro hB
  have hsingleton : ({1} : Finset (Fin 2)) ∈ (⊥ : Partition 2).parts :=
    Finpartition.mem_bot_iff.mpr ⟨1, mem_univ _, rfl⟩
  obtain ⟨U, hU, hsum⟩ := hB {1} hsingleton
  have h := hsum 1 ((onlyBlock U hU).symm ▸ hsecond)
  norm_num [B] at h

private theorem no_partition_chain :
    ¬ HasPartitionChain factors (oneBlock (by decide)) ⊥ := by
  rintro ⟨Δ, hfirst, hlast, hstep⟩
  have hA : BracketedPositive A (Δ 0) (Δ 1) := hstep 0
  have hB : BracketedPositive B (Δ 1) (Δ (Fin.last 2)) := hstep 1
  rw [hfirst] at hA
  rw [hlast] at hB
  exact no_middle (Δ 1) _ hA hB

/-- The two row-stochastic factors have a positive product and exclude every middle partition. -/
theorem result : ¬ claim := by
  intro h
  refine no_partition_chain (h 2 (by decide) (fun _ => 2) (fun _ => by decide) factors ?_ ?_)
  · intro i
    fin_cases i
    · exact allowable_of_stochastic a_stochastic
    · exact allowable_of_stochastic b_stochastic
  · intro i j
    rw [product_eq, mul_apply]
    norm_num

end D5.S3.LinearAlgebra.Matrix.PaunFixedEndpointConverseRefutation
