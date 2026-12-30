/- GID: D5/S3/Quantum/Algebra/Pauli/PauliDegreeRank
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/Pauli/PauliDegreeRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp rank lower bound for complex operators of bounded Pauli degree. -/

/-!
For an n-qubit complex operator of Pauli degree at most d, nonzero implies rank
at least 2^(n-d), where subtraction is natural subtraction. No Hermitian or
trace condition is required. For every d<=n the bound is attained.

This proof arose from the Pauli UDP/UDA question (Wishpool): it formalizes only
the algebraic degree/rank input, not the original universal UDP=>UDA assertion.
The scalar labels follow that question's I/X/Y/Z convention, with Y[0,1]=-i.
The single-qubit matrix carrier is reused from the existing Pauli library;
tensor entries use the same coordinate product as the stabilizer tensorOp.

proof_shape: rank_lower_bound, exists_sharp_degree_rank: content.
admission_basis: escape-witness. The first result uses block rank induction;
the second constructs successive rank-one coordinate projectors. All other
lemmas are consumed on these live proof paths; they provide no admission witness.
Direct frozen dependencies: D5/S3/Quantum/Information/Pauli/PauliMatrix
(statement_id sha256:8bb0d13639a22d4574ecd87ee9d6eeb12308012c5227b34ca0341f95f89934ff),
via its generic Pauli labels and pauliMatrix.
Provenance: Codex root developed the degree/block/rank and sharpness proofs;
Codex finch_quality61 ports them to repository-native carriers and validates them.
No claim of global novelty or of resolving an external open conjecture is made.
-/

import D5.S3.Quantum.Information.Pauli.PauliMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Module

open scoped Matrix BigOperators
noncomputable section
namespace D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
open Matrix Module
open D5.S3.Quantum.FiniteDimensional
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence

abbrev QubitIndex (n : ℕ) := Fin n → Fin 2
abbrev PauliLabel (n : ℕ) := Fin n → Fin 4
abbrev RegisterMatrix (n : ℕ) := Matrix (QubitIndex n) (QubitIndex n) ℂ

/-- Fin 4 uses the original question's I, X, Y, Z order. -/
noncomputable def singlePauli (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliMatrix (![Pauli.I, Pauli.X, Pauli.Y, Pauli.Z] k)

/-- The actual tensor product of the existing single-qubit Pauli matrices. -/
noncomputable def pauliObservable {n : ℕ} (p : PauliLabel n) : RegisterMatrix n :=
  Matrix.of fun x y => ∏ i, singlePauli (p i) (x i) (y i)

private theorem observable_zero {n : ℕ} : pauliObservable (fun _ : Fin n => 0)=1 := by
  ext x y
  simp [pauliObservable, singlePauli, pauliMatrix, Matrix.one_apply,
    Fintype.prod_ite_zero, ← funext_iff]


private theorem rank_fromBlocks_diagonal {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow m n ℂ ℂ
  let f := (Matrix.fromBlocks A 0 0 B).mulVecLin
  let g := A.mulVecLin.prodMap B.mulVecLin
  have hg : g = (e.toLinearMap.comp f).comp e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> funext i
    · simp [g, f, e, LinearEquiv.sumArrowLequivProdArrow,
        Matrix.fromBlocks_mulVec, Function.comp_def]
      rfl
    · simp [g, f, e, LinearEquiv.sumArrowLequivProdArrow,
        Matrix.fromBlocks_mulVec, Function.comp_def]
      rfl
  have hr : g.range = f.range.map e.toLinearMap := by
    rw [hg]
    simp only [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hf : Module.finrank ℂ g.range = Module.finrank ℂ f.range := by
    rw [hr]
    exact e.finrank_map_eq _
  have hp : Module.finrank ℂ g.range = A.rank + B.rank := by
    dsimp only [g]
    rw [LinearMap.range_prodMap]
    calc
      Module.finrank ℂ ↥(A.mulVecLin.range.prod B.mulVecLin.range) =
          Module.finrank ℂ (A.mulVecLin.range × B.mulVecLin.range) :=
        (Submodule.prodEquiv _ _).finrank_eq
      _ = A.rank + B.rank := Module.finrank_prod
  exact hf.symm.trans hp

private theorem rank_topRight_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    B.rank ≤ (Matrix.fromBlocks A B C D).rank := by
  have he : (Matrix.fromBlocks A B C D).submatrix
      (Sum.inl : m → m ⊕ n) (Sum.inr : n → m ⊕ n) = B := by
    ext i j
    rfl
  have hr := (Matrix.fromBlocks A B C D).rank_submatrix_le
    (Sum.inl : m → m ⊕ n) (Sum.inr : n → m ⊕ n)
  rw [he] at hr
  exact hr

private theorem rank_bottomLeft_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    C.rank ≤ (Matrix.fromBlocks A B C D).rank := by
  have he : (Matrix.fromBlocks A B C D).submatrix
      (Sum.inr : n → m ⊕ n) (Sum.inl : m → m ⊕ n) = C := by
    ext i j
    rfl
  have hr := (Matrix.fromBlocks A B C D).rank_submatrix_le
    (Sum.inr : n → m ⊕ n) (Sum.inl : m → m ⊕ n)
  rw [he] at hr
  exact hr

private theorem one_le_rank_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (hA : A ≠ 0) : 1 ≤ A.rank := by
  classical
  apply Submodule.one_le_finrank_iff.mpr
  intro hzero
  have hz : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp hzero
  apply hA
  ext i j
  have hi := congrArg
    (fun f : (n → ℂ) →ₗ[ℂ] (m → ℂ) => f (Pi.single j 1) i) hz
  simpa [Matrix.mulVecLin_apply] using hi


def weight {n : ℕ} (p : PauliLabel n) : ℕ :=
  ∑ i, if p i = 0 then 0 else 1

private theorem weight_cons {n : ℕ} (k : Fin 4) (p : PauliLabel n) :
    weight (Fin.cons k p) = (if k = 0 then 0 else 1) + weight p := by
  simp [weight, Fin.sum_univ_succ]

def wordSum {n : ℕ} (c : PauliLabel n → ℂ) : RegisterMatrix n :=
  ∑ p, c p • pauliObservable p

def cutoff {n : ℕ} (d : ℕ) (c : PauliLabel n → ℂ) : Prop :=
  ∀ p, d < weight p → c p = 0

def HasDegree {n : ℕ} (d : ℕ) (M : RegisterMatrix n) : Prop :=
  ∃ c : PauliLabel n → ℂ, cutoff d c ∧ wordSum c = M

private theorem wordSum_add {n : ℕ} (c e : PauliLabel n → ℂ) :
    wordSum (c + e) = wordSum c + wordSum e := by
  simp [wordSum, add_smul, Finset.sum_add_distrib]

private theorem wordSum_smul {n : ℕ} (a : ℂ) (c : PauliLabel n → ℂ) :
    wordSum (a • c) = a • wordSum c := by
  simp [wordSum, Finset.smul_sum, smul_smul]

private theorem hasDegree_mono {n d e : ℕ} {M : RegisterMatrix n}
    (h : HasDegree d M) (hde : d ≤ e) : HasDegree e M := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c, fun p hp => hc p (lt_of_le_of_lt hde hp), rfl⟩

private theorem hasDegree_add {n d : ℕ} {A B : RegisterMatrix n}
    (hA : HasDegree d A) (hB : HasDegree d B) : HasDegree d (A+B) := by
  obtain ⟨c,hc,rfl⟩ := hA
  obtain ⟨e,he,rfl⟩ := hB
  refine ⟨c+e, ?_, wordSum_add c e⟩
  intro p hp
  simp [hc p hp, he p hp]

private theorem hasDegree_smul {n d : ℕ} {A : RegisterMatrix n}
    (a : ℂ) (hA : HasDegree d A) : HasDegree d (a • A) := by
  obtain ⟨c,hc,rfl⟩ := hA
  refine ⟨a • c, ?_, wordSum_smul a c⟩
  intro p hp
  simp [hc p hp]

private theorem hasDegree_neg {n d : ℕ} {A : RegisterMatrix n}
    (hA : HasDegree d A) : HasDegree d (-A) := by
  simpa only [neg_one_smul] using hasDegree_smul (-1) hA

private theorem hasDegree_sub {n d : ℕ} {A B : RegisterMatrix n}
    (hA : HasDegree d A) (hB : HasDegree d B) : HasDegree d (A-B) := by
  simpa only [sub_eq_add_neg] using hasDegree_add hA (hasDegree_neg hB)

private theorem cutoff_slice {n d : ℕ} {c : PauliLabel (n+1) → ℂ}
    (hc : cutoff d c) (k : Fin 4) :
    cutoff d (fun p : PauliLabel n => c (Fin.cons k p)) := by
  intro p hp
  apply hc
  rw [weight_cons]
  split_ifs <;> omega

private theorem cutoff_slice_nonzero {n d : ℕ} {c : PauliLabel (n+1) → ℂ}
    (hc : cutoff (d+1) c) (k : Fin 4) (hk : k ≠ 0) :
    cutoff d (fun p : PauliLabel n => c (Fin.cons k p)) := by
  intro p hp
  apply hc
  rw [weight_cons, if_neg hk]
  omega

private theorem hasDegree_slice {n d : ℕ} {c : PauliLabel (n+1) → ℂ}
    (hc : cutoff d c) (k : Fin 4) :
    HasDegree d (wordSum (fun p : PauliLabel n => c (Fin.cons k p))) :=
  ⟨_, cutoff_slice hc k, rfl⟩

private theorem hasDegree_slice_nonzero {n d : ℕ} {c : PauliLabel (n+1) → ℂ}
    (hc : cutoff (d+1) c) (k : Fin 4) (hk : k ≠ 0) :
    HasDegree d (wordSum (fun p : PauliLabel n => c (Fin.cons k p))) :=
  ⟨_, cutoff_slice_nonzero hc k hk, rfl⟩


private def qubitSumEquiv (n : ℕ) :
    (QubitIndex n ⊕ QubitIndex n) ≃ QubitIndex (n+1) where
  toFun x := match x with
    | Sum.inl i => Fin.cons 0 i
    | Sum.inr i => Fin.cons 1 i
  invFun i := if i 0 = 0 then Sum.inl (Fin.tail i) else Sum.inr (Fin.tail i)
  left_inv x := by cases x <;> simp
  right_inv i := by
    by_cases h : i 0 = 0
    · simpa [h] using Fin.cons_self_tail i
    · have h1 : i 0 = 1 := by omega
      simpa [h1] using Fin.cons_self_tail i

private theorem observable_cons_apply {n : ℕ} (k : Fin 4) (p : PauliLabel n)
    (a b : Fin 2) (i j : QubitIndex n) :
    pauliObservable (Fin.cons k p) (Fin.cons a i) (Fin.cons b j) =
      singlePauli k a b * pauliObservable p i j := by
  simp [pauliObservable, Fin.prod_univ_succ]

private theorem wordSum_entry {n : ℕ} (c : PauliLabel n → ℂ) (i j : QubitIndex n) :
    wordSum c i j = ∑ p, c p * pauliObservable p i j := by
  simp only [wordSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private theorem wordSum_cons_entry {n : ℕ} (c : PauliLabel (n+1) → ℂ)
    (a b : Fin 2) (i j : QubitIndex n) :
    wordSum c (Fin.cons a i) (Fin.cons b j) =
      ∑ k : Fin 4, singlePauli k a b *
        wordSum (fun p : PauliLabel n => c (Fin.cons k p)) i j := by
  rw [wordSum_entry,
    ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)).sum_comp
      (fun p => c p * pauliObservable p (Fin.cons a i) (Fin.cons b j)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k hk
  change (∑ p : PauliLabel n, c (Fin.cons k p) *
      pauliObservable (Fin.cons k p) (Fin.cons a i) (Fin.cons b j)) = _
  simp only [observable_cons_apply, wordSum_entry, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

private def slice {n : ℕ} (c : PauliLabel (n+1) → ℂ) (k : Fin 4) : RegisterMatrix n :=
  wordSum (fun p : PauliLabel n => c (Fin.cons k p))

private theorem wordSum_blocks {n : ℕ} (c : PauliLabel (n+1) → ℂ) :
    (wordSum c).submatrix (qubitSumEquiv n) (qubitSumEquiv n) =
      Matrix.fromBlocks (slice c 0 + slice c 3)
        (slice c 1 + (-Complex.I) • slice c 2)
        (slice c 1 + Complex.I • slice c 2)
        (slice c 0 - slice c 3) := by
  ext x y
  cases x <;> cases y
  all_goals
    simp only [Matrix.submatrix_apply, qubitSumEquiv, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    rw [wordSum_cons_entry]
    norm_num [Fin.sum_univ_succ, singlePauli, pauliMatrix, qubitX, qubitZ, Matrix.mul_apply, Fin.sum_univ_two, slice,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg]

private theorem wordSum_blocks_rank {n : ℕ} (c : PauliLabel (n+1) → ℂ) :
    (wordSum c).rank =
      (Matrix.fromBlocks (slice c 0 + slice c 3)
        (slice c 1 + (-Complex.I) • slice c 2)
        (slice c 1 + Complex.I • slice c 2)
        (slice c 0 - slice c 3)).rank := by
  rw [← wordSum_blocks]
  exact ((wordSum c).rank_submatrix (qubitSumEquiv n) (qubitSumEquiv n)).symm


private theorem slice_eq_zero_of_cutoff_zero {n : ℕ} {c : PauliLabel (n+1) → ℂ}
    (hc : cutoff 0 c) (k : Fin 4) (hk : k ≠ 0) : slice c k = 0 := by
  have he : (fun p : PauliLabel n => c (Fin.cons k p)) = 0 := by
    funext p
    apply hc
    rw [weight_cons, ite_eq_right hk]
    omega
  dsimp only [slice]
  rw [he]
  simp [wordSum]

theorem rank_lower_bound : ∀ (n d : ℕ) (M : RegisterMatrix n),
    HasDegree d M → M ≠ 0 → 2^(n-d) ≤ M.rank := by
  intro n
  induction n with
  | zero =>
    intro d M hM hne
    simpa only [Nat.zero_sub, pow_zero] using one_le_rank_of_ne_zero M hne
  | succ n ih =>
    intro d M hM hne
    by_cases hlarge : n+1 ≤ d
    · simpa only [Nat.sub_eq_zero_of_le hlarge, pow_zero] using
        one_le_rank_of_ne_zero M hne
    obtain ⟨c,hc,rfl⟩ := hM
    have hpos := one_le_rank_of_ne_zero (wordSum c) hne
    cases d with
    | zero =>
      have h1 : slice c 1 = 0 := slice_eq_zero_of_cutoff_zero hc 1 (by decide)
      have h2 : slice c 2 = 0 := slice_eq_zero_of_cutoff_zero hc 2 (by decide)
      have h3 : slice c 3 = 0 := slice_eq_zero_of_cutoff_zero hc 3 (by decide)
      have hr := wordSum_blocks_rank c
      simp only [h1,h2,h3,smul_zero,add_zero,sub_zero,rank_fromBlocks_diagonal] at hr
      have hA : slice c 0 ≠ 0 := by
        intro hz
        simp only [hz, Matrix.rank_zero, zero_add] at hr
        omega
      have hi := ih 0 (slice c 0) (hasDegree_slice hc 0) hA
      simp only [Nat.sub_zero] at hi ⊢
      rw [hr, pow_succ]
      omega
    | succ d =>
      have hd : d < n := by omega
      let A := slice c 0
      let B := slice c 1
      let C := slice c 2
      let D := slice c 3
      let E := A + D
      let F := A - D
      let U := B + (-Complex.I) • C
      let V := B + Complex.I • C
      have hA : HasDegree (d+1) A := hasDegree_slice hc 0
      have hB : HasDegree d B := hasDegree_slice_nonzero hc 1 (by decide)
      have hC : HasDegree d C := hasDegree_slice_nonzero hc 2 (by decide)
      have hD : HasDegree d D := hasDegree_slice_nonzero hc 3 (by decide)
      have hU : HasDegree d U := hasDegree_add hB (hasDegree_smul (-Complex.I) hC)
      have hV : HasDegree d V := hasDegree_add hB (hasDegree_smul Complex.I hC)
      have hr : (wordSum c).rank = (Matrix.fromBlocks E U V F).rank :=
        wordSum_blocks_rank c
      have hpower : n+1-(d+1) = n-d := by omega
      rw [hpower]
      by_cases hU0 : U = 0
      · by_cases hV0 : V = 0
        · have hdiag : (wordSum c).rank = E.rank + F.rank := by
            rw [hr,hU0,hV0,rank_fromBlocks_diagonal]
          by_cases hE0 : E = 0
          · have hFne : F ≠ 0 := by
              intro hF0
              simp only [hE0,hF0,Matrix.rank_zero,zero_add] at hdiag
              omega
            have hAeq : A = -D := eq_neg_of_add_eq_zero_left hE0
            have hFsmall : HasDegree d F := by
              have heq : F = (-2 : ℂ) • D := by
                dsimp only [F]
                rw [hAeq]
                module
              rw [heq]
              exact hasDegree_smul _ hD
            have hi := ih d F hFsmall hFne
            rw [hdiag,hE0,Matrix.rank_zero,zero_add]
            exact hi
          · by_cases hF0 : F = 0
            · have hAeq : A = D := sub_eq_zero.mp hF0
              have hEsmall : HasDegree d E := by
                have heq : E = (2 : ℂ) • D := by
                  dsimp only [E]
                  rw [hAeq]
                  module
                rw [heq]
                exact hasDegree_smul _ hD
              have hi := ih d E hEsmall hE0
              rw [hdiag,hF0,Matrix.rank_zero,add_zero]
              exact hi
            · have hDlarge := hasDegree_mono hD (Nat.le_succ d)
              have hElarge : HasDegree (d+1) E := hasDegree_add hA hDlarge
              have hFlarge : HasDegree (d+1) F := hasDegree_sub hA hDlarge
              have hiE := ih (d+1) E hElarge hE0
              have hiF := ih (d+1) F hFlarge hF0
              have hexp : n-d = (n-(d+1))+1 := by omega
              rw [hdiag,hexp,pow_succ]
              omega
        · exact (ih d V hV hV0).trans (by
            rw [hr]
            exact rank_bottomLeft_le E U V F)
      · exact (ih d U hU hU0).trans (by
          rw [hr]
          exact rank_topRight_le E U V F)


private theorem weight_zero_label (n : ℕ) : weight (fun _ : Fin n => (0 : Fin 4)) = 0 := by
  simp [weight]

private theorem identity_hasDegree_zero (n : ℕ) : HasDegree 0 (1 : RegisterMatrix n) := by
  classical
  let c : PauliLabel n → ℂ := fun p => if p = (fun _ => 0) then 1 else 0
  refine ⟨c, ?_, ?_⟩
  · intro p hp
    have hn : p ≠ (fun _ => 0) := by
      intro hz
      subst p
      rw [weight_zero_label] at hp
      omega
    exact ite_eq_right hn
  · simp [wordSum, c, observable_zero]

private def attachProjector {n : ℕ} (c : PauliLabel n → ℂ) : PauliLabel (n+1) → ℂ :=
  fun p => if p 0 = 0 ∨ p 0 = 3 then (1/2 : ℂ) * c (Fin.tail p) else 0

private theorem attachProjector_cutoff {n d : ℕ} {c : PauliLabel n → ℂ}
    (hc : cutoff d c) : cutoff (d+1) (attachProjector c) := by
  intro p hp
  have hweight : weight p = (if p 0 = 0 then 0 else 1) + weight (Fin.tail p) := by
    conv_lhs => rw [← Fin.cons_self_tail p]
    exact weight_cons _ _
  have htail : d < weight (Fin.tail p) := by
    split_ifs at hweight <;> omega
  simp [attachProjector, hc _ htail]

private theorem attachProjector_slice {n : ℕ} (c : PauliLabel n → ℂ) (k : Fin 4) :
    slice (attachProjector c) k =
      if k = 0 ∨ k = 3 then (1/2 : ℂ) • wordSum c else 0 := by
  by_cases hk : k = 0 ∨ k = 3
  · rw [ite_eq_left hk]
    change wordSum (fun p => attachProjector c (Fin.cons k p)) = _
    have he : (fun p : PauliLabel n => attachProjector c (Fin.cons k p)) =
        (1/2 : ℂ) • c := by
      funext p
      simp [attachProjector, hk]
    rw [he,wordSum_smul]
  · rw [ite_eq_right hk]
    change wordSum (fun p => attachProjector c (Fin.cons k p)) = _
    have he : (fun p : PauliLabel n => attachProjector c (Fin.cons k p)) = 0 := by
      funext p
      simp [attachProjector, hk]
    rw [he]
    simp [wordSum]

private theorem attachProjector_rank {n : ℕ} (c : PauliLabel n → ℂ) :
    (wordSum (attachProjector c)).rank = (wordSum c).rank := by
  rw [wordSum_blocks_rank]
  simp only [attachProjector_slice, Fin.reduceEq, true_or, false_or, or_true,
    or_false, ite_true, ite_false, smul_zero, add_zero]
  have he : (1/2 : ℂ) • wordSum c + (1/2 : ℂ) • wordSum c = wordSum c := by module
  rw [he,sub_self,rank_fromBlocks_diagonal,Matrix.rank_zero,add_zero]

theorem exists_sharp_degree_rank : ∀ n d : ℕ, d ≤ n →
    ∃ M : RegisterMatrix n, HasDegree d M ∧ M ≠ 0 ∧ M.rank = 2^(n-d) := by
  intro n
  induction n with
  | zero =>
    intro d hd
    have hd0 : d=0 := by omega
    subst d
    refine ⟨1,identity_hasDegree_zero 0,one_ne_zero,?_⟩
    simp [Matrix.rank_one,QubitIndex]
  | succ n ih =>
    intro d hd
    cases d with
    | zero =>
      refine ⟨1,identity_hasDegree_zero (n+1),one_ne_zero,?_⟩
      simp [Matrix.rank_one,QubitIndex]
    | succ d =>
      obtain ⟨M,hM,hne,hrank⟩ := ih d (by omega)
      obtain ⟨c,hc,rfl⟩ := hM
      refine ⟨wordSum (attachProjector c),⟨_,attachProjector_cutoff hc,rfl⟩,?_,?_⟩
      · intro hz
        have hr := attachProjector_rank c
        rw [hz,Matrix.rank_zero,hrank] at hr
        have hp : 0 < (2 : ℕ)^(n-d) := pow_pos (by decide) _
        omega
      · rw [attachProjector_rank,hrank]
        congr 1
        omega

end D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
