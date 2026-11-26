/- GID: D5/S3/Quantum/Measurement/WuGibbsAllCopyPPT
   generality: G
   mirror-B: none(waiver:finite-operator-transfer)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every nontrivial cut of at least three active Wu Gibbs copies has a strict PPT gap. -/

import D5.S3.Quantum.Information.GroupInvariantPsi.Defs
import D5.S3.Quantum.Measurement.WuGibbsFourCopyUnbalanced
import D5.S3.Quantum.Measurement.WuGibbsSingletCompression

/-!
# All-copy PPT gap for the active Wu Gibbs qubit

The parties hold tensor powers of the two trace-one qubit hypotheses. Local singlet
compression preserves PPT feasibility and transfers a determinant times the
retained Helstrom loss for each removed pair. The base cuts are the three-copy
cut and the two four-copy cuts. The balanced base is the full-space obstruction
from the exact coupled-block calculation in `partition-two-two.txt`.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace D5.S3.Quantum.Measurement.WuGibbsAllCopyPPT

open _root_.Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Information.GroupInvariantPsi.Defs (tensorPower)
open D5.S3.Quantum.Reduction.IsometricCompression (compress)
open WuGibbsThreeCopyDiscrimination (qubit)
open WuGibbsSingletCompression

open private qubit_state from D5.S3.Quantum.Measurement.WuGibbsThreeCopyDiscrimination
open private effectPayoffs effectPayoffs_nonempty from
  D5.S3.Quantum.Measurement.WuGibbsSingletCompression

abbrev Word (n : ℕ) := Fin n → Qubit
abbrev CutMat (m n : ℕ) := Matrix (Word m × Word n) (Word m × Word n) ℂ

/-- One actual tensor-product hypothesis in the coordinates of the cut. -/
def hypothesis (x z : ℝ) (m n : ℕ) : CutMat m n :=
  tensorPower (qubit x z) m ⊗ₖ tensorPower (qubit x z) n

/-- The equal-prior decision matrix, in the payoff convention. -/
def difference (x z : ℝ) (m n : ℕ) : CutMat m n :=
  hypothesis x z m n - hypothesis (-x) z m n

/-- The determinant shared by the two qubit hypotheses. -/
def determinant (x z : ℝ) : ℝ := (1 - x ^ 2 - z ^ 2) / 4

/-- Probability of a correct decision under equal priors, with `F` deciding for `+x`. -/
def success (x z : ℝ) {m n : ℕ} (F : CutMat m n) : ℝ :=
  ((F * hypothesis x z m n).trace.re + ((1 - F) * hypothesis (-x) z m n).trace.re) / 2

private abbrev pull {a b : Type*} (e : a ≃ b) (M : Matrix b b ℂ) : Matrix a a ℂ :=
  M.submatrix e e

private theorem pull_sub {a b : Type*} (e : a ≃ b) (M N : Matrix b b ℂ) :
    pull e (M - N) = pull e M - pull e N := rfl

private theorem pull_refl {a : Type*} (M : Matrix a a ℂ) :
    pull (Equiv.refl a) M = M := rfl

private theorem pull_symm_pull {a b : Type*} (e : a ≃ b) (M : Matrix b b ℂ) :
    pull e.symm (pull e M) = M := by
  apply Matrix.ext
  intro i j
  change M (e (e.symm i)) (e (e.symm j)) = M i j
  simp

private theorem trace_pull {a b : Type*} [Fintype a] [Fintype b]
    (e : a ≃ b) (M : Matrix b b ℂ) : (pull e M).trace = M.trace :=
  Equiv.sum_comp e (fun i => M i i)

private theorem effect_pull {a b : Type*} [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (F : Matrix b b ℂ) :
    IsEffect (pull e F) ↔ IsEffect F := by
  have hone : pull e (1 : Matrix b b ℂ) = 1 := Matrix.submatrix_one_equiv e
  have hcomplement : pull e (1 - F) = 1 - pull e F := by
    rw [pull_sub, hone]
  unfold IsEffect
  rw [← hcomplement]
  exact and_congr (Matrix.posSemidef_submatrix_equiv e) (Matrix.posSemidef_submatrix_equiv e)

private theorem ppt_pull {a b A B : Type*} [DecidableEq a] [DecidableEq b]
    [DecidableEq A] [DecidableEq B]
    (e : a ≃ A) (f : b ≃ B) {F : Matrix (A × B) (A × B) ℂ} (hF : IsPPTEffect F) :
    IsPPTEffect (pull (e.prodCongr f) F) := by
  change IsEffect (pull (e.prodCongr f) F) ∧
    IsEffect (pull (e.prodCongr f) (partialTranspose F))
  exact ⟨(effect_pull _ _).2 hF.1, (effect_pull _ _).2 hF.2⟩

private theorem ppt_swap {A B : Type*} [Finite A] [Finite B] [DecidableEq A] [DecidableEq B]
    {F : Matrix (A × B) (A × B) ℂ} (hF : IsPPTEffect F) :
    IsPPTEffect (pull (Equiv.prodComm B A) F) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  change IsEffect (pull (Equiv.prodComm B A) F) ∧
    IsEffect (pull (Equiv.prodComm B A) (partialTranspose Fᵀ))
  exact ⟨(effect_pull _ _).2 hF.1,
    (effect_pull _ _).2 ((ppt_iff_firstTranspose F).1 hF).2⟩

private theorem payoff_pull {a b : Type*} [Fintype a] [Fintype b]
    (e : a ≃ b) (D F : Matrix b b ℂ) : payoff (pull e D) (pull e F) = payoff D F := by
  unfold payoff
  rw [Matrix.submatrix_mul_equiv F D e e e, trace_pull]

private theorem loss_pull {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (e : a ≃ b) (D F : Matrix b b ℂ) :
    helstromLoss (pull e D) (pull e F) = helstromLoss D F := by
  have h : effectPayoffs (pull e D) = effectPayoffs D := by
    ext r
    constructor
    · rintro ⟨G, hG, hpay⟩
      refine ⟨pull e.symm G, (effect_pull e.symm G).2 hG, ?_⟩
      simpa only [pull_symm_pull] using (payoff_pull e.symm (pull e D) G).trans hpay
    · rintro ⟨G, hG, rfl⟩
      exact ⟨pull e G, (effect_pull e G).2 hG, payoff_pull e D G⟩
  simp only [helstromLoss, helstromValue, h, payoff_pull]

private theorem kronecker_pull {a b A B : Type*} (e : a ≃ A) (f : b ≃ B)
    (L : Matrix A A ℂ) (R : Matrix B B ℂ) :
    pull (e.prodCongr f) (L ⊗ₖ R) = pull e L ⊗ₖ pull f R := rfl

private theorem tensorPower_append (M : Matrix Qubit Qubit ℂ) (p q : ℕ) :
    pull (Fin.appendEquiv p q) (tensorPower M (p + q)) =
      tensorPower M p ⊗ₖ tensorPower M q := by
  apply Matrix.ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  change (∏ r : Fin (p + q), M (Fin.append i k r) (Fin.append j l r)) =
    (∏ r : Fin p, M (i r) (j r)) * ∏ r : Fin q, M (k r) (l r)
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private def oneWord : Qubit ≃ Word 1 := (Equiv.funUnique (Fin 1) Qubit).symm

private def pairWord : QubitPair ≃ Word 2 := (finTwoArrowEquiv Qubit).symm

private def tripleWord : Qubit × QubitPair ≃ Word 3 :=
  (oneWord.prodCongr pairWord).trans (Fin.appendEquiv 1 2)

private theorem tensorPower_one (M : Matrix Qubit Qubit ℂ) :
    pull oneWord (tensorPower M 1) = M := by
  apply Matrix.ext
  intro i j
  change (∏ r : Fin 1, M (oneWord i r) (oneWord j r)) = M i j
  rw [Fin.prod_univ_one]
  rfl

private theorem tensorPower_two (M : Matrix Qubit Qubit ℂ) :
    pull pairWord (tensorPower M 2) = M ⊗ₖ M := by
  apply Matrix.ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  change (∏ r : Fin 2, M (pairWord (i, k) r) (pairWord (j, l) r)) = M i j * M k l
  rw [Fin.prod_univ_two]
  rfl

private theorem tensorPower_three (M : Matrix Qubit Qubit ℂ) :
    pull tripleWord (tensorPower M 3) = M ⊗ₖ (M ⊗ₖ M) := by
  change pull (oneWord.prodCongr pairWord) (pull (Fin.appendEquiv 1 2) (tensorPower M (1 + 2))) = _
  rw [tensorPower_append, kronecker_pull, tensorPower_one, tensorPower_two]

private def appendPair (p : ℕ) : Word p × QubitPair ≃ Word (p + 2) :=
  ((Equiv.refl _).prodCongr pairWord).trans (Fin.appendEquiv p 2)

private theorem tensorPower_append_pair (M : Matrix Qubit Qubit ℂ) (p : ℕ) :
    pull (appendPair p) (tensorPower M (p + 2)) = tensorPower M p ⊗ₖ (M ⊗ₖ M) := by
  change pull ((Equiv.refl _).prodCongr pairWord)
    (pull (Fin.appendEquiv p 2) (tensorPower M (p + 2))) = _
  rw [tensorPower_append, kronecker_pull, tensorPower_two, pull_refl]

private theorem tensorPower_state (M : Matrix Qubit Qubit ℂ) (hM : M.PosDef)
    (htr : M.trace = 1) (n : ℕ) :
    (tensorPower M n).PosDef ∧ (tensorPower M n).trace = 1 := by
  induction n with
  | zero =>
    have h : tensorPower M 0 = 1 := by
      apply Matrix.ext
      intro i j
      have hij : i = j := funext fun k => Fin.elim0 k
      change (∏ r : Fin 0, M (i r) (j r)) = (1 : Matrix (Word 0) (Word 0) ℂ) i j
      simp [Matrix.one_apply, hij]
    rw [h]
    exact ⟨Matrix.PosDef.one, by simp⟩
  | succ n ih =>
    let e := (Equiv.refl (Word n)).prodCongr oneWord |>.trans (Fin.appendEquiv n 1)
    have h : pull e (tensorPower M (n + 1)) = tensorPower M n ⊗ₖ M := by
      change pull ((Equiv.refl _).prodCongr oneWord)
        (pull (Fin.appendEquiv n 1) (tensorPower M (n + 1))) = _
      rw [tensorPower_append, kronecker_pull, tensorPower_one, pull_refl]
    have hp : (pull e (tensorPower M (n + 1))).PosDef := h ▸ ih.1.kronecker hM
    refine ⟨?_, ?_⟩
    · simpa only [pull_symm_pull] using hp.submatrix e.symm.injective
    · rw [← trace_pull e, h, Matrix.trace_kronecker, ih.2, htr, mul_one]

private theorem hypothesis_state (x z : ℝ) (hMixed : x ^ 2 + z ^ 2 < 1) (m n : ℕ) :
    (hypothesis x z m n).PosDef ∧ (hypothesis x z m n).trace = 1 := by
  obtain ⟨hp, ht⟩ := qubit_state x z hMixed
  have hm := tensorPower_state _ hp ht m
  have hn := tensorPower_state _ hp ht n
  exact ⟨hm.1.kronecker hn.1, by rw [hypothesis, Matrix.trace_kronecker, hm.2, hn.2, mul_one]⟩

private theorem difference_hermitian (x z : ℝ) (hMixed : x ^ 2 + z ^ 2 < 1) (m n : ℕ) :
    (difference x z m n).IsHermitian :=
  (hypothesis_state x z hMixed m n).1.isHermitian.sub
    (hypothesis_state (-x) z (by simpa using hMixed) m n).1.isHermitian

private theorem qubit_det (x z : ℝ) :
    (qubit x z).det = (determinant x z : ℂ) ∧
      (qubit (-x) z).det = (determinant x z : ℂ) := by
  have hq (t : ℝ) : qubit t z =
      !![(((1 + z) / 2 : ℝ) : ℂ), ((t / 2 : ℝ) : ℂ);
        ((t / 2 : ℝ) : ℂ), (((1 - z) / 2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := wu_det ((1 + z) / 2) ((1 - z) / 2) (x / 2)
  dsimp only at h
  have hd : (1 + z) / 2 * ((1 - z) / 2) - (x / 2) ^ 2 = determinant x z := by
    unfold determinant
    ring
  rw [hd] at h
  rw [hq x, hq (-x), neg_div]
  exact h

private theorem determinant_pos (x z : ℝ) (hMixed : x ^ 2 + z ^ 2 < 1) :
    0 < determinant x z := by
  unfold determinant
  linarith

private theorem loss_pos_of_improvement {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (e : a ≃ b) {D F : Matrix b b ℂ} {G : Matrix a a ℂ}
    (hD : D.IsHermitian) (hG : IsEffect G)
    (hlt : payoff (pull e D) (pull e F) < payoff (pull e D) G) :
    0 < helstromLoss D F := by
  rw [← loss_pull e D F]
  exact sub_pos.mpr (hlt.trans_le (payoff_le_helstromValue (hD.submatrix e) hG))

private theorem oneTwo_loss_pos (x z : ℝ) (hx : 0 < x) (hz : 0 < z)
    (hMixed : x ^ 2 + z ^ 2 < 1) {F : CutMat 1 2} (hF : IsPPTEffect F) :
    0 < helstromLoss (difference x z 1 2) F := by
  let e := oneWord.prodCongr pairWord
  have hD : pull e (difference x z 1 2) = WuGibbsThreeCopyDiscrimination.difference x z := by
    change pull (oneWord.prodCongr pairWord) (difference x z 1 2) = _
    simp only [difference, hypothesis, pull_sub, kronecker_pull, tensorPower_one,
      tensorPower_two, WuGibbsThreeCopyDiscrimination.difference,
      WuGibbsThreeCopyDiscrimination.threeCopy]
  obtain ⟨⟨hF0, hF1⟩, hΓ0, hΓ1⟩ := (ppt_iff_firstTranspose (pull e F)).1
    (ppt_pull oneWord pairWord hF)
  have hlt := WuGibbsThreeCopyDiscrimination.threeCopy_ppt_lt x z hx hz hMixed
    (pull e F) hF0 hF1 hΓ0 hΓ1
  obtain ⟨hG0, hG1, hGval, _, _⟩ := WuGibbsThreeCopyDiscrimination.threeCopy_helstrom x z hx hMixed
  exact loss_pos_of_improvement e (difference_hermitian x z hMixed 1 2) ⟨hG0, hG1⟩
    (by simpa only [hD, payoff, hGval] using hlt)

private theorem twoTwo_loss_pos (x z : ℝ) (hx : 0 < x) (hz : 0 < z)
    (hMixed : x ^ 2 + z ^ 2 < 1) {F : CutMat 2 2} (hF : IsPPTEffect F) :
    0 < helstromLoss (difference x z 2 2) F := by
  let e := pairWord.prodCongr pairWord
  have hD : pull e (difference x z 2 2) = WuGibbsFourCopyPPT.twoTwoWuDifference x z := by
    change pull (pairWord.prodCongr pairWord) (difference x z 2 2) = _
    simp only [difference, hypothesis, pull_sub, kronecker_pull, tensorPower_two,
      WuGibbsFourCopyPPT.twoTwoWuDifference]
  obtain ⟨⟨hF0, hF1⟩, hΓ0, hΓ1⟩ := (ppt_iff_firstTranspose (pull e F)).1
    (ppt_pull pairWord pairWord hF)
  obtain ⟨G, hG0, hG1, hlt⟩ :=
    WuGibbsFourCopyPPT.twoTwoWu_ppt_strict x z hx hz hMixed (pull e F) hF0 hF1 hΓ0 hΓ1
  exact loss_pos_of_improvement e (difference_hermitian x z hMixed 2 2) ⟨hG0, hG1⟩
    (by simpa only [hD, payoff] using hlt)

private theorem oneThree_loss_pos (x z : ℝ) (hx : 0 < x) (hz : 0 < z)
    (hMixed : x ^ 2 + z ^ 2 < 1) {F : CutMat 1 3} (hF : IsPPTEffect F) :
    0 < helstromLoss (difference x z 1 3) F := by
  let e := oneWord.prodCongr tripleWord
  have hD : pull e (difference x z 1 3) =
      WuGibbsFourCopyUnbalanced.fourCopy x z - WuGibbsFourCopyUnbalanced.fourCopy (-x) z := by
    change pull (oneWord.prodCongr tripleWord) (difference x z 1 3) = _
    simp only [difference, hypothesis, pull_sub, kronecker_pull, tensorPower_one,
      tensorPower_three, WuGibbsFourCopyUnbalanced.fourCopy,
      WuGibbsThreeCopyDiscrimination.threeCopy]
  obtain ⟨⟨hF0, hF1⟩, hΓ0, hΓ1⟩ := (ppt_iff_firstTranspose (pull e F)).1
    (ppt_pull oneWord tripleWord hF)
  obtain ⟨G, hG0, hG1, hlt⟩ :=
    WuGibbsFourCopyUnbalanced.oneThreeWu_ppt_strict x z hx hz hMixed (pull e F) hF0 hF1 hΓ0 hΓ1
  exact loss_pos_of_improvement e (difference_hermitian x z hMixed 1 3) ⟨hG0, hG1⟩
    (by simpa only [hD, payoff] using hlt)

private theorem loss_swap (x z : ℝ) {m n : ℕ} (F : CutMat m n) :
    helstromLoss (difference x z n m) (pull (Equiv.prodComm (Word n) (Word m)) F) =
      helstromLoss (difference x z m n) F := by
  let e := Equiv.prodComm (Word n) (Word m)
  have hD : pull e (difference x z m n) = difference x z n m := by
    apply Matrix.ext
    rintro ⟨i, k⟩ ⟨j, l⟩
    change tensorPower (qubit x z) m k l * tensorPower (qubit x z) n i j -
        tensorPower (qubit (-x) z) m k l * tensorPower (qubit (-x) z) n i j =
      tensorPower (qubit x z) n i j * tensorPower (qubit x z) m k l -
        tensorPower (qubit (-x) z) n i j * tensorPower (qubit (-x) z) m k l
    rw [mul_comm (tensorPower (qubit x z) m k l), mul_comm (tensorPower (qubit (-x) z) m k l)]
  rw [← hD]
  exact loss_pull e _ F

/-- The retained party sizes, including both orientations of the unbalanced cuts. -/
def RetainedCut (p q : ℕ) : Prop :=
  (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 2 ∧ q = 2) ∨
    (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1)

private theorem retained_loss_pos (x z : ℝ) (hx : 0 < x) (hz : 0 < z)
    (hMixed : x ^ 2 + z ^ 2 < 1) {p q : ℕ} (hCut : RetainedCut p q)
    {F : CutMat p q} (hF : IsPPTEffect F) :
    0 < helstromLoss (difference x z p q) F := by
  unfold RetainedCut at hCut
  rcases hCut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact oneTwo_loss_pos x z hx hz hMixed hF
  · rw [← loss_swap x z F]
    exact oneTwo_loss_pos x z hx hz hMixed (ppt_swap hF)
  · exact twoTwo_loss_pos x z hx hz hMixed hF
  · exact oneThree_loss_pos x z hx hz hMixed hF
  · rw [← loss_swap x z F]
    exact oneThree_loss_pos x z hx hz hMixed (ppt_swap hF)

private theorem remove_right_pair (x z : ℝ) (hMixed : x ^ 2 + z ^ 2 < 1)
    {m n : ℕ} {F : CutMat m (n + 2)} (hF : IsPPTEffect F) :
    ∃ G : CutMat m n, IsPPTEffect G ∧
      determinant x z * helstromLoss (difference x z m n) G ≤
        helstromLoss (difference x z m (n + 2)) F := by
  let e := (Equiv.refl (Word m)).prodCongr (appendPair n)
  let Fr := pull e F
  have hFr : IsPPTEffect Fr := ppt_pull (Equiv.refl _) (appendPair n) hF
  have hneg : (-x) ^ 2 + z ^ 2 < 1 := by simpa using hMixed
  obtain ⟨hp, hptr⟩ := qubit_state x z hMixed
  obtain ⟨hm, hmtr⟩ := qubit_state (-x) z hneg
  have hDet := qubit_det x z
  have h := right_singlet_transfer
    (tensorPower (qubit x z) m) (tensorPower (qubit (-x) z) m)
    (tensorPower (qubit x z) n) (tensorPower (qubit (-x) z) n) (qubit x z) (qubit (-x) z)
    (tensorPower_state _ hp hptr m).1.isHermitian
    (tensorPower_state _ hm hmtr m).1.isHermitian
    (tensorPower_state _ hp hptr n).1.isHermitian
    (tensorPower_state _ hm hmtr n).1.isHermitian
    hp.isHermitian hm.isHermitian (determinant_pos x z hMixed) hDet.1 hDet.2 Fr hFr
  let G := compress ((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ appendSinglet) Fr
  refine ⟨G, h.1, ?_⟩
  have hD : pull e (difference x z m (n + 2)) =
      productDifference (tensorPower (qubit x z) m) (tensorPower (qubit (-x) z) m)
        (tensorPower (qubit x z) n ⊗ₖ (qubit x z ⊗ₖ qubit x z))
        (tensorPower (qubit (-x) z) n ⊗ₖ (qubit (-x) z ⊗ₖ qubit (-x) z)) := by
    change pull ((Equiv.refl (Word m)).prodCongr (appendPair n)) _ = _
    simp only [difference, hypothesis, productDifference, pull_sub,
      kronecker_pull, tensorPower_append_pair, pull_refl]
  rw [← loss_pull e (difference x z m (n + 2)) F, hD]
  exact h.2

private theorem remove_left_pair (x z : ℝ) (hMixed : x ^ 2 + z ^ 2 < 1)
    {m n : ℕ} {F : CutMat (m + 2) n} (hF : IsPPTEffect F) :
    ∃ G : CutMat m n, IsPPTEffect G ∧
      determinant x z * helstromLoss (difference x z m n) G ≤
        helstromLoss (difference x z (m + 2) n) F := by
  obtain ⟨H, hH, hbound⟩ := remove_right_pair x z hMixed (m := n) (n := m) (ppt_swap hF)
  refine ⟨pull (Equiv.prodComm (Word m) (Word n)) H, ppt_swap hH, ?_⟩
  rw [loss_swap x z H]
  rw [loss_swap x z F] at hbound
  exact hbound

/-- Compress any prescribed number of local pairs. Each singlet contributes
one factor of the common determinant to the lower bound on the full loss. -/
theorem singlet_descent (x z : ℝ) (hMixed : x ^ 2 + z ^ 2 < 1) (p q i j : ℕ)
    (F : CutMat (p + 2 * i) (q + 2 * j)) (hF : IsPPTEffect F) :
    ∃ G : CutMat p q, IsPPTEffect G ∧
      determinant x z ^ (i + j) * helstromLoss (difference x z p q) G ≤
        helstromLoss (difference x z (p + 2 * i) (q + 2 * j)) F := by
  have hδ := determinant_pos x z hMixed
  induction i with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at *
    induction j with
    | zero =>
      exact ⟨F, hF, by simp⟩
    | succ j ih =>
      obtain ⟨H, hH, hstep⟩ := remove_right_pair x z hMixed
        (show IsPPTEffect (F : CutMat p ((q + 2 * j) + 2)) from hF)
      obtain ⟨G, hG, hbound⟩ := ih H hH
      refine ⟨G, hG, ?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hbound hδ.le).trans hstep
  | succ i ih =>
    obtain ⟨H, hH, hstep⟩ := remove_left_pair x z hMixed
      (show IsPPTEffect (F : CutMat ((p + 2 * i) + 2) (q + 2 * j)) from hF)
    obtain ⟨G, hG, hbound⟩ := ih H hH
    refine ⟨G, hG, ?_⟩
    rw [show i + 1 + j = (i + j) + 1 by omega, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hbound hδ.le).trans hstep

private theorem retained_sizes (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hCopies : 3 ≤ m + n) :
    ∃ p q i j : ℕ, m = p + 2 * i ∧ n = q + 2 * j ∧ RetainedCut p q := by
  by_cases hme : m % 2 = 0
  · by_cases hne : n % 2 = 0
    · exact ⟨2, 2, m / 2 - 1, n / 2 - 1, by omega, by omega, by unfold RetainedCut; decide⟩
    · exact ⟨2, 1, m / 2 - 1, n / 2, by omega, by omega, by unfold RetainedCut; decide⟩
  · by_cases hne : n % 2 = 0
    · exact ⟨1, 2, m / 2, n / 2 - 1, by omega, by omega, by unfold RetainedCut; decide⟩
    · by_cases hm₃ : 3 ≤ m
      · exact ⟨3, 1, m / 2 - 1, n / 2, by omega, by omega, by unfold RetainedCut; decide⟩
      · exact ⟨1, 3, m / 2, n / 2 - 1, by omega, by omega, by unfold RetainedCut; decide⟩

/-- Every PPT effect on a cut of at least three copies loses at least the
retained PPT effect's positive Helstrom loss times the determinant to the
power given by the number of compressed singlets. -/
theorem parity_descent (x z : ℝ) (hx : 0 < x) (hz : 0 < z) (hMixed : x ^ 2 + z ^ 2 < 1)
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hCopies : 3 ≤ m + n)
    (F : CutMat m n) (hF : IsPPTEffect F) :
    ∃ p q i j : ℕ, m = p + 2 * i ∧ n = q + 2 * j ∧ RetainedCut p q ∧
      ∃ G : CutMat p q, IsPPTEffect G ∧ 0 < helstromLoss (difference x z p q) G ∧
        determinant x z ^ (i + j) * helstromLoss (difference x z p q) G ≤
          helstromLoss (difference x z m n) F := by
  obtain ⟨p, q, i, j, rfl, rfl, hCut⟩ := retained_sizes m n hm hn hCopies
  obtain ⟨G, hG, hbound⟩ := singlet_descent x z hMixed p q i j F hF
  exact ⟨p, q, i, j, rfl, rfl, hCut, G, hG, retained_loss_pos x z hx hz hMixed hCut hG, hbound⟩

private theorem success_eq_payoff (x z : ℝ) (hMixed : x ^ 2 + z ^ 2 < 1)
    {m n : ℕ} (F : CutMat m n) :
    success x z F = (1 + payoff (difference x z m n) F) / 2 := by
  have ht := (hypothesis_state (-x) z (by simpa using hMixed) m n).2
  simp only [success, payoff, difference, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re, ht, Complex.one_re]
  ring

open scoped Matrix.Norms.L2Operator in
private theorem payoff_maxima {m n : ℕ} (D : CutMat m n) (hD : D.IsHermitian) :
    ∃ P : CutMat m n, IsPPTEffect P ∧ IsMaxOn (payoff D) {F | IsPPTEffect F} P ∧
      ∃ G : CutMat m n, IsEffect G ∧ IsMaxOn (payoff D) {F | IsEffect F} G ∧
        payoff D G = helstromValue D := by
  let M := CutMat m n
  have hEffects : {F : M | IsEffect F} = Set.Icc 0 1 := by
    ext F
    exact ⟨fun h => ⟨h.1.nonneg, Matrix.le_iff.mpr h.2⟩,
      fun h => ⟨Matrix.nonneg_iff_posSemidef.mp h.1, Matrix.le_iff.mp h.2⟩⟩
  have hCompact : IsCompact (Set.Icc 0 1 : Set M) := by
    apply (isCompact_closedBall (0 : M) 1).of_isClosed_subset isClosed_Icc
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg A hA.1).2 hA.2
  have hTranspose : Continuous (partialTranspose : M → M) := by
    apply continuous_matrix
    intro i j
    exact continuous_id.matrix_elem (i.1, j.2) (j.1, i.2)
  have hPPT : IsCompact {F : M | IsPPTEffect F} := by
    change IsCompact ({F : M | IsEffect F} ∩ partialTranspose ⁻¹' {F : M | IsEffect F})
    rw [hEffects]
    exact hCompact.inter_right (isClosed_Icc.preimage hTranspose)
  have hZero : (0 : M) ∈ {F : M | IsEffect F} := by
    rw [hEffects]
    exact ⟨le_rfl, zero_le_one⟩
  have hPZero : (0 : M) ∈ {F : M | IsPPTEffect F} := ⟨hZero, hZero⟩
  have hCont : Continuous (payoff D) :=
    Complex.continuous_re.comp (continuous_id.mul continuous_const).matrix_trace
  have hEffectCompact : IsCompact {F : M | IsEffect F} := hEffects.symm ▸ hCompact
  obtain ⟨P, hP, hMaxP⟩ := hPPT.exists_isMaxOn ⟨0, hPZero⟩ hCont.continuousOn
  obtain ⟨G, hG, hMaxG⟩ := hEffectCompact.exists_isMaxOn ⟨0, hZero⟩ hCont.continuousOn
  refine ⟨P, hP, hMaxP, G, hG, hMaxG, le_antisymm (payoff_le_helstromValue hD hG) ?_⟩
  unfold helstromValue
  refine csSup_le (effectPayoffs_nonempty D) ?_
  rintro _ ⟨H, hH, rfl⟩
  exact (isMaxOn_iff.mp hMaxG) H hH

/-- The optimal equal-prior PPT success probability is strictly smaller than
the optimal unrestricted probability on every nontrivial cut of at least three
active Wu Gibbs qubits. Both optima are attained by binary effects. -/
theorem allCopy_success_gap (x z : ℝ) (hx : 0 < x) (hz : 0 < z) (hMixed : x ^ 2 + z ^ 2 < 1)
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hCopies : 3 ≤ m + n) :
    ∃ P : CutMat m n, IsPPTEffect P ∧ IsMaxOn (success x z) {F | IsPPTEffect F} P ∧
      ∃ G : CutMat m n, IsEffect G ∧ IsMaxOn (success x z) {F | IsEffect F} G ∧
        success x z P < success x z G := by
  let D := difference x z m n
  obtain ⟨P, hP, hMaxP, G, hG, hMaxG, hValue⟩ :=
    payoff_maxima D (difference_hermitian x z hMixed m n)
  obtain ⟨_, _, i, j, _, _, _, _, _, hPos, hBound⟩ :=
    parity_descent x z hx hz hMixed m n hm hn hCopies P hP
  have hLoss : 0 < helstromLoss D P :=
    (mul_pos (pow_pos (determinant_pos x z hMixed) (i + j)) hPos).trans_le hBound
  have hStrict : payoff D P < payoff D G := by
    rw [hValue]
    exact sub_pos.mp hLoss
  refine ⟨P, hP, isMaxOn_iff.mpr ?_, G, hG, isMaxOn_iff.mpr ?_, ?_⟩
  · intro F hF
    have h := (isMaxOn_iff.mp hMaxP) F hF
    rw [success_eq_payoff x z hMixed F, success_eq_payoff x z hMixed P]
    change payoff (difference x z m n) F ≤ payoff (difference x z m n) P at h
    linarith only [h]
  · intro F hF
    have h := (isMaxOn_iff.mp hMaxG) F hF
    rw [success_eq_payoff x z hMixed F, success_eq_payoff x z hMixed G]
    change payoff (difference x z m n) F ≤ payoff (difference x z m n) G at h
    linarith only [h]
  · rw [success_eq_payoff x z hMixed P, success_eq_payoff x z hMixed G]
    change payoff (difference x z m n) P < payoff (difference x z m n) G at hStrict
    linarith only [hStrict]

#print axioms singlet_descent
#print axioms parity_descent
#print axioms allCopy_success_gap

end D5.S3.Quantum.Measurement.WuGibbsAllCopyPPT
