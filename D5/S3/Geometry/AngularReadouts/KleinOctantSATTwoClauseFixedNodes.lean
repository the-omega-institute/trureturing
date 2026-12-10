/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseFixedNodes
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseFixedNodes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prove that k+1 fixed nonnegative nodes are necessary and sufficient for exact linear readout of the actual board curves. Boolean diagonals already force the lower bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseDiagonalCurve
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseNonnegativeQueries

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseFixedNodes
open Finset Polynomial
open KleinOctantSATTwoClauseRookCurve (curve)
set_option autoImplicit false
variable {k r : ℕ}

private def bit (b : Bool) : ℚ := if b then 1 else 0
private def coefficient (x : ℚ) (b : Bool) := if b then x else 1-x

private theorem blend (s : Fin k → ℚ) (t : ℚ) :
    (∑ a : Fin k → Bool, (∏ i, coefficient (s i) (a i))*(∏ i, (t+bit (a i))))=
      ∏ i, (t+s i) := by
  simp_rw [←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i b => coefficient (s i) b*(t+bit b))]
  apply prod_congr rfl
  intro i _
  simp [coefficient,bit]
  ring

/-- Correctness even on the Boolean diagonals would extend the product identity to arbitrary rational diagonal parameters. -/
private theorem extend (t c : Fin r → ℚ) (h : ∀ a : Fin k → Bool,
    (∏ i, bit (a i))=∑ j, c j*∏ i, (1+t j+bit (a i))) (s : Fin k → ℚ) :
    (∏ i, s i)=∑ j, c j*∏ i, (1+t j+s i) := by
  let w (a : Fin k → Bool) := ∏ i, coefficient (s i) (a i)
  have lhs := blend s 0
  simp only [zero_add] at lhs
  rw [←lhs]
  change (∑ a, w a*(∏ i, bit (a i)))=_
  simp_rw [h,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←blend s (1+t j),Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  dsimp only [w]; ring

def diagonal (a : Fin k → Bool) : Matrix (Fin k) (Fin k) ℚ := Matrix.diagonal (bit ∘ a)

/-- The nodes and combination coefficients are fixed before seeing the matrix. Repeated nodes are allowed. -/
theorem lower (t c : Fin r → ℚ) (nonnegative : ∀ j, 0≤t j)
    (correct : ∀ a : Fin k → Bool,
      (diagonal a).permanent=∑ j, c j*(curve (diagonal a)).eval (t j)) : k+1≤r := by
  by_contra small
  have le : r≤k := by omega
  let s (i : Fin k) : ℚ := if h : i.val<r then -(1+t ⟨i.val,h⟩) else 1
  have cert := extend t c (k:=k) (fun a => by
    have hd (i : Fin k) : 0≤(bit ∘ a) i := by simp [bit]; split <;> norm_num
    simpa only [diagonal,Matrix.permanent_diagonal,KleinOctantSATTwoClauseDiagonalCurve.evaluate _ hd,
      Function.comp_apply] using correct a) s
  have zero (j : Fin r) : (∏ i, (1+t j+s i))=0 := by
    apply prod_eq_zero (mem_univ (Fin.castLE le j))
    simp [s,j.isLt]
  have nz : (∏ i, s i)≠0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    dsimp [s]; split
    · rename_i hi
      have := nonnegative ⟨i.val,hi⟩
      linarith
    · norm_num
  simp only [zero,mul_zero,sum_const_zero] at cert
  exact nz cert

theorem optimal : (∃ (t c : Fin (k+1) → ℚ), (∀ j, 0≤t j) ∧
    ∀ A : Matrix (Fin k) (Fin k) ℚ, A.permanent=∑ j, c j*(curve A).eval (t j)) ∧
    (∀ (t c : Fin r → ℚ), (∀ j, 0≤t j) →
      (∀ a : Fin k → Bool, (diagonal a).permanent=∑ j, c j*(curve (diagonal a)).eval (t j)) → k+1≤r) := by
  refine ⟨⟨SignedPermanentInterpolation.node,SignedPermanentInterpolation.coefficient,
    fun j => Nat.cast_nonneg j.val,fun A => ?_⟩,lower⟩
  simpa only [KleinOctantSATTwoClauseRookCurve.at_signed] using
    SignedPermanentInterpolation.at_neg_one (curve A) (KleinOctantSATTwoClauseRookCurve.degree A)

/-- On the Boolean diagonal subfamily, a nonlinear equality test can recover the permanent at node zero. -/
theorem boolean_test (a : Fin k → Bool) : (diagonal a).permanent=
    if (curve (diagonal a)).eval 0=2^k then 1 else 0 := by
  have hd (i : Fin k) : 0≤(bit ∘ a) i := by simp [bit]; split <;> norm_num
  rw [diagonal,Matrix.permanent_diagonal,KleinOctantSATTwoClauseDiagonalCurve.evaluate _ hd]
  by_cases full : ∀ i, a i=true
  · norm_num [bit,full]
  · obtain ⟨i,hi⟩ := not_forall.mp full
    have zero : (∏ j, (bit ∘ a) j)=0 := prod_eq_zero (mem_univ i) (by simp [bit,hi])
    have strict : (∏ j, (1+0+(bit ∘ a) j)) < (2:ℚ)^k := by
      have split := mul_prod_erase univ (fun j => (1+0+(bit ∘ a) j)) (mem_univ i)
      rw [←split]
      have bound : (∏ j ∈ univ.erase i, (1+0+(bit ∘ a) j)) ≤ ∏ _j ∈ univ.erase i, (2:ℚ) := by
        apply prod_le_prod₀
        · intro j _; simp [bit]; split <;> norm_num
        · intro j _; simp [bit]; split <;> norm_num
      have pow : (∏ _j ∈ univ.erase i, (2:ℚ))*2=2^k := by
        simp only [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,←pow_succ]
        rw [show k-1+1=k by have := i.isLt; omega]
      rw [show 1+0+(bit ∘ a) i=1 by simp [bit,hi],one_mul]
      have pos : (0:ℚ)<∏ _j ∈ univ.erase i, (2:ℚ) := by positivity
      linarith
    rw [zero,ite_eq_right strict.ne]

/-- Actual file interpretation at a scalar node. The default is unreachable by the sample theorem. -/
noncomputable def fileValue (A : Matrix (Fin k) (Fin k) ℚ) (t : ℚ) : ℚ :=
  (KleinOctantSATFirstTruePairReadout.interpret (KleinOctantSATTwoClauseNonnegativeQueries.weights A t)
    (KleinOctantSATFirstTrueSourceReduction.target (Complexity.SAT.encode (KleinOctantSATFirstTrueTwoClausePermanent.board k)))).getD 0

theorem file_optimal :
    (∃ (t c : Fin (k+1) → ℚ), (∀ j, 0≤t j) ∧ ∀ A : Matrix (Fin k) (Fin k) ℚ,
      A.permanent=∑ j, c j*fileValue A (t j)) ∧
    (∀ (t c : Fin r → ℚ), (∀ j, 0≤t j) →
      (∀ a : Fin k → Bool, (diagonal a).permanent=∑ j, c j*fileValue (diagonal a) (t j)) → k+1≤r) := by
  simpa only [fileValue,KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some] using
    (optimal (k:=k) (r:=r))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseFixedNodes
