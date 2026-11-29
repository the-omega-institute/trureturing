/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SpectralSelection
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fractional selection of eigenvalues can be replaced by an equally large set of lowest costs. -/
import OmegaBuild.Commands
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap

open Finset
open scoped BigOperators

/-- For a finite collection of costs, a fractional selection of integral mass
has a binary selection with no greater cost. -/
theorem exists_low_cost_subset {I : Type*} [Fintype I]
    (a w : I → ℝ) (k : ℕ) (hk : k ≤ Fintype.card I)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hm : ∑ i, w i = k) :
    ∃ t : Finset I, t.card = k ∧ ∑ i ∈ t, a i ≤ ∑ i, a i * w i := by
  classical
  by_cases hz : k = 0
  · refine ⟨∅, by simp [hz], ?_⟩
    have hwzero (i : I) : w i = 0 := by
      have hle := Finset.single_le_sum (fun j _ => (hw j).1) (mem_univ i)
      rw [hm, hz, Nat.cast_zero] at hle
      exact le_antisymm hle (hw i).1
    simp [hwzero]
  let candidates := (univ : Finset I).powersetCard k
  have hc : candidates.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image candidates (fun s => ∑ i ∈ s, a i) hc
  have hcard : t.card = k := (mem_powersetCard.mp ht).2
  have hne : t.Nonempty := card_pos.mp (by omega)
  have horder (i j : I) (hi : i ∈ t) (hj : j ∉ t) : a i ≤ a j := by
    let u := insert j (t.erase i)
    have hj' : j ∉ t.erase i := fun h => hj (mem_of_mem_erase h)
    have hu : u ∈ candidates := by
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _, ?_⟩
      unfold u
      rw [card_insert_of_notMem hj', card_erase_of_mem hi, hcard]
      omega
    have hle := hmin u hu
    rw [show (∑ x ∈ u, a x) = a j + ∑ x ∈ t.erase i, a x by
      unfold u
      rw [sum_insert hj']] at hle
    have he := sum_erase_add t a hi
    linarith
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image t a hne
  let tc := univ \ t
  have hsplit (f : I → ℝ) : (∑ j ∈ tc, f j) + (∑ j ∈ t, f j) = ∑ j, f j := by
    unfold tc
    exact sum_sdiff (subset_univ t)
  have hmass : (∑ j ∈ tc, w j) + (∑ j ∈ t, (w j - 1)) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard]
    linarith [hsplit w]
  have h₁ : (∑ j ∈ t, a j * (w j - 1)) ≥
      ∑ j ∈ t, a i * (w j - 1) := by
    exact sum_le_sum fun j hj => mul_le_mul_of_nonpos_right (hmax j hj)
      (sub_nonpos.mpr (hw j).2)
  have h₂ : (∑ j ∈ tc, a j * w j) ≥ ∑ j ∈ tc, a i * w j := by
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (horder i j hi (mem_sdiff.mp hj).2) (hw j).1
  have h₃ : (∑ j ∈ tc, a i * w j) + (∑ j ∈ t, a i * (w j - 1)) = 0 := by
    simp only [← mul_sum, ← mul_add, hmass, mul_zero]
  have h₄ : (∑ j ∈ t, a j * (w j - 1)) =
      (∑ j ∈ t, a j * w j) - ∑ j ∈ t, a j := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
  refine ⟨t, hcard, ?_⟩
  linarith [hsplit (fun j => a j * w j)]


open Matrix
open scoped RealInnerProductSpace

private theorem matrix_eigen_apply {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (i : I) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  apply PiLp.ext
  intro j
  have hj := congrFun (hA.mulVec_eigenvectorBasis i) j
  simpa [Matrix.toLpLin_apply] using hj

private theorem frobenius_basis {I : Type*} [Fintype I] [DecidableEq I]
    (E : Matrix I I ℝ) (hE : E.IsHermitian)
    (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) :
    (∑ j, ‖E.toEuclideanLin (b j)‖ ^ 2) = ∑ i, ∑ j, E i j ^ 2 := by
  let e := EuclideanSpace.basisFun I ℝ
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hE
  calc
    _ = ∑ j, ∑ i, ⟪e i, E.toEuclideanLin (b j)⟫ ^ 2 := by
      apply sum_congr rfl
      intro j _
      exact (e.sum_sq_inner_right _).symm
    _ = ∑ i, ∑ j, ⟪E.toEuclideanLin (e i), b j⟫ ^ 2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [hs]
    _ = ∑ i, ‖E.toEuclideanLin (e i)‖ ^ 2 := by
      apply sum_congr rfl
      intro i _
      exact b.sum_sq_inner_left _
    _ = ∑ i, ∑ j, E j i ^ 2 := by
      apply sum_congr rfl
      intro i _
      rw [← e.sum_sq_inner_right]
      apply sum_congr rfl
      intro j _
      congr 1
      rw [show e j = EuclideanSpace.basisFun I ℝ j by rfl, EuclideanSpace.basisFun_inner]
      simp [e, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, Matrix.col]
    _ = _ := sum_comm

/-- If one symmetric matrix has many zero eigenvalues, the Frobenius distance
to a second symmetric matrix bounds the squared energy of an equally large
set of eigenvalues of that second matrix. -/
theorem low_eigenvalue_energy {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (u : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (ev : I → ℝ)
    (heigen : ∀ i, A.toEuclideanLin (u i) = ev i • u i) :
    ∃ t : Finset I, t.card = Fintype.card I - B.rank ∧
      ∑ i ∈ t, ev i ^ 2 ≤ ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
  classical
  let z := univ.filter (fun j : I => hB.eigenvalues j = 0)
  let v := hB.eigenvectorBasis
  let w := fun i : I => ∑ j ∈ z, ⟪u i, v j⟫ ^ 2
  have hunitu (i : I) : ‖u i‖ = 1 := u.orthonormal.norm_eq_one i
  have hunitv (j : I) : ‖v j‖ = 1 := v.orthonormal.norm_eq_one j
  have hw (i : I) : 0 ≤ w i ∧ w i ≤ 1 := by
    refine ⟨sum_nonneg fun j _ => sq_nonneg _, ?_⟩
    calc
      _ ≤ ∑ j, ⟪u i, v j⟫ ^ 2 := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun j _ _ => sq_nonneg _)
      _ = 1 := by rw [v.sum_sq_inner_left, hunitu, one_pow]
  have hwm : (∑ i, w i) = z.card := by
    unfold w
    rw [sum_comm]
    calc
      _ = ∑ j ∈ z, (1 : ℝ) := by
        apply sum_congr rfl
        intro j _
        rw [u.sum_sq_inner_right, hunitv, one_pow]
      _ = _ := by simp
  obtain ⟨t, ht, hcost⟩ := exists_low_cost_subset
    (fun i => ev i ^ 2) w z.card (by simpa using card_le_univ z) hw hwm
  have hcz : z.card = Fintype.card I - B.rank := by
    have hr : B.rank = (univ.filter fun j : I => hB.eigenvalues j ≠ 0).card := by
      rw [hB.rank_eq_card_non_zero_eigs]
      simp [Fintype.card_subtype]
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset I))
      (p := fun j => hB.eigenvalues j = 0)
    simp only [card_univ] at hsum
    change z.card + (univ.filter fun j => hB.eigenvalues j ≠ 0).card = _ at hsum
    omega
  refine ⟨t, ht.trans hcz, hcost.trans ?_⟩
  let E := A - B
  have hE : E.IsHermitian := hA.sub hB
  have hzero (j : I) (hj : j ∈ z) : B.toEuclideanLin (v j) = 0 := by
    have hz' := (mem_filter.mp hj).2
    change hB.eigenvalues j = 0 at hz'
    rw [matrix_eigen_apply hB j, hz', zero_smul]
  have hsA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hentry (i j : I) (hj : j ∈ z) :
      ev i ^ 2 * ⟪u i, v j⟫ ^ 2 =
        ⟪u i, E.toEuclideanLin (v j)⟫ ^ 2 := by
    have hEapply : E.toEuclideanLin (v j) = A.toEuclideanLin (v j) := by
      simp [E, map_sub, LinearMap.sub_apply, hzero j hj]
    rw [hEapply, ← hsA, heigen i, real_inner_smul_left, mul_pow]
  calc
    _ = ∑ i, ∑ j ∈ z, ev i ^ 2 * ⟪u i, v j⟫ ^ 2 := by
      simp [w, mul_sum]
    _ = ∑ j ∈ z, ∑ i, ⟪u i, E.toEuclideanLin (v j)⟫ ^ 2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      exact sum_congr rfl fun i _ => hentry i j hj
    _ = ∑ j ∈ z, ‖E.toEuclideanLin (v j)‖ ^ 2 := by
      exact sum_congr rfl fun j _ => u.sum_sq_inner_right _
    _ ≤ ∑ j, ‖E.toEuclideanLin (v j)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)
    _ = _ := frobenius_basis E hE v


end KLLChordalGap
