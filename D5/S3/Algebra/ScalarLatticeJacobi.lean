/- GID: D5/S3/Algebra/ScalarLatticeJacobi
   generality: G
   mirror-B: D5/B/S3/Algebra/ScalarLatticeJacobi
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite antisymmetric integer-axis stencil has zero Laurent Jacobi polynomial only for the zero stencil. -/

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Algebra.ScalarLatticeJacobi

open scoped BigOperators

variable {K : Type*} [CommRing K]

/-- The contribution of one cyclic summand, in the coordinate order of that summand. -/
private noncomputable def cyclicCoeff (b : (ℤ × ℤ) →₀ K) (x y z : ℤ) : K :=
  ∑ v ∈ b.support, if v.2 = z then b (x - v.1, y - v.1) * b v else 0

/-- The coefficient of the indicated monomial in the three cyclic terms. -/
private noncomputable def jacobiCoeff (b : (ℤ × ℤ) →₀ K) (x y z : ℤ) : K :=
  cyclicCoeff b x y z + cyclicCoeff b y z x + cyclicCoeff b z x y

private abbrev Exponent := ℤ × ℤ × ℤ

private def rotate : Exponent ≃+ Exponent where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv := by rintro ⟨i, j, k⟩; rfl
  right_inv := by rintro ⟨i, j, k⟩; rfl
  map_add' := by rintro ⟨i, j, k⟩ ⟨i', j', k'⟩; rfl

private noncomputable def cyclicTerm (b : (ℤ × ℤ) →₀ K) (place : Exponent ≃+ Exponent) :
    AddMonoidAlgebra K Exponent :=
  (∑ u ∈ b.support, AddMonoidAlgebra.single (place (u.1, u.2, 0)) (b u)) *
  (∑ v ∈ b.support, AddMonoidAlgebra.single (place (v.1, v.1, v.2)) (b v))

/-- The Laurent polynomial B(z,w)B(zw,u) + B(w,u)B(wu,z) + B(u,z)B(uz,w). -/
noncomputable def jacobiLaurent (b : (ℤ × ℤ) →₀ K) : AddMonoidAlgebra K (ℤ × ℤ × ℤ) :=
  cyclicTerm b (AddEquiv.refl _) + cyclicTerm b rotate + cyclicTerm b rotate.symm

private theorem coeff_cyclicTerm (b : (ℤ × ℤ) →₀ K) (place : Exponent ≃+ Exponent)
    (x y z : ℤ) : (cyclicTerm b place).coeff (place (x, y, z)) = cyclicCoeff b x y z := by
  classical
  simp only [cyclicTerm, Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    ← map_add, EmbeddingLike.apply_eq_iff_eq]
  unfold cyclicCoeff
  apply Finset.sum_congr rfl
  intro v hv
  have hcoords (u : ℤ × ℤ) :
      (u.1, u.2, (0 : ℤ)) + (v.1, v.1, v.2) = (x, y, z) ↔
        u = (x - v.1, y - v.1) ∧ v.2 = z := by
    change (u.1 + v.1, u.2 + v.1, 0 + v.2) = (x, y, z) ↔ _
    simp [Prod.ext_iff, ← eq_sub_iff_add_eq, and_assoc]
  simp only [hcoords]
  by_cases hz : v.2 = z
  · simp only [hz, and_true, ite_true]
    rw [Finset.sum_eq_single (x - v.1, y - v.1)]
    · rw [ite_eq_left rfl]
    · intro u hu hne
      rw [ite_eq_right hne]
    · intro hmiss
      rw [ite_eq_left rfl, not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hmiss), zero_mul]
  · simp [hz]

private theorem coeff_jacobiLaurent (b : (ℤ × ℤ) →₀ K) (x y z : ℤ) :
    (jacobiLaurent b).coeff (x, y, z) = jacobiCoeff b x y z := by
  have h₁ := coeff_cyclicTerm b (AddEquiv.refl _) x y z
  have h₂ := coeff_cyclicTerm b rotate y z x
  have h₃ := coeff_cyclicTerm b rotate.symm z x y
  change (cyclicTerm b (AddEquiv.refl _)).coeff (x, y, z) = _ at h₁
  change (cyclicTerm b rotate).coeff (x, y, z) = _ at h₂
  change (cyclicTerm b rotate.symm).coeff (x, y, z) = _ at h₃
  simp [jacobiLaurent, jacobiCoeff, h₁, h₂, h₃]

private theorem extremal_coefficient (b : (ℤ × ℤ) →₀ K)
    (hanti : ∀ i j, b (i, j) = -b (j, i)) (s A M : ℤ)
    (hM : 0 < s * M) (hbound : ∀ i j, b (i, j) ≠ 0 → s * i ≤ s * M)
    (hA : ∀ i, b (i, M) ≠ 0 → s * i ≤ s * A) (hsupp : b (A, M) ≠ 0) :
    jacobiCoeff b (A + M) A (2 * M) = b (A, M) ^ 2 := by
  have hs : s ≠ 0 := by
    intro he
    simp [he] at hM
  have hswap (i j : ℤ) (h : b (i, j) ≠ 0) : b (j, i) ≠ 0 := by
    intro hz
    exact h (by rw [hanti i j, hz, neg_zero])
  have hzeroFirst (i j : ℤ) (h : s * M < s * i) : b (i, j) = 0 := by
    by_contra hn
    exact (not_le_of_gt h) (hbound i j hn)
  have hzeroSecond (i j : ℤ) (h : s * M < s * j) : b (i, j) = 0 := by
    rw [hanti i j, hzeroFirst j i h, neg_zero]
  have hinner (v : ℤ × ℤ) (hv : v ∈ b.support) (hk : v.1 ≠ M) :
      s * M < s * (2 * M - v.1) := by
    have hle := hbound v.1 v.2 (Finsupp.mem_support_iff.mp hv)
    have hlt := lt_of_le_of_ne hle (fun he => hk (mul_left_cancel₀ hs he))
    nlinarith only [hlt]
  have hfirst : cyclicCoeff b (A + M) A (2 * M) = 0 := by
    unfold cyclicCoeff
    apply Finset.sum_eq_zero
    intro v hv
    split_ifs with h
    · have hz := hzeroSecond v.1 v.2 (by rw [h]; nlinarith only [hM])
      have hvzero : b v = 0 := hz
      rw [hvzero, mul_zero]
    · rfl
  have hsecond : cyclicCoeff b A (2 * M) (A + M) = 0 := by
    unfold cyclicCoeff
    apply Finset.sum_eq_zero
    intro v hv
    split_ifs with h
    · by_cases hk : v.1 = M
      · have hz : b v = 0 := by
          by_contra hn
          have ha := hA (A + M) (hswap M (A + M) (by
            have he : v = (M, A + M) := Prod.ext hk h
            rwa [he] at hn))
          nlinarith only [ha, hM]
        rw [hz, mul_zero]
      · rw [hzeroSecond _ _ (hinner v hv hk), zero_mul]
    · rfl
  have hthird : cyclicCoeff b (2 * M) (A + M) A = b (M, A) ^ 2 := by
    unfold cyclicCoeff
    rw [Finset.sum_eq_single (M, A)]
    · simp [show 2 * M - M = M by omega, pow_two]
    · intro v hv hne
      split_ifs with h
      · have hk : v.1 ≠ M := fun he => hne (Prod.ext he h)
        rw [hzeroFirst _ _ (hinner v hv hk), zero_mul]
      · rfl
    · intro hmiss
      exact (hmiss (Finsupp.mem_support_iff.mpr (hswap A M hsupp))).elim
  rw [jacobiCoeff, hfirst, hsecond, hthird, hanti M A]
  simp

private theorem eq_zero_of_coeffs_zero [IsDomain K] [CharZero K] (b : (ℤ × ℤ) →₀ K)
    (hanti : ∀ i j, b (i, j) = -b (j, i))
    (hj : ∀ x y z, jacobiCoeff b x y z = 0) : b = 0 := by
  classical
  by_contra hb
  have hdiag (i : ℤ) : b (i, i) = 0 := by
    have ht : (2 : K) * b (i, i) = 0 := by linear_combination hanti i i
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  have hswap (i j : ℤ) (h : b (i, j) ≠ 0) : b (j, i) ≠ 0 := by
    intro hz
    exact h (by rw [hanti i j, hz, neg_zero])
  have hsupport : b.support.Nonempty := by
    by_contra hn
    apply hb
    ext v
    have hv : v ∉ b.support := fun hm => hn ⟨v, hm⟩
    simpa using not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hv)
  obtain ⟨⟨i, j⟩, hij⟩ := hsupport
  have hseed : ∃ v ∈ b.support, v.1 ≠ 0 := by
    by_cases hi : i = 0
    · refine ⟨(j, i), Finsupp.mem_support_iff.mpr (hswap i j (Finsupp.mem_support_iff.mp hij)), ?_⟩
      intro hj'
      have hji : j = i := hj'.trans hi.symm
      exact Finsupp.mem_support_iff.mp hij (by simpa [hji] using hdiag i)
    · exact ⟨(i, j), hij, hi⟩
  obtain ⟨v, hv, hvne⟩ := hseed
  let s : ℤ := if 0 < v.1 then 1 else -1
  have hpos : 0 < s * v.1 := by
    dsimp [s]
    split_ifs with h
    · simpa using h
    · simp
      omega
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image b.support (fun p => s * p.1) ⟨v, hv⟩
  let M := w.1
  have hM : 0 < s * M := lt_of_lt_of_le hpos (hmax _ hv)
  have hbound (i j : ℤ) (h : b (i, j) ≠ 0) : s * i ≤ s * M :=
    hmax (i, j) (Finsupp.mem_support_iff.mpr h)
  have hcolumn : (b.support.filter (fun p => p.2 = M)).Nonempty := by
    refine ⟨(w.2, w.1), Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
    exact Finsupp.mem_support_iff.mpr (hswap _ _ (Finsupp.mem_support_iff.mp hw))
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image _ (fun p => s * p.1) hcolumn
  let A := a.1
  have hA (i : ℤ) (h : b (i, M) ≠ 0) : s * i ≤ s * A :=
    hamax (i, M) (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, rfl⟩)
  have hab : b (A, M) ≠ 0 := by
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp ha
    simpa [A, ← he] using Finsupp.mem_support_iff.mp hm
  have he := extremal_coefficient b hanti s A M hM hbound hA hab
  rw [hj] at he
  exact (pow_ne_zero 2 hab) he.symm

/-- An antisymmetric finite scalar stencil on the integer axis has zero Laurent Jacobi
polynomial exactly when the stencil is zero. -/
theorem jacobiLaurent_eq_zero_iff [IsDomain K] [CharZero K] (b : (ℤ × ℤ) →₀ K)
    (hanti : ∀ i j, b (i, j) = -b (j, i)) : jacobiLaurent b = 0 ↔ b = 0 := by
  constructor
  · intro hj
    apply eq_zero_of_coeffs_zero b hanti
    intro x y z
    rw [← coeff_jacobiLaurent, hj]
    simp
  · rintro rfl
    simp [jacobiLaurent, cyclicTerm]

end D5.S3.Algebra.ScalarLatticeJacobi
