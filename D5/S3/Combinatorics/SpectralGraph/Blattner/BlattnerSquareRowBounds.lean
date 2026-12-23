/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSquareRowBounds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSquareRowBounds
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Square Row Bounds for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticCancellation
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSpectralDecimation
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticTrace

section

open Polynomial Matrix BlattnerContinuants BlattnerDecimation BlattnerBounds
open BlattnerDefects BlattnerAffine BlattnerFoldCount
open scoped BigOperators

namespace BlattnerOrdered

private theorem sum_with_center {R : Type*} [AddCommMonoid R] (f : ℕ → R) (q : ℕ) :
    (∑ i ∈ Finset.range (2*q+1), f i) =
      (∑ i ∈ Finset.range q, f i) + f q + ∑ i ∈ Finset.range q, f (2*q-i) := by
  rw [show 2*q+1=(q+1)+q by omega, Finset.sum_range_add, Finset.sum_range_succ]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => f (q+1+i)) q]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  congr 1
  omega

theorem diagonal_sign_cases (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (i : ℕ) :
    diagonalWeight s i = 0 ∨ diagonalWeight s i = 2 ∨ diagonalWeight s i = -2 := by
  rcases hs (2*i) with h | h <;> rcases hs (2*i+1) with h' | h' <;>
    norm_num [diagonalWeight, h, h']

theorem product_sign_cases (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (i : ℕ) :
    edgeProduct s i = 1 ∨ edgeProduct s i = -1 := by
  rcases hs (2*i+1) with h | h <;> rcases hs (2*(i+1)) with h' | h' <;>
    norm_num [edgeProduct, h, h']

theorem defectCount_left_reflect (s : ℕ → ℤ) (q : ℕ)
    (hd : ∀ i < q, diagonalWeight s (2*q-i) = 0 ↔ diagonalWeight s i = 0) :
    defectCount s (2*q+1) =
      2 * defectCount s q + (if diagonalWeight s q ≠ 0 then 1 else 0) := by
  classical
  unfold defectCount
  have hsum (n : ℕ) :
      ((Finset.range n).filter fun i => diagonalWeight s i ≠ 0).card =
        ∑ i ∈ Finset.range n, if diagonalWeight s i ≠ 0 then (1:ℕ) else 0 := by
    exact (Finset.sum_boole (R := ℕ) (fun i => diagonalWeight s i ≠ 0) (Finset.range n)).symm
  rw [hsum, hsum]
  rw [sum_with_center]
  have hr : (∑ i ∈ Finset.range q, if diagonalWeight s (2*q-i) ≠ 0 then (1:ℕ) else 0) =
      ∑ i ∈ Finset.range q, if diagonalWeight s i ≠ 0 then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hh := hd i (Finset.mem_range.mp hi)
    by_cases h : diagonalWeight s i = 0
    · simp [h, hh.mpr h]
    · have hn : diagonalWeight s (2*q-i) ≠ 0 := fun hz => h (hh.mp hz)
      simp [h, hn]
  rw [hr]
  omega

theorem square_left_diagonals (s : ℕ → ℤ) (q : ℕ) (hq : q%2=1)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (a : Bool)
    (hm : ∀ e < 2*q, s (4*q+1-e) = if a then -s e else s e)
    (hp : ∀ j < q, edgeProduct s (2*j) + edgeProduct s (2*j+1) = 0) :
    (∀ i < q, diagonalWeight s (2*q-i) = if a then -diagonalWeight s i else diagonalWeight s i) ∧
      (s (2*q+1) = if a then s (2*q) else -s (2*q)) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    unfold diagonalWeight
    rw [show 2*(2*q-i)=4*q+1-(2*i+1) by omega, hm _ (by omega),
      show 4*q+1-(2*i+1)+1=4*q+1-2*i by omega, hm _ (by omega)]
    cases a
    · simp
      ring
    · simp
  · have he := hm (2*q-1) (by omega)
    have h := hp (q/2) (by omega)
    rw [show 4*q+1-(2*q-1)=2*q+2 by omega] at he
    unfold edgeProduct at h
    rw [show 2*(2*(q/2))+1=2*q-1 by omega, show 2*(2*(q/2)+1)=2*q by omega,
      show 2*(2*(q/2)+1+1)=2*q+2 by omega,
      he] at h
    cases a <;> rcases hs (2*q-1) with h₁ | h₁ <;> simp [h₁] at h ⊢ <;> linarith

theorem square_left_edges (s : ℕ → ℤ) (q : ℕ) (hq : 0 < q)
    (hm : ∀ e < 2*q, s (4*q+1-e) = s e) :
    ∀ i < 2*q, i ≠ q-1 → i ≠ q → edgeProduct s (2*q-1-i) = edgeProduct s i := by
  suffices left : ∀ i < q-1, edgeProduct s (2*q-1-i) = edgeProduct s i by
    intro i hi h₀ h₁
    by_cases h : i < q-1
    · exact left i h
    · have hh := left (2*q-1-i) (by omega)
      rw [show 2*q-1-(2*q-1-i)=i by omega] at hh
      exact hh.symm
  intro i hi
  unfold edgeProduct
  rw [show 2*(2*q-1-i)+1=4*q+1-(2*(i+1)) by omega, hm _ (by omega),
    show 2*(2*q-1-i+1)=4*q+1-(2*i+1) by omega, hm _ (by omega), mul_comm]

theorem square_trace (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (q : ℕ) (hq : q%2=1)
    (hcenter : diagonalWeight s (2*q+1)=0)
    (hglobal : ∀ i < 2*q+1, diagonalWeight s (4*q+2-i) =
      if i%2=0 then -diagonalWeight s i else diagonalWeight s i)
    (a : Bool) (hleft : ∀ i < q, diagonalWeight s (2*q-i) =
      if a then -diagonalWeight s i else diagonalWeight s i) :
    (decimated (pathWeight s) (4*q+3)).trace =
      (2 * diagonalWeight s q + if a then 0 else
          4 * ∑ i ∈ Finset.range q, if i%2=1 then diagonalWeight s i else 0 : ℤ) := by
  let d := diagonalWeight s
  let f (i : ℕ) := if i%2=1 then d i else 0
  have hsum : (∑ i ∈ Finset.range (4*q+3), d i) = 2 * ∑ i ∈ Finset.range (2*q+1), f i := by
    rw [show 4*q+3=2*(2*q+1)+1 by omega, sum_with_center]
    change (∑ i ∈ Finset.range (2*q+1), d i) + d (2*q+1) +
      ∑ i ∈ Finset.range (2*q+1), d (2*(2*q+1)-i) = _
    rw [show 2*(2*q+1)=4*q+2 by omega, show d (2*q+1)=0 from hcenter, add_zero,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change diagonalWeight s i + diagonalWeight s (4*q+2-i) = _
    rw [hglobal i (Finset.mem_range.mp hi)]
    by_cases hp : i%2=0
    · simp [hp, f]
    · have hp' : i%2=1 := by omega
      simp [hp', f, d]
      ring
  have hsum' : (∑ i ∈ Finset.range q, f (2*q-i)) =
      if a then -(∑ i ∈ Finset.range q, f i) else ∑ i ∈ Finset.range q, f i := by
    cases a
    · simp only [Bool.false_eq_true, ite_false]
      apply Finset.sum_congr rfl
      intro i hi
      have hh := hleft i (Finset.mem_range.mp hi)
      have hi' := Finset.mem_range.mp hi
      have hp : (2*q-i)%2=i%2 := by omega
      change (if (2*q-i)%2=1 then diagonalWeight s (2*q-i) else 0) =
        (if i%2=1 then diagonalWeight s i else 0)
      simp [hp, hh]
    · simp only [ite_true, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hh := hleft i (Finset.mem_range.mp hi)
      have hi' := Finset.mem_range.mp hi
      have hp : (2*q-i)%2=i%2 := by omega
      change (if (2*q-i)%2=1 then diagonalWeight s (2*q-i) else 0) =
        -(if i%2=1 then diagonalWeight s i else 0)
      rw [hp, hh, ite_eq_left rfl]
      split <;> simp
  have hd (i : Fin (4*q+3)) : decimated (pathWeight s) (4*q+3) i i = (d i.val : ℂ) := by
    rw [decimated_diagonal _ _ (pathWeight_sq s hs)]
    simp [d, diagonalWeight]
  change (∑ i : Fin (4*q+3), decimated (pathWeight s) (4*q+3) i i) = _
  simp only [hd]
  rw [Fin.sum_univ_eq_sum_range (fun i => (d i : ℂ)), ← Int.cast_sum, hsum, sum_with_center, hsum', show f q=d q by simp [f, hq]]
  apply congrArg (fun x : ℤ => (x : ℂ))
  cases a
  · simp [f, d]
    ring
  · simp [f, d]

end BlattnerOrdered

end

section

open Complex Matrix Polynomial
open scoped BigOperators ComplexConjugate

namespace BlattnerOrdered

private theorem root_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {z : ℂ} (hz : A.charpoly.IsRoot z) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  have hz' : (Matrix.scalar ι z - A).det = 0 := by
    simpa only [Polynomial.IsRoot, Matrix.eval_charpoly] using hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz'
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at he
  rw [← he, Matrix.scalar_apply]
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

private theorem weighted_young (a b : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    a*b ≤ (q/p*a^2 + p/q*b^2)/2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (le_of_mul_le_mul_right _ (mul_pos hp hq))
  have hcancel : (q/p*a^2 + p/q*b^2)*(p*q) = (q*a)^2 + (p*b)^2 := by
    field_simp
  rw [hcancel]
  nlinarith [sq_nonneg (q*a-p*b)]

/-- Weighted upper bound on the real part of a root of a complex symmetric
matrix. The diagonal keeps its sign in the bound. -/
theorem root_real_le_weighted_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : ∀ i j, A i j = A j i)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (M : ℝ)
    (hrow : ∀ i, (A i i).re + (∑ j, if i = j then 0 else |(A i j).re| * (p j / p i)) ≤ M)
    (z : ℂ) (hz : A.charpoly.IsRoot z) : z.re ≤ M := by
  obtain ⟨v, hv, he⟩ := root_eigenvector A hz
  let Q (i j : ι) := (conj (v i) * A i j * v j).re
  let V (i : ι) := ‖v i‖^2
  have posV (i : ι) : 0 ≤ V i := sq_nonneg _
  have hV : 0 < ∑ i, V i := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    exact Finset.sum_pos' (fun i _ => posV i)
      ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩
  have hleft : (∑ i, ∑ j, Q i j) = z.re * ∑ i, V i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrFun he i
    change ∑ j, A i j * v j = z*v i at hi
    calc
      (∑ j, Q i j) = (conj (v i) * ∑ j, A i j * v j).re := by
        simp only [Q, Finset.mul_sum, Complex.re_sum, mul_assoc]
      _ = z.re * V i := by
        rw [hi, ← mul_assoc, mul_comm (conj (v i)) z, mul_assoc, Complex.conj_mul']
        simp [V, Complex.mul_re, ← Complex.ofReal_pow]
  have hterm (i j : ι) :
      (Q i j + Q j i)/2 = (A i j).re * (conj (v i) * v j).re := by
    simp only [Q, ← hA i j, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hswap : (∑ i, ∑ j, (Q i j + Q j i)/2) = ∑ i, ∑ j, Q i j := by
    simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j => Q j i)]
    ring
  let U (i j : ι) := (if i = j then 0 else |(A i j).re| * (p j / p i)) * V i
  have hpoint (i j : ι) :
      (Q i j + Q j i)/2 ≤ (if i=j then (A i i).re * V i else 0) + (U i j+U j i)/2 := by
    rw [hterm]
    by_cases hij : i = j
    · subst j
      simp [U, V, Complex.conj_mul', ← Complex.ofReal_pow]
    · have hre := Complex.abs_re_le_norm (conj (v i) * v j)
      rw [norm_mul, Complex.norm_conj] at hre
      have h₁ : (A i j).re * (conj (v i) * v j).re ≤
          |(A i j).re| * |(conj (v i) * v j).re| := by
        simpa only [abs_mul] using le_abs_self ((A i j).re * (conj (v i) * v j).re)
      have h₂ := (hre.trans (weighted_young ‖v i‖ ‖v j‖ (hp i) (hp j)))
      have hh := h₁.trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg ((A i j).re)))
      simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), U, ← hA i j, V, zero_add]
      convert hh using 1
      ring
  have hu : (∑ i, ∑ j, (U i j + U j i)/2) = ∑ i, ∑ j, U i j := by
    simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j => U j i)]
    ring
  apply le_of_mul_le_mul_right _ hV
  rw [← hleft, ← hswap, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j).trans ?_
  simp only [Finset.sum_add_distrib, hu]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, U, ← Finset.sum_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (hrow i) (posV i)

end BlattnerOrdered

end

section

open Complex Matrix Polynomial BlattnerDecimation BlattnerBounds BlattnerDefects
open scoped BigOperators

namespace BlattnerOrdered

private theorem neighbor_sum {n : ℕ} (i : Fin n) (f : ℕ → ℝ) :
    (∑ j : Fin n, if i.val+1=j.val then f j.val else 0) =
      if i.val+1 < n then f (i.val+1) else 0 := by
  split
  · rename_i hi
    simp only [← Fin.ext_iff (a := (⟨i.val+1,hi⟩ : Fin n)), Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · rename_i hi
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (by omega)

private theorem previous_sum {n : ℕ} (i : Fin n) (f : ℕ → ℝ) :
    (∑ j : Fin n, if j.val+1=i.val then f j.val else 0) =
      if 0 < i.val then f (i.val-1) else 0 := by
  split
  · rename_i hi
    have he (j : Fin n) : j.val+1=i.val ↔ j=⟨i.val-1,by omega⟩ := by
      rw [Fin.ext_iff]
      dsimp
      omega
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rename_i hi
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (by omega)

private theorem realPathEdge (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (i : ℕ) :
    |(pathWeight s (2*i+1) * pathWeight s (2*(i+1))).re| =
      if edgeProduct s i = 1 then 1 else 0 := by
  rcases hs (2*i+1) with h | h <;> rcases hs (2*(i+1)) with h' | h' <;>
    norm_num [pathWeight, edgeProduct, h, h', Complex.I_mul_I]

theorem decimated_root_signed_real_le_of_rows (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (negate : Bool) (n : ℕ) (p : ℕ → ℝ) (hp : ∀ i < n, 0 < p i) (M : ℝ)
    (hrow : ∀ i < n, (if negate then -((diagonalWeight s i : ℤ) : ℝ) else ((diagonalWeight s i : ℤ) : ℝ)) +
      (if i + 1 < n ∧ edgeProduct s i=1 then p (i+1)/p i else 0) +
      (if 0 < i ∧ edgeProduct s (i-1)=1 then p (i-1)/p i else 0) ≤ M)
    (z : ℂ) (hz : (decimated (pathWeight s) n).charpoly.IsRoot z) : (if negate then -z.re else z.re) ≤ M := by
  let A := decimated (pathWeight s) n
  have hA (i j : Fin n) : A i j = A j i := by
    change decimated (pathWeight s) n i j = decimated (pathWeight s) n j i
    rw [decimated_apply, decimated_apply]
    by_cases hij : i = j
    · subst j
      rfl
    · by_cases hr : i.val+1=j.val
      · simp [hij, Ne.symm hij, hr, show j.val+1≠i.val by omega, mul_comm]
      · by_cases hl : j.val+1=i.val
        · simp [hij, Ne.symm hij, hr, hl, mul_comm]
        · simp [hij, Ne.symm hij, hr, hl]
  have hd (i : Fin n) : (A i i).re = ((diagonalWeight s i.val : ℤ) : ℝ) := by
    change (decimated (pathWeight s) n i i).re = _
    rw [decimated_diagonal _ _ (pathWeight_sq s hs)]
    simp [diagonalWeight]
  have hob (i j : Fin n) :
      (if i = j then 0 else |(A i j).re| * (p j.val / p i.val)) =
        (if i.val+1=j.val then if edgeProduct s i.val=1 then p j.val/p i.val else 0 else 0) +
        (if j.val+1=i.val then if edgeProduct s j.val=1 then p j.val/p i.val else 0 else 0) := by
    by_cases hij : i = j
    · subst j
      simp
    change (if i=j then 0 else |(decimated (pathWeight s) n i j).re| * (p j.val / p i.val)) = _
    rw [decimated_apply, ite_eq_right hij, ite_eq_right hij]
    by_cases h : i.val+1=j.val
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (show j.val+1≠i.val by omega), add_zero,
        ← h, realPathEdge s hs]
      split <;> simp
    · rw [ite_eq_right h, ite_eq_right h, zero_add]
      by_cases g : j.val+1=i.val
      · rw [ite_eq_left g, ite_eq_left g, ← g, mul_comm (pathWeight s (2*(j.val+1))) _, realPathEdge s hs]
        split <;> simp
      · simp [g]
  have hrows (i : Fin n) :
      (if negate then -(A i i).re else (A i i).re) +
        (∑ j, if i = j then 0 else |(A i j).re| * (p j.val/p i.val)) ≤ M := by
    simp only [hd, hob, Finset.sum_add_distrib]
    rw [neighbor_sum i (fun j => if edgeProduct s i.val=1 then p j/p i.val else 0),
      previous_sum i (fun j => if edgeProduct s j=1 then p j/p i.val else 0)]
    simpa only [add_assoc, ite_and] using hrow i.val i.isLt
  cases negate
  · exact root_real_le_weighted_row A hA (fun i => p i.val) (fun i => hp _ i.isLt) M hrows z hz
  · have hneg : (-A).charpoly.IsRoot (-z) := by
      rw [← Matrix.mem_spectrum_iff_isRoot_charpoly]
      have h := (spectrum.smul_mem_smul_iff (r := (-1 : ℂˣ)) (a := A) (s := z)).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)
      simpa using h
    have h := root_real_le_weighted_row (-A)
      (fun i j => by simpa only [Matrix.neg_apply] using congrArg Neg.neg (hA i j))
      (fun i => p i.val) (fun i => hp _ i.isLt) M
      (fun i => by simpa only [Matrix.neg_apply, Complex.neg_re, abs_neg, ite_true] using hrows i)
      (-z) hneg
    simpa only [Complex.neg_re, ite_true] using h

theorem decimated_root_real_le_of_rows (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (n : ℕ) (p : ℕ → ℝ) (hp : ∀ i < n, 0 < p i) (M : ℝ)
    (hrow : ∀ i < n, ((diagonalWeight s i : ℤ) : ℝ) +
      (if i + 1 < n ∧ edgeProduct s i=1 then p (i+1)/p i else 0) +
      (if 0 < i ∧ edgeProduct s (i-1)=1 then p (i-1)/p i else 0) ≤ M)
    (z : ℂ) (hz : (decimated (pathWeight s) n).charpoly.IsRoot z) : z.re ≤ M := by
  exact decimated_root_signed_real_le_of_rows s hs false n p hp M hrow z hz

end BlattnerOrdered

end

section

open Polynomial BlattnerBounds BlattnerDefects BlattnerDecimation

namespace BlattnerOrdered

local macro "reduce_link " h:ident : tactic =>
  `(tactic| first | rw [ite_eq_left $h] | rw [ite_eq_right $h])

abbrev rightLink (b : ℕ → ℤ) (n i : ℕ) : Prop := i+1 < n ∧ b i = 1

abbrev leftLink (b : ℕ → ℤ) (i : ℕ) : Prop := 0 < i ∧ b (i-1) = 1

theorem odd_double_link_at_center (b : ℕ → ℤ) (q i : ℕ)
    (hi : i < 4*q+3) (ho : i%2=1)
    (hp : ∀ j ≤ 2*q, j ≠ q → b (2*j)+b (2*j+1)=0)
    (hr : rightLink b (4*q+3) i) (hl : leftLink b i) : i=2*q+1 := by
  by_contra hn
  obtain ⟨_, hr⟩ := hr
  obtain ⟨_, hl⟩ := hl
  have h := hp (i/2) (by omega) (by omega)
  rw [show 2*(i/2)=i-1 by omega, show i-1+1=i by omega, hr, hl] at h
  norm_num at h

private noncomputable def rowWeight (c : ℝ) (i : ℕ) : ℝ :=
  if i%2=0 then 1 else c

private theorem rowWeight_pos (c : ℝ) (hc : 0 < c) (i : ℕ) : 0 < rowWeight c i := by
  unfold rowWeight
  split <;> norm_num [hc]

private theorem neighbor_parity (i : ℕ) (hi : 0 < i) :
    (i+1)%2 = 1-i%2 ∧ (i-1)%2 = 1-i%2 := by omega

private theorem signed_diagonal_bounds (d : ℤ) (hd : d=0 ∨ d=2 ∨ d=-2) (a : Bool) :
    (if a then -(d : ℝ) else (d : ℝ)) ≤ 2 := by
  cases a <;> rcases hd with h | h | h <;> norm_num [h]

theorem square_root_bound_four (s : ℕ → ℤ) (hs : ∀ i, s i=1 ∨ s i=-1) (q : ℕ)
    (hp : ∀ j ≤ 2*q, j ≠ q → edgeProduct s (2*j)+edgeProduct s (2*j+1)=0)
    (hb : edgeProduct s (2*q) = -1)
    (hd : ∀ i, diagonalWeight s i=0 ∨ diagonalWeight s i=2 ∨ diagonalWeight s i=-2)
    (z : ℂ) (hz : (decimated (pathWeight s) (4*q+3)).charpoly.IsRoot z) :
    z.re ≤ 7/2 := by
  apply decimated_root_real_le_of_rows s hs (4*q+3) (rowWeight (3/4))
    (fun i _ => rowWeight_pos _ (by norm_num) i) (7/2) _ z hz
  intro i hi
  change ((diagonalWeight s i : ℤ) : ℝ) +
    (if rightLink (edgeProduct s) (4*q+3) i then rowWeight (3/4) (i+1)/rowWeight (3/4) i else 0) +
    (if leftLink (edgeProduct s) i then rowWeight (3/4) (i-1)/rowWeight (3/4) i else 0) ≤ _
  have hdi := signed_diagonal_bounds _ (hd i) false
  simp only [Bool.false_eq_true, ite_false] at hdi
  by_cases he : i%2=0
  · have hr : (i+1)%2=1 := by omega
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_link hl
    · have hprev := (neighbor_parity i hl.1).2
      rw [he] at hprev
      by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr' <;>
        norm_num [rowWeight, he, hr, hprev, hl, hr'] <;> linarith
    · by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr' <;>
        norm_num [rowWeight, he, hr, hl, hr'] <;> linarith
  · have hno (hr : rightLink (edgeProduct s) (4*q+3) i) (hl : leftLink (edgeProduct s) i) : False := by
      have h := odd_double_link_at_center _ q i hi (by omega) hp hr hl
      have h' := hl.2
      rw [h, show 2*q+1-1=2*q by omega, hb] at h'
      omega
    have hr : (i+1)%2=0 := by omega
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_link hl
    · have hprev : (i-1)%2=0 := by have := hl.1; omega
      have hh : ¬ rightLink (edgeProduct s) (4*q+3) i := fun h => hno h hl
      reduce_link hh
      norm_num [rowWeight, he, hprev, hl, hh]
      linarith
    · by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr' <;>
        norm_num [rowWeight, he, hr, hl, hr'] <;> linarith

private noncomputable def centerRowWeight (q i : ℕ) : ℝ :=
  if i=2*q+1 then 2/3 else rowWeight (1/3) i

private theorem centerRowWeight_pos (q i : ℕ) : 0 < centerRowWeight q i := by
  unfold centerRowWeight
  split
  · norm_num
  · exact rowWeight_pos _ (by norm_num) i

theorem square_root_bound_two_positive (s : ℕ → ℤ) (hs : ∀ i, s i=1 ∨ s i=-1) (q : ℕ)
    (hp : ∀ j ≤ 2*q, j ≠ q → edgeProduct s (2*j)+edgeProduct s (2*j+1)=0)
    (hd : ∀ i, diagonalWeight s i=0 ∨ diagonalWeight s i=2 ∨ diagonalWeight s i=-2)
    (hzero : ∀ i < 4*q+3, i%2=1 → diagonalWeight s i=0)
    (z : ℂ) (hz : (decimated (pathWeight s) (4*q+3)).charpoly.IsRoot z) :
    z.re ≤ 3 := by
  apply decimated_root_real_le_of_rows s hs (4*q+3) (centerRowWeight q)
    (fun i _ => centerRowWeight_pos q i) 3 _ z hz
  intro i hi
  change ((diagonalWeight s i : ℤ) : ℝ) +
    (if rightLink (edgeProduct s) (4*q+3) i then centerRowWeight q (i+1)/centerRowWeight q i else 0) +
    (if leftLink (edgeProduct s) i then centerRowWeight q (i-1)/centerRowWeight q i else 0) ≤ _
  have hdi := signed_diagonal_bounds _ (hd i) false
  simp only [Bool.false_eq_true, ite_false] at hdi
  by_cases he : i%2=0
  · have hn : i≠2*q+1 := by omega
    have hr : ¬ (i+1)%2=0 := by omega
    have hw : centerRowWeight q i = 1 := by
      unfold centerRowWeight rowWeight
      rw [ite_eq_right hn, ite_eq_left he]
    have hwR : centerRowWeight q (i+1) = if i=2*q then 2/3 else 1/3 := by
      unfold centerRowWeight rowWeight
      rw [ite_eq_right hr]
      by_cases h : i=2*q
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    rw [hw, hwR]
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_link hl
    · have hm : 0 < i := hl.1
      have hprev : ¬ (i-1)%2=0 := by omega
      have hwL : centerRowWeight q (i-1) = if i=2*q+2 then 2/3 else 1/3 := by
        unfold centerRowWeight rowWeight
        rw [ite_eq_right hprev]
        by_cases h : i=2*q+2
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [hwL]
      by_cases h₁ : i=2*q <;> by_cases h₂ : i=2*q+2
      · omega
      all_goals
        by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr' <;>
          norm_num [h₁, h₂] at hdi ⊢ <;> linarith
    · by_cases h₁ : i=2*q <;>
        by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr' <;>
        norm_num [h₁] at hdi ⊢ <;> linarith
  · rw [hzero i hi (by omega)]
    have hr : (i+1)%2=0 := by omega
    have hr' : i+1≠2*q+1 := by omega
    have hwR : centerRowWeight q (i+1) = 1 := by
      unfold centerRowWeight rowWeight
      rw [ite_eq_right hr', ite_eq_left hr]
    rw [hwR]
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_link hl
    · have hm : 0 < i := hl.1
      have hp₁ : (i-1)%2=0 := by omega
      have hp₂ : i-1≠2*q+1 := by omega
      have hwL : centerRowWeight q (i-1) = 1 := by
        unfold centerRowWeight rowWeight
        rw [ite_eq_right hp₂, ite_eq_left hp₁]
      rw [hwL]
      by_cases hr'' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr''
      · have h := odd_double_link_at_center _ q i hi (by omega) hp hr'' hl
        norm_num [centerRowWeight, h]
      · by_cases hc : i=2*q+1 <;> norm_num [centerRowWeight, rowWeight, hc, he]
    · by_cases hc : i=2*q+1 <;>
        by_cases hr'' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr'' <;>
        norm_num [centerRowWeight, rowWeight, hc, he]

theorem square_root_bound_two_negative (s : ℕ → ℤ) (hs : ∀ i, s i=1 ∨ s i=-1) (q : ℕ)
    (hp : ∀ j ≤ 2*q, j ≠ q → edgeProduct s (2*j)+edgeProduct s (2*j+1)=0)
    (hb : edgeProduct s (2*q) = -1)
    (hd : ∀ i, diagonalWeight s i=0 ∨ diagonalWeight s i=2 ∨ diagonalWeight s i=-2)
    (hzero : ∀ i < 4*q+3, i%2=1 → diagonalWeight s i=0)
    (a : Bool)
    (hn : ∀ i < 4*q+3, rightLink (edgeProduct s) (4*q+3) i → leftLink (edgeProduct s) i →
      (if a then -diagonalWeight s i else diagonalWeight s i) ≤ 0)
    (z : ℂ) (hz : (decimated (pathWeight s) (4*q+3)).charpoly.IsRoot z) :
    (if a then -z.re else z.re) ≤ 29/12 := by
  apply decimated_root_signed_real_le_of_rows s hs a (4*q+3) (rowWeight (5/12))
    (fun i _ => rowWeight_pos _ (by norm_num) i) (29/12) _ z hz
  intro i hi
  let D : ℝ := if a then -((diagonalWeight s i : ℤ) : ℝ) else ((diagonalWeight s i : ℤ) : ℝ)
  change D +
    (if rightLink (edgeProduct s) (4*q+3) i then rowWeight (5/12) (i+1)/rowWeight (5/12) i else 0) +
    (if leftLink (edgeProduct s) i then rowWeight (5/12) (i-1)/rowWeight (5/12) i else 0) ≤ _
  have hdi : D ≤ 2 := signed_diagonal_bounds _ (hd i) a
  by_cases he : i%2=0
  · have hr : (i+1)%2=1 := by omega
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_link hl
    · have hm : 0 < i := hl.1
      have hprev : (i-1)%2=1 := by omega
      by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr'
      · have h := hn i hi hr' hl
        have hD : D ≤ 0 := by
          cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true, D] at h ⊢ <;> exact_mod_cast h
        norm_num [rowWeight, he, hr, hprev, hl, hr']
        linarith
      · norm_num [rowWeight, he, hprev, hl, hr']
        linarith
    · by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr' <;>
        norm_num [rowWeight, he, hr, hl, hr'] <;> linarith
  · have hzero' : D = 0 := by simp [D, hzero i hi (by omega)]
    have hr : (i+1)%2=0 := by omega
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_link hl
    · have hm : 0 < i := hl.1
      have hprev : (i-1)%2=0 := by omega
      have hh : ¬ rightLink (edgeProduct s) (4*q+3) i := by
        intro h
        have h' := odd_double_link_at_center _ q i hi (by omega) hp h hl
        have he' := hl.2
        rw [h', show 2*q+1-1=2*q by omega, hb] at he'
        omega
      reduce_link hh
      norm_num [rowWeight, he, hprev, hl, hh, hzero']
    · by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_link hr' <;>
        norm_num [rowWeight, he, hr, hl, hr', hzero']

end BlattnerOrdered

end
