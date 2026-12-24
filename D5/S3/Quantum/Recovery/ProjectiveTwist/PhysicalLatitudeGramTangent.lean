/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeGramTangent
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeGramTangent
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: The original physical Gram admits canonical pivot factors and a uniform exact quadratic tangent remainder. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeGramTangent

variable {K I : Type*} [Fintype K]

def gramPair (X Y : K → I → ℂ) (i j : I) := ∑ k : K, conj (X k i) * Y k j

def gapSize (W : K → I → ℂ) (i : I) : ℝ := (gramPair W W i i).re

def gramLinear (V W : K → I → ℂ) (i j : I) := gramPair V W i j + gramPair W V i j

noncomputable def correctTangent (V W : K → I → ℂ) (k : K) (i : I) :=
  W k i + ((gapSize W i / 2 : ℝ) : ℂ) * V k i

private theorem expand_pair (V W : K → I → ℂ) (i j : I) :
    gramPair (fun k l => V k l + W k l) (fun k l => V k l + W k l) i j =
    gramPair V V i j + gramLinear V W i j + gramPair W W i j := by
  unfold gramLinear gramPair
  simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

private theorem correction_pair (V W : K → I → ℂ) (i j : I) :
    gramLinear V (correctTangent V W) i j =
      gramLinear V W i j +
      (((gapSize W i + gapSize W j)/2 : ℝ) : ℂ) * gramPair V V i j := by
  simp only [gramLinear, correctTangent, gramPair, map_add, map_mul,
    add_mul, mul_add, Finset.sum_add_distrib, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_ofNat]
  have htwo : conj (2 : ℂ) = 2 := by
    simpa only [one_add_one_eq_two] using (map_add (starRingEnd ℂ) 1 1).trans (by norm_num)
  have h : ∀ x : ℝ, conj ((x : ℂ) / 2) = (x : ℂ) / 2 := by
    intro x
    rw [map_div₀, htwo]
    simp
  simp_rw [h, mul_left_comm (starRingEnd ℂ (V _ i)), mul_assoc, ← Finset.mul_sum]
  ring

/-- Exact quadratic remainder on the unit-diagonal Gram stratum. -/
theorem corrected_gram_exact_remainder (V W : K → I → ℂ) (i j : I) :
    gramPair (fun k l => V k l + W k l) (fun k l => V k l + W k l) i j -
      gramPair V V i j - gramLinear V (correctTangent V W) i j =
    gramPair W W i j -
      (((gapSize W i + gapSize W j)/2 : ℝ) : ℂ) * gramPair V V i j := by
  rw [expand_pair, correction_pair]
  ring

private theorem gramPair_self_real (W : K → I → ℂ) (i : I) :
    (gramPair W W i i : ℂ) = (gapSize W i : ℂ) := by
  unfold gapSize gramPair
  simp_rw [← Complex.normSq_eq_conj_mul_self]
  have he : (∑ k : K, (Complex.normSq (W k i) : ℂ)) =
      ((∑ k : K, Complex.normSq (W k i) : ℝ) : ℂ) := by
    exact (map_sum Complex.ofRealHom _ _).symm
  rw [he]
  simp

/-- The corrected first variation is tangent to the exact unit-diagonal condition. -/
theorem corrected_gram_linear_zero_diag (V W : K → I → ℂ) (i : I)
    (hV : gramPair V V i i = 1)
    (hW : gramPair (fun k l => V k l + W k l) (fun k l => V k l + W k l) i i = 1) :
    gramLinear V (correctTangent V W) i i = 0 := by
  rw [expand_pair, hV, gramPair_self_real] at hW
  rw [correction_pair, hV]
  push_cast
  linear_combination hW

private theorem gramPair_norm_le (W : K → I → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hW : ∀ k i, ‖W k i‖ ≤ d) (i j : I) :
    ‖gramPair W W i j‖ ≤ (Fintype.card K : ℝ)*d^2 := by
  unfold gramPair
  calc
    ‖∑ k : K, conj (W k i)*W k j‖ ≤ ∑ k : K, ‖conj (W k i)*W k j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : K, d^2 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Complex.norm_mul, Complex.norm_conj, pow_two]
      exact mul_le_mul (hW k i) (hW k j) (norm_nonneg _) hd
    _ = _ := by simp [nsmul_eq_mul]

private theorem gapSize_nonneg (W : K → I → ℂ) (i : I) : 0 ≤ gapSize W i := by
  unfold gapSize gramPair
  simp_rw [← Complex.normSq_eq_conj_mul_self]
  have he : (∑ k : K, (Complex.normSq (W k i) : ℂ)) =
      ((∑ k : K, Complex.normSq (W k i) : ℝ) : ℂ) := by
    exact (map_sum Complex.ofRealHom _ _).symm
  rw [he, Complex.ofReal_re]
  exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _

/-- Entrywise quadratic bound for the exact normalized Gram-stratum remainder.
For two spinors the constant is four in the maximum-entry norm. -/
theorem corrected_remainder_bound (V W : K → I → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hW : ∀ k i, ‖W k i‖ ≤ d) (i j : I) (hV : ‖gramPair V V i j‖ ≤ 1) :
    ‖gramPair (fun k l => V k l + W k l) (fun k l => V k l + W k l) i j -
      gramPair V V i j - gramLinear V (correctTangent V W) i j‖ ≤
      2*(Fintype.card K : ℝ)*d^2 := by
  rw [corrected_gram_exact_remainder]
  have hU (l : I) : gapSize W l ≤ (Fintype.card K : ℝ)*d^2 :=
    (Complex.re_le_norm _).trans (gramPair_norm_le W d hd hW l l)
  have hN : 0 ≤ (gapSize W i + gapSize W j)/2 := by
    linarith [gapSize_nonneg W i, gapSize_nonneg W j]
  have hB : (gapSize W i + gapSize W j)/2 ≤ (Fintype.card K : ℝ)*d^2 := by
    linarith [hU i, hU j]
  have hm : ‖(((gapSize W i + gapSize W j)/2 : ℝ) : ℂ) * gramPair V V i j‖ ≤
      (Fintype.card K : ℝ)*d^2 := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN]
    calc
      _ ≤ ((gapSize W i + gapSize W j)/2)*1 := mul_le_mul_of_nonneg_left hV hN
      _ ≤ _ := by simpa using hB
  have hT := norm_sub_le (gramPair W W i j)
    ((((gapSize W i + gapSize W j)/2 : ℝ) : ℂ) * gramPair V V i j)
  linarith [gramPair_norm_le W d hd hW i j]

def spinorDot (a d : I → ℂ) (i j : I) := conj (a i)*a j + conj (d i)*d j

def pivotDet (a d : I → ℂ) (p i : I) := a p*d i-d p*a i

/-- The first Gram column and its determinant companion preserve the exact Gram. -/
theorem pivot_orthogonalize (a d : I → ℂ) (p i j : I)
    (h : spinorDot a d p p = 1) :
    conj (spinorDot a d p i)*spinorDot a d p j +
      conj (pivotDet a d p i)*pivotDet a d p j = spinorDot a d i j := by
  have he :
      conj (spinorDot a d p i)*spinorDot a d p j +
        conj (pivotDet a d p i)*pivotDet a d p j =
      spinorDot a d p p * spinorDot a d i j := by
    simp [spinorDot, pivotDet, map_add, map_sub, map_mul]
    ring
  rw [he,h,one_mul]

/-- The canonical second coordinate is a function of Gram data alone (pivot member q). -/
theorem pivot_canonical_second (a d : I → ℂ) (p q i : I) (r : ℝ)
    (h : spinorDot a d p p = 1) :
    (spinorDot a d q i-conj (spinorDot a d p q)*spinorDot a d p i)/(r:ℂ) =
      conj (pivotDet a d p q)*pivotDet a d p i/(r:ℂ) := by
  have he := pivot_orthogonalize a d p q i h
  congr 1
  linear_combination -he

/-- The canonical numerator normalization is a unit phase, hence preserves Gram exactly. -/
theorem pivot_phase_gram (a d : I → ℂ) (p q i j : I) (r : ℝ) (hr : r ≠ 0)
    (h : spinorDot a d p p = 1)
    (hunit : conj (pivotDet a d p q)*pivotDet a d p q=(r:ℂ)^2) :
    spinorDot (fun i => spinorDot a d p i)
      (fun i => (spinorDot a d q i-conj (spinorDot a d p q)*spinorDot a d p i)/(r:ℂ)) i j =
      spinorDot a d i j := by
  change conj (spinorDot a d p i)*spinorDot a d p j +
    conj ((spinorDot a d q i-conj (spinorDot a d p q)*spinorDot a d p i)/(r:ℂ)) *
      ((spinorDot a d q j-conj (spinorDot a d p q)*spinorDot a d p j)/(r:ℂ)) = spinorDot a d i j
  rw [pivot_canonical_second a d p q i r h,
    pivot_canonical_second a d p q j r h]
  have he : conj (conj (pivotDet a d p q)*pivotDet a d p i/(r:ℂ)) *
      (conj (pivotDet a d p q)*pivotDet a d p j/(r:ℂ)) =
      conj (pivotDet a d p i)*pivotDet a d p j := by
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
    simp only [map_div₀, map_mul, RingHomCompTriple.comp_apply, Complex.conj_ofReal]
    field_simp [hr']
    linear_combination (conj (pivotDet a d p i)*pivotDet a d p j) * hunit
  rw [he]
  exact pivot_orthogonalize a d p i j h

/-- When the base overlap is zero, an aligned second coordinate changes by
at most five times the max-entry Gram displacement. -/
theorem orthogonal_pivot_lipschitz (a b c x : ℂ) (d r : ℝ)
    (hd : 0 ≤ d) (hhalf : d ≤ 1/2)
    (ha : ‖a‖ ≤ d) (hb : ‖b-c‖ ≤ d) (hx : ‖x‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hr : 0 ≤ r) (hq : r^2=1-‖a‖^2) :
    ‖(b-conj a*x)/(r:ℂ)-c‖ ≤ 5*d := by
  have hprod := mul_nonneg (sub_nonneg.mpr ha) (add_nonneg hd (norm_nonneg a))
  have hs : ‖a‖^2 ≤ d^2 := by nlinarith only [hprod]
  have h1 : r ≤ 1 := by nlinarith [sq_nonneg (‖a‖)]
  have h2 : 1/2 ≤ r := by
    nlinarith [mul_nonneg hd (show 0 ≤ 1/2-d by linarith),
      mul_nonneg hr (show 0 ≤ 1-r by linarith)]
  have h3 : 1-r ≤ d^2 := by
    nlinarith [mul_nonneg hr (show 0 ≤ 1-r by linarith)]
  have hn : ‖conj a*x‖ ≤ d := by
    rw [Complex.norm_mul, Complex.norm_conj]
    simpa using mul_le_mul ha hx (norm_nonneg x) hd
  have hp : ‖(((1-r : ℝ) : ℂ))*c‖ ≤ d^2 := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h1)]
    have hm := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h1)
    linarith
  have he : (b-conj a*x)/(r:ℂ)-c =
      ((b-c)-conj a*x + (((1-r : ℝ) : ℂ))*c)/(r:ℂ) := by
    push_cast
    have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
    field_simp
    ring
  rw [he, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  apply (div_le_iff₀ (by linarith : 0 < r)).2
  have hT := norm_add_le ((b-c)-conj a*x) ((((1-r : ℝ) : ℂ))*c)
  have hS := norm_sub_le (b-c) (conj a*x)
  nlinarith [mul_nonneg hd (show 0 ≤ 1/2-d by linarith),
    mul_nonneg hd (show 0 ≤ r-1/2 by linarith)]

/-- Canonical positive pivot for normalized physical spinors. -/
theorem normalized_canonical_gram (a d : I → ℂ) (p q : I)
    (hp : spinorDot a d p p = 1) (hq : spinorDot a d q q = 1)
    (hv : ‖spinorDot a d p q‖ < 1) :
    let r := Real.sqrt (1-‖spinorDot a d p q‖^2)
    ∀ i j, spinorDot (fun i => spinorDot a d p i)
      (fun i => (spinorDot a d q i-conj (spinorDot a d p q)*spinorDot a d p i)/(r:ℂ)) i j =
      spinorDot a d i j := by
  dsimp only
  intro i j
  have hm := mul_pos (sub_pos.mpr hv) (by positivity : 0 < 1+‖spinorDot a d p q‖)
  have ha : 0 < 1-‖spinorDot a d p q‖^2 := by nlinarith only [hm]
  have hr : 0 < Real.sqrt (1-‖spinorDot a d p q‖^2) := Real.sqrt_pos.2 ha
  refine pivot_phase_gram a d p q i j _ hr.ne' hp ?_
  have he := pivot_orthogonalize a d p q q hp
  rw [hq, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at he
  rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination he

open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic

/-- Canonical coordinates preserve the literal original four-site compatibility
predicate on any supplied witness with a nonparallel pivot. -/
theorem canonical_physical_comp (b t : ℝ) (a d : F → ℂ) (p q : F)
    (hu : ∀ i, comp a d i i=1) (hv : ‖comp a d p q‖ < 1)
    (hp : Positive (calibrated b t (comp a d))) :
    let r := Real.sqrt (1-‖comp a d p q‖^2)
    let A := fun i => comp a d p i
    let D := fun i => (comp a d q i-conj (comp a d p q)*comp a d p i)/(r:ℂ)
    (∀ i, comp A D i i = 1) ∧ Positive (calibrated b t (comp A D)) := by
  dsimp only
  have he :
      comp (fun i => comp a d p i)
          (fun i => (comp a d q i-conj (comp a d p q)*comp a d p i)/
            (Real.sqrt (1-‖comp a d p q‖^2):ℂ)) = comp a d := by
    funext i j
    exact normalized_canonical_gram a d p q (hu p) (hu q) hv i j
  rw [he]
  exact ⟨hu,hp⟩

#print axioms canonical_physical_comp
#print axioms normalized_canonical_gram
#print axioms orthogonal_pivot_lipschitz
#print axioms pivot_orthogonalize
#print axioms pivot_canonical_second
#print axioms pivot_phase_gram
#print axioms corrected_remainder_bound
#print axioms corrected_gram_exact_remainder
#print axioms corrected_gram_linear_zero_diag
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeGramTangent

open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeGramTangent
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic

private theorem comp_norm_le_one (a d : F → ℂ)
    (hu : ∀ i, comp a d i i=1) (i j : F) : ‖comp a d i j‖ ≤ 1 := by
  have hi : spinorDot a d i i = 1 := hu i
  have hj : spinorDot a d j j = 1 := hu j
  have he := pivot_orthogonalize a d i j j hi
  rw [hj] at he
  simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at he
  have h : ‖spinorDot a d i j‖^2 + ‖pivotDet a d i j‖^2 = 1 := by exact_mod_cast he
  change ‖spinorDot a d i j‖ ≤ 1
  nlinarith [norm_nonneg (spinorDot a d i j), sq_nonneg ‖pivotDet a d i j‖]

private noncomputable def canPivot (C : F → F → ℂ) (k : Fin 2) (i : F) : ℂ :=
  ![C 0 i, (C 1 i-conj (C 0 1)*C 0 i)/(Real.sqrt (1-‖C 0 1‖^2):ℂ)] k

private theorem canPivot_gram (a d : F → ℂ) (hu : ∀ i, comp a d i i=1)
    (hv : ‖comp a d 0 1‖ < 1) (i j : F) :
    gramPair (canPivot (comp a d)) (canPivot (comp a d)) i j = comp a d i j := by
  simp only [gramPair, Fin.sum_univ_two, canPivot]
  exact normalized_canonical_gram a d 0 1 (hu 0) (hu 1) hv i j

/-- A finite exact zero-pivot specialization at the original four-site Gram.
The tangent is generated by actual spinor first variations, not arbitrary matrices. -/
theorem orthogonal_physical_gram_tangent (a₀ d₀ a d : F → ℂ)
    (hbase : ∀ i, comp a₀ d₀ i i=1) (hcomp : ∀ i, comp a d i i=1)
    (hzero : comp a₀ d₀ 0 1=0) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1/2)
    (hclose : ∀ i j, ‖comp a d i j-comp a₀ d₀ i j‖ ≤ e) :
    ∃ V W : Fin 2 → F → ℂ, (∀ i j, gramPair V V i j=comp a₀ d₀ i j) ∧
      (∀ i, gramLinear V W i i=0) ∧
      ∀ i j, ‖comp a d i j-comp a₀ d₀ i j-gramLinear V W i j‖ ≤ 100*e^2 := by
  let C₀ := comp a₀ d₀
  let C := comp a d
  let V := canPivot C₀
  let X := canPivot C
  let U := fun k i => X k i-V k i
  have hv0 : ‖C₀ 0 1‖ < 1 := by dsimp [C₀]; rw [hzero]; simp
  have hp0 : ‖C 0 1‖ ≤ e := by simpa [C,C₀,hzero] using hclose 0 1
  have hv : ‖C 0 1‖ < 1 := by linarith
  have hg (i j : F) : gramPair V V i j=C₀ i j := canPivot_gram a₀ d₀ hbase hv0 i j
  have hX (i j : F) : gramPair X X i j=C i j := canPivot_gram a d hcomp hv i j
  have hsum : (fun k i => V k i+U k i) = X := by funext k i; dsimp [U]; ring
  have hU (k : Fin 2) (i : F) : ‖U k i‖ ≤ 5*e := by
    fin_cases k
    · change ‖C 0 i-C₀ 0 i‖ ≤ 5*e
      exact (hclose 0 i).trans (by linarith)
    · change ‖(C 1 i-conj (C 0 1)*C 0 i)/(Real.sqrt (1-‖C 0 1‖^2):ℂ)-
          (C₀ 1 i-conj (C₀ 0 1)*C₀ 0 i)/(Real.sqrt (1-‖C₀ 0 1‖^2):ℂ)‖ ≤ 5*e
      have hz : C₀ 0 1=0 := hzero
      rw [hz]
      simp only [map_zero, zero_mul, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.sqrt_one, Complex.ofReal_one, div_one]
      have hs : 0 ≤ 1-‖C 0 1‖^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hp0) (add_nonneg he0 (norm_nonneg (C 0 1))),
          mul_nonneg he0 (show 0 ≤ 1/2-e by linarith)]
      exact orthogonal_pivot_lipschitz _ _ _ _ e _ he0 he1 hp0 (hclose 1 i)
        (comp_norm_le_one a d hcomp 0 i) (comp_norm_le_one a₀ d₀ hbase 1 i)
        (Real.sqrt_nonneg _) (Real.sq_sqrt hs)
  refine ⟨V,correctTangent V U,hg,?_,?_⟩
  · intro i
    exact corrected_gram_linear_zero_diag V U i ((hg i i).trans (hbase i)) (by
      rw [hsum,hX]; exact hcomp i)
  · intro i j
    have h := corrected_remainder_bound V U (5*e) (by positivity) hU i j
      (by rw [hg]; exact comp_norm_le_one a₀ d₀ hbase i j)
    rw [hsum,hX,hg] at h
    norm_num at h
    nlinarith [h]

#print axioms orthogonal_physical_gram_tangent
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeGramTangent

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeGramTangent

variable {K I : Type*} [Fintype K] [Fintype I]

def factorAction (V : K → I → ℂ) (x : I → ℂ) (k : K) :=
  ∑ i : I, V k i * x i

def compress (M : I → I → ℂ) (x y : I → ℂ) :=
  ∑ i : I, ∑ j : I, conj (x i) * M i j * y j

/-- Compressing a cross-Gram is the Gram of the images of the tested vectors. -/
theorem cross_gram_compress (V W : K → I → ℂ) (x y : I → ℂ) :
    compress (gramPair V W) x y =
      ∑ k : K, conj (factorAction V x k) * factorAction W y k := by
  unfold compress gramPair factorAction
  simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ j : I, ∑ k : K, ∑ i : I,
        conj (x i) * (conj (V k i) * W k j) * y j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- Every genuine spinor tangent has identically zero compression to the
nullspace of the base factor, including off-diagonal cross terms. -/
theorem gram_tangent_null_compression (V W : K → I → ℂ) (x y : I → ℂ)
    (hx : ∀ k, factorAction V x k = 0)
    (hy : ∀ k, factorAction V y k = 0) :
    compress (gramLinear V W) x y = 0 := by
  have hf : compress (gramLinear V W) x y =
      compress (gramPair V W) x y + compress (gramPair W V) x y := by
    simp only [compress, gramLinear, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hf, cross_gram_compress, cross_gram_compress]
  simp [hx, hy]

/-- The kernel block starts at exactly second order: no negative mixed term
survives, and the entire remainder is itself a Gram of the factor variations. -/
theorem gram_null_block_exact (V W : K → I → ℂ) (x y : I → ℂ)
    (hx : ∀ k, factorAction V x k = 0)
    (hy : ∀ k, factorAction V y k = 0) :
    compress (gramPair (fun k i => V k i + W k i)
      (fun k i => V k i + W k i)) x y = compress (gramPair W W) x y := by
  rw [cross_gram_compress, cross_gram_compress]
  have hadd (z : I → ℂ) (k : K) :
      factorAction (fun k i => V k i + W k i) z k =
        factorAction V z k + factorAction W z k := by
    simp only [factorAction, add_mul, Finset.sum_add_distrib]
  simp [hadd, hx, hy]

#print axioms cross_gram_compress
#print axioms gram_tangent_null_compression
#print axioms gram_null_block_exact
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeGramTangent
