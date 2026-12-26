/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalSchedulePolynomial
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PhysicalSchedulePolynomial
   mirror-E: none(waiver:literal-schedule-normalizer-polynomial)
   anchors: []
   utility: none
   digest: Exact literal grouped size polynomial and finite interpolation certificate. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalSchedulePolynomial
open Polynomial
open ActualDiamondDecoder
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationCoefficient
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
noncomputable section

private theorem positiveCoeff_below (j δ : ℕ) (h : δ<j) :
    positiveCoeff j δ=0 := by
  unfold positiveCoeff
  rw [show positivePoly=(8+16*X+8*X^4)*X by unfold positivePoly; ring,
    mul_pow,coeff_mul_X_pow']
  simp [Nat.not_le_of_lt h]

private theorem positiveCoeff_diagonal (j : ℕ) :
    positiveCoeff j j=8^j := by
  unfold positiveCoeff
  rw [show positivePoly=(8+16*X+8*X^4)*X by unfold positivePoly; ring,
    mul_pow,coeff_mul_X_pow',if_pos le_rfl,Nat.sub_self]
  rw [coeff_zero_eq_eval_zero,eval_pow]
  simp

/-- Actual normalized fixed-excess coefficient extended to a polynomial
in the true number of free through sites, using the falling factorial
basis.  The weights are the literal protected positive coefficients. -/
def actualSizePoly (δ : ℕ) : ℚ[X] :=
  ∑ j∈Finset.range (δ+1),
    C ((positiveCoeff j δ:ℚ)/((14:ℚ)^j*(j.factorial:ℚ))) *
      descPochhammer ℚ j

private theorem totalCoeff_binomial (s δ : ℕ) :
    totalCoeff s δ=∑ j∈Finset.range (s+1),
      positiveCoeff j δ * 14^(s-j) * s.choose j := by
  unfold totalCoeff
  rw [show noncapPoly false=positivePoly+14 by simp [noncapPoly,positivePoly] <;> ring,
    add_pow,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  simp [positiveCoeff,←Nat.cast_pow]
  left
  rw [show (14:ℕ[X])=C (14:ℕ) by simp,←C_pow,coeff_mul_C]

private theorem actualSizePoly_eval (s δ : ℕ) :
    (actualSizePoly δ).eval (s:ℚ)=(totalCoeff s δ:ℚ)/(14:ℚ)^s := by
  unfold actualSizePoly
  rw [eval_finsetSum,totalCoeff_binomial,Nat.cast_sum,Finset.sum_div]
  simp only [eval_mul,eval_C]
  have hleft (j : ℕ) :
      ((positiveCoeff j δ:ℚ)/((14:ℚ)^j*(j.factorial:ℚ))) *
        (descPochhammer ℚ j).eval (s:ℚ) =
        (positiveCoeff j δ:ℚ)/(14:ℚ)^j*(s.choose j:ℚ) := by
    rw [Nat.cast_choose_eq_descPochhammer_div]
    have hf : (j.factorial:ℚ)≠0 := by positivity
    field_simp <;> ring
  simp_rw [hleft,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hright : (∑ j∈Finset.range (s+1),
      (positiveCoeff j δ:ℚ)*14^(s-j)*(s.choose j:ℚ)/14^s) =
      ∑ j∈Finset.range (s+1),(positiveCoeff j δ:ℚ)/14^j*(s.choose j:ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjs : j≤s := by have hh:=Finset.mem_range.mp hj; omega
    have he : (14:ℚ)^s=14^j*14^(s-j) := by rw [← pow_add,Nat.add_sub_of_le hjs]
    rw [he]
    field_simp <;> ring
  rw [hright]
  let f (j : ℕ) : ℚ := (positiveCoeff j δ:ℚ)/14^j*(s.choose j:ℚ)
  change (∑ j∈Finset.range (δ+1),f j)=∑ j∈Finset.range (s+1),f j
  by_cases h : δ≤s
  · apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro j hj hn
    have hlt : δ<j := by
      simp only [Finset.mem_range] at hn
      omega
    simp [f,positiveCoeff_below j δ hlt]
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro j hj hn
    have hlt : s<j := by
      simp only [Finset.mem_range] at hn
      omega
    simp [f,Nat.choose_eq_zero_of_lt hlt]

private theorem actualSizePoly_degree_le (δ : ℕ) :
    (actualSizePoly δ).natDegree≤δ := by
  unfold actualSizePoly
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  have hh:=Finset.mem_range.mp hj
  omega

/-- The exact physical size polynomial has degree precisely the
excess, with nonzero leading coefficient determined by the all-single
positive inventory. No floating approximation enters. -/
theorem actual_size_polynomial (δ : ℕ) :
    (∀ s : ℕ,(actualSizePoly δ).eval (s:ℚ)=(totalCoeff s δ:ℚ)/(14:ℚ)^s) ∧
    (actualSizePoly δ).natDegree=δ ∧
    (actualSizePoly δ).leadingCoeff=(8:ℚ)^δ/(14^δ*(δ.factorial:ℚ)) := by
  have hc : (actualSizePoly δ).coeff δ=(8:ℚ)^δ/(14^δ*(δ.factorial:ℚ)) := by
    unfold actualSizePoly
    rw [finsetSum_coeff,Finset.sum_eq_single δ]
    · rw [coeff_C_mul,positiveCoeff_diagonal]
      rw [show (descPochhammer ℚ δ).coeff δ=1 by
        simpa only [leadingCoeff,descPochhammer_natDegree] using
          (monic_descPochhammer ℚ δ).leadingCoeff]
      simp
    · intro j hj hne
      rw [coeff_C_mul]
      have hlt : j<δ := by have hh:=Finset.mem_range.mp hj; omega
      rw [coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree]),mul_zero]
    · simp
  have hp : 0<(8:ℚ)^δ/(14^δ*(δ.factorial:ℚ)) := by positivity
  have hne : (actualSizePoly δ).coeff δ ≠ 0 := by rw [hc]; exact hp.ne'
  have hdeg : (actualSizePoly δ).natDegree=δ :=
    le_antisymm (actualSizePoly_degree_le δ) (le_natDegree_of_ne_zero hne)
  exact ⟨fun s=>actualSizePoly_eval s δ,hdeg,by rw [leadingCoeff,hdeg,hc]⟩

/-- A heterogeneous physical schedule has a literal normalizer
polynomial, with degree bounded by the total excess. -/
def actualSchedulePoly {m : ℕ} (d : Fin m→ℕ) : ℚ[X] :=
  ∏ i,actualSizePoly (d i)

private theorem schedule_eval {m : ℕ} (d : Fin m→ℕ) (s : ℕ) :
    (actualSchedulePoly d).eval (s:ℚ)=
      ∏ i,(totalCoeff s (d i):ℚ)/(14:ℚ)^s := by
  unfold actualSchedulePoly
  rw [eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact (actual_size_polynomial (d i)).1 s

private theorem schedule_degree_le {m : ℕ} (d : Fin m→ℕ) :
    (actualSchedulePoly d).natDegree≤∑ i,d i := by
  unfold actualSchedulePoly
  apply (natDegree_prod_le _ _).trans
  exact Finset.sum_le_sum (fun i _=>(actual_size_polynomial (d i)).2.1.le)

/-- Equality of the actual normalized physical schedule laws over
more cardinality states than the total excess forces equality of
their exact schedule polynomials, including all missing low states.
This is the polynomial step of the fixed-ceiling Blackwell
identifiability argument. -/
theorem actual_schedule_polynomial_identification {m n N D : ℕ}
    (d : Fin m→ℕ) (e : Fin n→ℕ) (C0 : ℚ)
    (hd : (∑ i,d i)≤D) (he : (∑ i,e i)≤D) (hN : D<N+1)
    (h : ∀ s≤N,
      (∏ i,(totalCoeff s (d i):ℚ)/(14:ℚ)^s)=
        C0*(∏ i,(totalCoeff s (e i):ℚ)/(14:ℚ)^s)) :
    actualSchedulePoly d=C C0*actualSchedulePoly e := by
  apply eq_of_natDegree_lt_card_of_eval_eq (ι:=Fin (N+1))
    (f:=fun s=>(s.val:ℚ)) _ _ (by
      intro i j hij
      apply Fin.ext
      change (i.val:ℚ)=(j.val:ℚ) at hij
      exact_mod_cast hij)
  · intro s
    rw [eval_mul,eval_C,schedule_eval,schedule_eval]
    exact h s.val (by omega)
  · rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ hN
    exact max_le (le_trans (schedule_degree_le d) hd)
      (le_trans (natDegree_C_mul_le _ _) (le_trans (schedule_degree_le e) he))

#print axioms actual_size_polynomial
#print axioms actual_schedule_polynomial_identification
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalSchedulePolynomial
