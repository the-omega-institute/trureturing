/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness
   mirror-E: none(waiver:fixed-source-calibrated-rank-three-elliptope)
   anchors: []
   utility: none
   digest: Fixed-source stationarity splits the gap to an arbitrary positive phase comparator into two nonnegative leakages and forces exactness at equal objective. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.StationaryElliptopeExactness

open scoped BigOperators
local notation "Cconj" => starRingEnd ℂ

section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

abbrev CMat (I : Type*) := I → I → ℂ
def outer (x : I → ℂ) : CMat I := fun i j => x i*Cconj (x j)
def pair (S M : CMat I) : ℂ := ∑ i, ∑ j, S i j*M j i
def qf (S : CMat I) (x : I → ℂ) : ℂ := ∑ i, ∑ j, S i j*(x j*Cconj (x i))
def fromColumns (v : J → I → ℂ) : CMat I := fun i j => ∑ k, outer (v k) i j

omit [DecidableEq I] in
theorem pair_columns (S : CMat I) (v : J → I → ℂ) :
    pair S (fromColumns v) = ∑ k, qf S (v k) := by
  unfold pair qf fromColumns outer
  simp_rw [Finset.mul_sum]
  calc
    (∑ i : I, ∑ j : I, ∑ k : J, S i j*(v k j*Cconj (v k i))) =
      (∑ i : I, ∑ k : J, ∑ j : I, S i j*(v k j*Cconj (v k i))) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [DecidableEq I] in
theorem real_pair_columns (S : CMat I) (v : J → I → ℂ) :
    (pair S (fromColumns v)).re=∑ k, (qf S (v k)).re := by
  rw [pair_columns]
  exact map_sum Complex.reAddGroupHom _ _

omit [DecidableEq I] in
theorem trace_leakage_nonnegative (S : CMat I) (v : J → I → ℂ)
    (hS : ∀ x, 0≤(qf S x).re) : 0≤(pair S (fromColumns v)).re := by
  rw [real_pair_columns]
  exact Finset.sum_nonneg (fun k _ => hS (v k))

omit [DecidableEq I] in
theorem equal_trace_forces_phase (S : CMat I) (v : J → I → ℂ) (q : I → ℂ)
    (δ : ℝ) (i0 : I)
    (hS : ∀ x, 0≤(qf S x).re)
    (hker : ∀ x, (qf S x).re=0 → ∃ z : ℂ, ∀ i, x i=z*q i)
    (hq : q i0*Cconj (q i0)=1)
    (hdiag : fromColumns v i0 i0=(δ:ℂ))
    (hzero : (pair S (fromColumns v)).re=0) :
    ∀ i j, fromColumns v i j=(δ:ℂ)*outer q i j := by
  classical
  rw [real_pair_columns] at hzero
  have hz : ∀ k : J, (qf S (v k)).re=0 := by
    intro k
    have hn := hS (v k)
    have hu : (∑ j : J, (qf S (v j)).re)=0 := hzero
    have hp : (qf S (v k)).re ≤ ∑ j : J, (qf S (v j)).re :=
      Finset.single_le_sum (f := fun j : J => (qf S (v j)).re)
        (fun j _ => hS (v j)) (Finset.mem_univ k)
    linarith
  choose z hlin using fun k => hker (v k) (hz k)
  have hr (i j : I) :
      fromColumns v i j = (∑ k, z k*Cconj (z k))*outer q i j := by
    unfold fromColumns
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold outer
    simp only [hlin k,map_mul]
    ring
  have hscale : (∑ k, z k*Cconj (z k))=(δ:ℂ) := by
    rw [hr,outer,hq,mul_one] at hdiag
    exact hdiag
  intro i j
  rw [hr,hscale]

/-- The stationary off-diagonal tester identity contracts the original
Hadamard variation, not a change of basis or a phase-only surrogate. -/
theorem stationary_hadamard_contraction (S H G Y : CMat I)
    (a : I → ℂ) (lam : ℂ)
    (hDiag : ∀ i, Y i i=G i i)
    (hOff : ∀ i j, i≠j → S i j*H j i= -(lam*(a i*Cconj (a j)))) :
    pair S (fun i j => H i j*(G i j-Y i j))=
      lam*(qf Y a-qf G a) := by
  have he (i j : I) : S i j*(H j i*(G j i-Y j i)) =
      lam*(Y j i*(a i*Cconj (a j))-G j i*(a i*Cconj (a j))) := by
    by_cases h : i=j
    · subst j
      rw [hDiag]
      simp
    · rw [←mul_assoc,hOff i j h]
      ring
  unfold pair qf
  simp_rw [he, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I))
    (f := fun i j => Y j i*(a i*Cconj (a j)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I))
    (f := fun i j => G j i*(a i*Cconj (a j)))]

/-- Core saturation identity, valid for arbitrary positive-phase
comparators, not just rank-one phase matrices. -/
theorem coherent_gap_identity
    (δ δ' a b : ℝ) (hs : (δ'-δ-b)/2 = a) :
    δ'-δ = 2*a+b := by linarith

theorem exact_minimum_and_leakages (δ t A L : ℝ) (s : ℝ)
    (hs : 0<s) (hA : 0≤A) (hL : 0≤L)
    (he : t-δ=2*s*A+L) :
    δ≤t ∧ L≤t-δ ∧ 2*s*A≤t-δ ∧
      (t=δ → A=0 ∧ L=0) := by
  have hsa : 0≤s*A := mul_nonneg hs.le hA
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  intro ht
  refine ⟨?_,by linarith⟩
  by_contra! hx
  have hh := mul_pos hs (lt_of_le_of_ne hA (Ne.symm hx))
  linarith

omit [DecidableEq I] in
private theorem pair_affine_gap (S A P Q : CMat I) (μ ν : ℂ)
    (hA : ∀ i j, 2*A i j=μ+ν*Q i j-P i j) :
    2*pair S A = μ*pair S (fun _ _ => 1)+ν*pair S Q-pair S P := by
  calc
    2*pair S A = ∑ i : I, ∑ j : I, S i j*(2*A j i) := by
      unfold pair
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : I, ∑ j : I, (μ*(S i j*1)+ν*(S i j*Q j i)-S i j*P j i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hA]
      ring
    _ = _ := by
      unfold pair
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]

/-- An actual calibrated stationary candidate is the unique optimizer of
the affine positive-phase relaxation whenever the effect has only the
coherent phase kernel. Notice that the relaxed input is an arbitrary Gram
factor, not a rank-one phase or a candidate with independent stationarity. -/
theorem stationary_elliptope_exact (S H G Y : CMat I) (v : J → I → ℂ)
    (a q : I → ℂ) (δ t lam : ℝ) (i0 : I)
    (hlam : 0<lam)
    (hDiag : ∀ i, Y i i=G i i)
    (hH : ∀ i j, i≠j → H i j≠0)
    (hOff : ∀ i j, i≠j → S i j*H j i= -((lam:ℂ)*(a i*Cconj (a j))))
    (hnull : qf G a=0)
    (hOne : pair S (fun _ _ => 1)=1)
    (hQ : pair S (outer q)=0)
    (hS : ∀ x, 0≤(qf S x).re)
    (hY : 0≤(qf Y a).re)
    (hker : ∀ x, (qf S x).re=0 → ∃ z : ℂ, ∀ i, x i=z*q i)
    (hq : q i0*Cconj (q i0)=1)
    (hP : fromColumns v i0 i0=(t:ℂ))
    (haff : ∀ i j, 2*(H i j*(G i j-Y i j))=
      ((t-δ:ℝ):ℂ)+(δ:ℂ)*outer q i j-fromColumns v i j) :
    t-δ=2*lam*(qf Y a).re+(pair S (fromColumns v)).re ∧
      δ≤t ∧ (t=δ → Y=G ∧ fromColumns v=fun i j => (δ:ℂ)*outer q i j) := by
  have h := pair_affine_gap S (fun i j => H i j*(G i j-Y i j))
    (fromColumns v) (outer q) ((t-δ:ℝ):ℂ) (δ:ℂ) haff
  rw [stationary_hadamard_contraction S H G Y a (lam:ℂ) hDiag hOff,
    hnull,hOne,hQ,mul_one,mul_zero,add_zero,sub_zero] at h
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, zero_mul,
    sub_zero, add_zero] at hr
  have hEq : t-δ=2*lam*(qf Y a).re+(pair S (fromColumns v)).re := by linarith
  have hn := trace_leakage_nonnegative S v hS
  obtain ⟨hmin,_,_,he⟩ := exact_minimum_and_leakages δ t (qf Y a).re
    (pair S (fromColumns v)).re lam hlam hY hn hEq
  refine ⟨hEq,hmin,?_⟩
  intro ht
  have hphase := equal_trace_forces_phase S v q t i0 hS hker hq hP (he ht).2
  simp only [ht] at hphase
  refine ⟨?_,funext (fun i => funext (hphase i))⟩
  funext i j
  by_cases hij : i=j
  · subst j
    exact hDiag i
  have hh := haff i j
  simp only [ht,sub_self,Complex.ofReal_zero,zero_add,hphase] at hh
  have hz : (2:ℂ)*H i j*(G i j-Y i j)=0 := by
    rw [mul_assoc]
    exact hh
  have hG := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) (hH i j hij))
  exact (sub_eq_zero.mp hG).symm

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.StationaryElliptopeExactness

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.StationaryElliptopeExactness.pair_columns
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.StationaryElliptopeExactness.trace_leakage_nonnegative
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.StationaryElliptopeExactness.equal_trace_forces_phase
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.StationaryElliptopeExactness.stationary_hadamard_contraction
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.StationaryElliptopeExactness.exact_minimum_and_leakages

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.StationaryElliptopeExactness.stationary_elliptope_exact
