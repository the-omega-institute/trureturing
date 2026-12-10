/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarIntervalLower
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarIntervalLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the degrees of a pole-free quotient on all integers of bounded magnitude by counting the positive roots of its decoding residual. A cross-sign collision already prevents every scalar decoder. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarSignedInterval

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalLower
open Polynomial Finset
open KleinOctantSATScalarSignedInterval (Reads Separated answer pos_query neg_query)
set_option autoImplicit false

theorem necessary {B : ℕ} {t : ℚ} {p q : ℚ[X]} (valid : Reads B t p q) : Separated B t := by
  intro i j eq
  let n := i.val+1
  let m := j.val+1
  have a := valid (Int.ofNat n) (show n≤B from i.isLt)
  have b := valid (-(Int.ofNat m)) (by rw [Int.natAbs_neg]; exact j.isLt)
  simp only [Int.cast_neg,Int.cast_natCast,Int.ofNat_eq_natCast,pos_query,neg_query] at a b
  dsimp only [n,m] at a b
  push_cast at a b
  have same : (i.val+1:ℚ)= -(j.val+1:ℚ) := by
    rw [show 1+t+(i.val+1)=1+t+t*(j.val+1) by rw [eq]] at a
    exact a.2.symm.trans b.2
  linarith [Nat.cast_nonneg (α:=ℚ) i.val,Nat.cast_nonneg (α:=ℚ) j.val]

noncomputable def residual (t : ℚ) (p q : ℚ[X]) := p-(X-C (1+t))*q

theorem at_positive {B : ℕ} {t : ℚ} {p q : ℚ[X]} (valid : Reads B t p q) {i : ℕ} (hi : i≤B) :
    (residual t p q).eval (1+t+i)=0 := by
  have hit := valid (i:ℤ) (by simpa using hi)
  push_cast at hit
  simp only [pos_query] at hit
  have equation := (div_eq_iff hit.1).mp hit.2
  simp only [residual,eval_sub,eval_mul,eval_X,eval_C,add_sub_cancel_left]
  exact sub_eq_zero.mpr equation

theorem nonzero {B : ℕ} (hB : 0<B) {t : ℚ} (ordinary : t≠ -1) {p q : ℚ[X]} (valid : Reads B t p q) :
    residual t p q≠0 := by
  intro hz
  let s := 1+t
  have hit := valid (-1) (by norm_num; omega)
  have neg : answer t (-1)=s+t := by simpa [s] using neg_query t 1
  simp only [Int.cast_neg,Int.cast_one,neg] at hit
  have val := congrArg (Polynomial.eval (s+t)) hz
  change (p-(X-C s)*q).eval (s+t)=(0:ℚ[X]).eval (s+t) at val
  simp only [eval_zero,eval_sub,eval_X,eval_C,eval_mul,add_sub_cancel_left] at val
  have eq := (div_eq_iff hit.1).mp hit.2
  apply ordinary
  exact mul_right_cancel₀ hit.1 ((sub_eq_zero.mp val).symm.trans eq)

theorem lower {B : ℕ} (hB : 0<B) {t : ℚ} (ordinary : t≠ -1) {p q : ℚ[X]} (valid : Reads B t p q) :
    B+1 ≤ max p.natDegree (q.natDegree+1) := by
  let s := 1+t
  let vals := (univ : Finset (Fin (B+1))).image (fun i => s+(i.val:ℚ))
  have size : vals.card=B+1 := by
    have inj : Function.Injective (fun i : Fin (B+1) => s+(i.val:ℚ)) := by
      intro i j eq; apply Fin.ext; exact_mod_cast add_left_cancel eq
    simp [vals,card_image_of_injective _ inj]
  have bound : vals.card≤(residual t p q).natDegree := card_le_degree_of_subset_roots (by
    intro a mem
    change a∈(univ : Finset (Fin (B+1))).image (fun i => s+(i.val:ℚ)) at mem
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact (mem_roots (nonzero hB ordinary valid)).mpr (at_positive valid (Nat.le_of_lt_succ i.isLt)))
  rw [←size]
  have product : ((X-C s)*q).natDegree≤q.natDegree+1 := by
    exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
  exact bound.trans ((natDegree_sub_le _ _).trans (max_le_max_left _ product))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalLower
