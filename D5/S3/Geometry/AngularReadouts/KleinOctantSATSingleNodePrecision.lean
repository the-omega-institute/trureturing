/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSingleNodePrecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSingleNodePrecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Express the optimum degree at a reduced nonnegative query in the magnitude precision, including all boundary nodes. On b-bit magnitudes the separating integer node 2^b requires degree exactly 2^b-1. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalOptimal

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSingleNodePrecision
open Polynomial
open KleinOctantSATScalarSignedInterval (answer Reads Separated fraction)
open KleinOctantSATScalarIntervalOptimal (budget_iff)
set_option autoImplicit false

theorem rational_node {B : ℕ} (hB : 0<B) (a d : ℕ) (ha : 0<a) (hd : 0<d) (cop : a.Coprime d) (D : ℕ) :
    (∃ p q : ℚ[X],p.natDegree≤D ∧ q.natDegree≤D ∧ Reads B ((a:ℚ)/d) p q) ↔
      (B<a ∨ B<d) ∧ B≤D := by
  have pos : 0<(a:ℚ)/d := by positivity
  rw [budget_iff hB (by linarith),fraction B a d ha hd cop]
  simp [pos.ne']

theorem magnitude_bits {b : ℕ} (hb : 0<b) (D : ℕ) :
    (∃ p q : ℚ[X],p.natDegree≤D ∧ q.natDegree≤D ∧ Reads (2^b-1) (2^b:ℚ) p q) ↔ 2^b-1≤D := by
  have h : 1<(2:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
  simpa [show 2^b-1<2^b by omega] using rational_node (B:=2^b-1) (by omega) (2^b) 1
    (by omega) (by decide) (by simp) D

theorem direct_budget {B : ℕ} (hB : 0<B) (D : ℕ) :
    (∃ p q : ℚ[X],p.natDegree≤D ∧ q.natDegree≤D ∧ Reads B (-1) p q) ↔ 1≤D := by
  constructor
  · rintro ⟨p,q,hp,hq,valid⟩
    by_contra! small
    have hd : D=0 := by omega
    subst D
    have ep := eq_C_of_natDegree_le_zero hp
    have eq := eq_C_of_natDegree_le_zero hq
    have h0 := valid 0 (by simp)
    have h1 := valid 1 (by norm_num; omega)
    rw [ep,eq] at h0 h1
    simp only [eval_C,Int.cast_zero,Int.cast_one] at h0 h1
    exact zero_ne_one (h0.2.symm.trans h1.2)
  · intro h
    exact ⟨X,1,by simpa using h,by simp,KleinOctantSATScalarIntervalOptimal.direct B⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSingleNodePrecision
