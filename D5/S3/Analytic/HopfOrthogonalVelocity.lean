/- GID: D5/S3/Analytic/HopfOrthogonalVelocity
   generality: G
   mirror-B: D5/B/S3/Analytic/HopfOrthogonalVelocity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: classify equal-speed tangent velocities with the same Hopf derivative -/

import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.HopfOrthogonalVelocity

abbrev H := Quaternion ℝ

noncomputable def axis : H := ⟨0,1,0,0⟩
noncomputable def body (a b c : ℝ) : H := ⟨0,a,b,c⟩
noncomputable def hopf (q : H) : H := q*axis*star q
noncomputable def linearTerm (q v : H) : H := v*axis*star q + q*axis*star v
noncomputable def projected (b c : ℝ) : H := ⟨0,0,2*c,-2*b⟩

theorem hopf_has_deriv_at {f : ℝ → H} {v : H} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => hopf (f s)) (linearTerm (f t) v) t := by
  letI : StarModule ℝ H := ⟨fun r x => by apply Quaternion.ext <;> simp [smul_eq_mul]⟩
  exact (h.mul_const axis).mul h.star

private theorem commutator (a b c : ℝ) :
    body a b c * axis + axis * star (body a b c) = projected b c := by
  apply Quaternion.ext <;> simp [body,axis,projected,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

theorem tangent_linear_term (q : H) (a b c : ℝ) :
    linearTerm q (q*body a b c) = q*projected b c*star q := by
  rw [← commutator a]
  simp [linearTerm,star_mul,mul_add,add_mul,mul_assoc]

theorem reflected_linear_term (q : H) (a b c : ℝ) :
    linearTerm q (q*body a b c) = linearTerm q (q*body (-a) b c) := by
  rw [tangent_linear_term,tangent_linear_term]

private theorem body_norm_sq (a b c : ℝ) : ‖body a b c‖^2 = a^2+b^2+c^2 := by
  rw [pow_two,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  simp [body]

theorem projected_speed (q : H) (a b c : ℝ) (hq : ‖q‖ = 1) :
    ‖linearTerm q (q*body a b c)‖^2 = 4*(b^2+c^2) := by
  rw [tangent_linear_term,norm_mul,norm_mul,norm_star,hq,one_mul,mul_one,pow_two,
    ← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  simp [projected]
  ring

theorem reflected_speed (q : H) (a b c : ℝ) :
    ‖q*body (-a) b c‖ = ‖q*body a b c‖ := by
  have h₁ := body_norm_sq (-a) b c
  have h₂ := body_norm_sq a b c
  rw [norm_mul,norm_mul]
  congr 1
  nlinarith [norm_nonneg (body (-a) b c),norm_nonneg (body a b c)]

theorem aligned_inner (q : H) (a b c : ℝ) (hq : ‖q‖ = 1) :
    2*inner ℝ (q*body a b c) (q*body (-a) b c) =
      ‖linearTerm q (q*body a b c)‖^2 - 2*‖q*body a b c‖^2 := by
  have hinner := norm_sub_sq_real (q*body a b c) (q*body (-a) b c)
  have sub_body : body a b c - body (-a) b c = body (2*a) 0 0 := by
    apply Quaternion.ext <;> simp [body]
    ring
  rw [← mul_sub,sub_body,norm_mul,norm_mul,norm_mul,hq,one_mul,one_mul,one_mul,
    body_norm_sq,body_norm_sq,body_norm_sq] at hinner
  rw [projected_speed q a b c hq,norm_mul,hq,one_mul,body_norm_sq]
  linarith

theorem orthogonal_iff (q : H) (a b c : ℝ) (hq : ‖q‖ = 1) :
    inner ℝ (q*body a b c) (q*body (-a) b c) = 0 ↔
      ‖linearTerm q (q*body a b c)‖^2 = 2*‖q*body a b c‖^2 := by
  have h := aligned_inner q a b c hq
  constructor <;> intro hh <;> linarith

theorem equal_speed_lifts_iff (q : H) (a b c d e f : ℝ) (hq : ‖q‖ = 1) :
    (linearTerm q (q*body d e f) = linearTerm q (q*body a b c) ∧
      ‖q*body d e f‖ = ‖q*body a b c‖) ↔
    (e=b ∧ f=c ∧ (d=a ∨ d = -a)) := by
  have hn : q ≠ 0 := fun he => by simp [he] at hq
  constructor
  · rintro ⟨hd,hs⟩
    rw [tangent_linear_term,tangent_linear_term] at hd
    have hh : projected e f = projected b c := mul_left_cancel₀ hn (mul_right_cancel₀ (star_ne_zero.mpr hn) hd)
    have he := congrArg QuaternionAlgebra.imK hh
    have hf := congrArg QuaternionAlgebra.imJ hh
    change -2*e = -2*b at he
    change 2*f = 2*c at hf
    have e_eq : e=b := by linarith
    have f_eq : f=c := by linarith
    rw [norm_mul,norm_mul,hq,one_mul,one_mul] at hs
    have hv := congrArg (fun t : ℝ => t^2) hs
    simp only [body_norm_sq,e_eq,f_eq] at hv
    exact ⟨e_eq,f_eq,sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)⟩
  · rintro ⟨rfl,rfl,rfl|rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨(reflected_linear_term q a e f).symm,reflected_speed q a e f⟩

end D5.S3.Analytic.HopfOrthogonalVelocity
