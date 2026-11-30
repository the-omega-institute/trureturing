/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A sixth moment isolates the unique interior coincidence of two native Hurwitz gate routes. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

noncomputable section

open scoped Quaternion

namespace D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment

abbrev Address := Bool × Bool × Bool
abbrev Gate := Address × Address

/-- A set bit selects the positive imaginary sign. -/
def sign (s : Bool) : ℝ := if s then 1 else -1

/-- The eight native addresses are the half-integral units with positive real part. -/
def unit (a : Address) : ℍ[ℝ] :=
  ⟨1/2, sign a.1/2, sign a.2.1/2, sign a.2.2/2⟩

/-- Apply a word in chronological order by bilateral quaternion multiplication. -/
def run (w : List Gate) (v : ℍ[ℝ]) : ℍ[ℝ] :=
  w.foldl (fun z g => unit g.1 * z * star (unit g.2)) v

/-- Sum of sixth powers of projections onto the 24 doubled Hurwitz units.
The axial coefficient counts the two signs of each doubled coordinate unit.
For the sixteen sign vectors, opposite directions have the same sixth power. -/
def moment (v : ℍ[ℝ]) : ℝ :=
  128*(v.re^6+v.imI^6+v.imJ^6+v.imK^6) +
    2*∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
      (v.re+sign i*v.imI+sign j*v.imJ+sign k*v.imK)^6

private def symmetricMoment (v : ℍ[ℝ]) : ℝ :=
  let a := v.re^2
  let b := v.imI^2
  let c := v.imJ^2
  let d := v.imK^2
  let e := a+b+c+d
  144*e^3 - 192*e*(a*b+a*c+a*d+b*c+b*d+c*d) + 1152*(a*b*c+a*b*d+a*c*d+b*c*d)

private theorem expansion (v : ℍ[ℝ]) : moment v = symmetricMoment v := by
  simp [moment, symmetricMoment, sign]
  ring

/-- The broken route numerator, before division by 1+t². -/
def broken (s : Bool) (t : ℝ) : ℍ[ℝ] := ⟨1,sign s*t,sign s*t,t^2⟩

/-- The direct route numerator, before division by (1+t²)². -/
def direct (s : Bool) (t : ℝ) : ℍ[ℝ] :=
  ⟨1+t^2,-sign s*t*(1+t^2),sign s*t*(1-3*t^2),t^2*(3-t^2)⟩

/-- No prescribed length allows arbitrary words. The index n prescribes n+1 letters each. -/
def coincides (length : Option ℕ) (t : ℝ) : Prop :=
  let A := 1+t^2
  ∃ (u v : List Gate) (s r : Bool),
    (∀ n, length = some n → u.length = n+1 ∧ v.length = n+1) ∧
    run u (A⁻¹ • broken s t) = run v ((A^2)⁻¹ • direct r t)

private theorem hom (r : ℝ) (v : ℍ[ℝ]) : moment (r • v) = r^6 * moment v := by
  simp only [expansion, symmetricMoment, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul]
  ring

private theorem left_preserves (a : Address) (v : ℍ[ℝ]) :
    moment (unit a * v) = moment v := by
  obtain ⟨i,j,k⟩ := a
  cases i <;> cases j <;> cases k <;>
    simp only [expansion, symmetricMoment, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, unit, sign, Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem right_preserves (a : Address) (v : ℍ[ℝ]) :
    moment (v * star (unit a)) = moment v := by
  obtain ⟨i,j,k⟩ := a
  cases i <;> cases j <;> cases k <;>
    simp only [expansion, symmetricMoment, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, unit, sign, Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- The actual sixth moment is conserved by every finite word of native bilateral gates. -/
theorem native_word_moment (w : List Gate) (v : ℍ[ℝ]) : moment (run w v) = moment v := by
  induction w generalizing v with
  | nil => rfl
  | cons g w ih => exact (ih _).trans ((right_preserves _ _).trans (left_preserves _ _))

private theorem difference (s r : Bool) (t : ℝ) :
    moment (direct r t) - (1+t^2)^6 * moment (broken s t) =
      -1536*t^6*(t-1)^2*(t+1)^2*(t^2-5)*(1+t^2)^3*(t^2-2*t-1)*(t^2+2*t-1) := by
  cases s <;> cases r <;> simp [expansion,symmetricMoment,broken,direct,sign] <;> ring

private theorem root_of_equal (u v : List Gate) (s r : Bool) (t : ℝ) (ht : 0<t) (ht' : t<1)
    (he : run u ((1+t^2)⁻¹ • broken s t) = run v (((1+t^2)^2)⁻¹ • direct r t)) :
    t^2+2*t-1=0 := by
  have hm := congrArg moment he
  rw [native_word_moment, native_word_moment, hom, hom] at hm
  have hA : 0 < 1+t^2 := by positivity
  have nz := ne_of_gt hA
  have raw : moment (direct r t) - (1+t^2)^6 * moment (broken s t) = 0 := by
    field_simp [nz] at hm
    linear_combination -hm
  rw [difference] at raw
  have h5 : t^2-5 < 0 := by nlinarith [mul_pos ht (sub_pos.mpr ht')]
  have h2 : t^2-2*t-1 < 0 := by nlinarith [mul_pos ht (sub_pos.mpr ht')]
  have hm1 : t-1 ≠ 0 := by linarith
  have hp1 : t+1 ≠ 0 := by linarith
  simpa [mul_eq_zero, ht.ne', hm1, hp1, h5.ne, nz, h2.ne] using raw

private theorem angular_root {a : ℝ} (ha : 0<a) (hb : a<Real.pi/4) :
    (Real.tan a)^2+2*Real.tan a-1=0 ↔ a=Real.pi/8 := by
  have pi := Real.pi_pos
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two ha (by linarith)
  have h8 : 0 < Real.tan (Real.pi/8) := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have h8' : Real.tan (Real.pi/8)<1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have h8sq : (Real.tan (Real.pi/8))^2+2*Real.tan (Real.pi/8)-1=0 := by
    have e := Real.tan_two_mul (x := Real.pi/8)
    rw [show 2*(Real.pi/8)=Real.pi/4 by ring, Real.tan_pi_div_four] at e
    have den : 0 < 1-(Real.tan (Real.pi/8))^2 := by nlinarith [mul_pos (sub_pos.mpr h8') (show 0<1+Real.tan (Real.pi/8) by linarith)]
    field_simp [den.ne'] at e
    linarith
  constructor
  · intro h
    have htEq : Real.tan a = Real.tan (Real.pi/8) := by
      have prod : (Real.tan a-Real.tan (Real.pi/8))*(Real.tan a+Real.tan (Real.pi/8)+2)=0 := by
        nlinarith only [h,h8sq]
      rcases mul_eq_zero.mp prod with h0 | h0 <;> linarith
    exact Real.tan_inj_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith) (by linarith) htEq
  · rintro rfl
    exact h8sq

private def first : Gate := ((true,true,false),(false,true,true))
private def second : Gate := ((false,false,false),(false,false,true))

private theorem witness (t : ℝ) (root : t^2+2*t-1=0) :
    run [first] ((1+t^2)⁻¹ • broken false t) =
      run [second] (((1+t^2)^2)⁻¹ • direct true t) := by
  have nz : 1+t^2 ≠ 0 := by positivity
  ext <;> simp only [run, List.foldl_cons, List.foldl_nil, first, second, unit,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    smul_eq_mul,direct,broken,sign,ite_true,Bool.false_eq_true,ite_false] <;>
    field_simp [nz] <;> grind

/-- With arbitrary words, or with any prescribed common positive number of gates,
the two hidden-sign endpoint sets intersect at exactly the interior angle π/8. -/
theorem native_coincidence_iff (length : Option ℕ) (a : ℝ) (ha : 0<a) (hb : a<Real.pi/4) :
    coincides length (Real.tan a) ↔ a=Real.pi/8 := by
  have pi := Real.pi_pos
  constructor
  · rintro ⟨u,v,s,r,_,eq⟩
    apply (angular_root ha hb).mp
    apply root_of_equal u v s r _ (Real.tan_pos_of_pos_of_lt_pi_div_two ha (by linarith)) _ eq
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two ha.le (by linarith) hb
  · intro eq
    have cert := witness (Real.tan a) ((angular_root ha hb).mpr eq)
    let tail := List.replicate (length.getD 0) first
    refine ⟨first :: tail,second :: tail,false,true,?_,?_⟩
    · rintro n hn
      subst length
      simp [tail]
    · exact congrArg (run tail) cert

end D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
