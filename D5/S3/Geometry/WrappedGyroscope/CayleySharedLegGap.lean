/- GID: D5/S3/Geometry/WrappedGyroscope/CayleySharedLegGap
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/CayleySharedLegGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational shared-leg endpoint matches reduce to a right triangle of area one. -/
import Mathlib.Tactic

namespace D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap

/-- Cosine and sine of an arc specified by its rational half-angle tangent. -/
def cayleyCos (x : ℚ) := (1-x^2)/(1+x^2)
def cayleySin (x : ℚ) := 2*x/(1+x^2)

/-- Endpoint cosine for the three-leg route; the Boolean records equal turn signs. -/
def twoEndpoint (a b c : ℚ) (same : Bool) :=
  cayleyCos a*cayleyCos b*cayleyCos c+(if same then 1 else -1)*cayleySin a*cayleySin c

/-- Endpoint of the matching-total one-turn route when its first leg equals the outer leg A. -/
def outerEndpoint (a b c : ℚ) :=
  cayleyCos a*(cayleyCos b*cayleyCos c-cayleySin b*cayleySin c)

/-- Endpoint of the matching-total one-turn route when its first leg equals the middle leg B. -/
def middleEndpoint (a b c : ℚ) :=
  cayleyCos b*(cayleyCos a*cayleyCos c-cayleySin a*cayleySin c)

/-- A pair of positive rational legs with a positive rational hypotenuse and area one. -/
def AreaOneTriangle : Prop :=
  ∃ l r h : ℚ, 0<l ∧ 0<r ∧ 0<h ∧ l^2+r^2=h^2 ∧ l*r/2=1

private theorem unit_circle (a : ℚ) : (cayleyCos a)^2+(cayleySin a)^2=1 := by
  unfold cayleyCos cayleySin
  field_simp [show 1+a^2≠0 by positivity]; ring

private theorem acute {a : ℚ} (hm : 0<a) (hp : a<1) :
    0<cayleyCos a ∧ cayleyCos a<1 ∧ 0<cayleySin a := by
  have den : 0<1+a^2 := by positivity
  unfold cayleyCos cayleySin
  exact ⟨div_pos (by nlinarith [mul_pos (sub_pos.mpr hp) (show 0<1+a by linarith)]) den,
    (div_lt_one den).mpr (by nlinarith [sq_pos_of_pos hm]), div_pos (by positivity) den⟩

private theorem triangle {x y t : ℚ} (hx : 0<x) (hy : 0≤y) (ht : 0<t)
    (x_sq : x^2=1+t^2) (y_sq : y^2=1-t^2) : AreaOneTriangle := by
  have xy : y<x := by
    by_contra! rev
    nlinarith [sq_le_sq' (by linarith : -y≤x) rev,sq_pos_of_pos ht]
  refine ⟨(x+y)/t,(x-y)/t,2/t,div_pos (by linarith) ht,div_pos (sub_pos.mpr xy) ht,
    div_pos (by norm_num) ht,?_,?_⟩
  · field_simp [ht.ne']; nlinarith
  · field_simp [ht.ne']; nlinarith

/-- For acute rational Cayley coordinates a shared middle leg cannot match. A shared outer
leg matches precisely at the opposite-sign sine/tangent condition, which yields the area-one
triangle with legs (sec A ± |cos B|)/sin B. -/
theorem shared_leg_criterion (a b c : ℚ) (same : Bool)
    (ha : 0<a) (ha' : a<1) (hb : 0<b) (hc : c≠0) :
    outerEndpoint a b c-twoEndpoint a b c same =
      -cayleySin c*(cayleyCos a*cayleySin b+(if same then 1 else -1)*cayleySin a) ∧
    middleEndpoint a b c-twoEndpoint a b c same =
      -(cayleyCos b+(if same then 1 else -1))*cayleySin a*cayleySin c ∧
    middleEndpoint a b c ≠ twoEndpoint a b c same ∧
    (outerEndpoint a b c=twoEndpoint a b c same ↔
      same=false ∧ cayleySin a=cayleyCos a*cayleySin b) ∧
    (outerEndpoint a b c=twoEndpoint a b c same → AreaOneTriangle) := by
  obtain ⟨ca,_,sa⟩ := acute ha ha'
  have den : 0<1+b^2 := by positivity
  have cb : -1<cayleyCos b := (lt_div_iff₀ den).mpr (by linarith)
  have cb1 : cayleyCos b<1 := (div_lt_iff₀ den).mpr (by nlinarith [sq_pos_of_pos hb])
  have sb : 0<cayleySin b := by unfold cayleySin; positivity
  have sc : cayleySin c≠0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by positivity)
  have middle : middleEndpoint a b c-twoEndpoint a b c same =
      -(cayleyCos b+(if same then 1 else -1))*cayleySin a*cayleySin c := by
    unfold middleEndpoint twoEndpoint; ring
  have outer : outerEndpoint a b c-twoEndpoint a b c same =
      -cayleySin c*(cayleyCos a*cayleySin b+(if same then 1 else -1)*cayleySin a) := by
    unfold outerEndpoint twoEndpoint; ring
  have criterion : outerEndpoint a b c=twoEndpoint a b c same ↔
      same=false ∧ cayleySin a=cayleyCos a*cayleySin b := by
    rw [←sub_eq_zero,outer,mul_eq_zero,or_iff_right (neg_ne_zero.mpr sc)]
    cases same <;> simp only [Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul,
      true_and,eq_self]
    · constructor <;> intro e <;> linarith
    · constructor
      · intro h; exfalso; linarith [mul_pos ca sb]
      · rintro ⟨h,_⟩; contradiction
  refine ⟨outer,middle,?_,criterion,?_⟩
  · intro h
    have impossible : -(cayleyCos b+(if same then 1 else -1))*cayleySin a*cayleySin c=0 :=
      middle.symm.trans (sub_eq_zero.mpr h)
    rcases mul_eq_zero.mp impossible with h|h
    · rcases mul_eq_zero.mp h with h|h
      · cases same <;> simp at h <;> linarith
      · linarith
    · exact sc h
  · intro h
    have needed := (criterion.mp h).2
    have sq := congrArg (fun u : ℚ => u^2) needed
    apply triangle (x:=(cayleyCos a)⁻¹) (y:=|cayleyCos b|) (t:=cayleySin b)
      (inv_pos.mpr ca) (abs_nonneg _) sb
    · field_simp [ca.ne']; nlinarith only [unit_circle a,sq]
    · rw [sq_abs]; linarith [unit_circle b]

/-- With all three half-angle tangents equal to 1/p, the opposite-sign outer-leg gap is
exactly this rational function, including the totalized value at p=0. -/
theorem equal_setting_gap (p : ℚ) :
    outerEndpoint p⁻¹ p⁻¹ p⁻¹-twoEndpoint p⁻¹ p⁻¹ p⁻¹ false =
      8*p^2/(p^2+1)^3 := by
  by_cases hp : p=0
  · subst p; norm_num [outerEndpoint,twoEndpoint,cayleyCos,cayleySin]
  · unfold outerEndpoint twoEndpoint cayleyCos cayleySin
    simp only [Bool.false_eq_true,ite_false]
    field_simp [hp,show 1+(p⁻¹)^2≠0 by positivity,show p^2+1≠0 by positivity]
    ring

end D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap
