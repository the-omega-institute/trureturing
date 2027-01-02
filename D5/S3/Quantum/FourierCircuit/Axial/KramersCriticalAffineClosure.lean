/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersCriticalAffineClosure
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersCriticalAffineClosure
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Strict Heron tangent amplitude, critical affine norm coefficient comparison, and normalized smaller-anchor mean contradiction on actual component profiles. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersLargerShapeSlope
import D5.S3.Quantum.FourierCircuit.Axial.KramersExtensionCriticalJacobian
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersCriticalAffineClosure
open KramersAnchorShapeElimination KramersLargerShapeSlope

def componentProduct (p : Fin 3 → ℂ) : ℝ :=
  Complex.normSq (p 0) * Complex.normSq (p 1) * Complex.normSq (p 2)

theorem actual_heron_product_identity (p : Fin 3 → ℂ) :
    3 * heronA (profileMean p) (profileVariance p) (profileSkew p) =
      4 * componentProduct p * (3 * profileMean p) -
        (Complex.normSq (p 0) * Complex.normSq (p 1) +
          Complex.normSq (p 0) * Complex.normSq (p 2) +
          Complex.normSq (p 1) * Complex.normSq (p 2))^2 := by
  unfold heronA profileVariance profileSkew profileMean componentProduct
  ring

/-- Strict inequality of the actual Heron mode square and component product. -/
theorem actual_heron_lt_product (p : Fin 3 → ℂ)
    (hp : ∀ i, 0 < Complex.normSq (p i) ∧ Complex.normSq (p i) < 1) :
    heronA (profileMean p) (profileVariance p) (profileSkew p) < componentProduct p := by
  let x := Complex.normSq (p 0)
  let y := Complex.normSq (p 1)
  let z := Complex.normSq (p 2)
  have hx : 0 < x ∧ x < 1 := hp 0
  have hy : 0 < y ∧ y < 1 := hp 1
  have hz : 0 < z ∧ z < 1 := hp 2
  have hP : 0 < x*y*z := mul_pos (mul_pos hx.1 hy.1) hz.1
  have hs : x+y+z < 3 := by linarith [hx.2,hy.2,hz.2]
  have hu : 3*(x*y*z)*(x+y+z) ≤ (x*y+x*z+y*z)^2 := by
    nlinarith [sq_nonneg (x*y-x*z),sq_nonneg (x*y-y*z),sq_nonneg (x*z-y*z)]
  have hmul := mul_lt_mul_of_pos_left hs hP
  have hi := actual_heron_product_identity p
  change 3 * heronA (profileMean p) (profileVariance p) (profileSkew p) =
    4*(x*y*z)*(3*((x+y+z)/3)) - (x*y+x*z+y*z)^2 at hi
  change heronA (profileMean p) (profileVariance p) (profileSkew p) < x*y*z
  nlinarith [hi,hu,hmul]

theorem actual_complement_moments (p q : Fin 3 → ℂ)
    (hu : ∀ i, Complex.normSq (p i) + Complex.normSq (q i) = 1) :
    profileMean q = 1-profileMean p ∧ profileVariance q=profileVariance p ∧
      profileSkew q= -profileSkew p := by
  have h0 : Complex.normSq (q 0) = 1-Complex.normSq (p 0) := by linarith [hu 0]
  have h1 : Complex.normSq (q 1) = 1-Complex.normSq (p 1) := by linarith [hu 1]
  have h2 : Complex.normSq (q 2) = 1-Complex.normSq (p 2) := by linarith [hu 2]
  have hm : profileMean q=1-profileMean p := by
    unfold profileMean
    rw [h0,h1,h2]
    ring
  refine ⟨hm,?_,?_⟩
  · unfold profileVariance
    rw [h0,h1,h2,hm]
    ring
  · unfold profileSkew
    rw [h0,h1,h2,hm]
    ring

theorem actual_heronB_lt_product (p q : Fin 3 → ℂ)
    (hu : ∀ i, Complex.normSq (p i)+Complex.normSq (q i)=1)
    (hq : ∀ i, 0<Complex.normSq (q i) ∧ Complex.normSq (q i)<1) :
    heronB (profileMean p) (profileVariance p) (profileSkew p) < componentProduct q := by
  obtain ⟨hm,hv,hs⟩ := actual_complement_moments p q hu
  have h := actual_heron_lt_product q hq
  rw [hm,hv,hs] at h
  unfold heronA heronB at *
  linarith

theorem complementary_heron_difference_identity (m v mu : ℝ) :
    heronB m v mu-heronA m v mu+
      2*((m^3-m*v/2+mu)-((1-m)^3-(1-m)*v/2-mu))-(2*m-1)=0 := by
  unfold heronA heronB
  ring

theorem actual_componentProduct_moment (p : Fin 3 → ℂ) :
    componentProduct p=(profileMean p)^3-profileMean p*profileVariance p/2+profileSkew p := by
  unfold componentProduct profileVariance profileSkew profileMean
  ring

/-- At the nondegenerate same-sign Heron tangent, the fixed-other-anchor
equation has exactly the prescribed amplitude line. -/
theorem heron_tangent_amplitude (da db p q k u v : ℝ)
    (hd : 0 < da*db) (hp : da^2<p) (hq : db^2<q)
    (hid : db^2-da^2+2*(p-q)-k=0)
    (he : u*((da+db)*(2*p/da-(da+db))-k)+
      v*((da+db)*((da+db)-2*q/db)-k)=0) :
    ∃ κ : ℝ, u=κ*da ∧ v=κ*db := by
  have hda : da≠0 := by intro h; simp [h] at hd
  have hdb : db≠0 := by intro h; simp [h] at hd
  let A := (da+db)*(2*p/da-(da+db))-k
  let B := (da+db)*((da+db)-2*q/db)-k
  have hA : da*A+db*B=0 := by
    calc
      _ = (da+db)*(db^2-da^2+2*(p-q)-k) := by
        dsimp [A,B]
        field_simp [hda,hdb]
        ring
      _ = 0 := by rw [hid,mul_zero]
  have hs : da+db≠0 := by
    intro hh
    nlinarith [sq_nonneg da]
  have hn : A≠0 ∨ B≠0 := by
    by_contra! h
    have hh : (da+db)*(2*p/da+2*q/db-2*(da+db))=0 := by
      dsimp [A,B] at h
      linear_combination h.1-h.2
    have heq := (mul_eq_zero.mp hh).resolve_left hs
    rcases mul_pos_iff.mp hd with ⟨hd1,hd2⟩|⟨hd1,hd2⟩
    · have hp' : 2*da<2*p/da := (lt_div_iff₀ hd1).2 (by nlinarith)
      have hq' : 2*db<2*q/db := (lt_div_iff₀ hd2).2 (by nlinarith)
      linarith
    · have hp' : 2*p/da<2*da := (div_lt_iff_of_neg hd1).2 (by nlinarith)
      have hq' : 2*q/db<2*db := (div_lt_iff_of_neg hd2).2 (by nlinarith)
      linarith
  have hu : u*A+v*B=0 := he
  have hcross : u*db-v*da=0 := by
    rcases hn with h|h
    · have hz : A*(u*db-v*da)=0 := by linear_combination db*hu-v*hA
      exact (mul_eq_zero.mp hz).resolve_left h
    · have hz : B*(u*db-v*da)=0 := by linear_combination u*hA-da*hu
      exact (mul_eq_zero.mp hz).resolve_left h
  refine ⟨u/da,by field_simp,?_⟩
  -- cancelled below instead of dividing by a variable-sign quantity.
  field_simp
  linarith

/-- Same-sign nondegenerate tangent amplitude using literal protected
complex profile moments. -/
theorem actual_heron_tangent_amplitude (p q : Fin 3 → ℂ) (da db u v : ℝ)
    (hu : ∀ i, Complex.normSq (p i)+Complex.normSq (q i)=1)
    (hp : ∀ i, 0<Complex.normSq (p i) ∧ Complex.normSq (p i)<1)
    (hq : ∀ i, 0<Complex.normSq (q i) ∧ Complex.normSq (q i)<1)
    (hd : 0<da*db)
    (hda : da^2=heronA (profileMean p) (profileVariance p) (profileSkew p))
    (hdb : db^2=heronB (profileMean p) (profileVariance p) (profileSkew p))
    (he : u*((da+db)*(2*componentProduct p/da-(da+db))-profileOffset p)+
      v*((da+db)*((da+db)-2*componentProduct q/db)-profileOffset p)=0) :
    ∃ κ : ℝ, u=κ*da ∧ v=κ*db := by
  have hpa := actual_heron_lt_product p hp
  have hqa := actual_heronB_lt_product p q hu hq
  obtain ⟨hm,hv,hs⟩ := actual_complement_moments p q hu
  have hP := actual_componentProduct_moment p
  have hQ := actual_componentProduct_moment q
  rw [hm,hv,hs] at hQ
  have hi := complementary_heron_difference_identity (profileMean p) (profileVariance p) (profileSkew p)
  rw [←hda,←hdb] at hi
  have hident : db^2-da^2+2*(componentProduct p-componentProduct q)-profileOffset p=0 := by
    unfold profileOffset
    nlinarith [hi,hP,hQ]
  exact heron_tangent_amplitude da db (componentProduct p) (componentProduct q)
    (profileOffset p) u v hd (hda ▸ hpa) (hdb ▸ hqa) hident he

/-- Three distinct actual row values determine a quadratic exactly. -/
theorem quadratic_three_values (a b c x y z : ℝ)
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (hx:a*x^2+b*x+c=0) (hy:a*y^2+b*y+c=0) (hz:a*z^2+b*z+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h1 : (x-y)*(a*(x+y)+b)=0 := by linear_combination hx-hy
  have h2 : (x-z)*(a*(x+z)+b)=0 := by linear_combination hx-hz
  have h1' := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
  have h2' := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz)
  have h3 : a*(y-z)=0 := by linear_combination h1'-h2'
  have ha := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hyz)
  have hb : b=0 := by simpa [ha] using h1'
  exact ⟨ha,hb,by simpa [ha,hb] using hx⟩

def criticalDisc (t r : ℝ) : ℝ := t*r-r^2
def criticalLead (t r : ℝ) : ℝ := -t^2-2*criticalDisc t r
def criticalLinear (s t r : ℝ) : ℝ := t^2+(2*s-1)*criticalDisc t r

theorem critical_square_pos (t r : ℝ) :
    0 ≤ t^2-criticalDisc t r ∧ (t^2-criticalDisc t r=0 ↔ t=0 ∧ r=0) := by
  unfold criticalDisc
  have hid : t^2-(t*r-r^2)=(t-r/2)^2+3*r^2/4 := by ring
  rw [hid]
  constructor
  · positivity
  · constructor
    · intro h
      have hr : r=0 := by nlinarith [sq_nonneg (t-r/2)]
      have ht : t=0 := by rw [hr] at h; nlinarith
      exact ⟨ht,hr⟩
    · rintro ⟨rfl,rfl⟩; norm_num

/-- Critical affine coefficient cancellation, including all degenerate
amplitude branches. The scaled r is κ/sqrt(3). -/
theorem critical_affine_cancel (n c s t r r' : ℝ)
    (hq : criticalLead t r=criticalLead t (n*r'))
    (hl : n*criticalLinear s t r=
      criticalLinear (n*s+3*c) t (n*r')+2*c*criticalLead t (n*r'))
    (hg : t≠0 ∨ r≠0 ∨ n*r'≠0) :
    n-1+2*c=0 := by
  have hd : criticalDisc t r=criticalDisc t (n*r') := by
    unfold criticalLead at hq
    linarith
  have hp := critical_square_pos t r
  have hpos : 0<t^2-criticalDisc t r := by
    refine lt_of_le_of_ne hp.1 ?_
    intro he
    obtain ⟨ht,hr⟩ := hp.2.mp he.symm
    rw [ht,hr] at hd
    unfold criticalDisc at hd
    have hr' : n*r'=0 := by nlinarith
    rcases hg with h|h|h <;> contradiction
  have he : (n-1+2*c)*(t^2-criticalDisc t r)=0 := by
    unfold criticalLinear criticalLead at hl
    rw [←hd] at hl
    linear_combination hl
  exact (mul_eq_zero.mp he).resolve_right hpos.ne'

/-- Actual complex profile affine transfer forces equal signed normalized
smaller mean once the critical quadratic norm coefficients agree. -/
theorem actual_critical_affine_normalized_offset
    (p q : Fin 3 → ℂ) (n c h h' t r r' : ℝ)
    (hn : 0<n) (hh : 0<h) (hh' : h'=n^2*h)
    (haff : ∀ i, Complex.normSq (q i)=c+n*Complex.normSq (p i))
    (hq : criticalLead t r=criticalLead t (n*r'))
    (hl : n*criticalLinear (3*profileMean p) t r=
      criticalLinear (n*(3*profileMean p)+3*c) t (n*r')+2*c*criticalLead t (n*r'))
    (hg : t≠0 ∨ r≠0 ∨ n*r'≠0) :
    profileOffset q/Real.sqrt h'=profileOffset p/Real.sqrt h := by
  have hc := critical_affine_cancel n c (3*profileMean p) t r r' hq hl hg
  have hk : profileOffset q=n*profileOffset p := by
    unfold profileOffset profileMean
    rw [haff 0,haff 1,haff 2]
    linear_combination hc
  have hs : Real.sqrt h'=n*Real.sqrt h := by
    rw [hh',Real.sqrt_mul (sq_nonneg n),Real.sqrt_sq_eq_abs,abs_of_pos hn]
  rw [hk,hs]
  field_simp


def criticalNormPoly (s t r c x : ℝ) : ℝ :=
  criticalLead t r*x^2+criticalLinear s t r*x+c

/-- The complete literal three-row quadratic comparison yields normalized
smaller anchored mean equality without assuming coefficient equality. -/
theorem actual_critical_three_rows_normalized_offset
    (p q : Fin 3 → ℂ) (n c h h' t t' r r' z z' : ℝ)
    (hn : 0<n) (hh : 0<h) (hh' : h'=n^2*h)
    (ht : t=n*t')
    (hxy : Complex.normSq (p 0)≠Complex.normSq (p 1))
    (hxz : Complex.normSq (p 0)≠Complex.normSq (p 2))
    (hyz : Complex.normSq (p 1)≠Complex.normSq (p 2))
    (haff : ∀ i, Complex.normSq (q i)=c+n*Complex.normSq (p i))
    (he : ∀ i, criticalNormPoly (3*profileMean p) t r z (Complex.normSq (p i)) =
      criticalNormPoly (3*profileMean q) t' r' z' (Complex.normSq (q i)))
    (hg : t≠0 ∨ r≠0 ∨ n*r'≠0) :
    profileOffset q/Real.sqrt h'=profileOffset p/Real.sqrt h := by
  let S := 3*profileMean p
  let S' := 3*profileMean q
  have hs : S'=n*S+3*c := by
    dsimp [S,S']
    unfold profileMean
    rw [haff 0,haff 1,haff 2]
    ring
  let a := criticalLead t r-n^2*criticalLead t' r'
  let b := criticalLinear S t r-n*criticalLinear S' t' r'-2*c*n*criticalLead t' r'
  let d := z-z'-c*criticalLinear S' t' r'-c^2*criticalLead t' r'
  have hp (i : Fin 3) : a*(Complex.normSq (p i))^2+b*Complex.normSq (p i)+d=0 := by
    have hi := he i
    rw [haff i] at hi
    unfold criticalNormPoly at hi
    dsimp [a,b,d,S,S']
    linear_combination hi
  obtain ⟨ha,hb,_⟩ := quadratic_three_values a b d _ _ _ hxy hxz hyz (hp 0) (hp 1) (hp 2)
  have hscaleA : criticalLead t (n*r')=n^2*criticalLead t' r' := by
    rw [ht]
    unfold criticalLead criticalDisc
    ring
  have hscaleB : criticalLinear S' t (n*r')=n^2*criticalLinear S' t' r' := by
    rw [ht]
    unfold criticalLinear criticalDisc
    ring
  have hqa : criticalLead t r=criticalLead t (n*r') := by
    change criticalLead t r-n^2*criticalLead t' r'=0 at ha
    linarith
  have hl : n*criticalLinear S t r=
      criticalLinear (n*S+3*c) t (n*r')+2*c*criticalLead t (n*r') := by
    change criticalLinear S t r-n*criticalLinear S' t' r'-2*c*n*criticalLead t' r'=0 at hb
    rw [←hs,hscaleA,hscaleB]
    linear_combination n*hb
  exact actual_critical_affine_normalized_offset p q n c h h' t r r' hn hh hh' haff hqa hl hg

private theorem inv_profile_root (x s u p : ℝ) (hx:x≠0) (hp:p≠0)
    (h : x^3-s*x^2+u*x-p=0) :
    1/x=(x^2-s*x+u)/p := by
  field_simp
  linear_combination -h

def criticalJ (s u x : ℝ) : ℝ := -2*x^2+(2*s-1)*x-u

def criticalJquot (s u x : ℝ) : ℝ :=
  -4*s^2+12*s-4*u-4*x^2+(8*s-8)*x-9

theorem critical_J_square_split (s u x : ℝ) (hx:0<x) (hx':x<1) :
    (criticalJ s u x)^2/(x*(1-x)) =
      u^2/x+(3-2*s+u)^2/(1-x)+criticalJquot s u x := by
  unfold criticalJ criticalJquot
  field_simp
  ring

theorem critical_R_square_split (a b x : ℝ) (hx:0<x) (hx':x<1) :
    (a+(b-a)*x)^2/(x*(1-x)) = a^2/x+b^2/(1-x)-(b-a)^2 := by
  field_simp
  ring

/-- Exact rational polynomial reduction of the transverse-generator norm
on a root of the literal three-mass cubic. -/
theorem critical_norm_polynomial (s u p da db t r x : ℝ)
    (hx:0<x) (hx':x<1) (hp:p≠0) (hp':1-s+u-p≠0)
    (hroot:x^3-s*x^2+u*x-p=0)
    (hda:da^2=(4*p*s-u^2)/3)
    (hdb:db^2=(4*(1-s+u-p)*(3-s)-(3-2*s+u)^2)/3) :
    ((3*r^2*(da+(db-da)*x)^2/4)+(t*x*(1-x)+r*criticalJ s u x/2)^2)/(x*(1-x)) =
      criticalNormPoly s t r
        (-t*r*u+3*r^2*(-s/3+2*u/3-(db-da)^2/4+1/4)) x := by
  have hroot' : (1-x)^3-(3-s)*(1-x)^2+(3-2*s+u)*(1-x)-(1-s+u-p)=0 := by
    linear_combination -hroot
  have hi := inv_profile_root x s u p (ne_of_gt hx) hp hroot
  have hj := inv_profile_root (1-x) (3-s) (3-2*s+u) (1-s+u-p) (by linarith) hp' hroot'
  have hspl : ((3*r^2*(da+(db-da)*x)^2/4)+(t*x*(1-x)+r*criticalJ s u x/2)^2)/(x*(1-x)) =
      t^2*x*(1-x)+t*r*criticalJ s u x+
      3*r^2*((da+(db-da)*x)^2/(x*(1-x))/4+
        (criticalJ s u x)^2/(x*(1-x))/12) := by
    field_simp
    ring
  rw [hspl,critical_R_square_split da db x hx hx',critical_J_square_split s u x hx hx']
  rw [hda,hdb]
  unfold criticalNormPoly criticalLead criticalLinear criticalDisc criticalJ criticalJquot
  -- rewrite inverse factors in the four split terms before polynomial clearing
  simp only [div_eq_mul_inv] at hi hj ⊢
  simp only [one_mul] at hi hj
  rw [hi,hj]
  field_simp
  ring

end KramersCriticalAffineClosure
