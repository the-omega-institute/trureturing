/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersSameSignRotorRigidity
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersSameSignRotorRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal same-sign relative quaternion row mass rigidity from unchirped cyclic area and three-point unit-circle geometry. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped ComplexConjugate Quaternion

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersSameSignRotorRigidity
open KramersCommonPhaseAutocorrelation

private theorem circle_line_nonvertical (x y d e f g : ℝ)
    (hd : d≠0) (h1 : 2*x*d+2*y*e+d^2+e^2=0)
    (h2 : 2*x*f+2*y*g+f^2+g^2=0) (hdet : d*g-e*f=0) :
    (f=0 ∧ g=0) ∨ (f=d ∧ g=e) := by
  have hprod : f*(f-d)*(d^2+e^2)=0 := by
    linear_combination d^2*h2-d*f*h1-(d*g+e*f+2*y*d)*hdet
  have hpos : 0<d^2+e^2 := by
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (sq_nonneg e)
  have hh := (mul_eq_zero.mp hprod).resolve_right hpos.ne'
  rcases mul_eq_zero.mp hh with hf|hf
  · left
    refine ⟨hf,?_⟩
    rw [hf,mul_zero,sub_zero] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left hd
  · right
    have hf' : f=d := sub_eq_zero.mp hf
    refine ⟨hf',?_⟩
    have hg : d*(g-e)=0 := by linear_combination hdet+e*hf
    exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hd)

private theorem unit_circle_duplicate (x y a b c d : ℝ)
    (h0 : x^2+y^2=1) (h1 : a^2+b^2=1) (h2 : c^2+d^2=1)
    (hdet : (a-x)*(d-y)-(b-y)*(c-x)=0) :
    (a=x ∧ b=y) ∨ (c=x ∧ d=y) ∨ (c=a ∧ d=b) := by
  have h1' : 2*x*(a-x)+2*y*(b-y)+(a-x)^2+(b-y)^2=0 := by
    linear_combination h1-h0
  have h2' : 2*x*(c-x)+2*y*(d-y)+(c-x)^2+(d-y)^2=0 := by
    linear_combination h2-h0
  by_cases ha : a-x=0
  · by_cases hb : b-y=0
    · exact Or.inl ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb⟩
    · have hdet' : (b-y)*(c-x)-(a-x)*(d-y)=0 := by linear_combination -hdet
      have h := circle_line_nonvertical y x (b-y) (a-x) (d-y) (c-x) hb
        (by linear_combination h1') (by linear_combination h2') hdet'
      rcases h with ⟨hg,hf⟩|⟨hg,hf⟩
      · exact Or.inr (Or.inl ⟨sub_eq_zero.mp hf,sub_eq_zero.mp hg⟩)
      · right; right; constructor <;> linarith only [hg,hf]
  · have h := circle_line_nonvertical x y (a-x) (b-y) (c-x) (d-y) ha h1' h2' hdet
    rcases h with ⟨hf,hg⟩|⟨hf,hg⟩
    · exact Or.inr (Or.inl ⟨sub_eq_zero.mp hf,sub_eq_zero.mp hg⟩)
    · right; right; constructor <;> linarith only [hg,hf]

private theorem cyclic_unit_duplicate (z : Fin 3 → ℂ)
    (hz : ∀ i, Complex.normSq (z i)=1) (ha : (cross z z).im=0) :
    z 0=z 1 ∨ z 0=z 2 ∨ z 1=z 2 := by
  have hnorm (i : Fin 3) : (z i).re^2+(z i).im^2=1 := by
    simpa [Complex.normSq_apply,pow_two] using hz i
  have hdet : ((z 1).re-(z 0).re)*((z 2).im-(z 0).im)-
      ((z 1).im-(z 0).im)*((z 2).re-(z 0).re)=0 := by
    simp [cross,Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im] at ha
    linear_combination -ha
  rcases unit_circle_duplicate _ _ _ _ _ _ (hnorm 0) (hnorm 1) (hnorm 2) hdet with
    ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩
  · exact Or.inl (Complex.ext hx.symm hy.symm)
  · exact Or.inr (Or.inl (Complex.ext hx.symm hy.symm))
  · exact Or.inr (Or.inr (Complex.ext hx.symm hy.symm))

/-- The actual raw relative quaternion row when the two incident physical
projective axial signs are chosen to agree at every packet. -/
def sameSignRow (c1 s1 c2 s2 : ℝ) (z : ℂ) : ℍ[ℝ] :=
  (⟨c1,0,0,s1⟩ : ℍ[ℝ])*(⟨z.re,z.im,0,0⟩ : ℍ[ℝ])*
    star (⟨c2,0,0,s2⟩ : ℍ[ℝ])

def sameSignAlpha (c1 s1 c2 s2 : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => let q := sameSignRow c1 s1 c2 s2 (z i); ⟨q.re,q.imI⟩

def sameSignBeta (c1 s1 c2 s2 : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => let q := sameSignRow c1 s1 c2 s2 (z i); ⟨q.imJ,q.imK⟩

private theorem alpha_area (c1 s1 c2 s2 : ℝ) (z : Fin 3 → ℂ) :
    (cross (sameSignAlpha c1 s1 c2 s2 z) (sameSignAlpha c1 s1 c2 s2 z)).im =
      (c1*c2+s1*s2)*(c1*c2-s1*s2)*(cross z z).im := by
  simp [cross,sameSignAlpha,sameSignRow,Complex.add_im,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

private theorem beta_area (c1 s1 c2 s2 : ℝ) (z : Fin 3 → ℂ) :
    (cross (sameSignBeta c1 s1 c2 s2 z) (sameSignBeta c1 s1 c2 s2 z)).im =
      -(s1*c2+c1*s2)*(s1*c2-c1*s2)*(cross z z).im := by
  simp [cross,sameSignBeta,sameSignRow,Complex.add_im,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

/-- Actual same-sign row rigidity. Equal chirps leave alpha unchirped;
opposite chirps leave beta unchirped. Distinct component masses rule out
equal chirps and force the two positive unit source rotors to agree. -/
theorem same_sign_axial_rigidity (c1 s1 c2 s2 : ℝ) (z : Fin 3 → ℂ) (equal : Bool)
    (hc1 : 0<c1) (hs1 : 0<s1) (hc2 : 0<c2) (hs2 : 0<s2)
    (hlt1 : s1<c1) (hlt2 : s2<c2)
    (hu1 : c1^2+s1^2=1) (hu2 : c2^2+s2^2=1)
    (hz : ∀ i, Complex.normSq (z i)=1)
    (hm : ∀ i j, i≠j → Complex.normSq (sameSignAlpha c1 s1 c2 s2 z i) ≠
      Complex.normSq (sameSignAlpha c1 s1 c2 s2 z j))
    (hflat : if equal then
      cross (sameSignAlpha c1 s1 c2 s2 z) (sameSignAlpha c1 s1 c2 s2 z)=0
      else cross (sameSignBeta c1 s1 c2 s2 z) (sameSignBeta c1 s1 c2 s2 z)=0) :
    equal=false ∧ (c1^2-s1^2)^2=(c2^2-s2^2)^2 := by
  have harea : (cross z z).im≠0 := by
    intro h
    rcases cyclic_unit_duplicate z hz h with h|h|h
    · exact hm 0 1 (by decide) (by simp [sameSignAlpha,h])
    · exact hm 0 2 (by decide) (by simp [sameSignAlpha,h])
    · exact hm 1 2 (by decide) (by simp [sameSignAlpha,h])
  have hA : 0<c1*c2+s1*s2 := add_pos (mul_pos hc1 hc2) (mul_pos hs1 hs2)
  have hB : 0<c1*c2-s1*s2 := by
    have hlt := lt_trans (mul_lt_mul_of_pos_right hlt1 hs2) (mul_lt_mul_of_pos_left hlt2 hc1)
    exact sub_pos.mpr hlt
  have hC : 0<s1*c2+c1*s2 := add_pos (mul_pos hs1 hc2) (mul_pos hc1 hs2)
  have he : equal=false := by
    cases equal
    · rfl
    · simp only [Bool.true_eq_false,ite_true] at hflat ⊢
      have h := alpha_area c1 s1 c2 s2 z
      rw [hflat,Complex.zero_im] at h
      exact (mul_ne_zero (mul_ne_zero hA.ne' hB.ne') harea) h.symm
  have hD : s1*c2-c1*s2=0 := by
    rw [he] at hflat
    simp only [Bool.false_eq_true,ite_false] at hflat
    have h := beta_area c1 s1 c2 s2 z
    rw [hflat,Complex.zero_im] at h
    have hDC := (mul_eq_zero.mp h.symm).resolve_right harea
    exact (mul_eq_zero.mp hDC).resolve_left (neg_ne_zero.mpr hC.ne')
  have hc : c1^2=c2^2 := by
    have hx : (s1*c2)^2=(c1*s2)^2 := by rw [sub_eq_zero.mp hD]
    linear_combination -hx+c2^2*hu1-c1^2*hu2
  have hs : s1^2=s2^2 := by linarith only [hc,hu1,hu2]
  exact ⟨he,by rw [hc,hs]⟩

end D5.S3.Quantum.FourierCircuit.Axial.KramersSameSignRotorRigidity
