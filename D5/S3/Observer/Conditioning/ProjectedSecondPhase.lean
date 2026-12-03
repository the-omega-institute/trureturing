/- GID: D5/S3/Observer/Conditioning/ProjectedSecondPhase
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/ProjectedSecondPhase
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Given an interior circular mean, a single real projection of its second phase moment has an exact attainable interval, and every value in the interval is realized by two unit phases. -/
import D5.S3.Observer.Conditioning.PhaseChordReconstruction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Observer.Conditioning.ProjectedSecondPhase
open D5.S3.Observer.Conditioning.PhaseChordReconstruction

private lemma squares (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by
  simpa only [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq z

private lemma choose_axis (S : ℂ) (y : ℝ) (bound : |y| ≤ ‖S‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (S*u^2).re = y := by
  by_cases hz : S=0
  · subst S
    have hy : y=0 := abs_nonpos_iff.mp (by simpa using bound)
    exact ⟨1,by simp,by simp [hy]⟩
  let z : ℂ := ⟨y,Real.sqrt (‖S‖^2-y^2)⟩
  have rem : 0 ≤ ‖S‖^2-y^2 := by
    nlinarith [sq_nonneg ‖S‖,sq_nonneg y,sq_abs y,
      mul_nonneg (sub_nonneg.mpr bound) (add_nonneg (norm_nonneg S) (abs_nonneg y))]
  have normz : ‖z‖=‖S‖ := by
    have eq := squares z
    change y^2+(Real.sqrt (‖S‖^2-y^2))^2=‖z‖^2 at eq
    rw [Real.sq_sqrt rem] at eq
    nlinarith [norm_nonneg z,norm_nonneg S]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (z/S) (by decide : 0<2)
  have unit : ‖u‖^2=1 := by rw [← norm_pow,hu,norm_div,normz,div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨u,by nlinarith [norm_nonneg u],?_⟩
  rw [hu,mul_div_cancel₀ _ hz]

private lemma boundary_norm (z w : ℂ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ‖(p:ℂ)*z^2+(1-(p:ℂ))*w^2-((p:ℂ)*z+(1-(p:ℂ))*w)^2‖ =
      1-‖(p:ℂ)*z+(1-(p:ℂ))*w‖^2 := by
  have product : (p:ℂ)*z^2+(1-(p:ℂ))*w^2-((p:ℂ)*z+(1-(p:ℂ))*w)^2 =
      (p:ℂ)*(1-(p:ℂ))*(z-w)^2 := by ring
  rw [product, norm_mul, norm_mul, norm_pow]
  rw [show (1:ℂ)-(p:ℂ)=((1-p:ℝ):ℂ) by push_cast; rfl]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp')]
  rw [← squares, ← squares]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  have zunit := squares z
  have wunit := squares w
  rw [hz,one_pow] at zunit
  rw [hw,one_pow] at wunit
  linear_combination p*zunit + (1-p)*wunit

/-- A two-angle law with interior mean m realizes precisely the closed interval of projected
second moments centered at Re(S m²) with radius ‖S‖(1−‖m‖²). -/
theorem projected_iff (m S : ℂ) (hm : ‖m‖<1) (y : ℝ) :
    (∃ (z w : ℂ) (p : ℝ), ‖z‖=1 ∧ ‖w‖=1 ∧ 0<p ∧ p<1 ∧
      (p:ℂ)*z+(1-(p:ℂ))*w=m ∧ (S*((p:ℂ)*z^2+(1-(p:ℂ))*w^2)).re=y) ↔
      |y-(S*m^2).re| ≤ ‖S‖*(1-‖m‖^2) := by
  let D := 1-‖m‖^2
  have hD : 0<D := by dsimp [D]; nlinarith [norm_nonneg m]
  constructor
  · rintro ⟨z,w,p,hz,hw,hp,hp',mean,second⟩
    let q := (p:ℂ)*z^2+(1-(p:ℂ))*w^2
    have gap : ‖q-m^2‖=D := by
      rw [← mean]; dsimp [q,D]; rw [← mean]; exact boundary_norm z w p hp.le hp'.le hz hw
    change (S*q).re=y at second
    rw [← second, ← Complex.sub_re, ← mul_sub]
    calc |(S*(q-m^2)).re| ≤ ‖S*(q-m^2)‖ := Complex.abs_re_le_norm _
         _ = _ := by rw [norm_mul,gap]
  · intro bound
    have byD : |(y-(S*m^2).re)/D| ≤ ‖S‖ := by
      rw [abs_div,abs_of_pos hD]
      exact (div_le_iff₀ hD).mpr bound
    obtain ⟨u,hu,angle⟩ := choose_axis S _ byD
    let k := m.re*u.re+m.im*u.im
    let h := halfSpan m.re m.im u.re u.im
    let a := -k-h
    let b := -k+h
    let p := b/(b-a)
    have inside : m.re^2+m.im^2<1 := by rw [squares]; nlinarith [norm_nonneg m]
    have unit : u.re^2+u.im^2=1 := by rw [squares,hu,one_pow]
    have data : prescribed m.re m.im u.re u.im a b p := ⟨rfl,rfl,rfl⟩
    obtain ⟨iff,variance⟩ := chord_law_iff m.re m.im u.re u.im inside unit a b p
    obtain ⟨_,_,hp,hp',left,right,balanced⟩ := iff.mpr data
    have var := variance data
    rw [squares] at var
    have endpt (t : ℝ) (on : onCircle m.re m.im u.re u.im t) : ‖m+(t:ℂ)*u‖=1 := by
      change (m.re+t*u.re)^2+(m.im+t*u.im)^2=1 at on
      have squares' := squares (m+(t:ℂ)*u)
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul,sub_zero,add_zero,on] at squares'
      nlinarith [norm_nonneg (m+(t:ℂ)*u)]
    have meanC : (p:ℂ)*a+(1-(p:ℂ))*b=0 := by exact_mod_cast balanced
    have varC : (p:ℂ)*(a:ℂ)^2+(1-(p:ℂ))*(b:ℂ)^2=(D:ℂ) := by exact_mod_cast var
    refine ⟨m+(a:ℂ)*u,m+(b:ℂ)*u,p,endpt a left,endpt b right,hp,hp',?_,?_⟩
    · linear_combination u * meanC
    · have moment : (p:ℂ)*(m+(a:ℂ)*u)^2+(1-(p:ℂ))*(m+(b:ℂ)*u)^2 =
          m^2+(D:ℂ)*u^2 := by linear_combination 2*m*u*meanC+u^2*varC
      rw [moment, mul_add, show S*((D:ℂ)*u^2)=(D:ℂ)*(S*u^2) by ring,
        Complex.add_re]
      have expand : ((D:ℂ)*(S*u^2)).re = D*(S*u^2).re := by
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      rw [expand]
      linarith [(eq_div_iff hD.ne').mp angle]

end D5.S3.Observer.Conditioning.ProjectedSecondPhase
