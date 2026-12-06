/- GID: D5/S3/Quantum/Foundation/TwoFringeMomentDisk
   generality: G
   mirror-B: D5/B/S3/Quantum/Foundation/TwoFringeMomentDisk
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: [D5/S3/Quantum/Foundation/TrigonometricMomentGap]
   utility: none
   digest: Exact disk of the first two complex fringes in the original moment body. -/
import D5.S3.Quantum.Foundation.TrigonometricMomentGap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set Complex
namespace D5.S3.Quantum.Foundation.TwoFringeMomentDisk
open TrigonometricMomentGap

/-- The four calibrated quadratures in the coordinate order of the original moment body. -/
def quadratures (m n : ℂ) : Coordinates := ![m.re,m.im,n.re,n.im]

private def first (x : Coordinates) : ℂ := ⟨x 0,x 1⟩
private def second (x : Coordinates) : ℂ := ⟨x 2,x 3⟩

private theorem first_q (m n : ℂ) : first (quadratures m n) = m := rfl
private theorem second_q (m n : ℂ) : second (quadratures m n) = n := rfl

private theorem mix_q (a b : ℝ) (j k r s : ℂ) :
    a • quadratures j k + b • quadratures r s =
      quadratures (a*j+b*r) (a*k+b*s) := by
  funext i
  fin_cases i <;> simp [quadratures, Complex.add_re, Complex.add_im]

private theorem disk_mix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (j k r s : ℂ) (hj : ‖k-j^2‖ ≤ 1-‖j‖^2) (hr : ‖s-r^2‖ ≤ 1-‖r‖^2) :
    ‖(a*k+b*s) - (a*j+b*r)^2‖ ≤ 1-‖(a*j+b*r)‖^2 := by
  have hc : (b:ℂ) = 1-(a:ℂ) := by exact_mod_cast (show b = 1-a by linarith)
  have hid : (a*k+b*s)-(a*j+b*r)^2 =
      (a:ℂ)*(k-j^2)+(b:ℂ)*(s-r^2)+(a:ℂ)*b*(j-r)^2 := by rw [hc]; ring
  have htri := (norm_add_le ((a:ℂ)*(k-j^2)+(b:ℂ)*(s-r^2)) ((a:ℂ)*b*(j-r)^2)).trans
    (add_le_add_left (norm_add_le ((a:ℂ)*(k-j^2)) ((b:ℂ)*(s-r^2))) _)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb] at htri
  rw [hid]
  apply htri.trans
  calc
    _ ≤ a*(1-‖j‖^2)+b*(1-‖r‖^2)+a*b*‖j-r‖^2 := by
      grw [hj,hr]
    _ = _ := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      rw [show b = 1-a by linarith]
      ring

private theorem atom (z : ℂ) (hz : ‖z‖ = 1) : quadratures z (z^2) ∈ range momentCurve := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  refine ⟨z.arg, ?_⟩
  funext i
  fin_cases i <;> simp [momentCurve,quadratures, Real.cos_two_mul, Real.sin_two_mul,
    Complex.cos_arg hn, Complex.sin_arg, hz, pow_two] <;>
    nlinarith [show z.re*z.re+z.im*z.im=1 by
      have h := Complex.sq_norm z; rw [hz] at h
      simpa [Complex.normSq_apply] using h.symm]

private theorem moment_eq (t : ℝ) : momentCurve t =
    quadratures (Complex.exp (t*Complex.I)) ((Complex.exp (t*Complex.I))^2) := by
  funext i
  fin_cases i <;> simp [momentCurve,quadratures,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul,
    Real.sin_two_mul, pow_two] <;> nlinarith [Real.sin_sq_add_cos_sq t]

private theorem necessary (m n : ℂ) (h : quadratures m n ∈ body) :
    ‖n-m^2‖ ≤ 1-‖m‖^2 := by
  let K : Set Coordinates := {x | ‖second x-(first x)^2‖ ≤ 1-‖first x‖^2}
  have rep (x : Coordinates) : quadratures (first x) (second x) = x := by
    funext i; fin_cases i <;> rfl
  have hc : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change ‖second _-(first _)^2‖ ≤ 1-‖first _‖^2
    have hxy := mix_q a b (first x) (second x) (first y) (second y)
    rw [rep,rep] at hxy
    rw [hxy,first_q,second_q]
    exact disk_mix a b ha hb hab _ _ _ _ hx hy
  have hb : body ⊆ K := convexHull_min (by
    rintro _ ⟨t,rfl⟩
    rw [moment_eq]
    change ‖_ - _‖ ≤ _
    simp [first_q,second_q,Complex.norm_exp]) hc
  exact hb h

/-- A classical two-phase law realizing the measured first two moments. -/
def OnChord (m n : ℂ) : Prop := ∃ a b : ℂ, ∃ p : ℝ,
  ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧
  (p:ℂ)*a+(1-p:ℝ)*b=m ∧ (p:ℂ)*a^2+(1-p:ℝ)*b^2=n

private theorem chord_body (m n : ℂ) (h : OnChord m n) : quadratures m n ∈ body := by
  obtain ⟨a,b,p,ha,hb,h0,h1,hm,hn⟩ := h
  have ha' : quadratures a (a^2) ∈ body := subset_convexHull ℝ _ (atom a ha)
  have hb' : quadratures b (b^2) ∈ body := subset_convexHull ℝ _ (atom b hb)
  have hh := (convex_convexHull ℝ (range momentCurve)) ha' hb' h0 (sub_nonneg.mpr h1)
    (show p+(1-p)=1 by ring)
  rwa [mix_q,hm,hn] at hh

private theorem endpoint (m u : ℂ) (hm : ‖m‖ < 1) (hu : ‖u‖=1) :
    OnChord m (m^2+(1-‖m‖^2:ℝ)*u^2) := by
  let c := 1-‖m‖^2
  let k := m.re*u.re + m.im*u.im
  let d := Real.sqrt (k^2+c)
  have hc : 0<c := by dsimp [c]; nlinarith [norm_nonneg m]
  have hd2 : d^2=k^2+c := Real.sq_sqrt (by positivity)
  have hd : 0<d := by dsimp [d]; positivity
  have hab : |k| < d := (sq_lt_sq₀ (abs_nonneg k) hd.le).mp (by rw [sq_abs]; linarith)
  have hplus : 0 < d-k := by linarith [le_abs_self k]
  have hminus : 0 < d+k := by linarith [neg_le_abs k]
  let p := (d+k)/(2*d)
  have h0 : 0 ≤ p := by dsimp [p]; positivity
  have h1 : p ≤ 1 := by dsimp [p]; apply (div_le_one (by positivity)).2; linarith
  have hp : p*(2*d)=d+k := by dsimp [p]; field_simp
  have hmix : p*(d-k)+(1-p)*(-d-k)=0 := by nlinarith [hp]
  have hvar : p*(d-k)^2+(1-p)*(-d-k)^2=c := by
    nlinarith [congrArg (fun t : ℝ => t*k) hp]
  have hunit (t : ℝ) (ht : t^2+2*k*t=c) : ‖m+t*u‖=1 := by
    have hmu := Complex.sq_norm m
    have huu := Complex.sq_norm u
    rw [hu] at huu
    have H := Complex.sq_norm (m+t*u)
    simp only [Complex.normSq_apply, add_re, add_im, re_ofReal_mul, im_ofReal_mul] at hmu huu H
    dsimp [c,k] at ht
    nlinarith [congrArg (fun x : ℝ => x*t^2) huu, norm_nonneg (m+t*u)]
  have hmC : (p:ℂ)*(d-k:ℝ)+(1-p:ℝ)*(-d-k:ℝ)=0 := by exact_mod_cast hmix
  have hvC : (p:ℂ)*(d-k:ℝ)^2+(1-p:ℝ)*(-d-k:ℝ)^2=(c:ℂ) := by exact_mod_cast hvar
  refine ⟨m+(d-k:ℝ)*u,m+(-d-k:ℝ)*u,p,
    hunit _ (by nlinarith [hd2]),hunit _ (by nlinarith [hd2]),h0,h1,?_,?_⟩
  · push_cast at *
    linear_combination u*hmC
  · change _ = m^2 + (c:ℂ)*u^2
    push_cast at *
    linear_combination 2*m*u*hmC + u^2*hvC

private theorem unit_direction (v : ℂ) :
    ∃ u : ℂ, ‖u‖=1 ∧ (‖v‖:ℂ)*u^2=v := by
  by_cases hv : v=0
  · exact ⟨1,by simp,by simp [hv]⟩
  have hpos := norm_pos_iff.mpr hv
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (v/(‖v‖:ℂ)) (by decide : 0<2)
  have hn := congrArg norm hu
  rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,div_self hpos.ne'] at hn
  refine ⟨u,by nlinarith [norm_nonneg u],?_⟩
  rw [hu]; field_simp [show (‖v‖:ℂ) ≠ 0 by exact_mod_cast hpos.ne']

private theorem boundary_chord (m n : ℂ) (h : ‖n-m^2‖ = 1-‖m‖^2) : OnChord m n := by
  have hm : ‖m‖≤1 := by nlinarith [norm_nonneg (n-m^2),norm_nonneg m]
  rcases hm.eq_or_lt with he | hi
  · have hnm : n=m^2 := by apply sub_eq_zero.mp; apply norm_le_zero_iff.mp; simpa [he] using h.le
    exact ⟨m,m,1,he,he,by norm_num,by norm_num,by simp,by simp [hnm]⟩
  obtain ⟨u,hu,hv⟩ := unit_direction (n-m^2)
  have ht := endpoint m u hi hu
  have hn : m^2+(1-‖m‖^2:ℝ)*u^2=n := by rw [← h]; linear_combination hv
  rw [hn] at ht; exact ht


private theorem chord_boundary (m n : ℂ) (h : OnChord m n) : ‖n-m^2‖=1-‖m‖^2 := by
  obtain ⟨a,b,p,ha,hb,hp,hp1,rfl,rfl⟩ := h
  have hv : (p:ℂ)*a^2+(1-p:ℝ)*b^2-((p:ℂ)*a+(1-p:ℝ)*b)^2
      = (p:ℂ)*(1-p:ℝ)*(a-b)^2 := by push_cast; ring
  rw [hv,norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hp1)]
  have h := Complex.sq_norm a
  have h' := Complex.sq_norm b
  rw [ha] at h
  rw [hb] at h'
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
    re_ofReal_mul, im_ofReal_mul] at h h' ⊢
  linear_combination -p*h - (1-p)*h'

private theorem interior (m n z : ℂ) (hz : ‖z‖=1)
    (h : ‖n-m^2‖ < 1-‖m‖^2) : ∃ a : ℝ, ∃ j k : ℂ,
      0<a ∧ a<1 ∧ OnChord j k ∧ (a:ℂ)*z+(1-a:ℝ)*j=m ∧ (a:ℂ)*z^2+(1-a:ℝ)*k=n := by
  let F (a : ℝ) := ‖((1-a:ℝ):ℂ)*(n-a*z^2)-(m-a*z)^2‖ + ‖m-a*z‖^2-(1-a)^2
  have hf : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 < 0 := by simpa [F] using (show ‖n-m^2‖+‖m‖^2-1<0 by linarith)
  have hm : m ≠ z := by intro he; rw [he,hz] at h; nlinarith [norm_nonneg (n-z^2)]
  have h1 : 0 < F 1 := by
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hm)
    simp [F]; positivity
  obtain ⟨a,ha,hroot⟩ := intermediate_value_Ioo (zero_le_one' ℝ) hf.continuousOn ⟨h0,h1⟩
  let b := 1-a
  have hb : 0<b := sub_pos.mpr ha.2
  have hbc : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  let j := (m-(a:ℂ)*z)/(b:ℂ)
  let k := (n-(a:ℂ)*z^2)/(b:ℂ)
  have hj : (b:ℂ)*j=m-(a:ℂ)*z := by dsimp [j]; field_simp
  have hk : (b:ℂ)*k=n-(a:ℂ)*z^2 := by dsimp [k]; field_simp
  change ‖(b:ℂ)*(n-(a:ℂ)*z^2)-(m-(a:ℂ)*z)^2‖ + ‖m-(a:ℂ)*z‖^2-b^2=0 at hroot
  rw [← hk,← hj,show (b:ℂ)*((b:ℂ)*k)-((b:ℂ)*j)^2=(b:ℂ)^2*(k-j^2) by ring,
    norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at hroot
  have H : b^2 * (‖k-j^2‖+‖j‖^2-1)=0 := by nlinarith only [hroot]
  have H' := (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ hb.ne')
  exact ⟨a,j,k,ha.1,ha.2,boundary_chord _ _ (by linarith),by change (a:ℂ)*z+(b:ℂ)*j=m; rw [hj]; ring,
    by change (a:ℂ)*z^2+(b:ℂ)*k=n; rw [hk]; ring⟩

/-- Exact disk and two-phase boundary. Every strict interior pair has a three-phase law
with positive mass at any prescribed phase. -/
theorem disk_and_chord (m n : ℂ) :
    (quadratures m n ∈ body ↔ ‖n-m^2‖ ≤ 1-‖m‖^2) ∧
    (‖n-m^2‖ = 1-‖m‖^2 ↔ OnChord m n) ∧
    (‖n-m^2‖ < 1-‖m‖^2 → ∀ z : ℂ, ‖z‖=1 → ∃ a : ℝ, ∃ j k : ℂ,
      0<a ∧ a<1 ∧ OnChord j k ∧ (a:ℂ)*z+(1-a:ℝ)*j=m ∧ (a:ℂ)*z^2+(1-a:ℝ)*k=n) := by
  refine ⟨⟨necessary _ _,?_⟩,⟨boundary_chord _ _,chord_boundary _ _⟩,fun h z hz => interior _ _ z hz h⟩
  intro h
  rcases h.eq_or_lt with he | hi
  · exact chord_body _ _ (boundary_chord _ _ he)
  obtain ⟨a,j,k,ha,ha1,hc,hm,hn⟩ := interior _ _ 1 (by simp) hi
  have hz : quadratures 1 (1^2) ∈ body := subset_convexHull ℝ _ (atom 1 (by simp))
  have H := (convex_convexHull ℝ (range momentCurve)) hz (chord_body _ _ hc)
    ha.le (sub_nonneg.mpr ha1.le) (by ring : a+(1-a)=1)
  rwa [mix_q,hm,hn] at H

end D5.S3.Quantum.Foundation.TwoFringeMomentDisk
