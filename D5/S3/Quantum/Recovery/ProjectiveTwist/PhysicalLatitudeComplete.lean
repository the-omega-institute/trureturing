/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete
   mirror-E: none(waiver:fixed-source-latitude-chart)
   anchors: []
   utility: none
   digest: Exclusion on the original four-source latitude strip for every normalized two-spinor companion. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Quadratic
abbrev F := Fin 4
abbrev Mat := F → F → ℂ
def gramTest (C : Mat) (z : F → ℂ) : ℂ :=
  ∑ i:F, ∑ j:F, (starRingEnd ℂ) (z i) * C i j * z j
def Positive (C : Mat) : Prop := ∀ z, 0 ≤ (gramTest C z).re
def Hermitian (C : Mat) : Prop := ∀ i j, C j i = (starRingEnd ℂ) (C i j)
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Quadratic

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Residual
abbrev F := Fin 4
abbrev Mat := F → F → ℂ
noncomputable def root : F → ℂ := ![1,Complex.I,-1,-Complex.I]
noncomputable def mode (k : F) (i : F) : ℂ := root (k*i)
noncomputable def sourceGram (b : ℝ) : Mat :=
  fun i j => (1-b:ℝ) + (b:ℂ) * mode 1 i * (starRingEnd ℂ) (mode 1 j)

private def den (b : ℝ) := 2*b^3+2*b^2-3*b+1
private def xn (b : ℝ) := -4*b^3+12*b^2-10*b+3
private def zn (b : ℝ) := -16*b^4+16*b^3+2*b^2-4*b+1
private def optN (b : ℝ) := -(32*b^6-96*b^5+148*b^4-136*b^3+68*b^2-16*b+1)
private def sc (b : ℝ) := (1-b)*den b
private def yN (b : ℝ) := (1-2*b)^2*(1+2*b-2*b^2)
private def pN (b : ℝ) := 2*(1-b)*xn b
private def lN (b : ℝ) := (1-b)^2*((1-2*b)^2+2*b^2)
private def mN (b : ℝ) := (1-2*b)^3
theorem sc_pos (b : ℝ) (h0 : 419/2000≤b) (h1 : b≤3/14) : 0<sc b := by
  let u := (14000*b-2933)/67
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤1-u := by dsimp [u]; linarith
  have e : sc b = ((3020788335279:ℝ)/8000000000000)*u^0*(1-u)^4 + ((3001850689:ℝ)/2000000000)*u^1*(1-u)^3 + ((219254149:ℝ)/98000000)*u^2*(1-u)^2 + ((63549:ℝ)/42875)*u^3*(1-u)^1 + ((7073:ℝ)/19208)*u^4*(1-u)^0 := by dsimp [sc,den,u]; ring
  have h : 0 ≤ ((3020788335279:ℝ)/8000000000000)*u^0*(1-u)^4 + ((3001850689:ℝ)/2000000000)*u^1*(1-u)^3 + ((219254149:ℝ)/98000000)*u^2*(1-u)^2 + ((63549:ℝ)/42875)*u^3*(1-u)^1 + ((7073:ℝ)/19208)*u^4*(1-u)^0 := by positivity
  have hpos : 0 ≤ ((179912793004879:ℝ)/19208000000000000)*u^0*(1-u)^4 + ((134443504289:ℝ)/4802000000000)*u^1*(1-u)^3 + ((133953301:ℝ)/4802000000)*u^2*(1-u)^2 + ((5561:ℝ)/600250)*u^3*(1-u)^1 + 0*u^4*(1-u)^0 := by positivity
  have hcomb : (((3020788335279:ℝ)/8000000000000)*u^0*(1-u)^4 + ((3001850689:ℝ)/2000000000)*u^1*(1-u)^3 + ((219254149:ℝ)/98000000)*u^2*(1-u)^2 + ((63549:ℝ)/42875)*u^3*(1-u)^1 + ((7073:ℝ)/19208)*u^4*(1-u)^0)=(((179912793004879:ℝ)/19208000000000000)*u^0*(1-u)^4 + ((134443504289:ℝ)/4802000000000)*u^1*(1-u)^3 + ((133953301:ℝ)/4802000000)*u^2*(1-u)^2 + ((5561:ℝ)/600250)*u^3*(1-u)^1 + 0*u^4*(1-u)^0)+((7073:ℝ)/19208) := by ring
  linarith
theorem m_at_least_half (b : ℝ) (h0 : 419/2000≤b) (h1 : b≤3/14) : sc b≤2*mN b := by
  let u := (14000*b-2933)/67
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤1-u := by dsimp [u]; linarith
  have e : 2*mN b-sc b = ((117178720721:ℝ)/8000000000000)*u^0*(1-u)^4 + ((3893803:ℝ)/80000000)*u^1*(1-u)^3 + ((5718347:ℝ)/98000000)*u^2*(1-u)^2 + ((251:ℝ)/8575)*u^3*(1-u)^1 + ((95:ℝ)/19208)*u^4*(1-u)^0 := by dsimp [mN,sc,den,u]; ring
  have h : 0 ≤ ((117178720721:ℝ)/8000000000000)*u^0*(1-u)^4 + ((3893803:ℝ)/80000000)*u^1*(1-u)^3 + ((5718347:ℝ)/98000000)*u^2*(1-u)^2 + ((251:ℝ)/8575)*u^3*(1-u)^1 + ((95:ℝ)/19208)*u^4*(1-u)^0 := by positivity
  linarith only [e,h]
theorem l_at_least_half (b : ℝ) (h0 : 419/2000≤b) (h1 : b≤3/14) : sc b≤2*lN b := by
  let u := (14000*b-2933)/67
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤1-u := by dsimp [u]; linarith
  have e : 2*lN b-sc b = ((1231879765047:ℝ)/8000000000000)*u^0*(1-u)^4 + ((244033741:ℝ)/400000000)*u^1*(1-u)^3 + ((88840883:ℝ)/98000000)*u^2*(1-u)^2 + ((25672:ℝ)/42875)*u^3*(1-u)^1 + ((407:ℝ)/2744)*u^4*(1-u)^0 := by dsimp [lN,sc,den,u]; ring
  have h : 0 ≤ ((1231879765047:ℝ)/8000000000000)*u^0*(1-u)^4 + ((244033741:ℝ)/400000000)*u^1*(1-u)^3 + ((88840883:ℝ)/98000000)*u^2*(1-u)^2 + ((25672:ℝ)/42875)*u^3*(1-u)^1 + ((407:ℝ)/2744)*u^4*(1-u)^0 := by positivity
  linarith only [e,h]
theorem p_at_least (b : ℝ) (h0 : 419/2000≤b) (h1 : b≤3/14) : 24*sc b≤25*pN b := by
  let u := (14000*b-2933)/67
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤1-u := by dsimp [u]; linarith
  have e : 25*pN b-24*sc b = ((92142349806351:ℝ)/2000000000000)*u^0*(1-u)^4 + ((640983229837:ℝ)/3500000000)*u^1*(1-u)^3 + ((6688489531:ℝ)/24500000)*u^2*(1-u)^2 + ((62038267:ℝ)/343000)*u^3*(1-u)^1 + ((215787:ℝ)/4802)*u^4*(1-u)^0 := by dsimp [pN,xn,sc,den,u]; ring
  have h : 0 ≤ ((92142349806351:ℝ)/2000000000000)*u^0*(1-u)^4 + ((640983229837:ℝ)/3500000000)*u^1*(1-u)^3 + ((6688489531:ℝ)/24500000)*u^2*(1-u)^2 + ((62038267:ℝ)/343000)*u^3*(1-u)^1 + ((215787:ℝ)/4802)*u^4*(1-u)^0 := by positivity
  linarith only [e,h]
theorem y_at_least (b : ℝ) (h0 : 419/2000≤b) (h1 : b≤3/14) : 24*sc b≤25*yN b := by
  let u := (14000*b-2933)/67
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤1-u := by dsimp [u]; linarith
  have e : 25*yN b-24*sc b = ((4343659270301:ℝ)/2000000000000)*u^0*(1-u)^4 + ((2147838533:ℝ)/250000000)*u^1*(1-u)^3 + ((1248690699:ℝ)/98000000)*u^2*(1-u)^2 + ((720023:ℝ)/85750)*u^3*(1-u)^1 + ((4981:ℝ)/2401)*u^4*(1-u)^0 := by dsimp [yN,sc,den,u]; ring
  have h : 0 ≤ ((4343659270301:ℝ)/2000000000000)*u^0*(1-u)^4 + ((2147838533:ℝ)/250000000)*u^1*(1-u)^3 + ((1248690699:ℝ)/98000000)*u^2*(1-u)^2 + ((720023:ℝ)/85750)*u^3*(1-u)^1 + ((4981:ℝ)/2401)*u^4*(1-u)^0 := by positivity
  linarith only [e,h]
theorem z_at_least (b : ℝ) (h0 : 419/2000≤b) (h1 : b≤3/14) : 24*sc b≤25*zn b := by
  let u := (14000*b-2933)/67
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤1-u := by dsimp [u]; linarith
  have e : 25*zn b-24*sc b = ((44804413069:ℝ)/500000000000)*u^0*(1-u)^4 + ((1361585037:ℝ)/3500000000)*u^1*(1-u)^3 + ((61882249:ℝ)/98000000)*u^2*(1-u)^2 + ((155817:ℝ)/343000)*u^3*(1-u)^1 + ((587:ℝ)/4802)*u^4*(1-u)^0 := by dsimp [zn,sc,den,u]; ring
  have h : 0 ≤ ((44804413069:ℝ)/500000000000)*u^0*(1-u)^4 + ((1361585037:ℝ)/3500000000)*u^1*(1-u)^3 + ((61882249:ℝ)/98000000)*u^2*(1-u)^2 + ((155817:ℝ)/343000)*u^3*(1-u)^1 + ((587:ℝ)/4802)*u^4*(1-u)^0 := by positivity
  linarith only [e,h]
theorem opt_lb (b : ℝ) (h0 : 419/2000≤b) (h1 : b≤3/14) : 244*sc b≤250*optN b := by
  let u := (14000*b-2933)/67
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤1-u := by dsimp [u]; linarith
  have e : 250*optN b-244*sc b = ((769437681934519:ℝ)/8000000000000000)*u^0*(1-u)^6 + ((3867276607577:ℝ)/1000000000000)*u^1*(1-u)^5 + ((871751234405097:ℝ)/49000000000000)*u^2*(1-u)^4 + ((5902268626553:ℝ)/171500000000)*u^3*(1-u)^3 + ((10123724691:ℝ)/300125000)*u^4*(1-u)^2 + ((4988308:ℝ)/300125)*u^5*(1-u)^1 + ((386464:ℝ)/117649)*u^6*(1-u)^0 := by dsimp [optN,sc,den,u]; ring
  have h : 0 ≤ ((769437681934519:ℝ)/8000000000000000)*u^0*(1-u)^6 + ((3867276607577:ℝ)/1000000000000)*u^1*(1-u)^5 + ((871751234405097:ℝ)/49000000000000)*u^2*(1-u)^4 + ((5902268626553:ℝ)/171500000000)*u^3*(1-u)^3 + ((10123724691:ℝ)/300125000)*u^4*(1-u)^2 + ((4988308:ℝ)/300125)*u^5*(1-u)^1 + ((386464:ℝ)/117649)*u^6*(1-u)^0 := by positivity
  linarith only [e,h]

local notation "cc" => starRingEnd ℂ

noncomputable def fv (v : F → ℂ) (i : F) : ℂ :=
  (1/2 : ℂ) * ∑ j : F, cc (mode i j) * v j

noncomputable def lf (A : Mat) (i j : F) : ℂ := fv (fun k => A k j) i
noncomputable def rf (A : Mat) (i j : F) : ℂ := cc (fv (fun k => cc (A i k)) j)
noncomputable def ft (A : Mat) : Mat := rf (lf A)
noncomputable def frobSq (A : Mat) : ℝ := ∑ i:F, ∑ j:F, ‖A i j‖^2

theorem vector_fourier_parseval (v : F → ℂ) :
    (∑ i:F, ‖fv v i‖^2)=(∑ i:F, ‖v i‖^2) := by
  simp only [fv,Fin.sum_univ_four,mode,root,Complex.sq_norm]
  norm_num [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im, Complex.div_re,Complex.div_im]
  ring

theorem left_fourier_parseval (A : Mat) : frobSq (lf A) = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  calc
    _ = ∑ j:F, ∑ i:F, ‖A i j‖^2 := by
      apply Finset.sum_congr rfl
      intro j _
      exact vector_fourier_parseval (fun i=>A i j)
    _ = _ := Finset.sum_comm

theorem right_fourier_parseval (A : Mat) : frobSq (rf A) = frobSq A := by
  unfold frobSq
  apply Finset.sum_congr rfl
  intro i _
  simp only [rf,Complex.norm_conj]
  have h := vector_fourier_parseval (fun j=>cc (A i j))
  simpa only [Complex.norm_conj] using h

theorem actual_fourier_parseval (A : Mat) : frobSq (ft A) = frobSq A := by
  rw [ft,right_fourier_parseval,left_fourier_parseval]

theorem source_abs_lower (b : ℝ) (h₀ : 0≤b) (h₁ : b≤3/14) (i j : F) :
    4/7 ≤ ‖sourceGram b i j‖ := by
  have hm (i : F) : ‖mode 1 i‖=1 := by
    fin_cases i <;> norm_num [mode,root,Complex.sq_norm,Complex.norm_def]
  have h := norm_sub_norm_le (((1-b:ℝ):ℂ)) (-((b:ℂ)*mode 1 i*cc (mode 1 j)))
  have ha : ‖((1-b:ℝ):ℂ)‖ = 1-b := Complex.norm_of_nonneg (by linarith)
  have hb : ‖(b:ℂ)*mode 1 i*cc (mode 1 j)‖=b := by
    rw [Complex.norm_mul,Complex.norm_mul]
    change ‖(b:ℂ)‖*‖mode 1 i‖*‖conj (mode 1 j)‖=b
    simp only [hm,Complex.norm_conj,mul_one,Complex.norm_of_nonneg h₀]
  rw [ha,norm_neg,hb,sub_neg_eq_add] at h
  change 1-b-b ≤ ‖sourceGram b i j‖ at h
  linarith

theorem actual_schur_inverse_bound (b : ℝ) (h₀ : 0≤b) (h₁ : b≤3/14)
    (D E : Mat) (he : ∀ i j, E i j = 2*sourceGram b i j ^ 2 * D i j) :
    frobSq D ≤ (2401/1024) * frobSq E := by
  have hpoint (i j : F) : ‖D i j‖^2 ≤ (2401/1024:ℝ)*‖E i j‖^2 := by
    rw [he,Complex.norm_mul,Complex.norm_mul,Complex.norm_two]
    rw [show sourceGram b i j ^ 2 = sourceGram b i j * sourceGram b i j by ring,Complex.norm_mul]
    rw [← sq ‖sourceGram b i j‖]
    have h := source_abs_lower b h₀ h₁ i j
    have hs : (16/49:ℝ) ≤ ‖sourceGram b i j‖^2 :=
      calc
        _ = (4/7:ℝ)^2 := by norm_num
        _ ≤ _ := (sq_le_sq₀ (by norm_num : (0:ℝ)≤4/7) (norm_nonneg _)).2 h
    have hq := (sq_le_sq₀ (show (0:ℝ)≤2*(16/49) by norm_num)
      (show 0≤2*‖sourceGram b i j‖^2 by positivity)).2 (by linarith)
    have hh := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖D i j‖)
    rw [mul_pow]
    nlinarith
  unfold frobSq
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hpoint i j))

local notation "cc" => starRingEnd ℂ

theorem corrected_frob_debt (M : Mat) (s d : ℝ) (p : F → ℝ)
    (hd : 0≤d) (hp : ∀ i, 0≤p i) (hdiag : ∀ i, M i i=(p i:ℂ))
    (hcap : ∀ i j, i≠j → ‖M i j‖^2≤p i*p j)
    (htr : ∑ i:F, p i=4*(s+d)) :
    frobSq (fun i j => M i j- (if i=1 ∧ j=1 then ((4*s:ℝ):ℂ) else 0) -
      (if i=0 ∧ j=0 then ((4*d:ℝ):ℂ) else 0)) ≤
      32*d^2+8*s*(p 0+p 2+p 3) := by
  let E : Mat := fun i j => M i j - (if i=1 ∧ j=1 then ((4*s:ℝ):ℂ) else 0) -
      (if i=0 ∧ j=0 then ((4*d:ℝ):ℂ) else 0)
  let extra : F → ℝ := fun i => if i=1 then (p i-4*s)^2-(p i)^2 else
      if i=0 then (p i-4*d)^2-(p i)^2 else 0
  have hE (i j : F) : ‖E i j‖^2 ≤ p i*p j + (if i=j then extra i else 0) := by
    by_cases hij : i=j
    · subst j
      by_cases h1 : i=1
      · subst i
        simp only [E,extra,hdiag, true_and, and_true, ite_true]
        norm_num
        rw [show (4:ℂ)*(s:ℂ)=((4*s:ℝ):ℂ) by push_cast; rfl, ←Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs,sq_abs]
        ring_nf
        rfl
      · by_cases h0 : i=0
        · subst i
          norm_num [E,extra,hdiag]
          rw [show (4:ℂ)*(d:ℂ)=((4*d:ℝ):ℂ) by push_cast; rfl, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
          ring_nf
          rfl
        · simp [E,extra,hdiag,h1,h0,Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two]
    · have h0 : ¬(i=0∧j=0) := by rintro ⟨ha,hb⟩; exact hij (ha.trans hb.symm)
      have h1 : ¬(i=1∧j=1) := by rintro ⟨ha,hb⟩; exact hij (ha.trans hb.symm)
      simpa [E,extra,hij,h0,h1] using hcap i j hij
  have hsum : frobSq E ≤ ∑ i:F, ∑ j:F, (p i*p j + (if i=j then extra i else 0)) :=
    Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hE i j))
  have hsplit : (∑ i:F, ∑ j:F, (p i*p j + (if i=j then extra i else 0))) =
      (∑ i:F,p i)^2 + ∑ i:F, extra i := by
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [pow_two, Finset.sum_mul_sum]
  have htrace := htr
  simp only [Fin.sum_univ_four] at htrace
  rw [hsplit,htr] at hsum
  have he : (∑ i:F, extra i)=(p 1-4*s)^2-(p 1)^2+(p 0-4*d)^2-(p 0)^2 := by
    norm_num [Fin.sum_univ_four,extra]
    ring
  rw [he] at hsum
  change frobSq E ≤ _
  have hcross := mul_nonneg hd (hp 0)
  have heq : p 1 = 4*(s+d)-(p 0+p 2+p 3) := by linarith
  rw [heq] at hsum
  apply hsum.trans
  calc
    _ = 32*d^2+8*s*(p 0+p 2+p 3)-8*d*p 0 := by ring
    _ ≤ _ := by nlinarith

theorem strip_numeric (d s ell : ℝ) (h0 : 0≤d) (hd : d≤3/500)
    (hs : s≤1/4) (he : 0≤ell) (he' : ell≤8*d) :
    (2401/1024)*(32*d^2+8*s*ell) < (12/25)^2 := by
  have h1 := mul_le_mul_of_nonneg_right hd h0
  have h2 := mul_le_mul_of_nonneg_right hs he
  nlinarith


noncomputable def threshold (b : ℝ) : ℝ := optN b/(4*sc b)

/-- An actual calibrated Fourier residual in this strip cannot simultaneously
satisfy its diagonal dual identity and a three-positive-mode rank gap. This
uses the original (not twirled) matrix E and Schur correction. -/
theorem original_residual_excludes_strip
    (b t : ℝ) (hb0 : 419/2000≤b) (hb1 : b≤3/14)
    (D E M : Mat) (p : F → ℝ) (r : ℝ)
    (hp : ∀ i, 0≤p i) (hr : 0≤r)
    (hdual : 4*(t-threshold b)*sc b =
          sc b * p 0 + lN b*p 2 + mN b*p 3 + r)
    (hdiag : ∀ i, M i i=(p i:ℂ))
    (hcap : ∀ i j, i≠j → ‖M i j‖^2≤p i*p j)
    (htr : ∑ i:F, p i=4*t)
    (hE : ∀ i j, E i j=2*sourceGram b i j ^2*D i j)
    (hft : ft E = fun i j => M i j -
      (if i=1 ∧ j=1 then ((4*threshold b:ℝ):ℂ) else 0) -
      (if i=0 ∧ j=0 then ((4*(t-threshold b):ℝ):ℂ) else 0))
    (hker : (12/25)^2≤frobSq D) :
    1/4<t := by
  let s := threshold b
  let d := t-s
  let ell := p 0+p 2+p 3
  have hsc := sc_pos b hb0 hb1
  have hscale : (sc b/2)*ell ≤ 4*d*sc b := by
    have h₂ := mul_le_mul_of_nonneg_right (l_at_least_half b hb0 hb1) (hp 2)
    have h₃ := mul_le_mul_of_nonneg_right (m_at_least_half b hb0 hb1) (hp 3)
    have h₀ := mul_nonneg hsc.le (hp 0)
    unfold ell d s
    linarith [hdual]
  have hell : 0≤ell := by unfold ell; linarith [hp 0,hp 2,hp 3]
  have hle : ell≤8*d := by
    apply le_of_mul_le_mul_right _ hsc
    linarith
  have hd : 0≤d := by linarith
  have hbound : 61/250≤s := by
    unfold s threshold
    apply (le_div_iff₀ (by positivity : 0<4*sc b)).2
    linarith [opt_lb b hb0 hb1]
  have heq : s+d=t := by unfold d; ring
  by_contra! ht
  have hds : d≤3/500 := by linarith
  have hs : s≤1/4 := by linarith
  have hc := corrected_frob_debt M s d p hd hp hdiag hcap (by rw [heq]; exact htr)
  have hf : frobSq E ≤ 32*d^2+8*s*ell := by
    rw [← actual_fourier_parseval E, hft]
    exact hc
  have hboundE := actual_schur_inverse_bound b (by linarith) hb1 D E hE
  have hclose := mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤2401/1024)
  have hstrict := strip_numeric d s ell hd hds hs hell hle
  linarith

end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Residual

open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Dual
abbrev F := Fin 4
abbrev Mat := F → F → ℂ
noncomputable def root : F → ℂ := ![1,Complex.I,-1,-Complex.I]
noncomputable def mode (k i : F) : ℂ := root (k*i)
noncomputable def source (b : ℝ) (i j : F) : ℂ :=
  (1-b:ℝ) + (b:ℂ)*mode 1 i*conj (mode 1 j)
noncomputable def calibrated (b t : ℝ) (C : Mat) (i j : F) : ℂ :=
  2*source b i j^2*C i j - (if i=j then 1 else 0) - ((1-t:ℝ):ℂ)
noncomputable def diagReadout (C : Mat) (k : F) : ℝ :=
  (∑ i:F, ∑ j:F, conj (mode k i)*C i j*mode k j).re / 4
noncomputable def weight (C : Mat) (k : F) : ℝ := diagReadout C k / 4
noncomputable def v (b : ℝ) (x : F → ℝ) (k : F) : ℝ :=
   (1-b)^2*x k + 2*(1-b)*b*x (k-1) + b^2*x (k-2)
def sc (b : ℝ) : ℝ := (1-b)*(2*b^3+2*b^2-3*b+1)
def ll (b : ℝ) : ℝ := (1-b)^2*((1-2*b)^2+2*b^2)
def mm (b : ℝ) : ℝ := (1-2*b)^3
def nn (b : ℝ) : ℝ := (1-2*b)^2*(2*b^2-2*b+1)^2
def opt (b : ℝ) : ℝ := -(32*b^6-96*b^5+148*b^4-136*b^3+68*b^2-16*b+1)
noncomputable def threshold (b : ℝ) : ℝ := opt b/(4*sc b)

set_option maxHeartbeats 2000000 in
theorem literal_calibrated_diagonal (b t : ℝ) (C : Mat) (k : F) :
    diagReadout (calibrated b t C) k =
       8*v b (weight C) k - 1 - (if k=0 then 4*(1-t) else 0) := by
  fin_cases k <;>
    norm_num [diagReadout, calibrated, source, root, mode, v, weight, Fin.sum_univ_four,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.conj_re,Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,pow_two] <;> ring

set_option maxHeartbeats 2000000 in
theorem literal_trace (C : Mat) :
    (∑ k:F, diagReadout C k) = ∑ i:F,(C i i).re := by
  norm_num [diagReadout, root, mode, Fin.sum_univ_four,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im] <;> ring

theorem actual_dual_scaled (b t : ℝ) (C : Mat) (hunit : ∀ i, C i i=1) :
    4*t*sc b-opt b = sc b*diagReadout (calibrated b t C) 0 +
      ll b*diagReadout (calibrated b t C) 2 + mm b*diagReadout (calibrated b t C) 3 +
      8*nn b*weight C 1 := by
  have hb : ∑ i:F, diagReadout C i = 4 := by
    rw [literal_trace]; simp [hunit]
  have hsum : (∑ i:F, weight C i)=1 := by
    unfold weight
    simp only [Fin.sum_univ_four] at hb ⊢
    linarith
  rw [literal_calibrated_diagonal, literal_calibrated_diagonal, literal_calibrated_diagonal]
  simp only [Fin.sum_univ_four] at hsum
  unfold sc opt ll mm nn v
  simp only [show (0-1:F)=3 by decide,show (0-2:F)=2 by decide,
    show (2-1:F)=1 by decide,show (2-2:F)=0 by decide,
    show (3-1:F)=2 by decide,show (3-2:F)=1 by decide,
    show (2:F)≠0 by decide,show (3:F)≠0 by decide, ↓reduceIte]
  linear_combination (-8*(1-b)^2*(4*b^4-4*b^3+6*b^2-4*b+1))*hsum

noncomputable def debt (b : ℝ) (C : Mat) : ℝ := 8*nn b*weight C 1
theorem actual_dual_readout (b t : ℝ) (C : Mat) (hunit : ∀ i,C i i=1)
    (hp : 0 ≤ diagReadout C 1) (hsc : 0 < sc b) :
    0≤debt b C ∧
    4*(t-threshold b)*sc b = sc b*diagReadout (calibrated b t C) 0 +
      ll b*diagReadout (calibrated b t C) 2 + mm b*diagReadout (calibrated b t C) 3 + debt b C := by
  have hx : 0≤weight C 1 := div_nonneg hp (by norm_num)
  refine ⟨?_,?_⟩
  · unfold debt nn
    positivity
  · unfold threshold debt
    have hs : sc b ≠ 0 := ne_of_gt hsc
    have hcancel : 4*(t-opt b/(4*sc b))*sc b = 4*t*sc b-opt b := by field_simp
    rw [hcancel,actual_dual_scaled b t C hunit]

noncomputable def fv (z : F → ℂ) (i : F) : ℂ :=
  (1/2 : ℂ) * ∑ j:F, conj (mode i j)*z j
noncomputable def lf (C : Mat) (i j : F) : ℂ := fv (fun k=> C k j) i
noncomputable def forward (C : Mat) (i j : F) : ℂ :=
  conj (fv (fun k=>conj (lf C i k)) j)
noncomputable def direct (C : Mat) (i j : F) : ℂ :=
  (1/4 : ℂ) * ∑ k:F,∑ l:F,conj (mode i k)*C k l*mode j l
theorem actual_transform (C : Mat) (i j : F) :
    forward C i j = direct C i j := by
  simp only [forward,fv,lf,direct, map_mul,map_sum, starRingEnd_self_apply]
  simp only [Fin.sum_univ_four]
  rw [show conj (1/2:ℂ) = (1/2:ℂ) by norm_num [Complex.conj_ofNat]]
  ring
theorem actual_diag_identification (C : Mat) (i : F) :
    (forward C i i).re=diagReadout C i := by
  rw [actual_transform]
  simp only [direct,diagReadout]
  rw [show (1/4:ℂ)=((1/4:ℝ):ℂ) by norm_num,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

def pp (b : ℝ) := 2*(1-b)*(-4*b^3+12*b^2-10*b+3)
def yy (b : ℝ) := (1-2*b)^2*(1+2*b-2*b^2)
def zz (b : ℝ) := -16*b^4+16*b^3+2*b^2-4*b+1
noncomputable def ref (b : ℝ) (i j : F) : ℂ :=
  ((pp b:ℝ):ℂ)/(8*(sc b:ℂ)) +
  ((yy b:ℝ):ℂ)/(8*(sc b:ℂ))*mode 2 i*conj (mode 2 j) +
  ((zz b:ℝ):ℂ)/(8*(sc b:ℂ))*mode 3 i*conj (mode 3 j)
set_option maxHeartbeats 3000000 in
theorem literal_reference_calibration (b : ℝ) (h : sc b ≠ 0) (i j : F) :
    calibrated b (threshold b) (ref b) i j =
      (threshold b:ℂ)*mode 1 i*conj (mode 1 j) := by
  fin_cases i <;> fin_cases j <;>
  norm_num [calibrated,source,ref,threshold,root,mode,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one] <;>
  have h' : (sc b:ℂ) ≠ 0 := by exact_mod_cast h
  all_goals field_simp [h'] <;> push_cast <;> simp only [pp,yy,zz,opt,sc] <;> push_cast <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem original_entry_error (b t : ℝ) (C : Mat) (h : sc b ≠ 0) (i j : F) :
    2*source b i j^2*(C i j-ref b i j) =
      calibrated b t C i j - (threshold b:ℂ)*mode 1 i*conj (mode 1 j)
      - ((t-threshold b:ℝ):ℂ) := by
  rw [← literal_reference_calibration b h i j]
  simp only [calibrated,Complex.ofReal_sub]
  ring

set_option maxHeartbeats 3000000 in
theorem original_transform_error (b t : ℝ) (C : Mat) (h : sc b ≠ 0) (i j : F) :
    forward (fun k l=>2*source b k l^2*(C k l-ref b k l)) i j =
      forward (calibrated b t C) i j -
      (if i=1 ∧ j=1 then (4:ℂ)*(threshold b:ℂ) else 0) -
      (if i=0 ∧ j=0 then (4:ℂ)*((t-threshold b:ℝ):ℂ) else 0) := by
  have hfun : (fun k l=>2*source b k l^2*(C k l-ref b k l)) =
    fun k l => calibrated b t C k l - (threshold b:ℂ)*mode 1 k*conj (mode 1 l)
      - ((t-threshold b:ℝ):ℂ) := by
    funext k l
    exact original_entry_error b t C h k l
  simp only [hfun,actual_transform,direct]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_four,mode,root] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Dual

open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Rank
abbrev F := Fin 4
abbrev Mat := F → F → ℂ

-- Local standard linear-algebra helpers adapted from #42242,
-- but no pending module is imported.
theorem two_rows_have_kernel (a b c d e f : ℂ) :
    ∃ x y z : ℂ, (x≠0 ∨ y≠0 ∨ z≠0) ∧
      a*x+b*y+c*z=0 ∧ d*x+e*y+f*z=0 := by
  by_cases hx : b*f-c*e=0 <;> by_cases hy : c*d-a*f=0 <;> by_cases hz : a*e-b*d=0
  all_goals try
    first
    | exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inl hx,by ring,by ring⟩
    | exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inr (Or.inl hy),by ring,by ring⟩
    | exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inr (Or.inr hz),by ring,by ring⟩
  by_cases ha : a=0
  · by_cases hb : b=0
    · by_cases hc : c=0
      · by_cases hd : d=0
        · exact ⟨1,0,0,Or.inl one_ne_zero,by simp [ha],by simp [hd]⟩
        · exact ⟨e,-d,0,Or.inr (Or.inl (neg_ne_zero.mpr hd)),by simp [ha,hb],by ring⟩
      · exact ⟨c,0,-a,Or.inl hc,by ring,by linear_combination hy⟩
    · exact ⟨b,-a,0,Or.inl hb,by ring,by linear_combination -hz⟩
  · exact ⟨b,-a,0,Or.inr (Or.inl (neg_ne_zero.mpr ha)),by ring,by linear_combination -hz⟩

theorem quadratic_frobenius {α : Type*} [Fintype α]
    (D : α → α → ℂ) (u : α → ℂ) (s : ℝ)
    (hs : 0≤s) (hD : (∑ p : α×α, ‖D p.1 p.2‖^2) ≤ s^2) :
    (∑ p : α×α, conj (u p.1) * D p.1 p.2 * u p.2).re ≤
      s * (∑ i : α, ‖u i‖^2) := by
  let a : α×α → ℝ := fun p => ‖D p.1 p.2‖
  let b : α×α → ℝ := fun p => ‖u p.1‖*‖u p.2‖
  have hb : (∑ p : α×α, b p ^ 2) = (∑ i : α, ‖u i‖^2)^2 := by
    simp only [b,mul_pow]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    change (∑ i : α, ∑ j : α, ‖u i‖ ^ 2 * ‖u j‖ ^ 2) = (∑ i : α, ‖u i‖ ^ 2) ^ 2
    rw [← Finset.sum_mul_sum, pow_two]
  have hnorm : ‖∑ p : α×α, conj (u p.1) * D p.1 p.2 * u p.2‖ ≤
      ∑ p : α×α, a p*b p := by
    convert norm_sum_le Finset.univ (fun p : α×α => conj (u p.1)*D p.1 p.2*u p.2) using 1
    simp only [a,b,Complex.norm_mul,Complex.norm_conj]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [hb] at hCS
  have hq : (∑ p : α×α, a p * b p)^2 ≤ (s*(∑ i : α, ‖u i‖^2))^2 := by
    rw [mul_pow]
    exact hCS.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  have htot : 0≤s*(∑ i : α, ‖u i‖^2) :=
    mul_nonneg hs (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpow : (∑ p : α×α, a p * b p) ≤ s*(∑ i : α, ‖u i‖^2) := by
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) htot hq
  exact (Complex.re_le_norm _).trans (hnorm.trans hpow)

noncomputable def root : F → ℂ := ![1,Complex.I,-1,-Complex.I]
noncomputable def mode (k i : F) : ℂ := root (k*i)
noncomputable def witness (x y z : ℂ) (i : F) : ℂ :=
  x + y*mode 2 i + z*mode 3 i
noncomputable def row (a : F → ℂ) (k : F) : ℂ :=
  ∑ j:F, a j*mode k j
noncomputable def comp (a b : F → ℂ) (i j : F) : ℂ :=
  conj (a i)*a j + conj (b i)*b j
noncomputable def ref (r s t : ℝ) (i j : F) : ℂ :=
  (1/4:ℂ)*((r:ℂ)+(s:ℂ)*mode 2 i*conj (mode 2 j)+(t:ℂ)*mode 3 i*conj (mode 3 j))
noncomputable def energy (x y z : ℂ) : ℝ := ‖x‖^2+‖y‖^2+‖z‖^2
noncomputable def test (C : Mat) (u : F → ℂ) : ℝ :=
  (∑ p:F×F, conj (u p.1)*C p.1 p.2*u p.2).re
noncomputable def frobSq (C : Mat) : ℝ := ∑ i:F,∑ j:F,‖C i j‖^2

theorem witness_energy (x y z : ℂ) :
    (∑ i:F,‖witness x y z i‖^2)=4*energy x y z := by
  norm_num [Fin.sum_univ_four,witness,mode,root,energy,Complex.sq_norm,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem witness_row (a : F → ℂ) (x y z : ℂ) :
    (∑ j:F,a j*witness x y z j)=row a 0*x+row a 2*y+row a 3*z := by
  norm_num [Fin.sum_univ_four,witness,row,mode,root]
  ring

set_option maxHeartbeats 2000000 in
theorem literal_comp_test (a b u : F → ℂ) :
    test (comp a b) u = ‖∑ i:F,a i*u i‖^2+‖∑ i:F,b i*u i‖^2 := by
  unfold test
  rw [← Finset.univ_product_univ, Finset.sum_product]
  norm_num [Fin.sum_univ_four,comp,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  ring

set_option maxHeartbeats 2000000 in
theorem literal_ref_test (r s t : ℝ) (x y z : ℂ) :
    test (ref r s t) (witness x y z)=4*(r*‖x‖^2+s*‖y‖^2+t*‖z‖^2) := by
  unfold test
  rw [← Finset.univ_product_univ, Finset.sum_product]
  norm_num [Fin.sum_univ_four,ref,witness,mode,root,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem literal_difference_test (C D : Mat) (u : F → ℂ) :
    test (fun i j=>C i j-D i j) u = test C u-test D u := by
  simp only [test,mul_sub,sub_mul,Finset.sum_sub_distrib,Complex.sub_re]

theorem actual_three_mode_frobenius (a b : F → ℂ) (r s t m : ℝ)
    (hm : 0<m) (hr : m≤r) (hs : m≤s) (ht : m≤t) :
    m^2 ≤ frobSq (fun i j => ref r s t i j-comp a b i j) := by
  obtain ⟨x,y,z,hn,ha,hb⟩ := two_rows_have_kernel
    (row a 0) (row a 2) (row a 3) (row b 0) (row b 2) (row b 3)
  let u := witness x y z
  let D : Mat := fun i j => ref r s t i j-comp a b i j
  let f := frobSq D
  have hf : 0≤f := Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hE : 0<energy x y z := by
    unfold energy
    rcases hn with h|h|h
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)) (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos (norm_pos_iff.mpr h))
  have hker : test (comp a b) u=0 := by
    unfold u
    rw [literal_comp_test,witness_row,witness_row,ha,hb]
    norm_num
  have htest : test D u=4*(r*‖x‖^2+s*‖y‖^2+t*‖z‖^2) := by
    rw [show D = fun i j => ref r s t i j-comp a b i j from rfl,
      literal_difference_test,hker,sub_zero]
    exact literal_ref_test r s t x y z
  have hF : (∑ p:F×F,‖D p.1 p.2‖^2) ≤ (Real.sqrt f)^2 := by
    rw [Real.sq_sqrt hf,← Finset.univ_product_univ,Finset.sum_product]
    exact le_refl _
  have hCS : test D u ≤ Real.sqrt f*(4*energy x y z) := by
    have h := quadratic_frobenius D u (Real.sqrt f) (Real.sqrt_nonneg _) hF
    rw [show (∑ i:F,‖u i‖^2)=4*energy x y z from witness_energy x y z] at h
    exact h
  have hlow : m*(4*energy x y z) ≤ test D u := by
    rw [htest]
    unfold energy
    have h1 := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖x‖)
    have h2 := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖y‖)
    have h3 := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z‖)
    linarith
  have hsqrt : m≤Real.sqrt f := le_of_mul_le_mul_right (hlow.trans hCS) (by positivity)
  have hsq := (sq_le_sq₀ hm.le (Real.sqrt_nonneg f)).2 hsqrt
  rw [Real.sq_sqrt hf] at hsq
  exact hsq


def scale (b : ℝ) : ℝ := (1-b)*(2*b^3+2*b^2-3*b+1)
def pN (b : ℝ) : ℝ := 2*(1-b)*(-4*b^3+12*b^2-10*b+3)
def yN (b : ℝ) : ℝ := (1-2*b)^2*(1+2*b-2*b^2)
def zN (b : ℝ) : ℝ := -16*b^4+16*b^3+2*b^2-4*b+1
noncomputable def literalRef (b : ℝ) (i j : F) : ℂ :=
  (pN b:ℂ)/(8*(scale b:ℂ))+
  (yN b:ℂ)/(8*(scale b:ℂ))*mode 2 i*conj (mode 2 j)+
  (zN b:ℂ)/(8*(scale b:ℂ))*mode 3 i*conj (mode 3 j)

theorem literal_reference_bridge (b : ℝ) (h : scale b≠0) (i j : F) :
    literalRef b i j =
      ref (pN b/(2*scale b)) (yN b/(2*scale b)) (zN b/(2*scale b)) i j := by
  have hc : (scale b:ℂ)≠0 := by exact_mod_cast h
  simp only [literalRef,ref,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [hc] <;> ring

theorem strip_actual_rank_supplier (a d : F → ℂ) (b : ℝ) (hb : 0<scale b)
    (hp : 24*scale b≤25*pN b) (hy : 24*scale b≤25*yN b)
    (hz : 24*scale b≤25*zN b) :
    (12/25:ℝ)^2 ≤ frobSq (fun i j => comp a d i j-literalRef b i j) := by
  have hcoef (x : ℝ) (h : 24*scale b≤25*x) : (12/25:ℝ)≤x/(2*scale b) := by
    apply (le_div_iff₀ (by positivity : 0<2*scale b)).2
    linarith
  have heq : (fun i j => comp a d i j-literalRef b i j) =
      (fun i j => -(ref (pN b/(2*scale b)) (yN b/(2*scale b)) (zN b/(2*scale b)) i j-comp a d i j)) := by
    funext i j
    rw [literal_reference_bridge b (ne_of_gt hb)]
    ring
  rw [heq]
  simp only [frobSq,norm_neg]
  exact actual_three_mode_frobenius a d _ _ _ _ (by norm_num)
    (hcoef _ hp) (hcoef _ hy) (hcoef _ hz)

end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Rank

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Readout
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Quadratic (Positive Hermitian gramTest)
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Residual
local notation "cc" => starRingEnd ℂ

theorem two_sided_fourier (A : Mat) (i j : F) : ft A i j =
    (1/4:ℂ) * ∑ a:F, ∑ b:F, cc (mode i a)*A a b*mode j b := by
  unfold ft rf lf fv
  simp only [map_mul,map_sum,map_div₀,map_one,map_ofNat,starRingEnd_self_apply,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem fourier_positive (A : Mat) (hp : Positive A) : Positive (ft A) := by
  intro z
  let u : F→ℂ := fun i => (1/2:ℂ) * ∑ k:F, mode k i * z k
  have h : gramTest (ft A) z = gramTest A u := by
    unfold gramTest
    simp only [two_sided_fourier,u,map_mul,map_sum,map_div₀,map_one,map_ofNat,
      Finset.mul_sum,Finset.sum_mul]
    simp only [Fin.sum_univ_four]
    ring
  rw [h]
  exact hp u

theorem fourier_hermitian (A : Mat) (hh : Hermitian A) : Hermitian (ft A) := by
  intro i j
  simp only [two_sided_fourier,map_mul,map_sum,map_div₀,map_one,map_ofNat,
    starRingEnd_self_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [←hh]
  ring

end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Readout

open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.Quadratic (Positive Hermitian gramTest)
abbrev F := Fin 4
local notation "cc" => starRingEnd ℂ

theorem gram_pair (A : Residual.Mat) (i j : F) (h : i ≠ j) (u v : ℂ) :
    gramTest A (fun k => if k=i then u else if k=j then v else 0) =
      cc u*A i i*u + cc u*A i j*v + cc v*A j i*u + cc v*A j j*v := by
  classical
  unfold gramTest
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] at h ⊢ <;> ring

theorem diagonal_real (A : Residual.Mat) (hh : Hermitian A) (i : F) :
    A i i = ((A i i).re : ℂ) := by
  have he := congrArg Complex.im (hh i i)
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    rw [Complex.conj_im] at he
    linarith

theorem psd_diag (A : Residual.Mat) (hp : Positive A) (i : F) :
    0 ≤ (A i i).re := by
  classical
  simpa [gramTest, apply_ite, ite_mul, mul_ite] using hp (fun k=>if k=i then 1 else 0)

theorem psd_cap (A : Residual.Mat) (hp : Positive A) (hh : Hermitian A)
    (i j : F) (hij : i ≠ j) :
    ‖A i j‖^2 ≤ (A i i).re*(A j j).re := by
  let w := Complex.normSq (A i j)
  have hn : 0 ≤ w := Complex.normSq_nonneg _
  rw [Complex.sq_norm]
  change w ≤ _
  by_cases hw : w = 0
  · rw [hw]; exact mul_nonneg (psd_diag _ hp _) (psd_diag _ hp _)
  have hpoly (x : ℝ) : 0 ≤ ((A i i).re*w)*(x*x) + (2*w)*x + (A j j).re := by
    have h := hp (fun k => if k=i then (x:ℂ)*A i j else if k=j then 1 else 0)
    rw [gram_pair A i j hij,hh i j,diagonal_real A hh i,diagonal_real A hh j] at h
    convert h using 1
    simp only [w,Complex.normSq_apply,Complex.add_re,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
      Complex.one_im]
    ring
  have h := discrim_le_zero hpoly
  unfold discrim at h
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hn (Ne.symm hw))
  nlinarith

theorem cal_diagonal (b t : ℝ) (C : Residual.Mat) (hu : ∀ i, C i i=1) (i : F) :
    Dual.calibrated b t C i i=(t:ℂ) := by
  simp only [Dual.calibrated,hu,Dual.source,mul_one]
  fin_cases i <;> norm_num [Dual.mode,Dual.root,Complex.ofReal_sub] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem forward_eq (C : Residual.Mat) : Dual.forward C = Residual.ft C := by
  funext i j
  rfl

theorem comp_positive (a d : F → ℂ) : Positive (Rank.comp a d) := by
  intro z
  have hh : 0 ≤ Rank.test (Rank.comp a d) z := by
    rw [Rank.literal_comp_test]
    positivity
  simpa only [Rank.test, ← Finset.univ_product_univ,
    Finset.sum_product, gramTest] using hh

theorem source_hermitian (b : ℝ) (i j : F) : Dual.source b j i = cc (Dual.source b i j) := by
  simp only [Dual.source,map_add,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem cal_hermitian (b t : ℝ) (a d : F → ℂ) :
    Hermitian (Dual.calibrated b t (Rank.comp a d)) := by
  intro i j
  simp only [Dual.calibrated,Rank.comp,source_hermitian b i j,map_sub,map_mul,map_pow,map_ofNat,
    map_add,starRingEnd_self_apply,Complex.conj_ofReal,eq_comm (a:=j) (b:=i)]
  simp only [apply_ite, map_one,map_zero]
  simp [mul_comm]

theorem physical_two_spinor_excludes_strip (b t : ℝ) (a d : F → ℂ)
    (hmin : 419/2000≤b) (hmax : b≤3/14)
    (hunit : ∀ i, Rank.comp a d i i = 1)
    (hpsd : Positive (Dual.calibrated b t (Rank.comp a d))) : 1/4<t := by
  let C := Rank.comp a d
  let A := Dual.calibrated b t C
  let M := Residual.ft A
  let p : F → ℝ := fun i => (M i i).re
  let delta : Residual.Mat := fun i j => C i j - Dual.ref b i j
  let E : Residual.Mat := fun i j => 2*Dual.source b i j^2*delta i j
  have hsc : 0 < Dual.sc b := Residual.sc_pos b hmin hmax
  have hpM : Positive M := Readout.fourier_positive _ hpsd
  have hhM : Hermitian M := Readout.fourier_hermitian _ (cal_hermitian b t a d)
  have hread (K : Residual.Mat) (i : F) : (Residual.ft K i i).re = Dual.diagReadout K i := by
    rw [←forward_eq, Dual.actual_diag_identification]
  have hreadp (i : F) : p i = Dual.diagReadout A i := hread _ _
  have hc1 : 0 ≤ Dual.diagReadout C 1 := by
    rw [← hread]
    exact psd_diag _ (Readout.fourier_positive _ (comp_positive a d)) _
  obtain ⟨hr,hdual⟩ := Dual.actual_dual_readout b t C hunit hc1 hsc
  have htrace : ∑ i:F, p i=4*t := by
    simp only [hreadp,Dual.literal_trace,A,cal_diagonal b t C hunit,Complex.ofReal_re]
    simp
  have hgap : (12/25:ℝ)^2 ≤ Residual.frobSq delta :=
    Rank.strip_actual_rank_supplier a d b hsc (Residual.p_at_least b hmin hmax)
      (Residual.y_at_least b hmin hmax) (Residual.z_at_least b hmin hmax)
  refine Residual.original_residual_excludes_strip b t hmin hmax delta E M p (Dual.debt b C)
    (psd_diag _ hpM) hr ?_ (diagonal_real _ hhM) (psd_cap _ hpM hhM) htrace
    (fun _ _=> rfl) ?_ hgap
  · rw [← hreadp, ← hreadp, ← hreadp] at hdual
    exact hdual
  · funext i j
    have h := Dual.original_transform_error b t C hsc.ne' i j
    simp only [forward_eq] at h
    exact h.trans (by simp only [M,A,Complex.ofReal_mul,Complex.ofReal_ofNat]; rfl)


private theorem dual_strict_quarter (b : ℝ) (ha : 3/14≤b) (hb : b≤1/4) :
    Dual.sc b < Dual.opt b := by
  let x := 28*b-6
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ 1-x := by dsimp [x]; linarith
  have hsum : 0 < x + (1-x) := by linarith
  have hpoly : (225886080:ℝ) * (Dual.opt b-Dual.sc b) =
    971760*x^0*(1-x)^6 + 27031200*x^1*(1-x)^5 + 115577280*x^2*(1-x)^4 + 211932840*x^3*(1-x)^3 + 198046485*x^4*(1-x)^2 + 93278850*x^5*(1-x)^1 + 17647350*x^6*(1-x)^0 := by dsimp [x,Dual.opt,Dual.sc]; ring
  have hcmp : (971760:ℝ) * (x+(1-x))^6 ≤ 225886080*(Dual.opt b-Dual.sc b) := by
    rw [hpoly]
    have he : (971760:ℝ) * (x+(1-x))^6 =
      971760*x^0*(1-x)^6 + 5830560*x^1*(1-x)^5 + 14576400*x^2*(1-x)^4 + 19435200*x^3*(1-x)^3 + 14576400*x^4*(1-x)^2 + 5830560*x^5*(1-x)^1 + 971760*x^6*(1-x)^0 := by ring
    rw [he]
    have hf : 0 ≤ 0*x^0*(1-x)^6 + 21200640*x^1*(1-x)^5 + 101000880*x^2*(1-x)^4 + 192497640*x^3*(1-x)^3 + 183470085*x^4*(1-x)^2 + 87448290*x^5*(1-x)^1 + 16675590*x^6*(1-x)^0 := by positivity
    linarith only [hf]
  have hp : 0 < (971760:ℝ) * (x+(1-x))^6 := by positivity
  have hd : Dual.sc b<Dual.opt b := by linarith only [hcmp,hp]
  exact hd

theorem physical_two_spinor_excludes_extended_strip (b t : ℝ) (a d : F → ℂ)
    (hmin : 419/2000≤b) (hmax : b≤1/4)
    (hunit : ∀ i, Rank.comp a d i i = 1)
    (hpsd : Positive (Dual.calibrated b t (Rank.comp a d))) : 1/4<t := by
  by_cases hleft : b≤3/14
  · exact physical_two_spinor_excludes_strip b t a d hmin hleft hunit hpsd
  let C := Rank.comp a d
  let A := Dual.calibrated b t C
  have hb : 0≤b := by linarith
  have hrest : 0 < 1-3*b := by linarith
  have hsc : 0 < Dual.sc b := by
    unfold Dual.sc
    exact mul_pos (by linarith) (by
      have hl : 0≤2*b^3+2*b^2 := by positivity
      linarith)
  have hdiag (K : Residual.Mat) (hp : Positive K) (i : F) : 0≤Dual.diagReadout K i := by
    rw [←Dual.actual_diag_identification, forward_eq]
    exact psd_diag _ (Readout.fourier_positive _ hp) _
  obtain ⟨hr,hdu⟩ := Dual.actual_dual_readout b t C hunit
    (hdiag C (comp_positive a d) 1) hsc
  have hn0 := mul_nonneg hsc.le (hdiag A hpsd 0)
  have hn2 := mul_nonneg (show 0≤Dual.ll b by unfold Dual.ll; positivity) (hdiag A hpsd 2)
  have hn3 := mul_nonneg (show 0≤Dual.mm b by
    unfold Dual.mm
    exact pow_nonneg (by linarith) _) (hdiag A hpsd 3)
  have hn : 0≤4*(t-Dual.threshold b)*Dual.sc b := by
    rw [hdu]
    exact add_nonneg (add_nonneg (add_nonneg hn0 hn2) hn3) hr
  have ht : Dual.threshold b ≤ t := by
    by_contra! h
    have hh : 4*(t-Dual.threshold b)<0 := by linarith
    exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos hh hsc)
  apply lt_of_lt_of_le _ ht
  unfold Dual.threshold
  apply (lt_div_iff₀ (by positivity : 0<4*Dual.sc b)).2
  linarith [dual_strict_quarter b (le_of_not_ge hleft) hmax]

end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.physical_two_spinor_excludes_strip
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeComplete.physical_two_spinor_excludes_extended_strip
