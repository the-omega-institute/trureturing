/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/FourierCompanionStrip
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/FourierCompanionStrip
   mirror-E: none(waiver:four-source-off-twirl-rank-companion-strip)
   anchors: []
   utility: none
   digest: Exact mass budget and no-twirl matrix gap for a continuous rank-two companion latitude strip. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.FourierCompanionStrip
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

end D5.S3.Quantum.Recovery.ProjectiveTwist.FourierCompanionStrip

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.FourierCompanionStrip.original_residual_excludes_strip
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.FourierCompanionStrip.corrected_frob_debt
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.FourierCompanionStrip.actual_schur_inverse_bound
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.FourierCompanionStrip.actual_fourier_parseval
