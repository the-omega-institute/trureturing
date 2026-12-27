/- GID: D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion
   mirror-E: none(waiver:actual-full-relative-phase-rank)
   anchors: []
   utility: none
   digest: Full actual phase matrix rank criteria, rank-zero and comparison-phase multiplicity restrictions. -/
import D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes

noncomputable section
set_option autoImplicit false

open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open LaurentOne

/-- The sum of the two constant Laurent residuals equals eight times
the product of actual incident handedness coordinates. -/
theorem actual_mean_constant_sum (U V : Incident) :
    (gateMeanAlpha U V).constant+(gateMeanBeta U V).constant=
      8*(covMode U).im*(covMode V).im := by
  let X := ellipseX (covMode U) (covMode V)
  let Y := ellipseY (covMode U) (covMode V)
  let M := rawM U V
  have hn := actual_intercept_mean_norm U V
  change M.re^2+(mean (relB U V))^2+(mean (relD U V))^2+M.im^2=4 at hn
  have hx := axisL_formula _ _ (covMode_unit U) (covMode_unit V)
  have hy := axisK_formula _ _ (covMode_unit U) (covMode_unit V)
  unfold axisL at hx
  unfold axisK at hy
  change 4*Complex.normSq X=8*(1+(covMode U).re*(covMode V).re+
    (covMode U).im*(covMode V).im) at hx
  change 4*Complex.normSq Y=8*(1-(covMode U).re*(covMode V).re+
    (covMode U).im*(covMode V).im) at hy
  change Complex.normSq (conj X)+Complex.normSq (M.re:ℂ)+Complex.normSq X+
    ((mean (relB U V))^2-6)+
    (Complex.normSq (conj Y)+Complex.normSq (M.im:ℂ)+Complex.normSq Y+
    ((mean (relD U V))^2-6))=_
  rw [Complex.normSq_conj,Complex.normSq_conj]
  simp [Complex.normSq_apply,pow_two] at hn ⊢
  simp [Complex.normSq_apply] at hx hy
  linarith

/-- An identically zero coefficient matrix is incompatible with both
mean gates in the strict nonzero-handedness physical chart. -/
theorem actual_mean_folded_not_both_zero (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0)
    (hs : (covMode U).im≠0) (ht : (covMode V).im≠0)
    (hA : (mean (relA U V))^2+(mean (relB U V))^2=6)
    (hF : (mean (relD U V))^2+(mean (relF U V))^2=6) :
    (gateMeanAlpha U V).folded (relativeKappa U V)≠0 ∨
    (gateMeanBeta U V).folded (relativeKappa U V)≠0 := by
  by_contra! h
  have hh := relMode_unit U V
  have hc := actual_relative_kappa U V hU hV
  have ha := gateMeanAlpha_eval U V
  have hf := gateMeanBeta_eval U V
  rw [hA,sub_self,RealGate.eval_eq_affine _ _ _ hh hc,RealGate.affine,h.1] at ha
  rw [hF,sub_self,RealGate.eval_eq_affine _ _ _ hh hc,RealGate.affine,h.2] at hf
  simp at ha hf
  have hz := actual_mean_constant_sum U V
  rw [ha,hf,zero_add] at hz
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hs) ht) hz.symm

/-- Sum of the affine residuals over a zero-sum unit cubic phase
triple is exactly three times the constant coefficient. -/
theorem triple_affine_sum (g : RealGate) (k h1 h2 h3 : ℂ)
    (hs : h1+h2+h3=0) :
    g.affine k h1+g.affine k h2+g.affine k h3=3*g.constant := by
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  simp [Complex.add_re,Complex.add_im] at hr hi
  unfold RealGate.affine
  simp [Complex.mul_re]
  linear_combination 2*(g.folded k).re*hr-2*(g.folded k).im*hi

/-- Two distinct roots of the same unit cubic determine the third
root by the zero-sum relation, and this root is also unit. -/
theorem third_unit_cubic_root (h1 h2 k : ℂ)
    (h1u : Complex.normSq h1=1)
    (h1c : h1^3=k) (h2c : h2^3=k) (hne : h1≠h2) :
    let h3 := -(h1+h2)
    h3^3=k ∧ Complex.normSq h3=1 ∧ h1+h2+h3=0 := by
  have hmul : (h1-h2)*(h1^2+h1*h2+h2^2)=0 := by
    linear_combination h1c-h2c
  have hz := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  let h3 : ℂ := -(h1+h2)
  have h3c : h3^3=k := by
    dsimp [h3]
    linear_combination -h1c+2*h2c-3*h2*hz
  have hk : Complex.normSq k=1 := by
    rw [← h1c,map_pow,h1u]
    norm_num
  have hs := congrArg Complex.normSq h3c
  rw [map_pow,hk] at hs
  have hnon := Complex.normSq_nonneg h3
  have h3u : Complex.normSq h3=1 := by
    have hf : (Complex.normSq h3-1)*((Complex.normSq h3)^2+Complex.normSq h3+1)=0 := by
      linear_combination hs
    have hpos : ((Complex.normSq h3)^2+Complex.normSq h3+1)>0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt hpos))
  exact ⟨h3c,h3u,by simp⟩

/-- For every unit phase, the sum of the two exact mean Laurent
gates is at least minus twelve. -/
theorem mean_gate_sum_lower (U V : Incident) (h : ℂ)
    (hh : Complex.normSq h=1) :
    -12≤(gateMeanAlpha U V).eval h+(gateMeanBeta U V).eval h := by
  rw [gateMeanAlpha,gateMeanBeta,RealGate.eval_shift,RealGate.eval_shift,
    normGate_eval _ _ hh,normGate_eval _ _ hh]
  nlinarith [Complex.normSq_nonneg ((polyMeanA U V).eval h),
    Complex.normSq_nonneg ((polyMeanF U V).eval h),
    sq_nonneg (mean (relB U V)),sq_nonneg (mean (relD U V))]

/-- Two distinct mean-compatible physical cubic phases imply
handedness product at least minus one half, irrespective of offset
equality. The entire opposite-handed region below this threshold has
at most one mean-compatible comparison phase. -/
theorem two_mean_phases_handedness (U V : Incident) (h1 h2 : ℂ)
    (h1u : Complex.normSq h1=1) (h2u : Complex.normSq h2=1)
    (h1c : h1^3=relativeKappa U V) (h2c : h2^3=relativeKappa U V)
    (hne : h1≠h2)
    (ha1 : (gateMeanAlpha U V).eval h1=0)
    (hf1 : (gateMeanBeta U V).eval h1=0)
    (ha2 : (gateMeanAlpha U V).eval h2=0)
    (hf2 : (gateMeanBeta U V).eval h2=0) :
    -1/2≤(covMode U).im*(covMode V).im := by
  let k := relativeKappa U V
  let h3 := -(h1+h2)
  have h := third_unit_cubic_root h1 h2 k h1u h1c h2c hne
  change h3^3=k ∧ Complex.normSq h3=1 ∧ h1+h2+h3=0 at h
  rcases h with ⟨h3c,h3u,hs⟩
  have ha := triple_affine_sum (gateMeanAlpha U V) k h1 h2 h3 hs
  have hf := triple_affine_sum (gateMeanBeta U V) k h1 h2 h3 hs
  rw [← RealGate.eval_eq_affine _ _ _ h1u h1c,
    ← RealGate.eval_eq_affine _ _ _ h2u h2c,
    ← RealGate.eval_eq_affine _ _ _ h3u h3c,ha1,ha2] at ha
  rw [← RealGate.eval_eq_affine _ _ _ h1u h1c,
    ← RealGate.eval_eq_affine _ _ _ h2u h2c,
    ← RealGate.eval_eq_affine _ _ _ h3u h3c,hf1,hf2] at hf
  have hz := actual_mean_constant_sum U V
  have hlo := mean_gate_sum_lower U V h3 h3u
  linarith

end D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes

private theorem cube_re (z : ℂ) :
    (z^3).re=z.re^3-3*z.re*z.im^2 := by
  simp [pow_succ,Complex.mul_re,Complex.mul_im]
  ring
private theorem cube_im (z : ℂ) :
    (z^3).im=z.im*(3*z.re^2-z.im^2) := by
  simp [pow_succ,Complex.mul_re,Complex.mul_im]
  ring

/-- Phase-free polynomial rank-one affine line test. This is an iff,
including the tangent D=0 and zero imaginary coefficient cases. -/
theorem affine_line_cubic_iff (G k : ℂ) (x : ℝ) (hG : G≠0) :
    (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧ (G*h).re=x) ↔
    let D := Complex.normSq G-x^2
    let M := 3*x^2-D
    0≤D ∧ (G^3*k).re=x^3-3*x*D ∧ (G^3*k).im^2=M^2*D := by
  let D := Complex.normSq G-x^2
  let M := 3*x^2-D
  let T := G^3*k
  change (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧ (G*h).re=x) ↔
    0≤D ∧ T.re=x^3-3*x*D ∧ T.im^2=M^2*D
  constructor
  · rintro ⟨h,hu,hk,hx⟩
    let z := G*h
    have hz : Complex.normSq z=Complex.normSq G := by
      dsimp [z]
      rw [Complex.normSq_mul,hu,mul_one]
    have hx' : z.re=x := hx
    have hy : z.im^2=D := by
      simp [Complex.normSq_apply,←pow_two] at hz
      rw [hx'] at hz
      simp [D,Complex.normSq_apply,←pow_two]
      linarith
    have he : z^3=T := by
      dsimp [z,T]
      rw [mul_pow,hk]
    have hre := congrArg Complex.re he
    rw [cube_re,hx',hy] at hre
    have him := congrArg Complex.im he
    rw [cube_im,hx',hy] at him
    change z.im*M=T.im at him
    refine ⟨by rw [←hy]; positivity, hre.symm,?_⟩
    rw [← him,mul_pow,hy]
    ring
  · rintro ⟨hD,hRe,hIm⟩
    have hy : ∃ y : ℝ, y^2=D ∧ y*M=T.im := by
      by_cases hM : M=0
      · use Real.sqrt D
        refine ⟨Real.sq_sqrt hD,?_⟩
        rw [hM,mul_zero]
        rw [hM,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] at hIm
        nlinarith
      · use T.im/M
        constructor
        · rw [div_pow,hIm]
          field_simp [hM]
        · exact div_mul_cancel₀ _ hM
    obtain ⟨y,hy,hyM⟩ := hy
    let z : ℂ := ⟨x,y⟩
    have hz : Complex.normSq z=Complex.normSq G := by
      simp [z,Complex.normSq_apply,←pow_two,hy,D]
    have he : z^3=T := by
      apply Complex.ext
      · rw [cube_re]
        change x^3-3*x*y^2=T.re
        rw [hy,hRe]
      · rw [cube_im]
        change y*(3*x^2-y^2)=T.im
        rw [hy]
        exact hyM
    use z/G
    refine ⟨?_,?_,?_⟩
    · rw [Complex.normSq_div,hz,div_self (Complex.normSq_eq_zero.not.mpr hG)]
    · rw [div_pow,he]
      apply (div_eq_iff (pow_ne_zero _ hG)).2
      dsimp [T]
      ring
    · rw [← mul_div_assoc,mul_div_cancel_left₀ _ hG]

/-- Cramer's-rule rank-two polynomial test for two independent real
affine gate rows and the unit complex cubic. -/
theorem affine_pair_cubic_iff (a b c d g j : ℝ) (k : ℂ)
    (hΔ : a*d-c*b≠0) :
    (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧
      g+a*h.re+b*h.im=0 ∧ j+c*h.re+d*h.im=0) ↔
    let Δ := a*d-c*b
    let X := b*j-d*g
    let Y := c*g-a*j
    X^2+Y^2=Δ^2 ∧ (⟨X,Y⟩:ℂ)^3=k*(Δ:ℂ)^3 := by
  let Δ := a*d-c*b
  let X := b*j-d*g
  let Y := c*g-a*j
  change (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧
    g+a*h.re+b*h.im=0 ∧ j+c*h.re+d*h.im=0) ↔
    X^2+Y^2=Δ^2 ∧ (⟨X,Y⟩:ℂ)^3=k*(Δ:ℂ)^3
  have hΔ' : Δ≠0 := hΔ
  constructor
  · rintro ⟨h,hu,hk,h1,h2⟩
    have hx : X=Δ*h.re := by
      dsimp [X,Δ]
      linear_combination b*h2-d*h1
    have hy : Y=Δ*h.im := by
      dsimp [Y,Δ]
      linear_combination c*h1-a*h2
    have he : (⟨X,Y⟩:ℂ)=(Δ:ℂ)*h := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hx,hy]
    constructor
    · have hu' : h.re^2+h.im^2=1 := by simpa [Complex.normSq_apply,pow_two] using hu
      rw [hx,hy]
      linear_combination Δ^2*hu'
    · rw [he,mul_pow,hk]
      ring
  · rintro ⟨hn,hc⟩
    let z : ℂ := ⟨X,Y⟩
    let h : ℂ := z/(Δ:ℂ)
    have hd : (Δ:ℂ)≠0 := by exact_mod_cast hΔ'
    have hz : Complex.normSq z=Δ^2 := by simpa [z,Complex.normSq_apply,pow_two] using hn
    have hnorm : Complex.normSq h=1 := by
      dsimp [h]
      rw [Complex.normSq_div,hz]
      simp [Complex.normSq_apply,←pow_two,div_self (pow_ne_zero _ hΔ')]
    have hc' : h^3=k := by
      dsimp [h]
      rw [div_pow]
      exact (div_eq_iff (pow_ne_zero _ hd)).2 hc
    have he : h* (Δ:ℂ)=z := by dsimp [h]; exact div_mul_cancel₀ _ hd
    have hx : h.re*Δ=X := by
      have hh := congrArg Complex.re he
      simpa [z,Complex.mul_re,Complex.mul_im] using hh
    have hy : h.im*Δ=Y := by
      have hh := congrArg Complex.im he
      simpa [z,Complex.mul_re,Complex.mul_im] using hh
    have h1 : (g+a*h.re+b*h.im)*Δ=0 := by
      dsimp [X,Y,Δ] at hx hy
      dsimp [Δ]
      linear_combination a*hx+b*hy
    have h2 : (j+c*h.re+d*h.im)*Δ=0 := by
      dsimp [X,Y,Δ] at hx hy
      dsimp [Δ]
      linear_combination c*hx+d*hy
    exact ⟨h,hnorm,hc',(mul_eq_zero.mp h1).resolve_right hΔ',
      (mul_eq_zero.mp h2).resolve_right hΔ'⟩

end D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes

/-- Complete linear-system rank-two phase-free criterion. A fixed
independent pivot supplies Cramer's numerators, all other rows are
checked by a polynomial consistency equality. -/
theorem affine_system_rank_two_iff {ι : Type*}
    (a b g : ι→ℝ) (i j : ι) (k : ℂ)
    (hΔ : a i*b j-a j*b i≠0) :
    (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧
      ∀ s : ι, g s+a s*h.re+b s*h.im=0) ↔
    let Δ := a i*b j-a j*b i
    let X := b i*g j-b j*g i
    let Y := a j*g i-a i*g j
    (∀ s : ι, g s*Δ+a s*X+b s*Y=0) ∧
    X^2+Y^2=Δ^2 ∧ (⟨X,Y⟩:ℂ)^3=k*(Δ:ℂ)^3 := by
  let Δ := a i*b j-a j*b i
  let X := b i*g j-b j*g i
  let Y := a j*g i-a i*g j
  change (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧
    ∀ s, g s+a s*h.re+b s*h.im=0) ↔
    (∀ s, g s*Δ+a s*X+b s*Y=0) ∧
    X^2+Y^2=Δ^2 ∧ (⟨X,Y⟩:ℂ)^3=k*(Δ:ℂ)^3
  constructor
  · rintro ⟨h,hu,hk,hs⟩
    have hx : X=Δ*h.re := by
      dsimp [X,Δ]
      linear_combination b i*hs j-b j*hs i
    have hy : Y=Δ*h.im := by
      dsimp [Y,Δ]
      linear_combination a j*hs i-a i*hs j
    refine ⟨?_,?_⟩
    · intro s
      rw [hx,hy]
      linear_combination Δ*hs s
    · exact (affine_pair_cubic_iff (a i) (b i) (a j) (b j)
        (g i) (g j) k hΔ).mp ⟨h,hu,hk,hs i,hs j⟩
  · rintro ⟨hs,hn,hc⟩
    obtain ⟨h,hu,hk,hi,hj⟩ :=
      (affine_pair_cubic_iff (a i) (b i) (a j) (b j)
        (g i) (g j) k hΔ).mpr ⟨hn,hc⟩
    have hx : X=Δ*h.re := by
      dsimp [X,Δ]
      linear_combination b i*hj-b j*hi
    have hy : Y=Δ*h.im := by
      dsimp [Y,Δ]
      linear_combination a j*hi-a i*hj
    refine ⟨h,hu,hk,?_⟩
    intro s
    have hr := hs s
    rw [hx,hy] at hr
    have hz : (g s+a s*h.re+b s*h.im)*Δ=0 := by
      linear_combination hr
    exact (mul_eq_zero.mp hz).resolve_right hΔ

/-- Complete rank-one affine system test in complex coefficient form.
The coefficient rows span one real direction. Augmented consistency
and the phase-free scalar cubic line criterion are necessary and sufficient. -/
theorem affine_system_rank_one_iff {ι : Type*}
    (G : ι→ℂ) (g : ι→ℝ) (i : ι) (k : ℂ)
    (hG : G i≠0)
    (hspan : ∀ s : ι, ∃ t : ℝ, G s=(t:ℂ)*G i) :
    (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧
      ∀ s : ι, g s+2*(G s*h).re=0) ↔
    let x := -g i/2
    let D := Complex.normSq (G i)-x^2
    let M := 3*x^2-D
    (∀ s : ι, ∃ t : ℝ, G s=(t:ℂ)*G i ∧ g s=t*g i) ∧
    0≤D ∧ ((G i)^3*k).re=x^3-3*x*D ∧
    ((G i)^3*k).im^2=M^2*D := by
  let x := -g i/2
  let D := Complex.normSq (G i)-x^2
  let M := 3*x^2-D
  change (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧
      ∀ s, g s+2*(G s*h).re=0) ↔
    (∀ s, ∃ t : ℝ, G s=(t:ℂ)*G i ∧ g s=t*g i) ∧
    0≤D ∧ ((G i)^3*k).re=x^3-3*x*D ∧
    ((G i)^3*k).im^2=M^2*D
  constructor
  · rintro ⟨h,hu,hk,hs⟩
    have hi := hs i
    have hx : (G i*h).re=x := by dsimp [x]; linarith
    refine ⟨?_,(affine_line_cubic_iff (G i) k x hG).mp ⟨h,hu,hk,hx⟩⟩
    intro s
    obtain ⟨t,ht⟩ := hspan s
    have hr := hs s
    rw [ht,mul_assoc] at hr
    simp [Complex.mul_re] at hr hi
    exact ⟨t,ht,by linear_combination hr-t*hi⟩
  · rintro ⟨hs,hD,hRe,hIm⟩
    obtain ⟨h,hu,hk,hx⟩ :=
      (affine_line_cubic_iff (G i) k x hG).mpr ⟨hD,hRe,hIm⟩
    refine ⟨h,hu,hk,?_⟩
    intro s
    obtain ⟨t,ht,hg⟩ := hs s
    rw [hg,ht,mul_assoc]
    simp [Complex.mul_re,hx,x]
    ring

end D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open LaurentOne

/-- The actual five-row matrix, ordered by both means, both areas,
then alpha amplitude. -/
def gateRow (U V : Incident) (i : Fin 5) : RealGate :=
    ![gateMeanAlpha U V,gateMeanBeta U V,gateAreaAlpha U V,
      gateAreaBeta U V,gateAmpAlpha U V] i
def rowConstant (U V : Incident) (i : Fin 5) : ℝ :=
    (gateRow U V i).constant
def rowFolded (U V : Incident) (i : Fin 5) : ℂ :=
    (gateRow U V i).folded (relativeKappa U V)
def rowReal (U V : Incident) (i : Fin 5) : ℝ := 2*(rowFolded U V i).re
def rowImag (U V : Incident) (i : Fin 5) : ℝ := -2*(rowFolded U V i).im

theorem indexed_affine_row (U V : Incident) (i : Fin 5) (h : ℂ) :
    (gateRow U V i).affine (relativeKappa U V) h=
      rowConstant U V i+rowReal U V i*h.re+rowImag U V i*h.im := by
  unfold RealGate.affine rowConstant rowReal rowImag rowFolded
  simp [Complex.mul_re]
  ring

/-- Native full actual relative Fourier flatness is equivalent to
the indexed five-by-three affine matrix equations at the actual phase. -/
theorem actual_indexed_affine_iff (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0) :
    (flatPair (relA U V) (relB U V) 6 ∧ flatPair (relD U V) (relF U V) 6) ↔
    ∀ i : Fin 5, rowConstant U V i+
      rowReal U V i*(relMode U V).re+rowImag U V i*(relMode U V).im=0 := by
  rw [actual_affine_gates_iff U V hU hV]
  simp only [← indexed_affine_row]
  unfold fiveAffineGates
  constructor
  · rintro ⟨ha,hb,hd,hf,hn⟩ i
    fin_cases i <;> assumption
  · intro hh
    exact ⟨hh 0,hh 1,hh 2,hh 3,hh 4⟩

/-- A fixed actual shape's rank-two phase test, with all five
coefficient rows and Cramer consistency. This is a polynomial
existence test of a phase; reconstruction of new Incident rows from
that phase is the separate written theorem. -/
theorem actual_shape_rank_two_phase_iff (U V : Incident) (i j : Fin 5)
    (hΔ : rowReal U V i*rowImag U V j-rowReal U V j*rowImag U V i≠0) :
    (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=relativeKappa U V ∧
      ∀ s : Fin 5, rowConstant U V s+
        rowReal U V s*h.re+rowImag U V s*h.im=0) ↔
    let Δ := rowReal U V i*rowImag U V j-rowReal U V j*rowImag U V i
    let X := rowImag U V i*rowConstant U V j-rowImag U V j*rowConstant U V i
    let Y := rowReal U V j*rowConstant U V i-rowReal U V i*rowConstant U V j
    (∀ s : Fin 5, rowConstant U V s*Δ+
      rowReal U V s*X+rowImag U V s*Y=0) ∧
    X^2+Y^2=Δ^2 ∧ (⟨X,Y⟩:ℂ)^3=relativeKappa U V*(Δ:ℂ)^3 := by
  exact affine_system_rank_two_iff (rowReal U V) (rowImag U V)
    (rowConstant U V) i j (relativeKappa U V) hΔ

/-- A fixed actual shape's rank-one phase test, phrased by coefficient
span and augmented consistency. The finite phase equation is exactly
the scalar rank-one polynomial test, including the degenerate cases. -/
theorem actual_shape_rank_one_phase_iff (U V : Incident) (i : Fin 5)
    (hGi : rowFolded U V i≠0)
    (hspan : ∀ s : Fin 5, ∃ t : ℝ, rowFolded U V s=(t:ℂ)*rowFolded U V i) :
    (∃ h : ℂ, Complex.normSq h=1 ∧ h^3=relativeKappa U V ∧
      ∀ s : Fin 5, rowConstant U V s+2*(rowFolded U V s*h).re=0) ↔
    let x := -rowConstant U V i/2
    let D := Complex.normSq (rowFolded U V i)-x^2
    let M := 3*x^2-D
    (∀ s : Fin 5, ∃ t : ℝ, rowFolded U V s=(t:ℂ)*rowFolded U V i ∧
      rowConstant U V s=t*rowConstant U V i) ∧
    0≤D ∧ ((rowFolded U V i)^3*relativeKappa U V).re=x^3-3*x*D ∧
    ((rowFolded U V i)^3*relativeKappa U V).im^2=M^2*D := by
  exact affine_system_rank_one_iff (rowFolded U V) (rowConstant U V)
    i (relativeKappa U V) hGi hspan

end D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
