/- GID: D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersNearMaximalMean
   mirror-E: none(waiver:actual-relative-fourier-mean-polarization)
   anchors: []
   utility: none
   digest: Actual Fourier mean-plane and two-handed polarization exclude both normalized relative mean gates throughout the radius-three-eighth physical incident mean disk. -/
import D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open scoped Quaternion ComplexConjugate
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction

/-- Parseval for two literal three-row real profiles. -/
theorem mean_product (x y : Fin 3 → ℝ) :
    mean (fun i => x i * y i) =
      mean x * mean y + 2 * (conj (mode x) * mode y).re := by
  have hs : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  simp [mean, mode, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linear_combination -(x 1-x 2)*(y 1-y 2)/18*hs

/-- Literal first physical relative mean, with centered real Parseval. -/
theorem relative_mean_re (U V : Incident) :
    mean (fun i => (relative U V i).re) =
      mean U.x * mean V.x + mean U.y * mean V.y + U.t * V.t + U.s * V.s +
      2 * (conj (mode U.x) * mode V.x).re +
      2 * (conj (mode U.y) * mode V.y).re := by
  have hx := mean_product U.x V.x
  have hy := mean_product U.y V.y
  simp [mean, relative, scaledRow] at hx hy ⊢
  linear_combination hx + hy

/-- Literal fourth quaternion coordinate mean. -/
theorem relative_mean_imK (U V : Incident) :
    mean (fun i => (relative U V i).imK) =
      mean U.x * mean V.y - mean U.y * mean V.x + U.t * V.s - U.s * V.t +
      2 * (conj (mode U.x) * mode V.y).re -
      2 * (conj (mode U.y) * mode V.x).re := by
  have hx := mean_product U.x V.y
  have hy := mean_product U.y V.x
  simp [mean, relative, scaledRow] at hx hy ⊢
  linear_combination hx - hy

theorem relative_mean_imI (U V : Incident) :
    mean (fun i => (relative U V i).imI) =
      -V.t * mean U.x + V.s * mean U.y +
      U.t * mean V.x - U.s * mean V.y := by
  simp [mean,relative,scaledRow]
  ring

theorem relative_mean_imJ (U V : Incident) :
    mean (fun i => (relative U V i).imJ) =
      V.s * mean U.x + V.t * mean U.y -
      U.s * mean V.x - U.t * mean V.y := by
  simp [mean,relative,scaledRow]
  ring

/-- Mixed complex centered modes, with both handed polarizations.
The two terms use opposite conjugation conventions. -/
theorem polarization_identity (p q r l : ℂ) :
    conj (p+Complex.I*q)*(r+Complex.I*l) +
      (p-Complex.I*q)*conj (r-Complex.I*l) =
    ⟨2*(conj p*r + conj q*l).re, 2*(conj p*l - conj q*r).re⟩ := by
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem polarization_plus (p q : ℂ) :
    Complex.normSq (p+Complex.I*q) =
      Complex.normSq p + Complex.normSq q - 2*(conj p*q).im := by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im]
  ring
theorem polarization_minus (p q : ℂ) :
    Complex.normSq (p-Complex.I*q) =
      Complex.normSq p + Complex.normSq q + 2*(conj p*q).im := by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im]
  ring

end D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

/- Scalar separation. -/



namespace D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

/-- The same-handed annulus and opposite-handed disk cannot meet the
two possible corner-distance ranges under the certified perturbation. -/
theorem corner_separation (d R : ℝ)
    (hd : 49 / 20 < d)
    (hsep : d < 5 / 2 ∨ 5 < d)
    (hclose₁ : d - R < 5 / 8)
    (hclose₂ : R - d < 5 / 8)
    (hR : (32 / 9 ≤ R ∧ R ≤ 4) ∨ R ≤ 20 / 11) : False := by
  rcases hR with ⟨hlo, hhi⟩ | hhi
  · rcases hsep with hs | hl <;> linarith
  · linarith

/-- The actual covariance identity and radius-three-eighth mean disk
force the absolute covariance below five elevenths. -/
theorem covariance_bound (m C : ℝ)
    (hm : m ≤ 9 / 64)
    (_hC : 0 ≤ C)
    (h : C ^ 2 ≤ m * (1 + C)) : C < 5 / 11 := by
  by_contra! hbad
  have hc : 0 ≤ (C - 5 / 11) * (C + 5 / 11 - 9 / 64) := by
    apply mul_nonneg <;> linarith
  have hm' : m * (1 + C) ≤ (9 / 64) * (1 + C) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  nlinarith

/-- A unit circular polarization with the certified covariance upper
bound has absolute handedness larger than eight ninths. -/
theorem handedness_bound (C S : ℝ)
    (hC₀ : 0 ≤ C) (hC₁ : C < 5 / 11)
    (hS₀ : 0 ≤ S)
    (hunit : C ^ 2 + S ^ 2 = 1) : 8 / 9 < S := by
  by_contra! hs
  have hc : C ^ 2 ≤ (5 / 11 : ℝ) ^ 2 :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hC₁.le) (show 0 ≤ C + 5 / 11 by linarith)]
  have hs' : S ^ 2 ≤ (8 / 9 : ℝ) ^ 2 :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ S + 8 / 9 by linarith)]
  nlinarith

end D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean

noncomputable section
open scoped Quaternion ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction

/-- Both physical incident constant-mode gates, derived from actual flatness. -/
theorem actual_mean_gates (D : Incident) :
    D.t^2=1-(mean D.x)^2 ∧ D.s^2=1-(mean D.y)^2 := by
  have ha := D.alpha_flat.1
  have hb := D.beta_flat.1
  simp [mean, Complex.normSq_apply] at ha hb ⊢
  constructor <;> nlinarith

/-- Both physical incident nonconstant-mode magnitudes. -/
theorem actual_mode_gates (D : Incident) :
    Complex.normSq (mode D.x)=1 ∧ Complex.normSq (mode D.y)=1 := by
  have hc (a : ℝ) : mode (fun _ => a)=0 := by
    apply Complex.ext <;> simp [mode]
    ring
  have ha := D.alpha_flat.2.1
  have hb := D.beta_flat.2.1
  rw [hc,mul_zero,add_zero] at ha
  rw [hc,zero_add,Complex.normSq_mul] at hb
  simp at hb
  exact ⟨ha,hb⟩

/-- Actual mean/covariance relation implies the absolute covariance bound
for every incident in the radius-three-eighth mean disk. -/
theorem actual_disk_covariance (D : Incident)
    (hm : (mean D.x)^2+(mean D.y)^2 ≤ 9/64) :
    |covariance D| < 5/11 := by
  let a := mean D.x
  let b := mean D.y
  let C := covariance D
  have hC := actual_mean_covariance D
  change a^2+b^2+2*C*a*b=C^2 at hC
  change a^2+b^2 ≤ 9/64 at hm
  change |C| < 5/11
  apply covariance_bound (a^2+b^2) |C| hm (abs_nonneg _)
  rw [sq_abs]
  rcases le_total 0 C with hs | hs
  · rw [abs_of_nonneg hs]
    nlinarith [mul_nonneg hs (sq_nonneg (a-b))]
  · rw [abs_of_nonpos hs]
    nlinarith [mul_nonneg (neg_nonneg.mpr hs) (sq_nonneg (a+b))]

/-- The actual centered mode handedness is bounded away from zero in
the disk; no sign branch is removed by convention. -/
theorem actual_disk_handedness (D : Incident)
    (hm : (mean D.x)^2+(mean D.y)^2 ≤ 9/64) :
    8/9 < |(conj (mode D.x)*mode D.y).im| := by
  have hb := actual_disk_covariance D hm
  have ⟨hx, hy⟩ := actual_mode_gates D
  have hN : Complex.normSq (conj (mode D.x)*mode D.y)=1 := by
    rw [Complex.normSq_mul, Complex.normSq_conj, hx, hy, mul_one]
  apply handedness_bound |covariance D| _ (abs_nonneg _) hb (abs_nonneg _)
  rw [sq_abs, sq_abs]
  simpa [covariance, Complex.normSq_apply, pow_two] using hN


/-- The literal actual relative AF mean is intercept product plus the
same two centered circular polarizations from the incident rows. -/
theorem actual_relative_mean_plane (U V : Incident) :
    (⟨mean (fun i => (relative U V i).re),
      mean (fun i => (relative U V i).imK)⟩ : ℂ) =
    (⟨U.t,-U.s⟩ : ℂ)*(⟨V.t,V.s⟩ : ℂ) +
    (⟨mean U.x,-mean U.y⟩ : ℂ)*(⟨mean V.x,mean V.y⟩ : ℂ) +
      (conj (mode U.x+Complex.I*mode U.y)*(mode V.x+Complex.I*mode V.y) +
      (mode U.x-Complex.I*mode U.y)*conj (mode V.x-Complex.I*mode V.y)) := by
  rw [polarization_identity]
  apply Complex.ext <;>
    simp [relative_mean_re, relative_mean_imK, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] <;> ring

end D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction

/-- Opposite circular polarization cross sum; exact unit-disk monotonicity. -/
theorem cross_polarization_bound (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : b ≤ a) (hcd : d ≤ c)
    (h1 : a^2+b^2=4) (h2 : c^2+d^2=4)
    (hp : a*b ≤ 10/11) (hq : c*d ≤ 10/11) :
    a*d+b*c ≤ 20/11 := by
  rcases le_total b d with hbd | hdb
  · have hca : c ≤ a := by
      apply (sq_le_sq₀ hc ha).mp
      nlinarith [mul_nonneg (sub_nonneg.mpr hbd) (add_nonneg hb hd)]
    have hsum : 0 < a+c := by
      by_contra! hs
      have hz : a=0 ∧ c=0 := by constructor <;> linarith
      have hb0 : b=0 := by rw [hz.1] at hab; linarith
      nlinarith
    have heq : (a-c)*(a+c)=(d-b)*(d+b) := by nlinarith
    have hbound : (d-b)*(d+b)≤(d-b)*(a+c) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hbd)
    have hdiff : a-c ≤ d-b :=
      (mul_le_mul_iff_right₀ hsum).mp (by simpa [mul_comm] using heq.trans_le hbound)
    have hp1 : (a-c)*d ≤ (d-b)*d :=
      mul_le_mul_of_nonneg_right hdiff hd
    have hp2 : (d-b)*d ≤ (d-b)*c :=
      mul_le_mul_of_nonneg_left hcd (sub_nonneg.mpr hbd)
    nlinarith [hp1.trans hp2]
  · have hac : a ≤ c := by
      apply (sq_le_sq₀ ha hc).mp
      nlinarith [mul_nonneg (sub_nonneg.mpr hdb) (add_nonneg hb hd)]
    have hsum : 0 < a+c := by
      by_contra! hs
      have hz : a=0 ∧ c=0 := by constructor <;> linarith
      have hb0 : b=0 := by rw [hz.1] at hab; linarith
      nlinarith
    have heq : (c-a)*(a+c)=(b-d)*(b+d) := by nlinarith
    have hbound : (b-d)*(b+d)≤(b-d)*(a+c) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hdb)
    have hdiff : c-a ≤ b-d :=
      (mul_le_mul_iff_right₀ hsum).mp (by simpa [mul_comm] using heq.trans_le hbound)
    have hp1 : (c-a)*b ≤ (b-d)*b :=
      mul_le_mul_of_nonneg_right hdiff hb
    have hp2 : (b-d)*b ≤ (b-d)*a :=
      mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hdb)
    nlinarith [hp1.trans hp2]

/-- The actual pair of centered circular-polarization magnitudes has
sum of squares four and product twice the absolute covariance. -/
theorem actual_polarization_magnitudes (D : Incident) :
    ‖mode D.x+Complex.I*mode D.y‖^2 +
      ‖mode D.x-Complex.I*mode D.y‖^2=4 ∧
    ‖mode D.x+Complex.I*mode D.y‖ *
      ‖mode D.x-Complex.I*mode D.y‖=2*|covariance D| := by
  let p := mode D.x
  let q := mode D.y
  let S := (conj p*q).im
  let C := covariance D
  have ⟨hp,hq⟩ := actual_mode_gates D
  change Complex.normSq p=1 at hp
  change Complex.normSq q=1 at hq
  have hP := polarization_plus p q
  have hQ := polarization_minus p q
  rw [← Complex.sq_norm, hp,hq] at hP hQ
  change ‖p+Complex.I*q‖^2=1+1-2*S at hP
  change ‖p-Complex.I*q‖^2=1+1+2*S at hQ
  have hN : Complex.normSq (conj p*q)=1 := by
    rw [Complex.normSq_mul,Complex.normSq_conj,hp,hq,mul_one]
  have hSC : C^2+S^2=1 := by
    simpa [C,S,covariance,p,q,Complex.normSq_apply,pow_two] using hN
  change ‖p+Complex.I*q‖^2+‖p-Complex.I*q‖^2=4 ∧
    ‖p+Complex.I*q‖*‖p-Complex.I*q‖=2*|C|
  constructor
  · linarith
  · have he : (‖p+Complex.I*q‖*‖p-Complex.I*q‖)^2=(2*|C|)^2 := by
      rw [mul_pow,hP,hQ,mul_pow,sq_abs]
      nlinarith
    apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (by norm_num) (abs_nonneg _))).mp
    exact he

end D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction

/-- Actual circular polarizations of the centered incident mixed signal. -/
def polPlus (D : Incident) : ℂ := mode D.x+Complex.I*mode D.y
def polMinus (D : Incident) : ℂ := mode D.x-Complex.I*mode D.y
def centeredRelative (U V : Incident) : ℂ :=
  conj (polPlus U)*polPlus V + polMinus U*conj (polMinus V)

private theorem prod_ge (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h1 : 34/9 ≤ a^2) (h2 : 34/9 ≤ c^2) : 34/9 ≤ a*c := by
  rcases le_total a c with h|h
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg hc (sub_nonneg.mpr h)]

private theorem prod_le (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h1 : a^2 ≤ 2/9) (h2 : c^2 ≤ 2/9) : a*c ≤ 2/9 := by
  rcases le_total a c with h|h
  · nlinarith [mul_nonneg hc (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]

private theorem actual_pol_cases (D : Incident)
    (hm : (mean D.x)^2+(mean D.y)^2 ≤ 9/64) :
    (‖polPlus D‖^2 ≤ 2/9 ∧ 34/9 ≤ ‖polMinus D‖^2 ∧
       ‖polPlus D‖ ≤ ‖polMinus D‖) ∨
    (‖polMinus D‖^2 ≤ 2/9 ∧ 34/9 ≤ ‖polPlus D‖^2 ∧
       ‖polMinus D‖ ≤ ‖polPlus D‖) := by
  let S := (conj (mode D.x)*mode D.y).im
  have h := actual_disk_handedness D hm
  change 8/9 < |S| at h
  have ⟨hp,hq⟩ := actual_mode_gates D
  have hP := polarization_plus (mode D.x) (mode D.y)
  have hQ := polarization_minus (mode D.x) (mode D.y)
  rw [← Complex.sq_norm,hp,hq] at hP hQ
  change ‖polPlus D‖^2=1+1-2*S at hP
  change ‖polMinus D‖^2=1+1+2*S at hQ
  rcases le_total 0 S with hs | hs
  · rw [abs_of_nonneg hs] at h
    left
    refine ⟨by linarith,by linarith,?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith
  · rw [abs_of_nonpos hs] at h
    right
    refine ⟨by linarith,by linarith,?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith

/-- Full actual centered-relative mean annulus/disk dichotomy. This
is the two-handedness gate required by the written mean-plane no-go. -/
theorem actual_centered_relative_dichotomy (U V : Incident)
    (hU : (mean U.x)^2+(mean U.y)^2 ≤ 9/64)
    (hV : (mean V.x)^2+(mean V.y)^2 ≤ 9/64) :
    (32/9 ≤ ‖centeredRelative U V‖ ∧ ‖centeredRelative U V‖ ≤ 4) ∨
      ‖centeredRelative U V‖ ≤ 20/11 := by
  let a := ‖polPlus U‖
  let b := ‖polMinus U‖
  let c := ‖polPlus V‖
  let d := ‖polMinus V‖
  let X := conj (polPlus U)*polPlus V
  let Y := polMinus U*conj (polMinus V)
  have hx : ‖X‖=a*c := by simp [X,a,c,Complex.norm_mul,Complex.norm_conj]
  have hy : ‖Y‖=b*d := by simp [Y,b,d,Complex.norm_mul,Complex.norm_conj]
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have ⟨hsU,hpU⟩ := actual_polarization_magnitudes U
  have ⟨hsV,hpV⟩ := actual_polarization_magnitudes V
  change a^2+b^2=4 at hsU
  change c^2+d^2=4 at hsV
  change a*b=2*|covariance U| at hpU
  change c*d=2*|covariance V| at hpV
  have hpu : a*b≤10/11 := by linarith [actual_disk_covariance U hU]
  have hpv : c*d≤10/11 := by linarith [actual_disk_covariance V hV]
  have hupper := norm_add_le X Y
  rw [hx,hy] at hupper
  have hlo1 := norm_sub_norm_le X (-Y)
  rw [norm_neg,sub_neg_eq_add,hx,hy] at hlo1
  have hlo2 := norm_sub_norm_le Y (-X)
  rw [norm_neg,sub_neg_eq_add,add_comm Y X,hy,hx] at hlo2
  have h4 : ‖X+Y‖≤4 := by nlinarith [sq_nonneg (a-c),sq_nonneg (b-d)]
  have hcaseU := actual_pol_cases U hU
  have hcaseV := actual_pol_cases V hV
  change (a^2 ≤ 2/9 ∧ 34/9 ≤ b^2 ∧ a≤b) ∨
    (b^2 ≤ 2/9 ∧ 34/9 ≤ a^2 ∧ b≤a) at hcaseU
  change (c^2 ≤ 2/9 ∧ 34/9 ≤ d^2 ∧ c≤d) ∨
    (d^2 ≤ 2/9 ∧ 34/9 ≤ c^2 ∧ d≤c) at hcaseV
  change (32/9 ≤ ‖X+Y‖ ∧ ‖X+Y‖≤4) ∨ ‖X+Y‖≤20/11
  rcases hcaseU with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
    rcases hcaseV with ⟨h5,h6,h7⟩ | ⟨h5,h6,h7⟩
  · left
    exact ⟨by linarith [prod_ge b d hb hd h2 h6,prod_le a c ha hc h1 h5],h4⟩
  · right
    have h := cross_polarization_bound b a c d hb ha hc hd h3 h7
      (by linarith [hsU]) hsV (by nlinarith [hpu]) hpv
    linarith
  · right
    have h := cross_polarization_bound a b d c ha hb hd hc h3 h7
      hsU (by linarith [hsV]) hpu (by nlinarith [hpv])
    linarith
  · left
    exact ⟨by linarith [prod_ge a c ha hc h2 h6,prod_le b d hb hd h1 h5],h4⟩

end D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean


open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction

private def signOne (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
private theorem signOne_sq (x : ℝ) : signOne x ^ 2=1 := by
  unfold signOne
  split <;> norm_num
private theorem signOne_cases (x : ℝ) : signOne x=1 ∨ signOne x= -1 := by
  unfold signOne
  split <;> simp

private theorem signOne_abs_diff (x : ℝ) (hx : |x| ≤ 1) :
    |x-signOne x|=1-|x| := by
  unfold signOne
  split
  · rename_i h
    rw [abs_of_nonneg h] at hx ⊢
    rw [abs_of_nonpos (by linarith)]
    ring
  · rename_i h
    rw [abs_of_nonpos (le_of_not_ge h)] at hx ⊢
    rw [abs_of_nonneg (by linarith)]
    ring

private theorem norm_pair_le_sum_abs (x y : ℝ) :
    ‖(⟨x,y⟩ : ℂ)‖ ≤ |x|+|y| := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply]
  nlinarith [sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]

private theorem intercept_error (a t : ℝ)
    (ha : a^2≤9/64) (ht : t^2=1-a^2) :
    |t-signOne t|≤(8/15)*a^2 := by
  have hta : 7/8 ≤ |t| := by
    apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs,ht]
    linarith
  have ht1 : |t|≤1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs,ht]
    nlinarith
  rw [signOne_abs_diff t ht1]
  have he : (1-|t|)*(1+|t|)=a^2 := by nlinarith [sq_abs t]
  have hm : (1-|t|)*(15/8) ≤ (1-|t|)*(1+|t|) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

private def intU (D : Incident) : ℂ := ⟨D.t,-D.s⟩
private def intV (D : Incident) : ℂ := ⟨D.t,D.s⟩
private def intU0 (D : Incident) : ℂ := ⟨signOne D.t,-signOne D.s⟩
private def intV0 (D : Incident) : ℂ := ⟨signOne D.t,signOne D.s⟩
private def mixedMean (D : Incident) : ℂ := ⟨mean D.x,mean D.y⟩

private theorem actual_int_error_U (D : Incident)
    (hm : (mean D.x)^2+(mean D.y)^2≤9/64) :
    ‖intU D-intU0 D‖≤(8/15)*((mean D.x)^2+(mean D.y)^2) := by
  have ⟨ht,hs⟩ := actual_mean_gates D
  have ha := intercept_error (mean D.x) D.t (by nlinarith) ht
  have hb := intercept_error (mean D.y) D.s (by nlinarith) hs
  have he : intU D-intU0 D=(⟨D.t-signOne D.t,-(D.s-signOne D.s)⟩ : ℂ) := by
    apply Complex.ext <;> simp [intU,intU0]
    ring
  rw [he]
  have h := norm_pair_le_sum_abs (D.t-signOne D.t) (-(D.s-signOne D.s))
  rw [abs_neg] at h
  linarith

private theorem actual_int_error_V (D : Incident)
    (hm : (mean D.x)^2+(mean D.y)^2≤9/64) :
    ‖intV D-intV0 D‖≤(8/15)*((mean D.x)^2+(mean D.y)^2) := by
  have ⟨ht,hs⟩ := actual_mean_gates D
  have ha := intercept_error (mean D.x) D.t (by nlinarith) ht
  have hb := intercept_error (mean D.y) D.s (by nlinarith) hs
  have he : intV D-intV0 D=(⟨D.t-signOne D.t,D.s-signOne D.s⟩ : ℂ) := by
    apply Complex.ext <;> simp [intV,intV0]
  rw [he]
  have h := norm_pair_le_sum_abs (D.t-signOne D.t) (D.s-signOne D.s)
  linarith

private theorem actual_intU0_bound (D : Incident) : ‖intU0 D‖≤10/7 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm]
  simp [intU0,Complex.normSq_apply,← pow_two,signOne_sq]
  norm_num

private theorem actual_intV_bound (D : Incident) : ‖intV D‖≤10/7 := by
  have ⟨ht,hs⟩ := actual_mean_gates D
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm]
  simp [intV,Complex.normSq_apply,← pow_two]
  nlinarith

private theorem actual_mixedMean_bound (D : Incident)
    (hm : (mean D.x)^2+(mean D.y)^2≤9/64) :
    ‖mixedMean D‖≤3/8 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm]
  simp [mixedMean,Complex.normSq_apply,← pow_two]
  linarith

def rawM (U V : Incident) : ℂ :=
  intU U*intV V + conj (mixedMean U)*mixedMean V
def axisM (U V : Incident) : ℂ := intU0 U*intV0 V

/-- The actual relative mean intercept is within 9/25 of a signed
coordinate-axis point, throughout the closed radius-three-eighth disk. -/
theorem actual_intercept_axis_error (U V : Incident)
    (hU : (mean U.x)^2+(mean U.y)^2≤9/64)
    (hV : (mean V.x)^2+(mean V.y)^2≤9/64) :
    ‖rawM U V-axisM U V‖<9/25 := by
  have hiU := actual_int_error_U U hU
  have hiV := actual_int_error_V V hV
  have he : rawM U V-axisM U V =
      ((intU U-intU0 U)*intV V + intU0 U*(intV V-intV0 V)) +
        conj (mixedMean U)*mixedMean V := by
    unfold rawM axisM
    ring
  rw [he]
  have hsum := norm_add_le ((intU U-intU0 U)*intV V + intU0 U*(intV V-intV0 V))
    (conj (mixedMean U)*mixedMean V)
  have hsum2 := norm_add_le ((intU U-intU0 U)*intV V) (intU0 U*(intV V-intV0 V))
  rw [Complex.norm_mul,Complex.norm_mul] at hsum2
  rw [Complex.norm_mul,Complex.norm_conj] at hsum
  have h1 : ‖intU U-intU0 U‖*‖intV V‖≤
      ((8/15)*(9/64))*(10/7) := by
    apply mul_le_mul
    · linarith
    · exact actual_intV_bound V
    · exact norm_nonneg _
    · norm_num
  have h2 : ‖intU0 U‖*‖intV V-intV0 V‖≤
      (10/7)*((8/15)*(9/64)) := by
    apply mul_le_mul
    · exact actual_intU0_bound U
    · linarith
    · exact norm_nonneg _
    · norm_num
  have h3 : ‖mixedMean U‖*‖mixedMean V‖≤(3/8)*(3/8) :=
    mul_le_mul (actual_mixedMean_bound U hU) (actual_mixedMean_bound V hV)
      (norm_nonneg _) (by norm_num)
  linarith

end D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean


namespace D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction

private theorem actual_relative_BD_bound (U V : Incident)
    (hU : (mean U.x)^2+(mean U.y)^2≤9/64)
    (hV : (mean V.x)^2+(mean V.y)^2≤9/64) :
    (mean (fun i => (relative U V i).imI))^2 +
      (mean (fun i => (relative U V i).imJ))^2≤9/8 := by
  rw [relative_mean_imI,relative_mean_imJ]
  let a := mean U.x
  let b := mean U.y
  let c := mean V.x
  let e := mean V.y
  let BU := -V.t*a+V.s*b
  let DU := V.s*a+V.t*b
  let BV := U.t*c-U.s*e
  let DV := -U.s*c-U.t*e
  change (a^2+b^2≤9/64) at hU
  change (c^2+e^2≤9/64) at hV
  have ⟨htU,hsU⟩ := actual_mean_gates U
  have ⟨htV,hsV⟩ := actual_mean_gates V
  have hu : U.t^2+U.s^2≤2 := by nlinarith
  have hv : V.t^2+V.s^2≤2 := by nlinarith
  have h1 : BU^2+DU^2=(V.t^2+V.s^2)*(a^2+b^2) := by dsimp [BU,DU]; ring
  have h2 : BV^2+DV^2=(U.t^2+U.s^2)*(c^2+e^2) := by dsimp [BV,DV]; ring
  have h1' : BU^2+DU^2≤9/32 := by
    rw [h1]
    have h := mul_le_mul hv hU (by positivity) (by norm_num : (0:ℝ)≤2)
    linarith
  have h2' : BV^2+DV^2≤9/32 := by
    rw [h2]
    have h := mul_le_mul hu hV (by positivity) (by norm_num : (0:ℝ)≤2)
    linarith
  have h3 : (BU+BV)^2+(DU+DV)^2≤9/8 := by
    nlinarith [sq_nonneg (BU-BV),sq_nonneg (DU-DV)]
  change (-V.t*a+V.s*b+U.t*c-U.s*e)^2+
    (V.s*a+V.t*b-U.s*c-U.t*e)^2≤9/8
  dsimp [BU,BV,DU,DV] at h3
  nlinarith

private theorem sqrt6_pos : 0<Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
private theorem sqrt6_sq : (Real.sqrt 6)^2=6 := Real.sq_sqrt (by norm_num)
private theorem sqrt6_bounds : 39/16<Real.sqrt 6 ∧ Real.sqrt 6<49/20 := by
  have hsq := sqrt6_sq
  have hp := sqrt6_pos
  constructor
  · exact (sq_lt_sq₀ (by norm_num) hp.le).mp (by rw [hsq]; norm_num)
  · exact (sq_lt_sq₀ hp.le (by norm_num)).mp (by rw [hsq]; norm_num)

/-- Difference to the corresponding signed radius-sqrt(6) endpoint
is controlled by the square of the other physical component. -/
private theorem signed_corner_component (A B : ℝ)
    (hgate : A^2+B^2=6) (hB : B^2≤9/8) :
    |signOne A*Real.sqrt 6-A|≤(5/23)*B^2 := by
  have hA : 11/5≤|A| := by
    apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs]
    linarith
  have hA' : |A|≤Real.sqrt 6 := by
    apply (sq_le_sq₀ (abs_nonneg _) sqrt6_pos.le).mp
    rw [sq_abs,sqrt6_sq]
    nlinarith
  have hdiff : |signOne A*Real.sqrt 6-A|=Real.sqrt 6-|A| := by
    unfold signOne
    split
    · rename_i h
      rw [abs_of_nonneg h] at hA' ⊢
      rw [one_mul,abs_of_nonneg (by linarith)]
    · rename_i h
      rw [abs_of_nonpos (le_of_not_ge h)] at hA' ⊢
      rw [neg_one_mul,abs_of_nonpos (by linarith)]
      ring
  rw [hdiff]
  have hs : (Real.sqrt 6-|A|)*(Real.sqrt 6+|A|)=B^2 := by
    nlinarith [sqrt6_sq,sq_abs A]
  have hlow : 23/5≤Real.sqrt 6+|A| := by
    have hh := sqrt6_bounds.1
    linarith
  have h := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hA')
  nlinarith

def relAF (U V : Incident) : ℂ :=
  ⟨mean (fun i => (relative U V i).re),mean (fun i => (relative U V i).imK)⟩
def corner (U V : Incident) : ℂ :=
  ⟨signOne (relAF U V).re*Real.sqrt 6,
   signOne (relAF U V).im*Real.sqrt 6⟩

/-- Under both relative mean gates, the literal AF point is close to
its signed sqrt(6) corner by the exact BD mean bound. -/
theorem actual_corner_error (U V : Incident)
    (hU : (mean U.x)^2+(mean U.y)^2≤9/64)
    (hV : (mean V.x)^2+(mean V.y)^2≤9/64)
    (hA : (mean (fun i => (relative U V i).re))^2 +
      (mean (fun i => (relative U V i).imI))^2=6)
    (hF : (mean (fun i => (relative U V i).imJ))^2 +
      (mean (fun i => (relative U V i).imK))^2=6) :
    ‖corner U V-relAF U V‖≤45/184 := by
  let A := mean (fun i => (relative U V i).re)
  let B := mean (fun i => (relative U V i).imI)
  let D := mean (fun i => (relative U V i).imJ)
  let F := mean (fun i => (relative U V i).imK)
  have hBD := actual_relative_BD_bound U V hU hV
  change B^2+D^2≤9/8 at hBD
  change A^2+B^2=6 at hA
  change D^2+F^2=6 at hF
  have ha := signed_corner_component A B hA (by nlinarith)
  have hf := signed_corner_component F D (by linarith) (by nlinarith)
  have he : corner U V-relAF U V=(⟨signOne A*Real.sqrt 6-A,signOne F*Real.sqrt 6-F⟩ : ℂ) := by
    apply Complex.ext <;> simp [corner,relAF,A,F]
  rw [he]
  have h := norm_pair_le_sum_abs (signOne A*Real.sqrt 6-A) (signOne F*Real.sqrt 6-F)
  linarith

end D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean


namespace D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction

private theorem axisM_cases (U V : Incident) :
    axisM U V=2 ∨ axisM U V= -2 ∨ axisM U V=2*Complex.I ∨
      axisM U V= -2*Complex.I := by
  rcases signOne_cases U.t with htU|htU <;>
    rcases signOne_cases U.s with hsU|hsU <;>
    rcases signOne_cases V.t with htV|htV <;>
    rcases signOne_cases V.s with hsV|hsV <;>
    simp [axisM,intU0,intV0,htU,hsU,htV,hsV,Complex.ext_iff,
      Complex.mul_re,Complex.mul_im] <;> norm_num

private theorem corner_distance_sq (U V : Incident) :
    ‖corner U V-axisM U V‖^2=16-4*Real.sqrt 6 ∨
      ‖corner U V-axisM U V‖^2=16+4*Real.sqrt 6 := by
  rcases axisM_cases U V with hM|hM|hM|hM <;>
    rcases signOne_cases (relAF U V).re with hA|hA <;>
    rcases signOne_cases (relAF U V).im with hF|hF <;>
    rw [Complex.sq_norm,hM] <;>
    simp [corner,hA,hF,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;>
    first | left; nlinarith [sqrt6_sq] | right; nlinarith [sqrt6_sq]

/-- Every actual signed target corner is separated from its signed
axis reference, independently of the relative mean hypotheses. -/
theorem actual_corner_distance (U V : Incident) :
    49/20<‖corner U V-axisM U V‖ ∧
    (‖corner U V-axisM U V‖<5/2 ∨ 5<‖corner U V-axisM U V‖) := by
  have h := corner_distance_sq U V
  have hs := sqrt6_bounds
  have hh := norm_nonneg (corner U V-axisM U V)
  rcases h with h|h
  · constructor
    · apply (sq_lt_sq₀ (by norm_num) hh).mp
      rw [h]
      linarith
    · left
      apply (sq_lt_sq₀ hh (by norm_num)).mp
      rw [h]
      linarith
  · constructor
    · apply (sq_lt_sq₀ (by norm_num) hh).mp
      rw [h]
      linarith
    · right
      apply (sq_lt_sq₀ (by norm_num) hh).mp
      rw [h]
      linarith

private theorem actual_plane_eq (U V : Incident) :
    relAF U V=rawM U V+centeredRelative U V := by
  rw [relAF,actual_relative_mean_plane]
  simp [rawM,intU,intV,mixedMean,centeredRelative,polPlus,polMinus]
  left
  apply Complex.ext <;> simp

/-- Full actual radius-three-eighth mean disk exclusion, using only
the two normalized relative mean gates, not the nonzero modes. -/
theorem actual_mean_disk_obstruction (U V : Incident)
    (hU : (mean U.x)^2+(mean U.y)^2≤9/64)
    (hV : (mean V.x)^2+(mean V.y)^2≤9/64)
    (hA : (mean (fun i => (relative U V i).re))^2 +
      (mean (fun i => (relative U V i).imI))^2=6)
    (hF : (mean (fun i => (relative U V i).imJ))^2 +
      (mean (fun i => (relative U V i).imK))^2=6) : False := by
  have hM := actual_intercept_axis_error U V hU hV
  have hZ := actual_corner_error U V hU hV hA hF
  have hD := actual_corner_distance U V
  have hR := actual_centered_relative_dichotomy U V hU hV
  have he : (corner U V-axisM U V)-centeredRelative U V =
      (corner U V-relAF U V)+(rawM U V-axisM U V) := by
    rw [actual_plane_eq]
    ring
  have hN : ‖(corner U V-axisM U V)-centeredRelative U V‖<5/8 := by
    rw [he]
    have hh := norm_add_le (corner U V-relAF U V) (rawM U V-axisM U V)
    linarith
  have hclose1 := norm_sub_norm_le (corner U V-axisM U V) (centeredRelative U V)
  have hclose2 := norm_sub_norm_le (centeredRelative U V) (corner U V-axisM U V)
  have hclose2' : ‖centeredRelative U V‖ - ‖corner U V-axisM U V‖ ≤
      ‖(corner U V-axisM U V)-centeredRelative U V‖ := by
    calc
      _ ≤ ‖centeredRelative U V-(corner U V-axisM U V)‖ := hclose2
      _ = _ := norm_sub_rev _ _
  exact corner_separation _ _ hD.1 hD.2 (hclose1.trans_lt hN) (hclose2'.trans_lt hN) hR

/-- In particular actual relative complex Fourier flatness on both
physical components is impossible throughout the disk. -/
theorem actual_mean_disk_not_flat (U V : Incident)
    (hU : (mean U.x)^2+(mean U.y)^2≤9/64)
    (hV : (mean V.x)^2+(mean V.y)^2≤9/64)
    (hA : flatPair (fun i => (relative U V i).re) (fun i => (relative U V i).imI) 6)
    (hF : flatPair (fun i => (relative U V i).imJ) (fun i => (relative U V i).imK) 6) :
    False := by
  apply actual_mean_disk_obstruction U V hU hV
  · simpa [Complex.normSq_apply,pow_two] using hA.1
  · simpa [Complex.normSq_apply,pow_two] using hF.1

end D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
