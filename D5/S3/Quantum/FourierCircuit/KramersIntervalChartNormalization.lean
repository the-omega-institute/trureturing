/- GID: D5/S3/Quantum/FourierCircuit/KramersIntervalChartNormalization
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersIntervalChartNormalization
   mirror-E: none(waiver:physical-interval-chart-normalization)
   anchors: []
   utility: none
   digest: Exact covariance floor and symmetry normalization of the literal full relative Fourier chart. -/
import D5.S3.Quantum.FourierCircuit.KramersFullPhaseUniqueness
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization
open Complex
open scoped ComplexConjugate
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes

/-- The exact small covariance implication used to avoid division by zero
in the phase recovery interval chart. -/
theorem actual_small_covariance_mean (U : Incident)
    (hc : |covariance U|≤1/4) :
    (mean U.x)^2+(mean U.y)^2≤1/12 := by
  let a:=mean U.x
  let b:=mean U.y
  let C:=covariance U
  change |C|≤1/4 at hc
  have hC1 := (abs_le.mp hc).1
  have hC2 := (abs_le.mp hc).2
  have hC : C^2≤(1/16:ℝ) := by
    nlinarith only [mul_nonneg (show 0≤C+1/4 by linarith) (show 0≤1/4-C by linarith)]
  have hcov := actual_mean_covariance U
  change a^2+b^2+2*C*a*b=C^2 at hcov
  have hp : -(a^2+b^2)/4≤2*C*a*b := by
    rcases le_or_gt 0 C with h | h
    · have h1 := mul_nonneg h (sq_nonneg (a+b))
      have h2 := mul_nonneg (show 0≤1/4-C by linarith) (show 0≤a^2+b^2 by positivity)
      nlinarith only [h1,h2]
    · have h1 := mul_nonneg (show 0≤ -C by linarith) (sq_nonneg (a-b))
      have h2 := mul_nonneg (show 0≤1/4+C by linarith) (show 0≤a^2+b^2 by positivity)
      nlinarith only [h1,h2]
  change a^2+b^2≤1/12
  linarith only [hC,hcov,hp]

/-- Literal comparison compatibility, without extra frame-level assumptions. -/
def Compatible (U V : Incident) : Prop :=
  flatPair (relA U V) (relB U V) 6 ∧
  flatPair (relD U V) (relF U V) 6

theorem actual_covariance_floor (U V : Incident) (h : Compatible U V) :
    1/4 < |covariance U| ∨ 1/4 < |covariance V| := by
  by_contra! hh
  have hU:=actual_small_covariance_mean U hh.1
  have hV:=actual_small_covariance_mean V hh.2
  exact actual_mean_disk_not_flat U V (by linarith) (by linarith) h.1 h.2

private theorem neg_mean (x : Fin 3→ℝ) :
    mean (fun i=> -x i) = -mean x := by
  simp [mean]
  ring
private theorem neg_mode (x : Fin 3→ℝ) :
    mode (fun i=> -x i) = -mode x := by
  apply Complex.ext <;> simp [mode] <;> ring

theorem flatPair_neg_left (x y : Fin 3→ℝ) (m : ℝ)
    (h : flatPair x y m) : flatPair (fun i => -x i) y m := by
  rw [flatPair_gate_iff] at h ⊢
  rcases h with ⟨h1,h2,h3⟩
  refine ⟨by simpa [neg_mean] using h1,?_,by simpa [neg_mode] using h3⟩
  simp [neg_mode,Complex.mul_im,Complex.conj_re,Complex.conj_im] at h2 ⊢
  linarith

theorem flatPair_neg_right (x y : Fin 3→ℝ) (m : ℝ)
    (h : flatPair x y m) : flatPair x (fun i => -y i) m := by
  rw [flatPair_gate_iff] at h ⊢
  rcases h with ⟨h1,h2,h3⟩
  refine ⟨by simpa [neg_mean] using h1,?_,by simpa [neg_mode] using h3⟩
  simp [neg_mode,Complex.mul_im,Complex.conj_re,Complex.conj_im] at h2 ⊢
  linarith

theorem flatPair_swap (x y : Fin 3→ℝ) (m : ℝ)
    (h : flatPair x y m) : flatPair y x m := by
  rw [flatPair_gate_iff] at h ⊢
  refine ⟨by linarith only [h.1],?_ ,by linarith only [h.2.2]⟩
  simp [Complex.mul_im,Complex.conj_re,Complex.conj_im] at h ⊢
  linarith only [h.2.1]

def negIncident (U : Incident) : Incident where
  x := fun i => -U.x i
  y := fun i => -U.y i
  s := -U.s
  t := -U.t
  row_norm := by
    intro i
    simpa [scaledRow,Quaternion.normSq, pow_two] using U.row_norm i
  alpha_flat := by
    simpa using flatPair_neg_right _ _ _ (flatPair_neg_left _ _ _ U.alpha_flat)
  beta_flat := flatPair_neg_right _ _ _ (flatPair_neg_left _ _ _ U.beta_flat)

def conjugateIIncident (U : Incident) : Incident where
  x := U.x
  y := fun i => -U.y i
  s := -U.s
  t := U.t
  row_norm := by
    intro i
    simpa [scaledRow,Quaternion.normSq,pow_two] using U.row_norm i
  alpha_flat := U.alpha_flat
  beta_flat := flatPair_neg_right _ _ _ (flatPair_neg_left _ _ _ U.beta_flat)

def rightKIncident (U : Incident) : Incident where
  x := fun i => -U.y i
  y := U.x
  s := U.t
  t := -U.s
  row_norm := by
    intro i
    have h := U.row_norm i
    simp [scaledRow, Quaternion.normSq] at h ⊢
    linarith
  alpha_flat := by
    simpa using flatPair_neg_left _ _ _ (flatPair_swap _ _ _ U.beta_flat)
  beta_flat := by
    simpa using flatPair_neg_left _ _ _ (flatPair_swap _ _ _ U.alpha_flat)

def conjugateKIncident (U : Incident) : Incident where
  x := U.x
  y := U.y
  s := -U.s
  t := -U.t
  row_norm := by
    intro i
    simpa [scaledRow,Quaternion.normSq,pow_two] using U.row_norm i
  alpha_flat := by simpa using flatPair_neg_right _ _ _ U.alpha_flat
  beta_flat := flatPair_neg_left _ _ _ U.beta_flat

theorem neg_covMode (U : Incident) :
    covMode (negIncident U)=covMode U := by
  simp [covMode,negIncident,neg_mode]

theorem conjugateI_covMode (U : Incident) :
    covMode (conjugateIIncident U)= -covMode U := by
  simp [covMode,conjugateIIncident,neg_mode]

theorem rightK_covMode (U : Incident) :
    covMode (rightKIncident U)= -conj (covMode U) := by
  simp [covMode,rightKIncident,neg_mode,mul_comm]

theorem conjugateK_covMode (U : Incident) :
    covMode (conjugateKIncident U)=covMode U := rfl

theorem compatible_swap (U V : Incident) (h : Compatible U V) :
    Compatible V U := by
  rcases h with ⟨ha,hb⟩
  constructor
  · convert flatPair_neg_right _ _ _ ha using 1 <;> funext i <;>
      simp [relA,relB,relative,scaledRow] <;> ring
  · convert flatPair_neg_right _ _ _ (flatPair_neg_left _ _ _ hb) using 1 <;>
      funext i <;> simp [relD,relF,relative,scaledRow] <;> ring

theorem compatible_neg_left (U V : Incident) (h : Compatible U V) :
    Compatible (negIncident U) V := by
  rcases h with ⟨ha,hb⟩
  constructor
  · convert flatPair_neg_right _ _ _ (flatPair_neg_left _ _ _ ha) using 1 <;>
      funext i <;> simp [relA,relB,relative,scaledRow,negIncident] <;> ring
  · convert flatPair_neg_right _ _ _ (flatPair_neg_left _ _ _ hb) using 1 <;>
      funext i <;> simp [relD,relF,relative,scaledRow,negIncident] <;> ring

theorem compatible_neg_right (U V : Incident) (h : Compatible U V) :
    Compatible U (negIncident V) :=
  compatible_swap _ _ (compatible_neg_left _ _ (compatible_swap _ _ h))

theorem compatible_conjugateI (U V : Incident) (h : Compatible U V) :
    Compatible (conjugateIIncident U) (conjugateIIncident V) := by
  rcases h with ⟨ha,hb⟩
  constructor
  · convert ha using 1 <;> funext i <;>
      simp [relA,relB,relative,scaledRow,conjugateIIncident]
  · convert flatPair_neg_right _ _ _ (flatPair_neg_left _ _ _ hb) using 1 <;>
      funext i <;> simp [relD,relF,relative,scaledRow,conjugateIIncident] <;> ring

theorem compatible_rightK (U V : Incident) (h : Compatible U V) :
    Compatible U (rightKIncident V) := by
  rcases h with ⟨ha,hb⟩
  constructor
  · convert flatPair_neg_left _ _ _ (flatPair_swap _ _ _ hb) using 1 <;>
      funext i <;> simp [relA,relB,relD,relF,relative,scaledRow,rightKIncident] <;> ring
  · convert flatPair_neg_left _ _ _ (flatPair_swap _ _ _ ha) using 1 <;>
      funext i <;> simp [relA,relB,relD,relF,relative,scaledRow,rightKIncident]
    all_goals ring

theorem compatible_rightK_both (U V : Incident) (h : Compatible U V) :
    Compatible (rightKIncident U) (rightKIncident V) :=
  compatible_swap _ _ (compatible_rightK _ _ (compatible_swap _ _ (compatible_rightK _ _ h)))

theorem compatible_conjugateK (U V : Incident) (h : Compatible U V) :
    Compatible (conjugateKIncident U) (conjugateKIncident V) := by
  rcases h with ⟨ha,hb⟩
  constructor
  · convert flatPair_neg_right _ _ _ ha using 1 <;> funext i <;>
      simp [relA,relB,relative,scaledRow,conjugateKIncident]
    all_goals ring
  · convert flatPair_neg_left _ _ _ hb using 1 <;> funext i <;>
      simp [relD,relF,relative,scaledRow,conjugateKIncident]
    all_goals ring

theorem abs_cov_neg (U : Incident) :
    |covariance (negIncident U)|=|covariance U| := by
  change |(covMode (negIncident U)).re|=|(covMode U).re|
  rw [neg_covMode]

theorem abs_cov_conjugateI (U : Incident) :
    |covariance (conjugateIIncident U)|=|covariance U| := by
  change |(covMode (conjugateIIncident U)).re|=|(covMode U).re|
  simp [conjugateI_covMode]

theorem abs_cov_rightK (U : Incident) :
    |covariance (rightKIncident U)|=|covariance U| := by
  change |(covMode (rightKIncident U)).re|=|(covMode U).re|
  simp [rightK_covMode]

theorem abs_cov_conjugateK (U : Incident) :
    |covariance (conjugateKIncident U)|=|covariance U| := rfl

/-- Exact normalization of the four offset signs; the covariance magnitudes
are preserved individually even when one or both offsets vanish. -/
theorem normalize_offsets (U V : Incident) (h : Compatible U V) :
    ∃ U' V' : Incident, Compatible U' V' ∧
      0≤U'.t ∧ 0≤U'.s ∧ 0≤V'.t ∧ 0≤V'.s ∧
      |covariance U'|=|covariance U| ∧ |covariance V'|=|covariance V| := by
  have h1 : ∃ A : Incident, Compatible A V ∧ 0≤A.t ∧
      |covariance A|=|covariance U| := by
    by_cases ht : 0≤U.t
    · exact ⟨U,h,ht,rfl⟩
    · exact ⟨negIncident U,compatible_neg_left _ _ h,by
        change 0≤ -U.t; linarith,abs_cov_neg U⟩
  obtain ⟨A,hA,htA,hcA⟩ := h1
  have h2 : ∃ B W : Incident, Compatible B W ∧ 0≤B.t ∧ 0≤B.s ∧
      |covariance B|=|covariance U| ∧ |covariance W|=|covariance V| := by
    by_cases hs : 0≤A.s
    · exact ⟨A,V,hA,htA,hs,hcA,rfl⟩
    · exact ⟨conjugateIIncident A,conjugateIIncident V,compatible_conjugateI _ _ hA,
        htA,by change 0≤ -A.s; linarith,(abs_cov_conjugateI A).trans hcA,
        abs_cov_conjugateI V⟩
  obtain ⟨B,W,hBW,htB,hsB,hcB,hcW⟩ := h2
  have h3 : ∃ Y : Incident, Compatible B Y ∧ 0≤Y.t ∧
      |covariance Y|=|covariance V| := by
    by_cases ht : 0≤W.t
    · exact ⟨W,hBW,ht,hcW⟩
    · exact ⟨negIncident W,compatible_neg_right _ _ hBW,by
        change 0≤ -W.t; linarith,(abs_cov_neg W).trans hcW⟩
  obtain ⟨Y,hBY,htY,hcY⟩ := h3
  by_cases hs : 0≤Y.s
  · exact ⟨B,Y,hBY,htB,hsB,htY,hs,hcB,hcY⟩
  · exact ⟨B,rightKIncident Y,compatible_rightK _ _ hBY,htB,hsB,
      by change 0≤ -Y.s; linarith,htY,hcB,(abs_cov_rightK Y).trans hcY⟩

/-- Simultaneous conjugation by I and right multiplication by K exchanges
each pair of offsets and conjugates the covariance mode. -/
theorem exchanged_covMode (U : Incident) :
    covMode (rightKIncident (conjugateIIncident U))=conj (covMode U) := by
  rw [rightK_covMode,conjugateI_covMode,map_neg,neg_neg]

/-- Complete symmetry reduction for the analytic interval enclosure:
any full relative-compatible pair has a normalized representative
satisfying the closed shape-box signs and a strict covariance floor. -/
theorem actual_normalized_chart (U V : Incident) (h : Compatible U V) :
    ∃ U' V' : Incident, Compatible U' V' ∧
      0≤U'.t ∧ 0≤U'.s ∧ 0≤V'.t ∧ 0≤V'.s ∧
      0≤(covMode U').im ∧ 0≤mean U'.x ∧
      1/4 < |covariance U'| ∧ |covariance V'|≤|covariance U'| := by
  have hf := actual_covariance_floor U V h
  have h1 : ∃ A B : Incident, Compatible A B ∧
      1/4 < |covariance A| ∧ |covariance B|≤|covariance A| := by
    rcases le_total |covariance V| |covariance U| with hle | hle
    · exact ⟨U,V,h,by rcases hf with hf|hf <;> linarith,hle⟩
    · exact ⟨V,U,compatible_swap _ _ h,by rcases hf with hf|hf <;> linarith,hle⟩
  obtain ⟨A,B,hAB,hAf,hABle⟩ := h1
  obtain ⟨X,Y,hXY,htX,hsX,htY,hsY,hcX,hcY⟩ := normalize_offsets A B hAB
  have hXf : 1/4 < |covariance X| := by rwa [hcX]
  have hXYle : |covariance Y|≤|covariance X| := by rwa [hcX,hcY]
  have h2 : ∃ P Q : Incident, Compatible P Q ∧
      0≤P.t ∧ 0≤P.s ∧ 0≤Q.t ∧ 0≤Q.s ∧ 0≤(covMode P).im ∧
      1/4 < |covariance P| ∧ |covariance Q|≤|covariance P| := by
    by_cases hi : 0≤(covMode X).im
    · exact ⟨X,Y,hXY,htX,hsX,htY,hsY,hi,hXf,hXYle⟩
    · refine ⟨rightKIncident (conjugateIIncident X),rightKIncident (conjugateIIncident Y),
        compatible_rightK_both _ _ (compatible_conjugateI _ _ hXY),
        by change 0≤ -(-X.s); linarith,htX,by change 0≤ -(-Y.s); linarith,htY,?_,?_,?_⟩
      · rw [exchanged_covMode,Complex.conj_im]; linarith
      · rwa [abs_cov_rightK,abs_cov_conjugateI]
      · rwa [abs_cov_rightK,abs_cov_rightK,abs_cov_conjugateI,abs_cov_conjugateI]
  obtain ⟨P,Q,hPQ,htP,hsP,htQ,hsQ,hiP,hPf,hPQle⟩ := h2
  by_cases hm : 0≤mean P.x
  · exact ⟨P,Q,hPQ,htP,hsP,htQ,hsQ,hiP,hm,hPf,hPQle⟩
  · refine ⟨negIncident (conjugateKIncident P),negIncident (conjugateKIncident Q),
      compatible_neg_right _ _ (compatible_neg_left _ _ (compatible_conjugateK _ _ hPQ)),
      ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change 0≤ -(-P.t); linarith
    · change 0≤ -(-P.s); linarith
    · change 0≤ -(-Q.t); linarith
    · change 0≤ -(-Q.s); linarith
    · rwa [neg_covMode,conjugateK_covMode]
    · change 0≤mean (fun i => -P.x i)
      rw [neg_mean]; linarith
    · rwa [abs_cov_neg,abs_cov_conjugateK]
    · rwa [abs_cov_neg,abs_cov_neg,abs_cov_conjugateK,abs_cov_conjugateK]

/-- Actual mean coordinates lie in the closed unit box, including zero
offset endpoints. -/
theorem actual_mean_unit_box (U : Incident) :
    |mean U.x|≤1 ∧ |mean U.y|≤1 := by
  obtain ⟨h1,h2⟩:=actual_mean_gates U
  constructor <;> apply abs_le.mpr <;> constructor
  · nlinarith only [h1,sq_nonneg U.t]
  · nlinarith only [h1,sq_nonneg U.t]
  · nlinarith only [h2,sq_nonneg U.s]
  · nlinarith only [h2,sq_nonneg U.s]

/-- The actual covariance identity gives the two signed algebraic roots,
without division by a covariance or a mean. -/
theorem actual_covariance_radical (U : Incident) :
    let a:=mean U.x
    let b:=mean U.y
    covariance U=a*b+Real.sqrt (a^2+b^2+(a*b)^2) ∨
    covariance U=a*b-Real.sqrt (a^2+b^2+(a*b)^2) := by
  let a:=mean U.x
  let b:=mean U.y
  let C:=covariance U
  let R:=Real.sqrt (a^2+b^2+(a*b)^2)
  have h := actual_mean_covariance U
  change a^2+b^2+2*C*a*b=C^2 at h
  have hR : R^2=a^2+b^2+(a*b)^2 := Real.sq_sqrt (by positivity)
  have hf : (C-a*b-R)*(C-a*b+R)=0 := by nlinarith only [h,hR]
  change C=a*b+R ∨ C=a*b-R
  rcases mul_eq_zero.mp hf with hf|hf
  · left; linarith
  · right; linarith

/-- On the nonzero covariance branches the physical cube is exactly the
product of the two unit conjugate incident cubics. -/
theorem actual_relative_cube_lambda (U V : Incident)
    (hC : covariance U≠0) (hE : covariance V≠0) :
    (relMode U V)^3=incidentLambda U*conj (incidentLambda V) := by
  rw [← actual_incident_lambda U hC,← actual_incident_lambda V hE,map_pow]
  simp [relMode,mul_pow]

/-- The principal arc cubic is monotone on the closed interval used by
the exact integer root enclosure. -/
theorem principal_real_cube_monotone (x y : ℝ)
    (hx : 1/2≤x) (hxy : x≤y) :
    4*x^3-3*x≤4*y^3-3*y := by
  have hy : 1/2≤y := le_trans hx hxy
  have h1 : 1/4≤x^2 := by
    nlinarith only [mul_nonneg (show 0≤x-1/2 by linarith) (show 0≤x+1/2 by linarith)]
  have h2 : 1/4≤y^2 := by
    nlinarith only [mul_nonneg (show 0≤y-1/2 by linarith) (show 0≤y+1/2 by linarith)]
  have h3 : 1/4≤x*y := by
    nlinarith only [mul_nonneg (show 0≤x-1/2 by linarith) (show 0≤y by linarith),hy]
  have hp := mul_nonneg (sub_nonneg.mpr hxy)
    (show 0≤4*(x^2+x*y+y^2)-3 by linarith)
  nlinarith only [hp]

/-- Exact real and imaginary coordinate cubics on the unit circle. -/
theorem unit_cube_coordinates (h : ℂ) (hu : Complex.normSq h=1) :
    (h^3).re=4*h.re^3-3*h.re ∧
    (h^3).im=(4*h.re^2-1)*h.im := by
  rw [Complex.normSq_apply] at hu
  constructor
  · simp [pow_succ,Complex.mul_re,Complex.mul_im]
    linear_combination -3*h.re*hu
  · simp [pow_succ,Complex.mul_re,Complex.mul_im]
    linear_combination -h.im*hu

/-- Every unit mode has one of its three cubic rotations in the
principal closed arc with real part at least one half. -/
theorem principal_arc_cover (h : ℂ) (hu : Complex.normSq h=1) :
    1/2≤h.re ∨ 1/2≤ -h.re/2-Real.sqrt 3*h.im/2 ∨
      1/2≤ -h.re/2+Real.sqrt 3*h.im/2 := by
  by_contra! hn
  rw [Complex.normSq_apply] at hu
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hx : -1≤h.re := by nlinarith only [hu,sq_nonneg h.im]
  have hp : 0<(1+h.re-Real.sqrt 3*h.im)*(1+h.re+Real.sqrt 3*h.im) :=
    mul_pos (by linarith only [hn.2.2]) (by linarith only [hn.2.1])
  have hprod : 0<2*(1+h.re)*(2*h.re-1) := by
    nlinarith only [hp,hu,mul_nonneg (sq_nonneg h.im) (sq_nonneg (Real.sqrt 3)),
      congrArg (fun z : ℝ => h.im^2*z) hs]
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (by linarith : 0≤2*(1+h.re)) (by linarith only [hn.1] : 2*h.re-1≤0))) hprod

end D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization
#print axioms D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization.actual_covariance_floor
#print axioms D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization.rightK_covMode
#print axioms D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization.compatible_rightK_both
#print axioms D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization.actual_normalized_chart
#print axioms D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization.actual_relative_cube_lambda
#print axioms D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization.principal_arc_cover
