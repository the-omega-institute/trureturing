/- GID: D5/S3/Quantum/FourierCircuit/KramersIndependentHandedness
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersIndependentHandedness
   mirror-E: none(waiver:actual-independent-handedness-gauge)
   anchors: []
   utility: none
   digest: Independent physical second-edge handedness normalization preserving arbitrary twist compatibility. -/
import D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge
set_option autoImplicit false
noncomputable section
open scoped Quaternion ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersIndependentHandedness
open Complex
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
open D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge

def exchangeFactor (eta : ℂ) : H := qOf 0 (-Complex.I*eta)

theorem exchangeFactor_norm (eta : ℂ) (he : normSq eta=1) :
    Quaternion.normSq (exchangeFactor eta)=1 := by
  rw [normSq_components]
  simp [exchangeFactor,alpha_qOf,beta_qOf,Complex.normSq_mul,he]

theorem exchange_components (eta : ℂ) (q : H) :
    alpha (q*exchangeFactor eta)=(-Complex.I*conj eta)*beta q ∧
    beta (q*exchangeFactor eta)=(-Complex.I*eta)*alpha q := by
  rw [←qOf_components q]
  simp [exchangeFactor,qOf_mul,alpha_qOf,beta_qOf,map_mul]
  constructor <;> ring

theorem exchange_flat_alpha (eta : ℂ) (he : normSq eta=1) (q : Fin 3→H) (m : ℝ)
    (h : flatPair (fun i=>(q i).imJ) (fun i=>(q i).imK) m) :
    flatPair (fun i=>(q i*exchangeFactor eta).re) (fun i=>(q i*exchangeFactor eta).imI) m := by
  have hz : normSq (-Complex.I*conj eta)=1 := by simp [Complex.normSq_mul,he]
  have hh:=flatPair_phase _ _ _ _ hz h
  have ha (i : Fin 3) := (exchange_components eta (q i)).1
  convert hh using 1 <;> funext i
  · exact congrArg Complex.re (ha i)
  · exact congrArg Complex.im (ha i)

theorem exchange_flat_beta (eta : ℂ) (he : normSq eta=1) (q : Fin 3→H) (m : ℝ)
    (h : flatPair (fun i=>(q i).re) (fun i=>(q i).imI) m) :
    flatPair (fun i=>(q i*exchangeFactor eta).imJ) (fun i=>(q i*exchangeFactor eta).imK) m := by
  have hz : normSq (-Complex.I*eta)=1 := by simp [Complex.normSq_mul,he]
  have hh:=flatPair_phase _ _ _ _ hz h
  have ha (i : Fin 3) := (exchange_components eta (q i)).2
  convert hh using 1 <;> funext i
  · exact congrArg Complex.re (ha i)
  · exact congrArg Complex.im (ha i)

def exchangeRows (V : ScaledRows) (eta : ℂ) (he : normSq eta=1) : ScaledRows where
  row := fun i=>V.row i*exchangeFactor eta
  row_norm := fun i=>by rw [map_mul,V.row_norm,exchangeFactor_norm eta he,mul_one]
  alpha_flat := exchange_flat_alpha eta he _ _ V.beta_flat
  beta_flat := exchange_flat_beta eta he _ _ V.alpha_flat

/-- Independent physical right quaternion exchange preserves actual
relative Fourier flatness, without a common direction-product assumption. -/
theorem compatible_exchangeRows (U V : ScaledRows) (eta : ℂ) (he : normSq eta=1)
    (h : RowCompatible U V) :
    RowCompatible U (exchangeRows V eta he) := by
  rcases h with ⟨ha,hb⟩
  constructor
  · have hh := exchange_flat_alpha eta he (fun i=>star (U.row i)*V.row i) _ hb
    convert hh using 1 <;> funext i <;> simp only [exchangeRows,mul_assoc]
  · have hh := exchange_flat_beta eta he (fun i=>star (U.row i)*V.row i) _ ha
    convert hh using 1 <;> funext i <;> simp only [exchangeRows,mul_assoc]

/-- Swap the literal canonical real coordinate profiles and offsets. -/
def exchangeIncident (V : Incident) : Incident where
  x := V.y
  y := V.x
  s := V.t
  t := V.s
  row_norm := fun i=>by
    have h:=V.row_norm i
    simp [scaledRow,Quaternion.normSq] at h ⊢
    linarith
  alpha_flat := by
    have hz : normSq (-Complex.I)=1 := by simp
    have hh:=flatPair_phase _ _ _ _ hz V.beta_flat
    convert hh using 1 <;> funext i <;> simp [phaseRe,phaseIm,pair,Complex.mul_re,Complex.mul_im]
  beta_flat := by
    have hz : normSq Complex.I=1 := by simp
    have hh:=flatPair_phase _ _ _ _ hz V.alpha_flat
    convert hh using 1 <;> funext i <;> simp [phaseRe,phaseIm,pair,Complex.mul_re,Complex.mul_im]

theorem exchangeIncident_covMode (V : Incident) :
    conj (mode (exchangeIncident V).x)*mode (exchangeIncident V).y =
      conj (conj (mode V.x)*mode V.y) := by
  simp [exchangeIncident,map_mul,mul_comm]

theorem exchangeIncident_covariance (V : Incident) :
    covariance (exchangeIncident V)=covariance V := by
  simp [covariance,exchangeIncident,Complex.mul_re]; ring

theorem exchanged_twisted_row (V : Incident) (eta : ℂ) (he : normSq eta=1) (i : Fin 3) :
    (exchangeRows (twistRows (incidentRows V) eta he) eta he).row i =
      (twistRows (incidentRows (exchangeIncident V)) (-eta) (by simpa using he)).row i := by
  have hunit : conj eta*eta=1 := by rw [mul_comm,Complex.mul_conj,he]; norm_num
  apply Quaternion.ext
  · have h := (exchange_components eta (twistRow eta ((incidentRows V).row i))).1
    rw [twistRow_beta] at h
    rw [show (-Complex.I*conj eta)*(eta*beta ((incidentRows V).row i))=
      -Complex.I*beta ((incidentRows V).row i) by calc
        _=(-Complex.I)*(conj eta*eta)*beta ((incidentRows V).row i) := by ring
        _=_ := by rw [hunit,mul_one]] at h
    have hh:=congrArg Complex.re h
    simp [exchangeRows,twistRows,incidentRows,exchangeIncident,twistRow,qOf,scaledRow,alpha,beta,exchangeFactor,Complex.mul_re,Complex.mul_im] at hh ⊢
    linear_combination hh
  · have h := (exchange_components eta (twistRow eta ((incidentRows V).row i))).1
    rw [twistRow_beta] at h
    rw [show (-Complex.I*conj eta)*(eta*beta ((incidentRows V).row i))=
      -Complex.I*beta ((incidentRows V).row i) by calc
        _=(-Complex.I)*(conj eta*eta)*beta ((incidentRows V).row i) := by ring
        _=_ := by rw [hunit,mul_one]] at h
    have hh:=congrArg Complex.im h
    simp [exchangeRows,twistRows,incidentRows,exchangeIncident,twistRow,qOf,scaledRow,alpha,beta,exchangeFactor,Complex.mul_re,Complex.mul_im] at hh ⊢
    linear_combination hh
  · have h := (exchange_components eta (twistRow eta ((incidentRows V).row i))).2
    rw [twistRow_alpha] at h
    have hh:=congrArg Complex.re h
    simp [exchangeRows,twistRows,incidentRows,exchangeIncident,twistRow,qOf,scaledRow,alpha,beta,exchangeFactor,Complex.mul_re,Complex.mul_im] at hh ⊢
    linear_combination hh
  · have h := (exchange_components eta (twistRow eta ((incidentRows V).row i))).2
    rw [twistRow_alpha] at h
    have hh:=congrArg Complex.im h
    simp [exchangeRows,twistRows,incidentRows,exchangeIncident,twistRow,qOf,scaledRow,alpha,beta,exchangeFactor,Complex.mul_re,Complex.mul_im] at hh ⊢
    linear_combination hh

/-- The second canonical covariance handedness can be reversed alone,
without changing either real covariance or the first Incident. -/
theorem twisted_exchange_handedness (U V : Incident) (eta : ℂ) (he : normSq eta=1)
    (h : TwistedCompatible U V eta he) :
    TwistedCompatible U (exchangeIncident V) (-eta) (by simpa using he) := by
  have hh:=compatible_exchangeRows (incidentRows U) (twistRows (incidentRows V) eta he) eta he h
  rcases hh with ⟨ha,hb⟩
  constructor
  · convert ha using 1 <;> funext i <;> rw [exchanged_twisted_row V eta he]
  · convert hb using 1 <;> funext i <;> rw [exchanged_twisted_row V eta he]

/-- A compatible arbitrary-twist pair can always choose a nonnegative
second covariance handedness while retaining the first Incident exactly
and the second real covariance exactly. -/
theorem normalize_second_handedness (U V : Incident) (eta : ℂ) (he : normSq eta=1)
    (h : TwistedCompatible U V eta he) (hs : 0≤V.s) (ht : 0≤V.t) :
    ∃ V' : Incident, ∃ eta' : ℂ, ∃ he' : normSq eta'=1,
      TwistedCompatible U V' eta' he' ∧ covariance V'=covariance V ∧
      0≤V'.s ∧ 0≤V'.t ∧ 0≤(conj (mode V'.x)*mode V'.y).im := by
  by_cases hT : 0≤(conj (mode V.x)*mode V.y).im
  · exact ⟨V,eta,he,h,rfl,hs,ht,hT⟩
  · refine ⟨exchangeIncident V,-eta,by simpa using he,
      twisted_exchange_handedness U V eta he h,exchangeIncident_covariance V,ht,hs,?_⟩
    rw [exchangeIncident_covMode,Complex.conj_im]
    linarith

end D5.S3.Quantum.FourierCircuit.KramersIndependentHandedness
#print axioms D5.S3.Quantum.FourierCircuit.KramersIndependentHandedness.twisted_exchange_handedness
#print axioms D5.S3.Quantum.FourierCircuit.KramersIndependentHandedness.exchangeIncident_covMode

#print axioms D5.S3.Quantum.FourierCircuit.KramersIndependentHandedness.normalize_second_handedness
