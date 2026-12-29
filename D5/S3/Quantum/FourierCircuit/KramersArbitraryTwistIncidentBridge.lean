/- GID: D5/S3/Quantum/FourierCircuit/KramersArbitraryTwistIncidentBridge
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersArbitraryTwistIncidentBridge
   mirror-E: none(waiver:actual-arbitrary-twist-normal-form)
   anchors: []
   utility: none
   digest: Literal arbitrary physical direction-product twist and exact Incident normal form. -/
import D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Quaternion ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge
open Complex
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization

/-- The independent beta dephasing is a parameterization, not a relative
compatibility symmetry. -/
def twistRow (eta : ℂ) (q : H) : H := qOf (alpha q) (eta*beta q)

theorem twistRow_alpha (eta : ℂ) (q : H) : alpha (twistRow eta q)=alpha q := by
  simp [twistRow,alpha_qOf]
theorem twistRow_beta (eta : ℂ) (q : H) : beta (twistRow eta q)=eta*beta q := by
  simp [twistRow,beta_qOf]

theorem twistRow_norm (eta : ℂ) (q : H) (he : normSq eta=1) :
    Quaternion.normSq (twistRow eta q)=Quaternion.normSq q := by
  rw [normSq_components,normSq_components q,twistRow_alpha,twistRow_beta,
    Complex.normSq_mul,he,one_mul]

theorem twistRow_cancel (eta : ℂ) (q : H) (he : normSq eta=1) :
    twistRow eta (twistRow (conj eta) q)=q := by
  have h : eta*conj eta=1 := by rw [Complex.mul_conj,he]; norm_num
  simp only [twistRow,alpha_qOf,beta_qOf,←mul_assoc,h,one_mul,qOf_components]

/-- Twisting one physical complex component preserves incident flatness
and norm, while relative flatness is retained as a separate test. -/
def twistRows (U : ScaledRows) (eta : ℂ) (he : normSq eta=1) : ScaledRows where
  row := fun i=>twistRow eta (U.row i)
  row_norm := fun i=>(twistRow_norm eta _ he).trans (U.row_norm i)
  alpha_flat := U.alpha_flat
  beta_flat := by
    have h:=flatPair_phase _ _ _ eta he U.beta_flat
    exact h

def incidentRows (U : Incident) : ScaledRows where
  row := scaledRow U.x U.y U.s U.t
  row_norm := U.row_norm
  alpha_flat := U.alpha_flat
  beta_flat := U.beta_flat

def TwistedCompatible (U V : Incident) (eta : ℂ) (he : normSq eta=1) : Prop :=
    RowCompatible (incidentRows U) (twistRows (incidentRows V) eta he)

/-- Exact literal relative product profiles in the arbitrary-twist
parameterization, before Fourier transform. -/
theorem twisted_relative_components (U V : H) (eta : ℂ) :
    alpha (star U*twistRow eta V)=
      conj (alpha U)*alpha V+conj eta*(beta U*conj (beta V)) ∧
    beta (star U*twistRow eta V)=
      eta*(conj (alpha U)*beta V)-beta U*conj (alpha V) := by
  rw [←qOf_components U,←qOf_components V]
  simp only [qOf_star,twistRow,alpha_qOf,beta_qOf,qOf_mul,map_mul,neg_mul,sub_neg_eq_add]
  constructor <;> ring

theorem twist_cancelled_beta_constant (V : ScaledRows) (l s d eta : ℂ)
    (hl : normSq l=1) (hs : normSq s=1) (he : normSq eta=1)
    (hd : Direction (fun i=>beta (V.row i)) d)
    (hline : l*d*conj s=Complex.I*eta) :
    ∀i, ((twistRows (rephaseRows V l s hl hs) (conj eta) (by rwa [Complex.normSq_conj])).row i).imJ=
      ((twistRows (rephaseRows V l s hl hs) (conj eta) (by rwa [Complex.normSq_conj])).row 0).imJ := by
  intro i
  obtain ⟨x,hx⟩:=direction_difference_real _ _ hd i
  have het : conj eta*eta=1 := by rw [mul_comm,Complex.mul_conj,he]; norm_num
  have hh : conj eta*(l*(beta (V.row i)-beta (V.row 0))*conj s)=Complex.I*(x:ℂ) := by
    rw [hx]
    calc
      _=conj eta*(l*d*conj s)*(x:ℂ) := by ring
      _=Complex.I*(x:ℂ) := by rw [hline]; calc
        conj eta*(Complex.I*eta)*(x:ℂ)=Complex.I*(conj eta*eta)*(x:ℂ) := by ring
        _=_ := by rw [het,mul_one]
  change (conj eta*(l*beta (V.row i)*conj s)).re =
    (conj eta*(l*beta (V.row 0)*conj s)).re
  have hs' := congrArg Complex.re hh
  rw [mul_sub,sub_mul,mul_sub,Complex.sub_re] at hs'
  simp [Complex.mul_re] at hs'
  simp [Complex.mul_re,Complex.mul_im]
  linarith

/-- Every literal full physical pair has two canonical Incident arrays
and one genuine arbitrary unit relative twist. -/
theorem arbitrary_twist_incident_attachment (U V : ScaledRows) (h : RowCompatible U V) :
    ∃ U' V' : Incident, ∃ eta : ℂ, ∃ he : normSq eta=1,
      TwistedCompatible U' V' eta he := by
  obtain ⟨a,b,ha,hb⟩:=actual_rows_directions U
  obtain ⟨c,d,hc,hd⟩:=actual_rows_directions V
  have hz : normSq (Complex.I*conj (a*b))=1 := by
    rw [Complex.normSq_mul,Complex.normSq_I,Complex.normSq_conj,Complex.normSq_mul,ha.1,hb.1]
    norm_num
  obtain ⟨l,hl,hl2⟩:=unit_square_root _ hz
  let r : ℂ := conj (l*a)
  let s : ℂ := conj (l*c)
  let eta : ℂ := (c*d)*conj (a*b)
  have hr : normSq r=1 := by dsimp [r]; rw [Complex.normSq_conj,Complex.normSq_mul,hl,ha.1]; norm_num
  have hs : normSq s=1 := by dsimp [s]; rw [Complex.normSq_conj,Complex.normSq_mul,hl,hc.1]; norm_num
  have he : normSq eta=1 := by
    dsimp [eta]
    rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_conj,Complex.normSq_mul,hc.1,hd.1,ha.1,hb.1]
    norm_num
  have hec : normSq (conj eta)=1 := by rwa [Complex.normSq_conj]
  have hα : l*a*r=1 := by dsimp [r]; rw [Complex.mul_conj,Complex.normSq_mul,hl,ha.1]; norm_num
  have hγ : l*c*s=1 := by dsimp [s]; rw [Complex.mul_conj,Complex.normSq_mul,hl,hc.1]; norm_num
  have hab : (a*b)*conj (a*b)=1 := by rw [Complex.mul_conj,Complex.normSq_mul,ha.1,hb.1]; norm_num
  have hβ : l*b*conj r=Complex.I := by
    dsimp [r]
    rw [Complex.conj_conj]
    calc l*b*(l*a)=l^2*(a*b) := by ring
      _ = _ := by rw [hl2]; calc
        Complex.I*conj (a*b)*(a*b)=Complex.I*((a*b)*conj (a*b)) := by ring
        _=Complex.I := by rw [hab,mul_one]
  have hδ : l*d*conj s=Complex.I*eta := by
    dsimp [s,eta]
    rw [Complex.conj_conj]
    calc l*d*(l*c)=l^2*(c*d) := by ring
      _=_ := by rw [hl2]; ring
  let U0:=rephaseRows U l r hl hr
  let V1:=rephaseRows V l s hl hs
  let V0:=twistRows V1 (conj eta) hec
  have hUα : ∀i,(U0.row i).imI=(U0.row 0).imI :=
    rephase_alpha_constant U a l r hl hr ha (by rw [hα]; norm_num)
  have hUβ : ∀i,(U0.row i).imJ=(U0.row 0).imJ :=
    rephase_beta_constant U b l r hl hr hb (by rw [hβ]; norm_num)
  have hVα : ∀i,(V0.row i).imI=(V0.row 0).imI :=
    rephase_alpha_constant V c l s hl hs hc (by rw [hγ]; norm_num)
  have hVβ : ∀i,(V0.row i).imJ=(V0.row 0).imJ :=
    twist_cancelled_beta_constant V l s d eta hl hs he hd hδ
  let A:=rowsToIncident U0 hUα hUβ
  let B:=rowsToIncident V0 hVα hVβ
  refine ⟨A,B,eta,he,?_⟩
  have hcomp:=compatible_rephaseRows U V l r s hl hr hs h
  have h1 : ∀i,(incidentRows A).row i=U0.row i := by
    intro i; exact rowsToIncident_row U0 hUα hUβ i
  have h2 : ∀i,(twistRows (incidentRows B) eta he).row i=V1.row i := by
    intro i
    change twistRow eta (scaledRow B.x B.y B.s B.t i)=V1.row i
    rw [show scaledRow B.x B.y B.s B.t i=V0.row i from rowsToIncident_row V0 hVα hVβ i]
    exact twistRow_cancel eta _ he
  rcases hcomp with ⟨h0,h1'⟩
  constructor
  · convert h0 using 1 <;> funext i <;> rw [h1 i,h2 i]
  · convert h1' using 1 <;> funext i <;> rw [h1 i,h2 i]

/-- Unit twist norm squares are exactly affine in its two real coordinates. -/
theorem twist_alpha_norm (P Q eta : ℂ) (he : normSq eta=1) :
    normSq (P+conj eta*Q)=normSq P+normSq Q+
      2*(P*conj Q).re*eta.re-2*(P*conj Q).im*eta.im := by
  rw [Complex.normSq_apply] at he
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  linear_combination (Q.re^2+Q.im^2)*he

theorem twist_beta_norm (R S eta : ℂ) (he : normSq eta=1) :
    normSq (eta*R+S)=normSq R+normSq S+
      2*(R*conj S).re*eta.re-2*(R*conj S).im*eta.im := by
  rw [Complex.normSq_apply] at he
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  linear_combination (R.re^2+R.im^2)*he

/-- Three literal normalized complex Fourier coefficients of a complex
row profile, in the same order as native flatPair. -/
def complexFourier (z : Fin 3→ℂ) : Fin 3→ℂ :=
  ![(⟨mean (fun i=>(z i).re),mean (fun i=>(z i).im)⟩ : ℂ),
    mode (fun i=>(z i).re)+Complex.I*mode (fun i=>(z i).im),
    conj (mode (fun i=>(z i).re))+Complex.I*conj (mode (fun i=>(z i).im))]

theorem complexFourier_add_phase (P Q : Fin 3→ℂ) (z : ℂ) (j : Fin 3) :
    complexFourier (fun i=>P i+z*Q i) j=complexFourier P j+z*complexFourier Q j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [complexFourier,mean,mode,Complex.mul_re,Complex.mul_im] <;> ring

theorem flatPair_complexFourier_iff (x y : Fin 3→ℝ) (m : ℝ) :
    flatPair x y m ↔ ∀ j, normSq (complexFourier (pair x y) j)=m := by
  constructor
  · intro h j
    fin_cases j
    · simpa [complexFourier,pair] using h.1
    · simpa [complexFourier,pair] using h.2.1
    · simpa [complexFourier,pair] using h.2.2
  · intro h
    exact ⟨by simpa [complexFourier,pair] using h 0,
      by simpa [complexFourier,pair] using h 1,
      by simpa [complexFourier,pair] using h 2⟩

def profileP (U V : Incident) (i : Fin 3) : ℂ :=
  conj (alpha ((incidentRows U).row i))*alpha ((incidentRows V).row i)
def profileQ (U V : Incident) (i : Fin 3) : ℂ :=
  beta ((incidentRows U).row i)*conj (beta ((incidentRows V).row i))
def profileR (U V : Incident) (i : Fin 3) : ℂ :=
  conj (alpha ((incidentRows U).row i))*beta ((incidentRows V).row i)
def profileS (U V : Incident) (i : Fin 3) : ℂ :=
  -beta ((incidentRows U).row i)*conj (alpha ((incidentRows V).row i))

/-- The six actual relative Fourier constraints are affine real equations
in the two coordinates of the one unit physical twist. -/
theorem twisted_full_affine_iff (U V : Incident) (eta : ℂ) (he : normSq eta=1) :
    TwistedCompatible U V eta he ↔
    ∀ j : Fin 3,
      let P:=complexFourier (profileP U V) j
      let Q:=complexFourier (profileQ U V) j
      let R:=complexFourier (profileR U V) j
      let S:=complexFourier (profileS U V) j
      normSq P+normSq Q+2*(P*conj Q).re*eta.re-2*(P*conj Q).im*eta.im=6 ∧
      normSq R+normSq S+2*(R*conj S).re*eta.re-2*(R*conj S).im*eta.im=6 := by
  let A : Fin 3→H := fun i=>star ((incidentRows U).row i)*(twistRows (incidentRows V) eta he).row i
  have hα : pair (fun i=>(A i).re) (fun i=>(A i).imI)=
      fun i=>profileP U V i+conj eta*profileQ U V i := by
    funext i
    exact (twisted_relative_components ((incidentRows U).row i) ((incidentRows V).row i) eta).1
  have hβ : pair (fun i=>(A i).imJ) (fun i=>(A i).imK)=
      fun i=>eta*profileR U V i+profileS U V i := by
    funext i
    have h := (twisted_relative_components ((incidentRows U).row i) ((incidentRows V).row i) eta).2
    exact h.trans (by unfold profileR profileS; ring)
  change (flatPair (fun i=>(A i).re) (fun i=>(A i).imI) 6 ∧
    flatPair (fun i=>(A i).imJ) (fun i=>(A i).imK) 6) ↔ _
  rw [flatPair_complexFourier_iff,flatPair_complexFourier_iff,hα,hβ]
  constructor
  · rintro ⟨ha,hb⟩ j
    dsimp
    have h1:=ha j
    rw [complexFourier_add_phase,twist_alpha_norm _ _ _ he] at h1
    have h2:=hb j
    have hh : (fun i=>eta*profileR U V i+profileS U V i)=
        (fun i=>profileS U V i+eta*profileR U V i) := by funext i; ring
    rw [hh,complexFourier_add_phase,add_comm,twist_beta_norm _ _ _ he] at h2
    exact ⟨h1,h2⟩
  · intro h
    constructor
    · intro j
      rw [complexFourier_add_phase,twist_alpha_norm _ _ _ he]
      exact (h j).1
    · intro j
      have hh : (fun i=>eta*profileR U V i+profileS U V i)=
          (fun i=>profileS U V i+eta*profileR U V i) := by funext i; ring
      rw [hh,complexFourier_add_phase,add_comm,twist_beta_norm _ _ _ he]
      exact (h j).2

/-- Cramer numerator identities and the unit circle test used in the
exact strip checker, valid whether the determinant is zero or not. -/
theorem affine_pair_cramer (a b c A B C x y : ℝ)
    (h1 : c+a*x+b*y=0) (h2 : C+A*x+B*y=0) (hu : x^2+y^2=1) :
    let D:=a*B-A*b
    let X:=b*C-B*c
    let Y:=A*c-a*C
    X=D*x ∧ Y=D*y ∧ X^2+Y^2=D^2 := by
  dsimp
  have hx : b*C-B*c=(a*B-A*b)*x := by linear_combination b*h2-B*h1
  have hy : A*c-a*C=(a*B-A*b)*y := by linear_combination A*h1-a*h2
  refine ⟨hx,hy,?_⟩
  rw [hx,hy]
  linear_combination (a*B-A*b)^2*hu

end D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge
#print axioms D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge.arbitrary_twist_incident_attachment
#print axioms D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge.twist_alpha_norm
#print axioms D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge.twist_beta_norm
#print axioms D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge.twisted_full_affine_iff
