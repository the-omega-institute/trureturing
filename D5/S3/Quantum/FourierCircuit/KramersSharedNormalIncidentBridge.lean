/- GID: D5/S3/Quantum/FourierCircuit/KramersSharedNormalIncidentBridge
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersSharedNormalIncidentBridge
   mirror-E: none(waiver:actual-shared-normal-incident-gauge)
   anchors: []
   utility: none
   digest: Exact common physical phase gauge from shared component-line products to literal Incident objects. -/
import D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization
import Mathlib.Analysis.SpecialFunctions.Complex.Log
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Quaternion ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
open Complex
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersIntervalChartNormalization
open D5.S3.Quantum.FourierCircuit.KramersProportionalReciprocal

abbrev H := ℍ[ℝ]
def pair (x y : Fin 3→ℝ) (i : Fin 3) : ℂ := ⟨x i,y i⟩
def phaseRe (z : ℂ) (x y : Fin 3→ℝ) (i : Fin 3) : ℝ := (z*pair x y i).re
def phaseIm (z : ℂ) (x y : Fin 3→ℝ) (i : Fin 3) : ℝ := (z*pair x y i).im

private theorem phase_mean (z : ℂ) (x y : Fin 3→ℝ) :
    (⟨mean (phaseRe z x y),mean (phaseIm z x y)⟩ : ℂ)=
      z*(⟨mean x,mean y⟩ : ℂ) := by
  apply Complex.ext <;> simp [phaseRe,phaseIm,pair,mean,Complex.mul_re,Complex.mul_im] <;> ring

private theorem phase_mode (z : ℂ) (x y : Fin 3→ℝ) :
    mode (phaseRe z x y)+Complex.I*mode (phaseIm z x y)=
      z*(mode x+Complex.I*mode y) := by
  apply Complex.ext <;>
    simp [phaseRe,phaseIm,pair,mode,Complex.mul_re,Complex.mul_im] <;> ring

private theorem phase_mode_conj (z : ℂ) (x y : Fin 3→ℝ) :
    conj (mode (phaseRe z x y))+Complex.I*conj (mode (phaseIm z x y))=
      z*(conj (mode x)+Complex.I*conj (mode y)) := by
  apply Complex.ext <;>
    simp [phaseRe,phaseIm,pair,mode,Complex.mul_re,Complex.mul_im] <;> ring

/-- Constant complex unit rephasing preserves literal Fourier flatness. -/
theorem flatPair_phase (x y : Fin 3→ℝ) (m : ℝ) (z : ℂ)
    (hz : normSq z=1) (h : flatPair x y m) :
    flatPair (phaseRe z x y) (phaseIm z x y) m := by
  rcases h with ⟨h0,h1,h2⟩
  unfold flatPair
  rw [phase_mean,phase_mode,phase_mode_conj,Complex.normSq_mul,Complex.normSq_mul,
    Complex.normSq_mul,hz,one_mul,one_mul,one_mul]
  exact ⟨h0,h1,h2⟩

/-- The normalized complex direction of a projected affine line. -/
def Direction (z : Fin 3→ℂ) (a : ℂ) : Prop :=
    normSq a=1 ∧ ∀ i, (conj a*(z i-z 0)).im=0

private theorem direction_of_nonzero_difference (x y : Fin 3→ℝ)
    (h : lineDet x y=0) (j : Fin 3)
    (hj : pair x y j-pair x y 0≠0) :
    ∃ a : ℂ, Direction (pair x y) a := by
  let v:=pair x y j-pair x y 0
  let r:=Real.sqrt (normSq v)
  have hv : v≠0 := hj
  have hr : 0<r := Real.sqrt_pos.2 (Complex.normSq_pos.mpr hv)
  let a:=v/(r:ℂ)
  refine ⟨a,?_,?_⟩
  · dsimp [a]
    rw [Complex.normSq_div,Complex.normSq_ofReal,←pow_two,show r^2=normSq v from
      Real.sq_sqrt (Complex.normSq_nonneg _),div_self (normSq_pos.mpr hv).ne']
  · intro i
    have hcol : (conj v*(pair x y i-pair x y 0)).im=0 := by
      fin_cases i <;> fin_cases j <;> simp [v,pair,Complex.mul_im,lineDet] at * <;> nlinarith
    have ha : conj a*(pair x y i-pair x y 0)=
        (conj v*(pair x y i-pair x y 0))/(r:ℂ) := by
      dsimp [a]
      rw [map_div₀,Complex.conj_ofReal]
      ring
    rw [ha]
    simp [Complex.div_im,hcol]

/-- Every literal flatPair admits a unit projected affine direction,
including the constant-profile degenerate case. -/
theorem actual_flatPair_direction (x y : Fin 3→ℝ) (m : ℝ)
    (h : flatPair x y m) : ∃ a : ℂ, Direction (pair x y) a := by
  by_cases he : ∀ i, pair x y i=pair x y 0
  · exact ⟨1,by simp [Direction,he]⟩
  · push Not at he
    obtain ⟨j,hj⟩:=he
    exact direction_of_nonzero_difference x y (flatPair_line _ _ _ h) j (sub_ne_zero.mpr hj)

def alpha (q : H) : ℂ := ⟨q.re,q.imI⟩
def beta (q : H) : ℂ := ⟨q.imJ,q.imK⟩
def qOf (a b : ℂ) : H := ⟨a.re,a.im,b.re,b.im⟩
def phaseQuat (z : ℂ) : H := qOf z 0

theorem alpha_qOf (a b : ℂ) : alpha (qOf a b)=a := by apply Complex.ext <;> rfl
theorem beta_qOf (a b : ℂ) : beta (qOf a b)=b := by apply Complex.ext <;> rfl
theorem qOf_components (q : H) : qOf (alpha q) (beta q)=q := by ext <;> rfl

theorem normSq_components (q : H) :
    Quaternion.normSq q=normSq (alpha q)+normSq (beta q) := by
  simp [Quaternion.normSq,alpha,beta,Complex.normSq_apply]
  ring

theorem qOf_mul (a b c d : ℂ) :
    qOf a b*qOf c d=qOf (a*c-b*conj d) (a*d+b*conj c) := by
  apply Quaternion.ext <;> simp [qOf,Complex.mul_re,Complex.mul_im] <;> ring

theorem qOf_star (a b : ℂ) :
    star (qOf a b)=qOf (conj a) (-b) := by
  apply Quaternion.ext <;> simp [qOf]

def rephaseRow (l r : ℂ) (q : H) : H :=
    qOf (l*alpha q*r) (l*beta q*conj r)

theorem rephaseRow_quaternion (l r : ℂ) (q : H) :
    rephaseRow l r q=phaseQuat l*q*phaseQuat r := by
  rw [← qOf_components q]
  simp [rephaseRow,phaseQuat,alpha_qOf,beta_qOf,qOf_mul]

theorem rephaseRow_norm (l r : ℂ) (q : H) (hl : normSq l=1) (hr : normSq r=1) :
    Quaternion.normSq (rephaseRow l r q)=Quaternion.normSq q := by
  rw [normSq_components,normSq_components q]
  simp [rephaseRow,alpha_qOf,beta_qOf,Complex.normSq_mul,hl,hr]

theorem rephaseRow_relative (l r u : ℂ) (a b : H) (hl : normSq l=1) :
    star (rephaseRow l r a)*rephaseRow l u b=rephaseRow (conj r) u (star a*b) := by
  have hll : star (phaseQuat l)*phaseQuat l=1 := by
    rw [Quaternion.star_mul_self,normSq_components]
    simp [phaseQuat,alpha_qOf,beta_qOf,hl]
  have hstar : star (phaseQuat r)=phaseQuat (conj r) := by
    simp [phaseQuat,qOf_star]
  simp only [rephaseRow_quaternion,star_mul,hstar]
  calc
    _= (phaseQuat (conj r)*star a)*(star (phaseQuat l)*phaseQuat l)*b*phaseQuat u := by
        simp only [mul_assoc]
    _= _ := by rw [hll,mul_one]; simp only [mul_assoc]

/-- Literal scaled physical quaternion rows before any Incident gauge. -/
structure ScaledRows where
  row : Fin 3→H
  row_norm : ∀ i, Quaternion.normSq (row i)=6
  alpha_flat : flatPair (fun i=>(row i).re) (fun i=>(row i).imI) 1
  beta_flat : flatPair (fun i=>(row i).imJ) (fun i=>(row i).imK) 1

def RowCompatible (U V : ScaledRows) : Prop :=
  flatPair (fun i=>(star (U.row i)*V.row i).re) (fun i=>(star (U.row i)*V.row i).imI) 6 ∧
  flatPair (fun i=>(star (U.row i)*V.row i).imJ) (fun i=>(star (U.row i)*V.row i).imK) 6

def rephaseRows (U : ScaledRows) (l r : ℂ) (hl : normSq l=1) (hr : normSq r=1) :
    ScaledRows where
  row := fun i => rephaseRow l r (U.row i)
  row_norm := fun i => (rephaseRow_norm l r _ hl hr).trans (U.row_norm i)
  alpha_flat := by
    have hz : normSq (l*r)=1 := by rw [Complex.normSq_mul,hl,hr]; norm_num
    have h := flatPair_phase _ _ _ (l*r) hz U.alpha_flat
    convert h using 1 <;> funext i <;> simp [rephaseRow,qOf,phaseRe,phaseIm,pair,alpha,Complex.mul_re,Complex.mul_im] <;> ring
  beta_flat := by
    have hz : normSq (l*conj r)=1 := by rw [Complex.normSq_mul,Complex.normSq_conj,hl,hr]; norm_num
    have h := flatPair_phase _ _ _ (l*conj r) hz U.beta_flat
    convert h using 1 <;> funext i <;> simp [rephaseRow,qOf,phaseRe,phaseIm,pair,beta,Complex.mul_re,Complex.mul_im] <;> ring

theorem compatible_rephaseRows (U V : ScaledRows) (l r s : ℂ)
    (hl : normSq l=1) (hr : normSq r=1) (hs : normSq s=1) (h : RowCompatible U V) :
    RowCompatible (rephaseRows U l r hl hr) (rephaseRows V l s hl hs) := by
  have ha : normSq (conj r*s)=1 := by rw [Complex.normSq_mul,Complex.normSq_conj,hr,hs]; norm_num
  have hb : normSq (conj r*conj s)=1 := by
    rw [Complex.normSq_mul,Complex.normSq_conj,Complex.normSq_conj,hr,hs]; norm_num
  rcases h with ⟨h0,h1⟩
  constructor
  · have hh := flatPair_phase _ _ _ (conj r*s) ha h0
    convert hh using 1 <;> funext i
    all_goals
      simp only [rephaseRows,rephaseRow_relative _ _ _ _ _ hl]
      simp [rephaseRow,qOf,phaseRe,phaseIm,pair,alpha,Complex.mul_re,Complex.mul_im]
      ring
  · have hh := flatPair_phase _ _ _ (conj r*conj s) hb h1
    convert hh using 1 <;> funext i
    all_goals
      simp only [rephaseRows,rephaseRow_relative _ _ _ _ _ hl]
      simp [rephaseRow,qOf,phaseRe,phaseIm,pair,beta,Complex.mul_re,Complex.mul_im]
      ring

/-- A constant-imaginary alpha and constant-real beta row set is literally
an Incident, without an offset or mean hypothesis. -/
def rowsToIncident (U : ScaledRows)
    (ha : ∀ i, (U.row i).imI=(U.row 0).imI)
    (hb : ∀ i, (U.row i).imJ=(U.row 0).imJ) : Incident where
  x := fun i => (U.row i).re
  y := fun i => (U.row i).imK
  s := (U.row 0).imJ
  t := -(U.row 0).imI
  row_norm := by
    intro i
    rw [← ha i,← hb i]
    simpa [scaledRow] using U.row_norm i
  alpha_flat := by
    have he : (fun _ : Fin 3 => -(-(U.row 0).imI))=(fun i => (U.row i).imI) := by
      funext i
      rw [ha i,neg_neg]
    rw [he]
    exact U.alpha_flat
  beta_flat := by
    have he : (fun _ : Fin 3 => (U.row 0).imJ)=(fun i => (U.row i).imJ) := by
      funext i; rw [hb i]
    rw [he]
    exact U.beta_flat

theorem rowsToIncident_row (U : ScaledRows) (ha hb) (i : Fin 3) :
    scaledRow (rowsToIncident U ha hb).x (rowsToIncident U ha hb).y
      (rowsToIncident U ha hb).s (rowsToIncident U ha hb).t i=U.row i := by
  apply Quaternion.ext <;> simp [rowsToIncident,scaledRow,ha i,hb i]

theorem compatible_rowsToIncident (U V : ScaledRows) (ha hb hc hd)
    (h : RowCompatible U V) :
    Compatible (rowsToIncident U ha hb) (rowsToIncident V hc hd) := by
  rcases h with ⟨h0,h1⟩
  constructor
  · convert h0 using 1 <;> funext i <;> simp only [relA,relB,relative,rowsToIncident_row]
  · convert h1 using 1 <;> funext i <;> simp only [relD,relF,relative,rowsToIncident_row]

theorem actual_rows_directions (U : ScaledRows) :
    ∃ a b : ℂ, Direction (fun i=>alpha (U.row i)) a ∧
      Direction (fun i=>beta (U.row i)) b := by
  obtain ⟨a,ha⟩:=actual_flatPair_direction _ _ _ U.alpha_flat
  obtain ⟨b,hb⟩:=actual_flatPair_direction _ _ _ U.beta_flat
  exact ⟨a,b,ha,hb⟩

theorem direction_difference_real (z : Fin 3→ℂ) (a : ℂ)
    (h : Direction z a) (i : Fin 3) :
    ∃ x : ℝ, z i-z 0=a*(x:ℂ) := by
  let v:=conj a*(z i-z 0)
  have hv : v.im=0 := h.2 i
  have hv' : v=(v.re:ℂ) := by
    apply Complex.ext <;> simp [hv]
  have haa : a*conj a=1 := by rw [Complex.mul_conj,h.1]; norm_num
  refine ⟨v.re,?_⟩
  calc
    _ = a*v := by dsimp [v]; rw [←mul_assoc,haa,one_mul]
    _ = _ := congrArg (fun z : ℂ => a*z) hv'

theorem rephase_alpha_constant (U : ScaledRows) (a l r : ℂ)
    (hl : normSq l=1) (hr : normSq r=1) (ha : Direction (fun i=>alpha (U.row i)) a)
    (hline : (l*a*r).im=0) :
    ∀ i, ((rephaseRows U l r hl hr).row i).imI=((rephaseRows U l r hl hr).row 0).imI := by
  intro i
  obtain ⟨x,hx⟩:=direction_difference_real _ _ ha i
  have h : l*(alpha (U.row i)-alpha (U.row 0))*r=(l*a*r)*(x:ℂ) := by rw [hx]; ring
  have hh:=congrArg Complex.im h
  simp only [mul_sub, sub_mul,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,hline,zero_mul,mul_zero,add_zero] at hh
  change (l*alpha (U.row i)*r).im=(l*alpha (U.row 0)*r).im
  simp only [Complex.mul_im]
  linarith

theorem rephase_beta_constant (U : ScaledRows) (b l r : ℂ)
    (hl : normSq l=1) (hr : normSq r=1) (hb : Direction (fun i=>beta (U.row i)) b)
    (hline : (l*b*conj r).re=0) :
    ∀ i, ((rephaseRows U l r hl hr).row i).imJ=((rephaseRows U l r hl hr).row 0).imJ := by
  intro i
  obtain ⟨x,hx⟩:=direction_difference_real _ _ hb i
  have h : l*(beta (U.row i)-beta (U.row 0))*conj r=(l*b*conj r)*(x:ℂ) := by rw [hx]; ring
  have hh:=congrArg Complex.re h
  simp only [mul_sub,sub_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,hline,zero_mul,mul_zero,sub_zero] at hh
  change (l*beta (U.row i)*conj r).re=(l*beta (U.row 0)*conj r).re
  simp only [Complex.mul_re]
  linarith

/-- The complex product of the two unit projected directions represents
the left affine normal on their real two-plane. -/
theorem left_normal_action (a b : ℂ) (ha : normSq a=1) (hb : normSq b=1) :
    qOf 0 (a*b)*qOf a 0=qOf 0 b ∧
    qOf 0 (a*b)*qOf 0 b=qOf (-a) 0 := by
  have h1 : a*conj a=1 := by rw [Complex.mul_conj,ha]; norm_num
  have h2 : b*conj b=1 := by rw [Complex.mul_conj,hb]; norm_num
  constructor
  · rw [qOf_mul]
    simp
    congr 1
    calc a*b*conj a=b*(a*conj a) := by ring
    _=b := by rw [h1,mul_one]
  · rw [qOf_mul]
    simp
    congr 1
    have hh : a*b*conj b=a := by
      rw [mul_assoc,h2,mul_one]
    rw [hh]

/-- A unit complex square root, including real/imaginary endpoints. -/
theorem unit_square_root (z : ℂ) (hz : normSq z=1) :
    ∃ l : ℂ, normSq l=1 ∧ l^2=z := by
  have hn : z≠0 := by intro he; rw [he,Complex.normSq_zero] at hz; norm_num at hz
  let l:=Complex.exp (Complex.log z/2)
  have hl2 : l^2=z := by
    dsimp [l]
    rw [←Complex.exp_nat_mul]
    have he : ((2:ℕ):ℂ)*(Complex.log z/2)=Complex.log z := by push_cast; ring
    rw [he,Complex.exp_log hn]
  have hn2 := congrArg normSq hl2
  rw [map_pow,hz] at hn2
  exact ⟨l,by nlinarith [normSq_nonneg l],hl2⟩

/-- The actual common physical direction-product condition descends to a
pair of literal Incident objects with full relative flatness. It is a
native analytic attachment, not the separate external interval no-go. -/
theorem shared_normal_incident_attachment (U V : ScaledRows)
    (a b c d : ℂ)
    (ha : Direction (fun i=>alpha (U.row i)) a)
    (hb : Direction (fun i=>beta (U.row i)) b)
    (hc : Direction (fun i=>alpha (V.row i)) c)
    (hd : Direction (fun i=>beta (V.row i)) d)
    (hshared : a*b=c*d ∨ a*b= -(c*d))
    (h : RowCompatible U V) :
    ∃ U' V' : Incident, Compatible U' V' := by
  have hz : normSq (Complex.I*conj (a*b))=1 := by
    rw [Complex.normSq_mul,Complex.normSq_I,Complex.normSq_conj,Complex.normSq_mul,ha.1,hb.1]
    norm_num
  obtain ⟨l,hl,hl2⟩:=unit_square_root _ hz
  let r:=conj (l*a)
  let s:=conj (l*c)
  have hr : normSq r=1 := by
    dsimp [r]; rw [Complex.normSq_conj,Complex.normSq_mul,hl,ha.1]; norm_num
  have hs : normSq s=1 := by
    dsimp [s]; rw [Complex.normSq_conj,Complex.normSq_mul,hl,hc.1]; norm_num
  have hα : l*a*r=1 := by
    dsimp [r]; rw [Complex.mul_conj,Complex.normSq_mul,hl,ha.1]; norm_num
  have hγ : l*c*s=1 := by
    dsimp [s]; rw [Complex.mul_conj,Complex.normSq_mul,hl,hc.1]; norm_num
  have hab : (a*b)*conj (a*b)=1 := by
    rw [Complex.mul_conj,Complex.normSq_mul,ha.1,hb.1]; norm_num
  have hβ : l*b*conj r=Complex.I := by
    dsimp [r]
    rw [Complex.conj_conj]
    calc l*b*(l*a)=l^2*(a*b) := by ring
    _ = _ := by rw [hl2]; calc Complex.I*conj (a*b)*(a*b)=Complex.I*((a*b)*conj (a*b)) := by ring
                                _ = Complex.I := by rw [hab,mul_one]
  have hδ : (l*d*conj s).re=0 := by
    dsimp [s]
    rw [Complex.conj_conj]
    have he : l*d*(l*c)=l^2*(c*d) := by ring
    rw [he]
    rcases hshared with h0|h0
    · rw [←h0]
      have hI : l^2*(a*b)=Complex.I := by rw [hl2]; calc Complex.I*conj (a*b)*(a*b)=Complex.I*((a*b)*conj (a*b)) := by ring
                                                           _ = Complex.I := by rw [hab,mul_one]
      rw [hI]; norm_num
    · have h0' : c*d= -(a*b) := by rw [h0,neg_neg]
      rw [h0',mul_neg]
      have hI : l^2*(a*b)=Complex.I := by rw [hl2]; calc Complex.I*conj (a*b)*(a*b)=Complex.I*((a*b)*conj (a*b)) := by ring
                                                           _ = Complex.I := by rw [hab,mul_one]
      rw [hI]; norm_num
  let U0:=rephaseRows U l r hl hr
  let V0:=rephaseRows V l s hl hs
  have hUα : ∀i,(U0.row i).imI=(U0.row 0).imI :=
    rephase_alpha_constant U a l r hl hr ha (by rw [hα]; norm_num)
  have hUβ : ∀i,(U0.row i).imJ=(U0.row 0).imJ :=
    rephase_beta_constant U b l r hl hr hb (by rw [hβ]; norm_num)
  have hVα : ∀i,(V0.row i).imI=(V0.row 0).imI :=
    rephase_alpha_constant V c l s hl hs hc (by rw [hγ]; norm_num)
  have hVβ : ∀i,(V0.row i).imJ=(V0.row 0).imJ :=
    rephase_beta_constant V d l s hl hs hd hδ
  exact ⟨rowsToIncident U0 hUα hUβ,rowsToIncident V0 hVα hVβ,
    compatible_rowsToIncident _ _ _ _ _ _ (compatible_rephaseRows U V l r s hl hr hs h)⟩

end D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
#print axioms D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge.actual_flatPair_direction
#print axioms D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge.compatible_rowsToIncident
#print axioms D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge.shared_normal_incident_attachment
