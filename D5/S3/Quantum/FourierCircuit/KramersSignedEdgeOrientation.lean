/- GID: D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation
   mirror-E: none(waiver:oriented-scalar-line-gauge)
   anchors: []
   utility: none
   digest: Physical signed row orientation data and simultaneous arbitrary-twist realization. -/
import D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge
set_option autoImplicit false
noncomputable section
open scoped Quaternion ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersSignedEdgeOrientation
open Complex
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
open D5.S3.Quantum.FourierCircuit.KramersArbitraryTwistIncidentBridge

structure OrientedProfile (z : Fin 3→ℂ) where
  dir : ℂ
  unit : normSq dir=1
  scalar : Fin 3→ℝ
  offset : ℝ
  offset_nonneg : 0≤offset
  row_eq : ∀ i, z i=dir*((scalar i:ℂ)-Complex.I*(offset:ℂ))

theorem orientedProfile_exists (z : Fin 3→ℂ) (a : ℂ) (h : Direction z a) :
    Nonempty (OrientedProfile z) := by
  let x : Fin 3→ℝ := fun i=>(conj a*z i).re
  let t : ℝ := -(conj a*z 0).im
  have hconst (i : Fin 3) : (conj a*z i).im=(conj a*z 0).im := by
    have hi:=h.2 i
    rw [mul_sub,Complex.sub_im] at hi
    linarith
  have hau : a*conj a=1 := by rw [Complex.mul_conj,h.1]; norm_num
  have hh (i : Fin 3) : conj a*z i=(x i:ℂ)-Complex.I*(t:ℂ) := by
    apply Complex.ext
    · simp [x,Complex.mul_re]
    · simp [t,Complex.mul_im,hconst i]
  have hr (i : Fin 3) : z i=a*((x i:ℂ)-Complex.I*(t:ℂ)) := by
    rw [←hh i,←mul_assoc,hau,one_mul]
  by_cases hT:0≤t
  · exact ⟨⟨a,h.1,x,t,hT,hr⟩⟩
  · refine ⟨⟨-a,by simpa using h.1,fun i=> -x i,-t,by linarith,?_⟩⟩
    intro i
    rw [hr i]
    push_cast
    ring

def orientedConj (z : Fin 3→ℂ) (P : OrientedProfile z) :
    OrientedProfile (fun i=>conj (z i)) where
  dir := -conj P.dir
  unit := by simp [P.unit]
  scalar := fun i=>-P.scalar i
  offset := P.offset
  offset_nonneg := P.offset_nonneg
  row_eq := by
    intro i
    rw [P.row_eq i]
    simp [map_mul,map_sub]
    ring

def orientedNeg (z : Fin 3→ℂ) (P : OrientedProfile z) :
    OrientedProfile (fun i=> -z i) where
  dir := -P.dir
  unit := by simpa using P.unit
  scalar := P.scalar
  offset := P.offset
  offset_nonneg := P.offset_nonneg
  row_eq := fun i=>by rw [P.row_eq i]; ring

structure OrientedRows (U : ScaledRows) where
  a : OrientedProfile (fun i=>alpha (U.row i))
  b : OrientedProfile (fun i=>beta (U.row i))

theorem orientedRows_exists (U : ScaledRows) : Nonempty (OrientedRows U) := by
  obtain ⟨a,b,ha,hb⟩:=actual_rows_directions U
  obtain ⟨A⟩:=orientedProfile_exists _ _ ha
  obtain ⟨B⟩:=orientedProfile_exists _ _ hb
  exact ⟨⟨A,B⟩⟩

def signedCovariance (U : ScaledRows) (P : OrientedRows U) : ℝ :=
    (conj (mode P.a.scalar)*mode P.b.scalar).re

theorem oriented_covariance_star (U : ScaledRows) (P : OrientedRows U) :
    (conj (mode (orientedConj _ P.a).scalar)*mode (orientedNeg _ P.b).scalar).re =
      -signedCovariance U P := by
  have hn : mode (fun i=> -P.a.scalar i)=-(mode P.a.scalar) := by
    apply Complex.ext <;> simp [mode] <;> ring
  change (conj (mode (fun i=> -P.a.scalar i))*mode P.b.scalar).re=_
  rw [hn,map_neg,neg_mul,Complex.neg_re]
  rfl

/-- Canonical literal Incident with exactly the chosen two oriented scalar
profiles and the nonnegative perpendicular offsets. -/
def canonical (U : ScaledRows) (P : OrientedRows U) : Incident where
  x := P.a.scalar
  y := P.b.scalar
  t := P.a.offset
  s := P.b.offset
  row_norm := by
    intro i
    have hu:=U.row_norm i
    rw [normSq_components,P.a.row_eq i,P.b.row_eq i,Complex.normSq_mul,Complex.normSq_mul,P.a.unit,P.b.unit,one_mul,one_mul] at hu
    simp [scaledRow,Quaternion.normSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at hu ⊢
    nlinarith
  alpha_flat := by
    have ha : normSq (conj P.a.dir)=1 := by simp [P.a.unit]
    have hh:=flatPair_phase _ _ _ _ ha U.alpha_flat
    have hu : conj P.a.dir*P.a.dir=1 := by rw [mul_comm,Complex.mul_conj,P.a.unit]; norm_num
    have he (i : Fin 3) : conj P.a.dir*alpha (U.row i)=(P.a.scalar i:ℂ)-Complex.I*(P.a.offset:ℂ) := by
      rw [P.a.row_eq i,←mul_assoc,hu,one_mul]
    convert hh using 1 <;> funext i
    · have h:=congrArg Complex.re (he i)
      simpa [phaseRe,pair,alpha,Complex.mul_re,Complex.mul_im] using h.symm
    · have h:=congrArg Complex.im (he i)
      simpa [phaseIm,pair,alpha,Complex.mul_re,Complex.mul_im] using h.symm
  beta_flat := by
    have ha : normSq (Complex.I*conj P.b.dir)=1 := by simp [Complex.normSq_mul,P.b.unit]
    have hh:=flatPair_phase _ _ _ _ ha U.beta_flat
    have hu : conj P.b.dir*P.b.dir=1 := by rw [mul_comm,Complex.mul_conj,P.b.unit]; norm_num
    have he (i : Fin 3) : (Complex.I*conj P.b.dir)*beta (U.row i)=
      (P.b.offset:ℂ)+Complex.I*(P.b.scalar i:ℂ) := by
      rw [P.b.row_eq i]
      calc
        _=Complex.I*(conj P.b.dir*P.b.dir)*((P.b.scalar i:ℂ)-Complex.I*(P.b.offset:ℂ)) := by ring
        _=_ := by rw [hu,mul_one]; calc
          _=Complex.I*(P.b.scalar i:ℂ)-(Complex.I*Complex.I)*(P.b.offset:ℂ) := by ring
          _=_ := by rw [Complex.I_mul_I]; ring
    convert hh using 1 <;> funext i
    · have h:=congrArg Complex.re (he i)
      simpa [phaseRe,pair,beta,Complex.mul_re,Complex.mul_im] using h.symm
    · have h:=congrArg Complex.im (he i)
      simpa [phaseIm,pair,beta,Complex.mul_re,Complex.mul_im] using h.symm

theorem canonical_covariance (U : ScaledRows) (P : OrientedRows U) :
    covariance (canonical U P)=signedCovariance U P := rfl

theorem rephase_canonical_twist (U : ScaledRows) (P : OrientedRows U)
    (l r eta : ℂ) (ha : l*P.a.dir*r=1)
    (hb : l*P.b.dir*conj r=Complex.I*eta) (i : Fin 3) :
    rephaseRow l r (U.row i)=twistRow eta ((incidentRows (canonical U P)).row i) := by
  unfold rephaseRow
  rw [P.a.row_eq i,P.b.row_eq i]
  have hα : l*(P.a.dir*((P.a.scalar i:ℂ)-Complex.I*(P.a.offset:ℂ)))*r=
      (P.a.scalar i:ℂ)-Complex.I*(P.a.offset:ℂ) := by
    calc
      _=(l*P.a.dir*r)*((P.a.scalar i:ℂ)-Complex.I*(P.a.offset:ℂ)) := by ring
      _=_ := by rw [ha,one_mul]
  have hβ : l*(P.b.dir*((P.b.scalar i:ℂ)-Complex.I*(P.b.offset:ℂ)))*conj r =
      eta*((P.b.offset:ℂ)+Complex.I*(P.b.scalar i:ℂ)) := by
    calc
      _=(l*P.b.dir*conj r)*((P.b.scalar i:ℂ)-Complex.I*(P.b.offset:ℂ)) := by ring
      _=_ := by
        rw [hb]
        calc
          _=eta*Complex.I*(P.b.scalar i:ℂ)-eta*(Complex.I*Complex.I)*(P.b.offset:ℂ) := by ring
          _=_ := by rw [Complex.I_mul_I]; ring
  rw [hα,hβ]
  apply Quaternion.ext <;> simp [twistRow,incidentRows,canonical,scaledRow,qOf,alpha,beta,Complex.mul_re,Complex.mul_im]

/-- Arbitrarily chosen oriented profiles, including either zero-offset
direction choice, simultaneously realize the literal compatible canonical
Incidents with a unit relative twist. -/
theorem oriented_compatible_attachment (U V : ScaledRows)
    (P : OrientedRows U) (Q : OrientedRows V) (h : RowCompatible U V) :
    ∃ eta : ℂ, ∃ he : normSq eta=1,
      TwistedCompatible (canonical U P) (canonical V Q) eta he := by
  let a:=P.a.dir
  let b:=P.b.dir
  let c:=Q.a.dir
  let d:=Q.b.dir
  have ha : normSq a=1 := P.a.unit
  have hb : normSq b=1 := P.b.unit
  have hc : normSq c=1 := Q.a.unit
  have hd : normSq d=1 := Q.b.unit
  have hz : normSq (Complex.I*conj (a*b))=1 := by
    simp [Complex.normSq_mul,ha,hb]
  obtain ⟨l,hl,hl2⟩:=unit_square_root _ hz
  let r : ℂ := conj (l*a)
  let s : ℂ := conj (l*c)
  let eta : ℂ := (c*d)*conj (a*b)
  have hr : normSq r=1 := by dsimp [r]; simp [Complex.normSq_mul,hl,ha]
  have hs : normSq s=1 := by dsimp [s]; simp [Complex.normSq_mul,hl,hc]
  have he : normSq eta=1 := by dsimp [eta]; simp [Complex.normSq_mul,ha,hb,hc,hd]
  have hα : l*a*r=1 := by dsimp [r]; rw [Complex.mul_conj,Complex.normSq_mul,hl,ha]; norm_num
  have hγ : l*c*s=1 := by dsimp [s]; rw [Complex.mul_conj,Complex.normSq_mul,hl,hc]; norm_num
  have hab : (a*b)*conj (a*b)=1 := by rw [Complex.mul_conj,Complex.normSq_mul,ha,hb]; norm_num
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
  refine ⟨eta,he,?_⟩
  have hcomp:=compatible_rephaseRows U V l r s hl hr hs h
  have h1 (i : Fin 3) : (rephaseRows U l r hl hr).row i=(incidentRows (canonical U P)).row i := by
    have hh:=rephase_canonical_twist U P l r 1 hα (by simpa using hβ) i
    change rephaseRow l r (U.row i)=_
    rw [hh]
    simp [twistRow,qOf_components]
  have h2 (i : Fin 3) : (rephaseRows V l s hl hs).row i=(twistRows (incidentRows (canonical V Q)) eta he).row i :=
    rephase_canonical_twist V Q l s eta hγ hδ i
  rcases hcomp with ⟨h0,h1'⟩
  constructor
  · convert h0 using 1 <;> funext i <;> rw [h1 i,h2 i]
  · convert h1' using 1 <;> funext i <;> rw [h1 i,h2 i]

end D5.S3.Quantum.FourierCircuit.KramersSignedEdgeOrientation
#print axioms D5.S3.Quantum.FourierCircuit.KramersSignedEdgeOrientation.orientedRows_exists
#print axioms D5.S3.Quantum.FourierCircuit.KramersSignedEdgeOrientation.oriented_covariance_star
#print axioms D5.S3.Quantum.FourierCircuit.KramersSignedEdgeOrientation.canonical_covariance

#print axioms D5.S3.Quantum.FourierCircuit.KramersSignedEdgeOrientation.oriented_compatible_attachment
