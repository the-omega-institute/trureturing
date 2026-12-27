/- GID: D5/S3/Quantum/Recovery/Projection/MixedRankFanInOptimum
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/MixedRankFanInOptimum
   mirror-E: none(waiver:three-label-mixed-rank-fan-in)
   anchors: []
   utility: none
   digest: Exact mixed-rank three-label fan-in scalar full-gate optimum with physical private-source budgets. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Recovery.Projection.MixedRankFanInOptimum
open IncidenceRecoveryCone
noncomputable section
set_option autoImplicit false

/-- Shared-row loss parameter for two unit-rank labels (one private row each)
and one rank-two label (five private unit rows), reference dimension two. -/
def loss : ℝ := (39 + Real.sqrt 905)/77

private theorem root_data :
    (8/9:ℝ) < loss ∧ loss < 9/10 ∧
    77*loss^2-78*loss+8=0 := by
  let z : ℝ := Real.sqrt 905
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz : z^2=905 := Real.sq_sqrt (by norm_num)
  have hzlo : 30 < z := by
    apply (sq_lt_sq₀ (by norm_num : 0 ≤ (30:ℝ)) hz0).1
    nlinarith only [hz]
  have hzhi : z < 303/10 := by
    apply (sq_lt_sq₀ hz0 (by norm_num : 0 ≤ (303/10:ℝ))).1
    nlinarith only [hz]
  have he : 77*loss-39=z := by unfold loss z; ring
  have hsq : (77*loss-39)^2=905 := by rw [he,hz]
  exact ⟨by linarith only [he,hzlo],by linarith only [he,hzhi],by nlinarith only [hsq]⟩

private theorem cone_bound (t a b c d : ℝ)
    (ht : 0 < t) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a+2*c ≤ t/2) (h2 : d+b ≤ (5*t-4)/4)
    (hcone : rowCone t a b c d) :
    (8/9:ℝ) ≤ t ∧ 0 ≤ 77*t^2-78*t+8 := by
  rcases hcone with ⟨htb,hx,hy,htc,u,v,hu,hv,hu2,hv2,hscore⟩
  let x := t+a-1
  let y := t+d-1
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hA : 0 ≤ 2*(t+c) := by positivity
  have hB : 0 ≤ (t+b)/2 := by positivity
  have hP : 0 ≤ 2*(t+c)+x := add_nonneg hA hx0
  have hQ : 0 ≤ (t+b)/2+y := add_nonneg hB hy0
  have hPr : 2*(t+c)+x ≤ (7*t-2)/2 := by dsimp [x]; linarith only [h1]
  have hQr : (t+b)/2+y ≤ (11*t-8)/4 := by dsimp [y]; linarith only [h2,hb]
  have hPL : 0 ≤ (7*t-2)/2 := hP.trans hPr
  have hQL : 0 ≤ (11*t-8)/4 := hQ.trans hQr
  have hvu : (u*v)^2 ≤ ((t+b)*(t+c))*(x*y) := by
    simpa [mul_pow] using mul_le_mul hu2 hv2 (sq_nonneg v) (mul_nonneg htb htc)
  have hR1 : 0 ≤ 2*(t+c)*y := by positivity
  have hR2 : 0 ≤ x*(t+b)/2 := by positivity
  have hmix : 2*u*v ≤ 2*(t+c)*y+x*(t+b)/2 := by
    apply le_of_sq_le_sq _ (add_nonneg hR1 hR2)
    nlinarith only [hvu,sq_nonneg (2*(t+c)*y-x*(t+b)/2)]
  have hsq : (u+v)^2 ≤ (2*(t+c)+x)*((t+b)/2+y) := by
    nlinarith only [hu2,hv2,hmix]
  have hone : 1 ≤ (u+v)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hscore) (show 0 ≤ u+v+1 by positivity)]
  have hp := mul_le_mul hPr hQr hQ hPL
  have hprod : (1:ℝ) ≤ ((7*t-2)/2)*((11*t-8)/4) := hone.trans (hsq.trans hp)
  exact ⟨by dsimp [y] at hy0; linarith only [hy0,h2,hb],by nlinarith only [hprod]⟩

/-- Every admissible compressed row spending the actual total shared-source
reserves has loss at least the exposed quadratic root. -/
theorem compressed_lower_bound (t a b c d : ℝ)
    (ht : 0 < t) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a+2*c ≤ t/2) (h2 : d+b ≤ (5*t-4)/4)
    (H : rowCone t a b c d) :
    loss ≤ t := by
  obtain ⟨hmin,hpoly⟩ := cone_bound t a b c d ht hb hc h1 h2 H
  have hr := root_data
  by_contra! hlt
  have hpos : 0 < 77*(loss+t)-78 := by linarith only [hmin,hr.1]
  have hh := mul_pos (sub_pos.mpr hlt) hpos
  nlinarith only [hh,hpoly,hr.2.2]

private theorem pair_average (K D E p : ℝ)
    (hK : 0 < K) (hD : 0 < D) (hE : 0 < E) (hp : 0 ≤ p)
    (he : K=(D+E)/2) :
    p/K ≤ (p/2)/D+(p/2)/E := by
  have h : (p/2)/D+(p/2)/E-p/K=p*(D-E)^2/(4*K*D*E) := by
    field_simp [hK.ne',hD.ne',hE.ne']
    rw [he]
    ring
  have hn : 0 ≤ p*(D-E)^2/(4*K*D*E) := by positivity
  linarith only [h,hn]

private theorem actual_compressed_gate
    (t a1 a2 b12 b21 e1 e2 c1 c2 d : ℝ)
    (ht : 0 < t)
    (hn : 0≤a1 ∧ 0≤a2 ∧ 0≤b12 ∧ 0≤b21 ∧ 0≤e1 ∧ 0≤e2 ∧ 0≤c1 ∧ 0≤c2 ∧ 0≤d)
    (h1 : a1+2*b21+4*c1 ≤ t) (h2 : a2+2*b12+4*c2 ≤ t)
    (h3 : 2*e1+2*e2+4*d ≤ 5*t-4)
    (H : ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → x+y+z=1 →
      x/(t+a1*x+b12*y+e1*z)+y/(t+b21*x+a2*y+e2*z)+
        z/(t+c1*x+c2*y+d*z)≤1) :
    rowCone t ((a1+a2+b12+b21)/4) ((e1+e2)/2) ((c1+c2)/2) d ∧
    ((a1+a2+b12+b21)/4)+2*((c1+c2)/2) ≤ t/2 ∧
    d+((e1+e2)/2) ≤ (5*t-4)/4 := by
  rcases hn with ⟨ha1,ha2,hb12,hb21,he1,he2,hc1,hc2,hd⟩
  let a := (a1+a2+b12+b21)/4
  let b := (e1+e2)/2
  let c := (c1+c2)/2
  have ha : 0≤a := by positivity
  have hb : 0≤b := by positivity
  have hc : 0≤c := by positivity
  have Hgate : rowCone t a b c d := (row_cone_iff_resolvent _ _ _ _ _ ht ha hb hc hd).2 (by
    intro p hp hp1
    have hq : 0≤1-p := sub_nonneg.mpr hp1
    have h := H (p/2) (p/2) (1-p) (by positivity) (by positivity) hq (by ring)
    let D := t+a1*(p/2)+b12*(p/2)+e1*(1-p)
    let E := t+b21*(p/2)+a2*(p/2)+e2*(1-p)
    have hD : 0<D := by dsimp [D]; positivity
    have hE : 0<E := by dsimp [E]; positivity
    have hK : 0<rowA t a b p := by unfold rowA; positivity
    have he : rowA t a b p=(D+E)/2 := by dsimp [rowA,a,b,D,E]; ring
    have hh := pair_average (rowA t a b p) D E p hK hD hE hp he
    have hlast : t+c1*(p/2)+c2*(p/2)+d*(1-p)=rowD t c d p := by dsimp [rowD,c]; ring
    rw [hlast] at h
    change (p/2)/D+(p/2)/E+(1-p)/rowD t c d p≤1 at h
    linarith only [h,hh])
  exact ⟨Hgate,by linarith only [h1,h2,hb12,hb21],by linarith only [h3]⟩

/-- Literal three-label reciprocal gate at every probability and physical source
budget implies the same exact loss lower bound; no symmetry assumption is
imposed on the competing actual row. The shared row has branches (1,1,2), k=2,
with residual per-label allocations t,t,5t−4 after singleton commitments. -/
theorem actual_fan_in_lower_bound
    (t a1 a2 b12 b21 e1 e2 c1 c2 d : ℝ)
    (ht : 0 < t)
    (hn : 0≤a1 ∧ 0≤a2 ∧ 0≤b12 ∧ 0≤b21 ∧ 0≤e1 ∧ 0≤e2 ∧ 0≤c1 ∧ 0≤c2 ∧ 0≤d)
    (h1 : a1+2*b21+4*c1 ≤ t) (h2 : a2+2*b12+4*c2 ≤ t)
    (h3 : 2*e1+2*e2+4*d ≤ 5*t-4)
    (H : ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → x+y+z=1 →
      x/(t+a1*x+b12*y+e1*z)+y/(t+b21*x+a2*y+e2*z)+
        z/(t+c1*x+c2*y+d*z)≤1) :
    loss ≤ t := by
  obtain ⟨Hgate,hA,hB⟩ := actual_compressed_gate t a1 a2 b12 b21 e1 e2 c1 c2 d ht hn h1 h2 h3 H
  rcases hn with ⟨ha1,ha2,hb12,hb21,he1,he2,hc1,hc2,hd⟩
  exact compressed_lower_bound t _ _ _ _ ht (by positivity) (by positivity) hA hB Hgate

/-- Compressed loss-attaining forward effective coefficient. -/
def forward : ℝ := let P := (7*loss-2)/2; loss*(P^2/4-1)

/-- Compressed own coefficients, with reverse cross zero. -/
def ownA : ℝ := loss/2-2*forward
def ownB : ℝ := (5*loss-4)/4

private theorem amgm_bound (u x y : ℝ) (hx : 0≤x) (hy : 0≤y)
    (h : u^2≤x*y) : 2*u≤x+y := by
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  nlinarith only [h,sq_nonneg (x-y)]

/-- Equality at the compressed root forces the exact directed row. -/
theorem compressed_mandatory (a b c d : ℝ) (hb : 0≤b) (hc : 0≤c)
    (h1 : a+2*c≤loss/2) (h2 : d+b≤(5*loss-4)/4)
    (H : rowCone loss a b c d) :
    a=ownA ∧ b=0 ∧ c=forward ∧ d=ownB := by
  let t := loss
  have hr := root_data
  have ht : 0<t := by linarith only [hr.1]
  let P := (7*t-2)/2
  let Q := (11*t-8)/4
  have hP : 0<P := by dsimp [P,t]; linarith only [hr.1]
  have hPQ : P*Q=1 := by dsimp [P,Q,t]; nlinarith only [hr.2.2]
  rcases H with ⟨htb,hx,hy,htc,u,v,hu,hv,hu2,hv2,hscore⟩
  let x := t+a-1
  let y := t+d-1
  have hx0 : 0≤x := hx
  have hy0 : 0≤y := hy
  let U1 := P*(t+b)/2
  let U2 := 2*(t+c)/P
  let V1 := x/P
  let V2 := P*y
  have hU1 : 0≤U1 := by dsimp [U1]; positivity
  have hU2 : 0≤U2 := by dsimp [U2]; positivity
  have hV1 : 0≤V1 := by positivity
  have hV2 : 0≤V2 := by positivity
  have hu2' : u^2≤U1*U2 := by
    convert hu2 using 1
    dsimp [U1,U2]
    field_simp [hP.ne']; ring
  have hv2' : v^2≤V1*V2 := by
    convert hv2 using 1
    dsimp [V1,V2,x,y,t]
    field_simp [hP.ne']
  have huu := amgm_bound u U1 U2 hU1 hU2 hu2'
  have hvv := amgm_bound v V1 V2 hV1 hV2 hv2'
  have hsum : U1+U2+V1+V2=P*((t+b)/2+y)+(x+2*(t+c))/P := by
    unfold U1 U2 V1 V2
    ring
  have hQle : (t+b)/2+y≤Q := by dsimp [y,Q,t]; linarith only [hb,h2]
  have hPle : x+2*(t+c)≤P := by dsimp [x,P,t]; linarith only [h1]
  have hQ1 : P*((t+b)/2+y)≤1 := by
    have hh := mul_le_mul_of_nonneg_left hQle hP.le
    simpa only [hPQ] using hh
  have hP1 : (x+2*(t+c))/P≤1 := (div_le_one hP).2 hPle
  have hQeq1 : P*((t+b)/2+y)=1 := by linarith only [huu,hvv,hscore,hsum,hQ1,hP1]
  have hPeq1 : (x+2*(t+c))/P=1 := by linarith only [huu,hvv,hscore,hsum,hQ1,hP1]
  have hQeq : (t+b)/2+y=Q := by
    have he : P*((t+b)/2+y-Q)=0 := by linarith only [hQeq1,hPQ]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hP.ne')
  have hPeq : x+2*(t+c)=P := by
    simpa using (div_eq_iff hP.ne').mp hPeq1
  have hb0 : b=0 := by dsimp [Q,y,t] at hQeq; linarith only [hQeq,h2,hb]
  have huEq : 2*u=U1+U2 := by linarith only [huu,hvv,hscore,hsum,hQeq1,hPeq1]
  have hsq := congrArg (fun x : ℝ => x^2) huEq
  have hdiff : (U1-U2)^2=0 := by
    have he : (U1-U2)^2≤0 := by nlinarith only [hsq,hu2']
    exact le_antisymm he (sq_nonneg _)
  have hUE : U1=U2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  have hcEq : c=forward := by
    dsimp [U1,U2] at hUE
    rw [hb0,add_zero] at hUE
    have he : P*t/2*P=2*(t+c) := by
      exact (eq_div_iff hP.ne').mp hUE
    unfold forward
    change c=t*(P^2/4-1)
    nlinarith only [he]
  refine ⟨?_,hb0,hcEq,?_⟩
  · dsimp [x,P,t] at hPeq
    unfold ownA
    linarith only [hPeq,hcEq]
  · dsimp [Q,y,t] at hQeq
    unfold ownB
    linarith only [hQeq,hb0]

/-- Exact positive forward-only row at the quadratic loss, including source
payments. No numerical root or approximate certificate is used. -/
theorem compressed_attainment :
    0≤ownA ∧ 0<forward ∧ 0≤ownB ∧ rowCone loss ownA 0 forward ownB ∧
    2*ownA+4*forward=loss ∧ 4*ownB=5*loss-4 := by
  have hr := root_data
  let t := loss
  have ht : 0<t := by linarith only [hr.1]
  have ht1 : t<1 := by linarith only [hr.2.1]
  let P : ℝ := (7*t-2)/2
  let Y : ℝ := (9*t-8)/4
  have hP : 2<P := by dsimp [P,t]; linarith only [hr.1]
  have hPmax : P<43/20 := by dsimp [P,t]; linarith only [hr.2.1]
  have hY : 0<Y := by dsimp [Y,t]; linarith only [hr.1]
  have hPQ : P*(Y+t/2)=1 := by
    dsimp [P,Y,t]
    nlinarith only [hr.2.2]
  have htp : t*P<2 := by
    have hh := mul_lt_mul_of_pos_right (show t<9/10 by exact hr.2.1) (show 0<P by linarith)
    linarith only [hh,hPmax]
  let u : ℝ := t*P/2
  let v : ℝ := 1-u
  have hu : 0≤u := by positivity
  have hv : 0<v := by dsimp [v,u]; linarith only [htp]
  have hpy : P*Y=v := by
    dsimp [v,u]
    nlinarith only [hPQ]
  have hce : forward=t*(P^2/4-1) := rfl
  have hc : 0<forward := by
    rw [hce]
    apply mul_pos ht
    nlinarith only [mul_pos (sub_pos.mpr hP) (show 0<P+2 by linarith)]
  have hxe : t+ownA-1=P*v := by
    unfold ownA
    rw [hce]
    dsimp [P,v,u,t]
    ring
  have hye : t+ownB-1=Y := by unfold ownB Y t; ring
  have hx0 : 0≤t+ownA-1 := by rw [hxe]; positivity
  have ha : 0≤ownA := by linarith
  have hd : 0≤ownB := by linarith only [hye,hY,ht1]
  refine ⟨ha,hc,hd,?_,by unfold ownA; ring,by unfold ownB; ring⟩
  unfold rowCone
  refine ⟨by simpa using ht.le,hx0,by rw [hye]; exact hY.le,by linarith, u,v,hu,hv.le,?_,?_,by dsimp [v]; linarith⟩
  · rw [hce]
    dsimp [u,t]
    ring_nf
    exact le_rfl
  · rw [hxe,hye]
    have hh : (P*v)*Y = v^2 := by rw [show (P*v)*Y=(P*Y)*v by ring,hpy]; ring
    rw [hh]

private theorem equal_own_compression (t a x y : ℝ) (ht : 0<t) (ha : 0≤a) (hx : 0≤x) (hy : 0≤y) :
    x/(t+2*a*x)+y/(t+2*a*y)≤(x+y)/(t+a*(x+y)) := by
  have h1 : 0<t+2*a*x := by positivity
  have h2 : 0<t+2*a*y := by positivity
  have h3 : 0<t+a*(x+y) := by positivity
  have h : (x+y)/(t+a*(x+y))-x/(t+2*a*x)-y/(t+2*a*y)=
      a*t*(x-y)^2/((t+a*(x+y))*(t+2*a*x)*(t+2*a*y)) := by
    field_simp [h1.ne',h2.ne',h3.ne']
    ring
  have hn : 0≤a*t*(x-y)^2/((t+a*(x+y))*(t+2*a*x)*(t+2*a*y)) := by positivity
  linarith only [h,hn]

/-- Actual three-label attainment, including positive directed fan-in and
per-source physical payments. The full simplex gate is verified directly. -/
theorem actual_fan_in_attainment :
    0≤2*ownA ∧ 0<forward ∧ 0≤ownB ∧
    2*ownA+4*forward=loss ∧ 4*ownB=5*loss-4 ∧
    (∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → x+y+z=1 →
      x/(loss+2*ownA*x)+y/(loss+2*ownA*y)+
      z/(loss+forward*x+forward*y+ownB*z)≤1) := by
  obtain ⟨ha,hc,hd,cone,hp,hq⟩ := compressed_attainment
  have ht : 0<loss := by linarith [root_data.1]
  have H := (row_cone_iff_resolvent _ _ _ _ _ ht ha le_rfl hc.le hd).1 cone
  refine ⟨by positivity,hc,hd,hp,hq,?_⟩
  intro x y z hx hy hz hsum
  have hp' : 0≤x+y := add_nonneg hx hy
  have hp1 : x+y≤1 := by linarith only [hz,hsum]
  have hh := H (x+y) hp' hp1
  have Hc := equal_own_compression loss ownA x y ht ha hx hy
  have he : 1-(x+y)=z := by linarith only [hsum]
  have hA : rowA loss ownA 0 (x+y)=loss+ownA*(x+y) := by unfold rowA; ring
  have hD : rowD loss forward ownB (x+y)=loss+forward*x+forward*y+ownB*z := by unfold rowD; rw [he]; ring
  rw [hA,hD,he] at hh
  linarith only [hh,Hc]

private theorem compressed_tight :
    ∃ p : ℝ, 0<p ∧ p<1 ∧
      p/(loss+ownA*p)+(1-p)/(loss+forward*p+ownB*(1-p))=1 := by
  let t := loss
  have hr := root_data
  have ht : 0<t := by linarith only [hr.1]
  let P := (7*t-2)/2
  have hP : 0<P := by dsimp [P,t]; linarith only [hr.1]
  let W := P^2+2
  have hW : 0<W := by dsimp [W]; positivity
  let p : ℝ := 2/W
  have hp : 0<p := by positivity
  have hp1 : p<1 := by
    apply (div_lt_one hW).2
    dsimp [W]
    nlinarith only [sq_pos_of_pos hP]
  have he : forward=t*(P^2/4-1) := rfl
  have hA : ownA=t*(5-P^2)/2 := by unfold ownA; rw [he]; ring
  have hB : ownB=(5*t-4)/4 := rfl
  have h11 : 0<11*t-4 := by linarith only [hr.1]
  have hden1 : t+ownA*p=7*t/W := by
    rw [hA]
    dsimp [p]
    field_simp [hW.ne']
    dsimp [W]
    ring
  have hden2 : t+forward*p+ownB*(1-p)=(11*t-4)/4*P^2/W := by
    rw [he,hB]
    dsimp [p]
    field_simp [hW.ne']
    dsimp [W]
    ring
  have ht1 : p/(t+ownA*p)=2/(7*t) := by
    rw [hden1]
    dsimp [p]
    field_simp [ht.ne',hW.ne']
  have ht2 : (1-p)/(t+forward*p+ownB*(1-p))=4/(11*t-4) := by
    rw [hden2]
    dsimp [p]
    field_simp [h11.ne',hW.ne',hP.ne']
    dsimp [W]
    ring
  refine ⟨p,hp,hp1,?_⟩
  change p/(t+ownA*p)+(1-p)/(t+forward*p+ownB*(1-p))=1
  rw [ht1,ht2]
  have h11' : t*11-4 ≠ 0 := by linarith only [h11]
  field_simp [ht.ne',h11.ne',h11']
  have hroot : 77*t^2-78*t+8=0 := hr.2.2
  nlinarith only [hroot]

/-- Every actual effective row attaining the exposed loss has the same
directed fan-in coefficients. Nonnegative within-A and reverse coefficients
are forced to zero, and both A labels carry the same positive forward cross. -/
theorem actual_fan_in_mandatory
    (a1 a2 b12 b21 e1 e2 c1 c2 d : ℝ)
    (hn : 0≤a1 ∧ 0≤a2 ∧ 0≤b12 ∧ 0≤b21 ∧ 0≤e1 ∧ 0≤e2 ∧ 0≤c1 ∧ 0≤c2 ∧ 0≤d)
    (h1 : a1+2*b21+4*c1≤loss) (h2 : a2+2*b12+4*c2≤loss)
    (h3 : 2*e1+2*e2+4*d≤5*loss-4)
    (H : ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → x+y+z=1 →
      x/(loss+a1*x+b12*y+e1*z)+y/(loss+b21*x+a2*y+e2*z)+
        z/(loss+c1*x+c2*y+d*z)≤1) :
    a1=2*ownA ∧ a2=2*ownA ∧ b12=0 ∧ b21=0 ∧ e1=0 ∧ e2=0 ∧
    c1=forward ∧ c2=forward ∧ d=ownB := by
  have ht : 0<loss := by linarith [root_data.1]
  obtain ⟨HC,hA,hB⟩ := actual_compressed_gate loss a1 a2 b12 b21 e1 e2 c1 c2 d ht hn h1 h2 h3 H
  rcases hn with ⟨ha1,ha2,hb12,hb21,he1,he2,hc1,hc2,hd⟩
  obtain ⟨hAvgA,hAvgE,hAvgC,hdEq⟩ :=
    compressed_mandatory ((a1+a2+b12+b21)/4) ((e1+e2)/2) ((c1+c2)/2) d
      (by positivity) (by positivity) hA hB HC
  have he10 : e1=0 := by linarith only [hAvgE,he1,he2]
  have he20 : e2=0 := by linarith only [hAvgE,he1,he2]
  have hsum := compressed_attainment.2.2.2.2.1
  have hbc12 : b12=0 := by linarith only [hAvgA,hAvgC,hsum,h1,h2,hb12,hb21]
  have hbc21 : b21=0 := by linarith only [hAvgA,hAvgC,hsum,h1,h2,hb12,hb21]
  have hcap1 : a1+4*c1=loss := by linarith only [hAvgA,hAvgC,hsum,h1,h2,hbc12,hbc21]
  have hcap2 : a2+4*c2=loss := by linarith only [hAvgA,hAvgC,hsum,h1,h2,hbc12,hbc21]
  obtain ⟨p,hp,hp1,htight⟩ := compressed_tight
  have hq : 0≤1-p := sub_nonneg.mpr hp1.le
  have hh := H (p/2) (p/2) (1-p) (by positivity) (by positivity) hq (by ring)
  rw [he10,he20,hbc12,hbc21,hdEq] at hh
  simp only [zero_mul,add_zero] at hh
  let D : ℝ := loss+a1*(p/2)
  let E : ℝ := loss+a2*(p/2)
  let K : ℝ := loss+ownA*p
  have hD : 0<D := by dsimp [D]; positivity
  have hE : 0<E := by dsimp [E]; positivity
  have hK : 0<K := by dsimp [K]; positivity [compressed_attainment.1]
  have hKmean : K=(D+E)/2 := by
    have ha : a1+a2=4*ownA := by linarith only [hAvgA,hbc12,hbc21]
    dsimp [K,D,E]
    nlinarith only [congrArg (fun x : ℝ => x*p) ha]
  have hlast : loss+c1*(p/2)+c2*(p/2)+ownB*(1-p)=loss+forward*p+ownB*(1-p) := by
    nlinarith only [congrArg (fun x : ℝ => x*p) hAvgC]
  rw [hlast] at hh
  change (p/2)/D+(p/2)/E+(1-p)/(loss+forward*p+ownB*(1-p))≤1 at hh
  change p/K+(1-p)/(loss+forward*p+ownB*(1-p))=1 at htight
  have hdiff : (p/2)/D+(p/2)/E-p/K=p*(D-E)^2/(4*K*D*E) := by
    field_simp [hD.ne',hE.ne',hK.ne']
    rw [hKmean]
    ring
  have hDE : D=E := by
    by_contra hne
    have hpos : 0<p*(D-E)^2/(4*K*D*E) :=
      div_pos (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (by positivity)
    linarith only [hh,htight,hdiff,hpos]
  have ha : a1=a2 := by
    dsimp [D,E] at hDE
    have z : (a1-a2)*p=0 := by nlinarith only [hDE]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right hp.ne')
  refine ⟨?_,?_,hbc12,hbc21,he10,he20,?_,?_,hdEq⟩
  · linarith only [hAvgA,hbc12,hbc21,ha]
  · linarith only [hAvgA,hbc12,hbc21,ha]
  · linarith only [hAvgC,hcap1,hcap2,ha]
  · linarith only [hAvgC,hcap1,hcap2,ha]


/-- No own-only allocation is feasible at any positive loss at most nine
tenths under these actual private-source reserves. Together with the exact
fan-in attainment this certifies a strict nonbinary improvement. -/
theorem actual_fan_in_own_only_gap
    (t a1 a2 d : ℝ) (ht : 0<t) (ht90 : t≤9/10)
    (ha1 : 0≤a1) (ha2 : 0≤a2) (hd : 0≤d)
    (h1 : a1≤t) (h2 : a2≤t) (h3 : 4*d≤5*t-4)
    (H : ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → x+y+z=1 →
      x/(t+a1*x)+y/(t+a2*y)+z/(t+d*z)≤1) :
    False := by
  have H' := actual_compressed_gate t a1 a2 0 0 0 0 0 0 d ht
    ⟨ha1,ha2,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,hd⟩
    (by linarith) (by linarith) (by linarith) (by simpa using H)
  rcases H'.1 with ⟨htb,hx,hy,htc,u,v,hu,hv,hu2,hv2,hscore⟩
  have hX : t+(a1+a2+0+0)/4-1≤7/20 := by linarith only [ht90,h1,h2]
  have hY : t+d-1≤1/40 := by linarith only [ht90,h3]
  have hXY := mul_le_mul hX hY hy (by norm_num : 0≤(7/20:ℝ))
  have hU : u≤t := by
    apply le_of_sq_le_sq _ ht.le
    simpa [pow_two] using hu2
  have hV : (1/10:ℝ)≤v := by linarith only [hscore,hU,ht90]
  have hVS : (1/100:ℝ)≤v^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hV) (show 0≤v+1/10 by positivity)]
  nlinarith only [hv2,hXY,hVS]


end
end D5.S3.Quantum.Recovery.Projection.MixedRankFanInOptimum
