/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/WeightedUniformContradiction
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/WeightedUniformContradiction
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact uniform-axis weighted trace equality exclusion from literal quaternion maximizer and the cubic residual. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.WeightedMidpointGeometry
import D5.S3.Quantum.Measurement.HigherUnbiased.QuaternionTraceMaximum
import D5.S3.Quantum.Measurement.HigherUnbiased.UniformMatchingCubic

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.WeightedUniformContradiction
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedModalInvariant
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedTraceRigidity
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedMidpointGeometry
open D5.S3.Quantum.Measurement.HigherUnbiased.QuaternionTraceMaximum
open D5.S3.Quantum.Measurement.HigherUnbiased.UniformMatchingCubic

theorem weighted_trace_le_equality (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (hw : w≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0) (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (heq : 3*traceK a b c w u v z=traceT a b c w*weightSum u v z)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1) :
    q⬝ᵥ(davenport (weightedMidpoint a b c w u v z)*ᵥq)≤traceK a b c w u v z := by
  by_contra! h
  have hlt := weighted_quad_lt a b c w u v z _ hn hw ha hb hc hu hv hz
    (by linarith) q hq
  exact (lt_irrefl _ hlt)

theorem weighted_gram_factor (a b c w u v z : ℝ) (i j : Fin 3) :
    (weightedMidpoint a b c w u v z*(weightedMidpoint a b c w u v z)ᵀ) i j =
      ![u*v,u*z,v*z] i * ![u*v,u*z,v*z] j *
        (scaledMidpoint a b c w*(scaledMidpoint a b c w)ᵀ) i j := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,weightedMidpoint,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem scaled_gram_off01 (a b c w : ℝ) (hn : a^2+b^2+c^2=1) :
    (scaledMidpoint a b c w*(scaledMidpoint a b c w)ᵀ) 0 1 =
    w^2*(2*a^2*b^2-pairSecond a b c)+(1-w^2)*(a*b*c)^2 := by
  simp [scaledMidpoint,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,pairSecond]
  linear_combination a^2*b^2*c^2*(w-1)^2*hn

theorem scaled_gram_off02 (a b c w : ℝ) (hn : a^2+b^2+c^2=1) :
    (scaledMidpoint a b c w*(scaledMidpoint a b c w)ᵀ) 0 2 =
    w^2*(2*a^2*c^2-pairSecond a b c)+(1-w^2)*(a*b*c)^2 := by
  simp [scaledMidpoint,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,pairSecond]
  linear_combination a^2*b^2*c^2*(w-1)^2*hn

theorem scaled_gram_off12 (a b c w : ℝ) (hn : a^2+b^2+c^2=1) :
    (scaledMidpoint a b c w*(scaledMidpoint a b c w)ᵀ) 1 2 =
    w^2*(2*b^2*c^2-pairSecond a b c)+(1-w^2)*(a*b*c)^2 := by
  simp [scaledMidpoint,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,pairSecond]
  linear_combination a^2*b^2*c^2*(w-1)^2*hn

/-- Scalar elimination of one off-diagonal matrix equation in the symmetric maximizer. -/
theorem weighted_offdiag_scalar (u v z B J X Y Z : ℝ) (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (hJ : J≠0)
    (hX : (v^2+z^2)*X=2*u^2*v*z*J)
    (hY : (u^2+z^2)*Y=2*v^2*u*z*J)
    (hZ : (u^2+v^2)*Z=2*z^2*u*v*J)
    (hN : X*(2*u^2*B)+Y*Z=u^2*v*z*J/3) :
    4*B*u^2/(v^2+z^2)+4*J*v^2*z^2/((u^2+z^2)*(u^2+v^2))=1/3 := by
  have hx : v^2+z^2≠0 := by positivity
  have hy : u^2+z^2≠0 := by positivity
  have hzz : u^2+v^2≠0 := by positivity
  have hX' : X=2*u^2*v*z*J/(v^2+z^2) := (eq_div_iff hx).2 (by linarith)
  have hY' : Y=2*v^2*u*z*J/(u^2+z^2) := (eq_div_iff hy).2 (by linarith)
  have hZ' : Z=2*z^2*u*v*J/(u^2+v^2) := (eq_div_iff hzz).2 (by linarith)
  calc
    _ = (X*(2*u^2*B)+Y*Z)/(u^2*v*z*J) := by
      rw [hX',hY',hZ']
      field_simp [hu,hv,hz,hJ,hx,hy,hzz]
      ring
    _ = _ := by rw [hN]; field_simp [hu,hv,hz,hJ]

theorem normalize_uniform_offdiag (u v z B J : ℝ) (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (h : 4*B*u^2/(v^2+z^2)+4*J*v^2*z^2/((u^2+z^2)*(u^2+v^2))=1/3) :
    let P := weightSum u v z
    let Q := weightPair u v z/P^2
    let p := u^2/P
    4*B*p/(1-p)+4*J*(1-p/(Q+p^2))=1/3 := by
  dsimp [weightSum,weightPair]
  let P := u^2+v^2+z^2
  let Q := u^2*v^2+u^2*z^2+v^2*z^2
  have hP : P≠0 := by dsimp [P]; positivity
  have hx : v^2+z^2≠0 := by positivity
  have hy : u^2+z^2≠0 := by positivity
  have hh : u^2+v^2≠0 := by positivity
  have hQ : Q≠0 := by dsimp [Q]; positivity
  have h1 : (u^2/P)/(1-u^2/P)=u^2/(v^2+z^2) := by
    have h0 : 1-u^2/P=(v^2+z^2)/P := by
      dsimp [P]; field_simp [hP]; ring
    rw [h0]
    field_simp [hP,hx]
  have h2 : 1-(u^2/P)/(Q/P^2+(u^2/P)^2)=v^2*z^2/((u^2+z^2)*(u^2+v^2)) := by
    have h0 : Q/P^2+(u^2/P)^2=(u^2+z^2)*(u^2+v^2)/P^2 := by
      dsimp [Q]; field_simp [hP]; ring
    rw [h0]
    dsimp [P]
    field_simp [hP,hy,hh]
    ring
  change 4*B*(u^2/P)/(1-u^2/P)+4*J*(1-(u^2/P)/(Q/P^2+(u^2/P)^2))=1/3
  rw [mul_div_assoc,h1,h2]
  simpa [mul_assoc,mul_div_assoc] using h

/-- Uniform axis squares give the exact common B,J,A values. -/
theorem uniform_axis_values (a b c w : ℝ)
    (ha : a^2=1/3) (hb : b^2=1/3) (hc : c^2=1/3) :
    (∀ i, traceB a b c w i=uniformB (w^2)) ∧
    (∀ i, traceJ a b c w i=uniformJ (w^2)) ∧ traceA a b c w=uniformA (w^2) := by
  constructor
  · intro i; fin_cases i <;> simp [traceB,uniformB,ha,hb,hc] <;> ring
  constructor
  · intro i; fin_cases i <;> simp [traceJ,uniformJ,ha,hb,hc] <;> ring
  unfold traceA pairSecond uniformA
  rw [mul_pow,mul_pow,ha,hb,hc]
  ring

set_option maxHeartbeats 1000000 in
/-- Equal trace on noncyclic uniform-axis midpoint is impossible for nonzero kernel weights. -/
theorem uniform_midpoint_equality_no_go (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (ha2 : a^2=1/3) (hb2 : b^2=1/3) (hc2 : c^2=1/3)
    (hw2 : 0<w^2) (hw1 : w^2<1) (hw4 : w^2≠1/4)
    (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1)
    (hE : midE a b c w (rightWeighted (qRotation q) u v z)=midErhs a b c w u v z)
    (hF : midF a b c (rightWeighted (qRotation q) u v z)=midFrhs a b c w u v z)
    (heq : 3*traceK a b c w u v z=traceT a b c w*weightSum u v z) : False := by
  have ha : a≠0 := by intro h; rw [h] at ha2; norm_num at ha2
  have hb : b≠0 := by intro h; rw [h] at hb2; norm_num at hb2
  have hc : c≠0 := by intro h; rw [h] at hc2; norm_num at hc2
  have hw : w≠0 := by intro h; rw [h] at hw2; norm_num at hw2
  let s := w^2
  let B := uniformB s
  let J := uniformJ s
  let A := uniformA s
  let P := weightSum u v z
  let Q := weightPair u v z/P^2
  have hJ : J≠0 := by
    intro h
    dsimp [J,s,uniformJ] at h
    apply hw4
    linarith
  obtain ⟨hB,hj,hA⟩ := uniform_axis_values a b c w ha2 hb2 hc2
  change (∀ i,traceB a b c w i=B) at hB
  change (∀ i,traceJ a b c w i=J) at hj
  change traceA a b c w=A at hA
  have hK : traceK a b c w u v z=B*P := by
    simp [traceK,P,weightSum,hB]
    ring
  have htrace := midpoint_trace_value _ _ _ _ _ _ _ _ hE hF
  have hquad : q⬝ᵥ(davenport (weightedMidpoint a b c w u v z)*ᵥq)=traceK a b c w u v z := by
    rw [davenport_quadratic,htrace]
  have hsq := weighted_trace_equality_square a b c w u v z hn hw ha hb hc hu hv hz q hq hquad heq
  have hP : 0<P := by dsimp [P,weightSum]; positivity
  have hQ : 0<Q := by dsimp [Q,weightPair]; positivity
  have hrel : B^2=A*Q := by
    rw [hK,hA] at hsq
    dsimp [Q]
    field_simp [hP.ne']
    nlinarith only [hsq]
  let M := weightedMidpoint a b c w u v z
  let R := qRotation q
  let N := M*R
  have hsym : Nᵀ=N := trace_max_symmetric M q hq (by
    intro r hr
    have hh := weighted_trace_le_equality a b c w u v z hn hw ha hb hc hu hv hz heq r hr
    rw [davenport_quadratic] at hh
    rw [htrace]
    exact hh)
  have hS (i j : Fin 3) : N j i=N i j := congrFun (congrFun hsym i) j
  have hdiag := midpoint_trace_diagonal _ _ _ _ _ _ _ _ hE hF
  have hd0 : N 0 0=B*(P-2*z^2) := by
    change (weightedMidpoint a b c w u v z*qRotation q) 0 0=_
    rw [hdiag 0,hK,hB]
    simp
    ring
  have hd1 : N 1 1=B*(P-2*v^2) := by
    change (weightedMidpoint a b c w u v z*qRotation q) 1 1=_
    rw [hdiag 1,hK,hB]
    simp
    ring
  have hd2 : N 2 2=B*(P-2*u^2) := by
    change (weightedMidpoint a b c w u v z*qRotation q) 2 2=_
    rw [hdiag 2,hK,hB]
    simp
    ring
  have h01 : (v^2+z^2)*N 0 1=2*u^2*v*z*J := by
    have h := mid_iso_off01 a b c w (rightWeighted R u v z)
    rw [hE,hF] at h
    have hh : v*z*((scaledMidpoint a b c w*rightWeighted R u v z) 0 1+
        (scaledMidpoint a b c w*rightWeighted R u v z) 1 0) =
        z^2*N 0 1+v^2*N 1 0 := by
      simp [N,M,rightWeighted,weightedMidpoint,Matrix.mul_apply,Fin.sum_univ_succ]
      ring
    rw [hS 0 1,h] at hh
    simp [midErhs,midFrhs] at hh
    have hJ0 : (1-w^2)*a^2*b^2-w^2*c^2=J := by simpa [traceJ] using hj 2
    linear_combination -hh+2*u^2*v*z*hJ0
  have h02 : (u^2+z^2)*N 0 2=2*v^2*u*z*J := by
    have h := mid_iso_off20 a b c w (rightWeighted R u v z)
    rw [hE,hF] at h
    have hh : u*z*((scaledMidpoint a b c w*rightWeighted R u v z) 2 0+
        (scaledMidpoint a b c w*rightWeighted R u v z) 0 2) =
        z^2*N 0 2+u^2*N 2 0 := by
      simp [N,M,rightWeighted,weightedMidpoint,Matrix.mul_apply,Fin.sum_univ_succ]
      ring
    rw [hS 0 2,h] at hh
    simp [midErhs,midFrhs] at hh
    have hJ0 : (1-w^2)*c^2*a^2-w^2*b^2=J := by simpa [traceJ,mul_comm,mul_left_comm,mul_assoc] using hj 1
    linear_combination -hh+2*v^2*u*z*hJ0
  have h12 : (u^2+v^2)*N 1 2=2*z^2*u*v*J := by
    have h := mid_iso_off12 a b c w (rightWeighted R u v z)
    rw [hE,hF] at h
    have hh : u*v*((scaledMidpoint a b c w*rightWeighted R u v z) 1 2+
        (scaledMidpoint a b c w*rightWeighted R u v z) 2 1) =
        v^2*N 1 2+u^2*N 2 1 := by
      simp [N,M,rightWeighted,weightedMidpoint,Matrix.mul_apply,Fin.sum_univ_succ]
      ring
    rw [hS 1 2,h] at hh
    simp [midErhs,midFrhs] at hh
    have hJ0 : (1-w^2)*b^2*c^2-w^2*a^2=J := by simpa [traceJ] using hj 0
    linear_combination -hh+2*z^2*u*v*hJ0
  have hNN : N*N=M*Mᵀ := by
    calc
      N*N=N*Nᵀ := by rw [hsym]
      _=M*Mᵀ := by
        change (M*R)*(M*R)ᵀ=M*Mᵀ
        rw [Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc R,show R*Rᵀ=1 from qRotation_right_orthogonal q hq,one_mul]
  have hg01 : (M*Mᵀ) 0 1=u^2*v*z*J/3 := by
    change (weightedMidpoint _ _ _ _ _ _ _*(weightedMidpoint _ _ _ _ _ _ _)ᵀ) _ _=_
    rw [weighted_gram_factor,scaled_gram_off01 _ _ _ _ hn]
    simp [pairSecond,J,s,uniformJ,mul_pow,ha2,hb2,hc2]
    ring
  have hg02 : (M*Mᵀ) 0 2=v^2*u*z*J/3 := by
    change (weightedMidpoint _ _ _ _ _ _ _*(weightedMidpoint _ _ _ _ _ _ _)ᵀ) _ _=_
    rw [weighted_gram_factor,scaled_gram_off02 _ _ _ _ hn]
    simp [pairSecond,J,s,uniformJ,mul_pow,ha2,hb2,hc2]
    ring
  have hg12 : (M*Mᵀ) 1 2=z^2*u*v*J/3 := by
    change (weightedMidpoint _ _ _ _ _ _ _*(weightedMidpoint _ _ _ _ _ _ _)ᵀ) _ _=_
    rw [weighted_gram_factor,scaled_gram_off12 _ _ _ _ hn]
    simp [pairSecond,J,s,uniformJ,mul_pow,ha2,hb2,hc2]
    ring
  have hsq01 : N 0 1*(2*u^2*B)+N 0 2*N 1 2=u^2*v*z*J/3 := by
    have hh := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ=>X 0 1) hNN
    change (N*N) 0 1=(M*Mᵀ) 0 1 at hh
    rw [hg01] at hh
    simp [Matrix.mul_apply,Fin.sum_univ_succ,hS 1 2,hd0,hd1] at hh
    dsimp [P,weightSum] at hh
    linear_combination hh
  have hsq02 : N 0 2*(2*v^2*B)+N 0 1*N 1 2=v^2*u*z*J/3 := by
    have hh := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ=>X 0 2) hNN
    change (N*N) 0 2=(M*Mᵀ) 0 2 at hh
    rw [hg02] at hh
    simp [Matrix.mul_apply,Fin.sum_univ_succ,hd0,hd2] at hh
    dsimp [P,weightSum] at hh
    linear_combination hh
  have hsq12 : N 1 2*(2*z^2*B)+N 0 1*N 0 2=z^2*u*v*J/3 := by
    have hh := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ=>X 1 2) hNN
    change (N*N) 1 2=(M*Mᵀ) 1 2 at hh
    rw [hg12] at hh
    simp [Matrix.mul_apply,Fin.sum_univ_succ,hS 0 1,hd1,hd2] at hh
    dsimp [P,weightSum] at hh
    linear_combination hh
  have huF := weighted_offdiag_scalar u v z B J _ _ _ hu hv hz hJ h01 h02 h12 hsq01
  have hvF := weighted_offdiag_scalar v u z B J (N 0 2) (N 0 1) (N 1 2) hv hu hz hJ
    (by linear_combination h02)
    (by linear_combination h01)
    (by linear_combination h12)
    (by linear_combination hsq02)
  have hzF := weighted_offdiag_scalar z u v B J (N 1 2) (N 0 1) (N 0 2) hz hu hv hJ
    (by linear_combination h12)
    (by linear_combination h01)
    (by linear_combination h02)
    (by linear_combination hsq12)
  have hnu := normalize_uniform_offdiag u v z B J hu hv hz huF
  have hnv := normalize_uniform_offdiag v u z B J hv hu hz hvF
  have hnz := normalize_uniform_offdiag z u v B J hz hu hv hzF
  have hp : 0<u^2/P := by positivity
  have hq0 : 0<v^2/P := by positivity
  have hr0 : 0<z^2/P := by positivity
  have hsum : u^2/P+v^2/P+z^2/P=1 := by dsimp [P,weightSum]; field_simp [hP.ne']
  have hpair : Q=(u^2/P)*(v^2/P)+(u^2/P)*(z^2/P)+(v^2/P)*(z^2/P) := by
    dsimp [Q,weightPair]
    field_simp [hP.ne']
  have hun := uniform_offdiag_to_cubic s (u^2/P) Q hp (by linarith) hQ (by simpa [P,Q,B,J] using hnu)
  have hvn := uniform_offdiag_to_cubic s (v^2/P) Q hq0 (by linarith) hQ (by
    simpa [P,Q,B,J,weightSum,weightPair,add_comm,add_assoc,mul_comm,mul_left_comm,add_left_comm] using hnv)
  have hzn := uniform_offdiag_to_cubic s (z^2/P) Q hr0 (by linarith) hQ (by
    simpa [P,Q,B,J,weightSum,weightPair,add_comm,add_assoc,mul_comm,mul_left_comm,add_left_comm] using hnz)
  exact uniform_cubic_no_go s _ _ _ Q hw2 hw1 hp hq0 hr0 hsum hpair hrel hun hvn hzn

/-- Noncyclic full-coordinate midpoint gives strict inequality once its matching gauge is normalized. -/
theorem full_pair_strict_in_normalized_gauge (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (hw2 : 0<w^2) (hw1 : w^2<1) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (q : Fin 4 → ℝ) (hq : q⬝ᵥq=1)
    (hE : midE a b c w (rightWeighted (qRotation q) u v z)=midErhs a b c w u v z)
    (hF : midF a b c (rightWeighted (qRotation q) u v z)=midFrhs a b c w u v z)
    (hbranch : (∃ i : Fin 3,3*traceB a b c w i≠traceT a b c w) ∨
      (a^2=1/3 ∧ b^2=1/3 ∧ c^2=1/3 ∧ w^2≠1/4)) :
    3*traceK a b c w u v z<traceT a b c w*weightSum u v z := by
  have hw : w≠0 := by intro h; rw [h] at hw2; norm_num at hw2
  apply lt_of_le_of_ne (midpoint_weighted_inequality a b c w u v z hn hw ha hb hc hu hv hz q hq hE hF)
  intro heq
  rcases hbranch with ⟨i,hi⟩|⟨ha2,hb2,hc2,hw4⟩
  · exact hi (midpoint_weighted_equality_rigid a b c w u v z hn hw ha hb hc hu hv hz q hq hE hF heq i)
  · exact uniform_midpoint_equality_no_go a b c w u v z hn ha2 hb2 hc2 hw2 hw1 hw4 hu hv hz q hq hE hF heq

end D5.S3.Quantum.Measurement.HigherUnbiased.WeightedUniformContradiction
