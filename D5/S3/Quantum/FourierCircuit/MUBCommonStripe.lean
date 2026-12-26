/- GID: D5/S3/Quantum/FourierCircuit/MUBCommonStripe
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MUBCommonStripe
   mirror-E: none(waiver:literal-common-c3-stripe-transport)
   anchors: []
   utility: none
   digest: Closed Born triples and literal stripe transport force exactly one internal reciprocal Heron degeneration. -/
import D5.S3.Quantum.FourierCircuit.BipartiteResidualElimination

namespace D5.S3.Quantum.FourierCircuit.MUBCommonStripe

open D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch
open D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ActualBipartiteClosure
open D5.S3.Quantum.FourierCircuit.BipartiteResidualElimination
open D5.S3.Quantum.FourierCircuit.BipartiteResidualElimination.StripeInvariant

/-- The actual cyclic factor of a closed overlap detects reciprocal Heron
degeneracy, without making a signed-real ansatz for the overlaps. -/
theorem internal_degeneracy_iff {x y z : ℝ} (B : BornCross x y z) :
    B.f₀.im=0 ↔ 4*x*y*z*(x+y+z)-(x*y+y*z+z*x)^2=0 := by
  have h := B.f₀_norm
  unfold H at h
  constructor
  · intro h0
    rw [h0,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
    nlinarith only [h]
  · intro h0
    have p : B.f₀.im^2=0 := by
      nlinarith only [h,h0]
    exact (mul_self_eq_zero.mp (by simpa [pow_two] using p))

private theorem Hsome {x y z : ℝ} (_hx : 0<x) (hy : 0<y) (hz : 0<z) :
    H x y z ≠ 0 ∨ H y z x ≠ 0 ∨ H z x y ≠ 0 := by
  by_contra! d
  obtain ⟨d0,d1,d2⟩ := d
  unfold H at d0 d1 d2
  have hp := mul_pos hy hz
  nlinarith only [d0,d1,d2,hp]

private theorem iq_of_real_square {e q : ℂ}
    (he : e.im=0) (h : (e*q^2).im=0) (hne : e≠0) (hq : q.im≠0) :
    q.re=0 := by
  rw [pow_two,Complex.mul_im,Complex.mul_im,he] at h
  have hr : e.re≠0 := by
    intro h0
    exact hne (Complex.ext (by simpa using h0) (by simpa using he))
  have hh : e.re*(2*q.re*q.im)=0 := by linear_combination h
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hr)).resolve_right hq
    |> mul_eq_zero.mp).resolve_left (by norm_num)

private theorem ie_of_real_square {e q : ℂ}
    (he : q.re=0) (h : (e*q^2).im=0) (hq : q.im≠0) :
    e.im=0 := by
  rw [pow_two,Complex.mul_im,Complex.mul_im,Complex.mul_re,he] at h
  have hh : e.im*(q.im*q.im)=0 := by linear_combination -h
  exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero hq hq)

/-- A nonconstant stripe cannot have both internal Born triples degenerate.
If the opposite axis is required to have real closed square transports, its
cyclic imaginary coordinate is nonzero and *all* three cross-real factors
are nonzero. Only two cyclic slots with nonzero crossing real are needed
for the ensuing scalar pressure test; the theorem itself uses all loops. -/
theorem twisted_axis_nondegenerate
    (e q : Fin 3 → ℂ) (E J : ℝ)
    (eqe : ∀ i, (e i).im=E) (eqq : ∀ i, (q i).im=J)
    (hne : ∀ i, e i ≠ 0) (hJ : J ≠ 0) (some : ∃ i, (q i).re≠0)
    (loops : ∀ i, (e i * (q i)^2).im=0) :
    E≠0 ∧ ∀ i, (q i).re≠0 := by
  have nE : E≠0 := by
    rintro hE
    obtain ⟨i,hi⟩ := some
    exact hi (iq_of_real_square ((eqe i).trans hE) (loops i) (hne i)
      (by rw [eqq i]; exact hJ))
  refine ⟨nE,fun i h => nE ?_⟩
  rw [← eqe i]
  exact ie_of_real_square h (loops i) (by rw [eqq i]; exact hJ)

private theorem im_of_ofReal_mul {k : ℝ} {z : ℂ} :
    ((k:ℂ)*z).im=k*z.im := by simp [Complex.mul_im]

private theorem mulstar_unit_im (z : ℂ) :
    (z*star z).im=0 := by simp [Complex.mul_im, Complex.star_def]; ring

private theorem mulstar_real_nz {z : ℂ} (hz : z.im ≠ 0) :
    (z*star z).re ≠ 0 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  apply (Complex.normSq_pos.mpr _).ne'
  intro h
  exact hz (by simp [h])

/-- In a row stripe, the straight axis gets physical degeneracy while the
crossed axis necessarily stays nondegenerate. The only imported loop
relation is the literal real proportionality of opposed readouts. The
column stripe is obtained by transposing the axes and reorienting q. -/
theorem row_stripe_transport
    (d e q T S : Fin 3 → ℂ) (k : Fin 3 → ℝ) (D E J : ℝ)
    (did : ∀ i, (d i).im=D) (eie : ∀ i, (e i).im=E) (qij : ∀ i, (q i).im=J)
    (hne : ∀ i, e i≠0) (hJ : J≠0) (some : ∃ i, (q i).re≠0)
    (op : ∀ i, S i=(k i:ℂ)*star (T i))
    (a0 : ∀ i, d i*(q i*star (q i))=T i)
    (a1 : ∀ i, d i*(q i*star (q i))=star (T i))
    (b0 : ∀ i, e i*(q i)^2=S i) :
    D=0 ∧ E≠0 ∧ ∀ i, (q i).re≠0 := by
  have Treal (i : Fin 3) : (T i).im=0 := by
    have h := congrArg Complex.im ((a0 i).symm.trans (a1 i))
    simp only [Complex.star_def,Complex.conj_im] at h
    linarith
  have Dr : D=0 := by
    have h := congrArg Complex.im (a0 0)
    rw [Complex.mul_im,mulstar_unit_im,mul_zero,zero_add,Treal,did] at h
    exact (mul_eq_zero.mp h).resolve_right (mulstar_real_nz (by rwa [qij]))
  refine ⟨Dr,twisted_axis_nondegenerate e q E J eie qij hne hJ some ?_⟩
  intro i
  rw [b0,op,im_of_ofReal_mul,Complex.star_def,Complex.conj_im,Treal,neg_zero,mul_zero]

/-- Exact squared pressure of the twisted axis, eliminating its phase. -/
theorem twisted_squared_pressure {e q : ℂ} (h : (e*q^2).im = 0) :
    e.im^2 * (Complex.normSq q)^2 =
      4 * Complex.normSq e * q.re^2 * q.im^2 := by
  simp only [pow_two,Complex.mul_im,Complex.mul_re] at h
  have hs : e.im*(q.re^2-q.im^2)= -(e.re*(2*q.re*q.im)) := by linear_combination h
  have h2 := congrArg (fun x : ℝ => x^2) hs
  rw [Complex.normSq_apply,Complex.normSq_apply]
  linear_combination h2

/-- For actual closed overlaps the three cyclic real values are the
corresponding Born polynomials, with one common imaginary coordinate. -/
def cyclicBornFactor {x y z : ℝ} (B : BornCross x y z) (i : Fin 3) : ℂ :=
  ![B.f₀,B.f₁,crossD B.w B.u B.v] i

theorem cyclicBornFactor_im {x y z : ℝ} (B : BornCross x y z) (i : Fin 3) :
    (cyclicBornFactor B i).im=B.f₀.im := by
  fin_cases i
  · rfl
  · exact crossD_im_cyclic B.closure
  · have h : Closed B.v B.w B.u := by linear_combination B.closure
    exact (crossD_im_cyclic h).trans (crossD_im_cyclic B.closure)

theorem cyclicBornFactor_re {x y z : ℝ} (B : BornCross x y z) (i : Fin 3) :
    (cyclicBornFactor B i).re= ![H x y z,H y z x,H z x y] i := by
  fin_cases i
  · change B.f₀.re=H x y z; rw [B.f₀_eq]; rfl
  · change B.f₁.re=H y z x; rw [B.f₁_eq]; rfl
  · have h : Closed B.w B.u B.v := by linear_combination B.closure
    change (crossD B.w B.u B.v).re=H z x y; simpa only [B.nx,B.ny,B.nz] using crossD_real h

theorem cyclicBornFactor_ne {x y z : ℝ} (B : BornCross x y z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (i : Fin 3) :
    cyclicBornFactor B i ≠ 0 := by
  have n (u v w : ℂ) (hu : 0 < Complex.normSq u) (hv : 0 < Complex.normSq v)
      (hw : 0 < Complex.normSq w) : crossD u v w ≠ 0 := by
    have hp : 0 < Complex.normSq (crossD u v w) := by rw [crossD_norm]; positivity
    exact Complex.normSq_pos.mp hp
  fin_cases i
  · exact n _ _ _ (by rwa [B.nx]) (by rwa [B.ny]) (by rwa [B.nz])
  · exact n _ _ _ (by rwa [B.ny]) (by rwa [B.nz]) (by rwa [B.nx])
  · exact n _ _ _ (by rwa [B.nz]) (by rwa [B.nx]) (by rwa [B.ny])

/-- Composes actual Born suppliers with literal common transport. A row
stripe forces precisely one of the two closed internal Born triangles
onto its reciprocal Heron boundary; the other cannot also be there.
This does not assume the residual reciprocal ratio parametrization. -/
theorem actual_row_stripe_heron
    {a b c A B C x y z : ℝ}
    (P : BornCross a b c) (Q : BornCross A B C) (R : BornCross x y z)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (J : R.f₀.im≠0)
    (T S : Fin 3 → ℂ) (k : Fin 3 → ℝ)
    (op : ∀ i, S i=(k i:ℂ)*star (T i))
    (a0 : ∀ i, cyclicBornFactor P i*(cyclicBornFactor R i*star (cyclicBornFactor R i))=T i)
    (a1 : ∀ i, cyclicBornFactor P i*(cyclicBornFactor R i*star (cyclicBornFactor R i))=star (T i))
    (b0 : ∀ i, cyclicBornFactor Q i*(cyclicBornFactor R i)^2=S i) :
    4*a*b*c*(a+b+c)-(a*b+b*c+c*a)^2=0 ∧
      4*A*B*C*(A+B+C)-(A*B+B*C+C*A)^2≠0 ∧
      H x y z≠0 ∧ H y z x≠0 ∧ H z x y≠0 := by
  have hs : ∃ i, (cyclicBornFactor R i).re≠0 := by
    rcases Hsome hx hy hz with h|h|h
    · exact ⟨0,by rwa [cyclicBornFactor_re]⟩
    · exact ⟨1,by rwa [cyclicBornFactor_re]⟩
    · exact ⟨2,by rwa [cyclicBornFactor_re]⟩
  obtain ⟨h₀,h₁,h₂⟩ := row_stripe_transport _ _ _ T S k _ _ _
    (cyclicBornFactor_im P) (cyclicBornFactor_im Q) (cyclicBornFactor_im R)
    (cyclicBornFactor_ne Q hA hB hC) J hs op a0 a1 b0
  exact ⟨(internal_degeneracy_iff P).mp h₀,fun h => h₁ ((internal_degeneracy_iff Q).mpr h),
    by simpa [cyclicBornFactor_re] using h₂ 0,
    by simpa [cyclicBornFactor_re] using h₂ 1,
    by simpa [cyclicBornFactor_re] using h₂ 2⟩

theorem cyclic_factor_eq_oriented {x y z : ℝ} (R S : BornCross x y z)
    (h : R.f₀.im=S.f₀.im) (i : Fin 3) :
    cyclicBornFactor R i=cyclicBornFactor S i := by
  apply Complex.ext
  · rw [cyclicBornFactor_re,cyclicBornFactor_re]
  · rw [cyclicBornFactor_im,cyclicBornFactor_im,h]

theorem cyclic_factor_eq_opposed {x y z : ℝ} (R S : BornCross x y z)
    (h : S.f₀.im= -R.f₀.im) (i : Fin 3) :
    cyclicBornFactor S i=star (cyclicBornFactor R i) := by
  apply Complex.ext
  · rw [Complex.star_def,Complex.conj_re,cyclicBornFactor_re,cyclicBornFactor_re]
  · rw [Complex.star_def,Complex.conj_im,cyclicBornFactor_im,cyclicBornFactor_im,h]

/-- Supplies the row stripe directly from four observed closed crossing
triples and their signed orientations. The three displayed transport
equalities still must come from the shared phase model; separate Born
closure alone does not imply them. -/
theorem four_cross_actual_row_stripe
    {a b c A B C x y z : ℝ}
    (P : BornCross a b c) (Q : BornCross A B C) (R₀ R₁ R₂ R₃ : BornCross x y z)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (J : R₀.f₀.im≠0)
    (same : R₀.f₀.im=R₁.f₀.im)
    (opp₂ : R₂.f₀.im= -R₀.f₀.im) (opp₃ : R₃.f₀.im= -R₀.f₀.im)
    (T S : Fin 3 → ℂ) (k : Fin 3 → ℝ)
    (op : ∀ i, S i=(k i:ℂ)*star (T i))
    (a0 : ∀ i, cyclicBornFactor P i*(cyclicBornFactor R₁ i*star (cyclicBornFactor R₀ i))=T i)
    (a1 : ∀ i, cyclicBornFactor P i*(cyclicBornFactor R₃ i*star (cyclicBornFactor R₂ i))=star (T i))
    (b0 : ∀ i, cyclicBornFactor Q i*(cyclicBornFactor R₀ i*star (cyclicBornFactor R₂ i))=S i) :
    4*a*b*c*(a+b+c)-(a*b+b*c+c*a)^2=0 ∧
      4*A*B*C*(A+B+C)-(A*B+B*C+C*A)^2≠0 ∧
      H x y z≠0 ∧ H y z x≠0 ∧ H z x y≠0 := by
  refine actual_row_stripe_heron P Q R₀ hA hB hC hx hy hz J T S k op ?_ ?_ ?_
  · intro i
    simpa only [← cyclic_factor_eq_oriented R₀ R₁ same i] using a0 i
  · intro i
    have h := a1 i
    rwa [cyclic_factor_eq_opposed R₀ R₂ opp₂ i,cyclic_factor_eq_opposed R₀ R₃ opp₃ i,
      star_star,mul_comm (star (cyclicBornFactor R₀ i))] at h
  · intro i
    have h := b0 i
    rwa [cyclic_factor_eq_opposed R₀ R₂ opp₂ i,star_star,←pow_two] at h

theorem twisted_profile_pressure (b p Hs : Fin 3 → ℝ) (E J B P : ℝ)
    (hb : 0<B) (hp : 0<P) (hE : E≠0) (hJ : J≠0)
    (e q : Fin 3 → ℂ)
    (ei : ∀ i, (e i).im=E) (qi : ∀ i, (q i).im=J)
    (qr : ∀ i, (q i).re=Hs i)
    (en : ∀ i, Complex.normSq (e i)=B*b i)
    (qn : ∀ i, Complex.normSq (q i)=P*p i)
    (loop : ∀ i, (e i*(q i)^2).im=0) :
    ∃ lam : ℝ, 0<lam ∧ ∀ i, b i*(Hs i)^2=lam*(p i)^2 := by
  let den := 4*B*J^2
  have hd : den>0 := by dsimp [den]; positivity
  refine ⟨E^2*P^2/den,by positivity,?_⟩
  intro i
  rw [div_mul_eq_mul_div, eq_div_iff hd.ne']
  have h := twisted_squared_pressure (loop i)
  rw [ei,qi,qr,en,qn] at h
  dsimp [den]
  linear_combination -h

/-- A repeated cross slot forces repeated profiles in a true stripe; on
the straight Heron boundary these would violate strictness of the other
internal profile. -/
theorem repeated_twisted_slot_impossible
    (a₀ a₁ a₂ b₀ b₁ b₂ c p h lam : ℝ)
    (ha : 0<a₀) (hb : 0<b₀) (hb₂ : b₂<1) (hh : h≠0)
    (fa : a₀+a₁+a₂=3/2) (fb : b₀+b₁+b₂=3/2)
    (heron : 4*a₀*a₁*a₂*(a₀+a₁+a₂)-(a₀*a₁+a₁*a₂+a₂*a₀)^2=0)
    (r₀ : a₀*b₀=c^2) (r₁ : a₁*b₁=c^2) (r₂ : a₂*b₂=(-2*c)^2)
    (pressure₀ : b₀*h^2=lam*p^2) (pressure₁ : b₁*h^2=lam*p^2) : False := by
  have b01 : b₀=b₁ := mul_right_cancel₀ (pow_ne_zero _ hh) (pressure₀.trans pressure₁.symm)
  have a01 : a₀=a₁ := by apply mul_right_cancel₀ hb.ne'; rw [r₀,b01,r₁]
  rw [←a01] at heron
  have h' : a₀^3*(4*a₂-a₀)=0 := by linear_combination heron
  have ha' : 4*a₂-a₀=0 := (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ ha.ne')
  have a0 : a₀=2/3 := by linarith only [fa,a01,ha']
  have a2 : a₂=1/6 := by linarith only [ha',a0]
  rw [a0] at r₀
  rw [a2] at r₂
  have b2 : b₂=16*b₀ := by nlinarith only [r₀,r₂]
  nlinarith only [hb₂,fb,b01,b2]

theorem cyclicBornFactor_norm {x y z : ℝ} (B : BornCross x y z) (i : Fin 3) :
    Complex.normSq (cyclicBornFactor B i) = (x*y*z)* ![y,z,x] i := by
  fin_cases i
  · change Complex.normSq (crossD B.u B.v B.w) = (x*y*z)*y
    rw [crossD_norm,B.nx,B.ny,B.nz]; ring
  · change Complex.normSq (crossD B.v B.w B.u) = (x*y*z)*z
    rw [crossD_norm,B.nx,B.ny,B.nz]; ring
  · change Complex.normSq (crossD B.w B.u B.v) = (x*y*z)*x
    rw [crossD_norm,B.nx,B.ny,B.nz]; ring

/-- Two equal ordered crossing Born slots cannot occur in a nonconstant
row stripe with strict internal profiles and the literal rank relation.
This uses no supplied reciprocal profile parametrization. -/
theorem actual_row_repeated_cross_impossible
    {a b c A B C x z : ℝ}
    (P : BornCross a b c) (Q : BornCross A B C) (R : BornCross x x z)
    (hb : 0<b) (hB : 0<B) (hC : 0<C) (hA : 0<A) (hC' : C<1)
    (hx : 0<x) (hz : 0<z)
    (J : R.f₀.im≠0)
    (fa : a+b+c=3/2) (fb : A+B+C=3/2) (fc : x+x+z=3/2)
    (rank₀ : b*B=(2*x-1)^2) (rank₂ : a*A=(2*x-1)^2) (rank₁ : c*C=(2*z-1)^2)
    (T S : Fin 3 → ℂ) (k : Fin 3 → ℝ)
    (op : ∀ i, S i=(k i:ℂ)*star (T i))
    (a0 : ∀ i, cyclicBornFactor P i*(cyclicBornFactor R i*star (cyclicBornFactor R i))=T i)
    (a1 : ∀ i, cyclicBornFactor P i*(cyclicBornFactor R i*star (cyclicBornFactor R i))=star (T i))
    (b0 : ∀ i, cyclicBornFactor Q i*(cyclicBornFactor R i)^2=S i) : False := by
  obtain ⟨hP,hQ,h₀,h₁,h₂⟩ := actual_row_stripe_heron P Q R hA hB hC hx hx hz J T S k op a0 a1 b0
  have e : Q.f₀.im≠0 := fun t => hQ ((internal_degeneracy_iff Q).mp t)
  have t (i : Fin 3) : (T i).im=0 := by
    have h := congrArg Complex.im ((a0 i).symm.trans (a1 i))
    simp only [Complex.star_def,Complex.conj_im] at h
    linarith
  have s (i : Fin 3) : (cyclicBornFactor Q i*(cyclicBornFactor R i)^2).im=0 := by
    rw [b0,op,Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_im,t,neg_zero,mul_zero,zero_mul,add_zero]
  obtain ⟨lam,_,hL⟩ := twisted_profile_pressure ![B,C,A] ![x,z,x]
    ![H x x z,H x z x,H z x x] _ _ _ _ (by positivity) (by positivity) e J
    _ _ (cyclicBornFactor_im Q) (cyclicBornFactor_im R)
    (cyclicBornFactor_re R) (cyclicBornFactor_norm Q) (cyclicBornFactor_norm R) s
  have Hr : H z x x=H x x z := by unfold H; ring
  have Rz : 2*z-1= -2*(2*x-1) := by linarith only [fc]
  apply repeated_twisted_slot_impossible b a c B A C (2*x-1) x (H x x z) lam
  · exact hb
  · exact hB
  · exact hC'
  · exact h₀
  · linarith only [fa]
  · linarith only [fb]
  · linear_combination hP
  · exact rank₀
  · exact rank₂
  · rw [Rz] at rank₁
    exact rank₁
  · exact hL 0
  · simpa [Hr] using hL 2

noncomputable def straightRaw (x h : ℝ) : ℝ := (2*x-1)^2 * (h/x)^2
noncomputable def twistedRaw (x h : ℝ) : ℝ := (x/h)^2

/-- Pressure and rank reconstruct both literal profiles with one common
normalizer. This removes the internal variables from the stripe test. -/
theorem stripe_slot_reconstruction (x h a b lam : ℝ)
    (hx : 0<x) (hh : h≠0) (hl : 0<lam)
    (hp : b*h^2=lam*x^2) (hr : a*b=(2*x-1)^2) :
    a=straightRaw x h/lam ∧ b=lam*twistedRaw x h := by
  have hb : b=lam*twistedRaw x h := by
    unfold twistedRaw
    rw [div_pow, ←mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hh)).2
    exact hp
  refine ⟨?_,hb⟩
  apply (eq_div_iff hl.ne').2
  unfold straightRaw
  rw [div_pow, ←mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 2 hx.ne')).2
  linear_combination h^2*hr-a*hp

/-- Necessary equations for the scalar elimination over the three crossing
entries. Straight Heron is homogeneous, so its normalizer cancels. -/
theorem normalized_stripe_necessary
    (x y z h k j a a' a'' b b' b'' lam : ℝ)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hh : h≠0) (hk : k≠0) (hj : j≠0) (hl : 0<lam)
    (p0 : b*h^2=lam*x^2) (p1 : b'*k^2=lam*y^2) (p2 : b''*j^2=lam*z^2)
    (r0 : a*b=(2*x-1)^2) (r1 : a'*b'=(2*y-1)^2) (r2 : a''*b''=(2*z-1)^2)
    (fa : a+a'+a''=3/2) (fb : b+b'+b''=3/2)
    (heron : 4*a*a'*a''*(a+a'+a'')-(a*a'+a'*a''+a''*a)^2=0) :
    let U := straightRaw x h
    let V := straightRaw y k
    let W := straightRaw z j
    (U+V+W)*(twistedRaw x h+twistedRaw y k+twistedRaw z j)=9/4 ∧
      4*U*V*W*(U+V+W)-(U*V+V*W+W*U)^2=0 := by
  obtain ⟨ha,hb⟩ := stripe_slot_reconstruction x h a b lam hx hh hl p0 r0
  obtain ⟨ha',hb'⟩ := stripe_slot_reconstruction y k a' b' lam hy hk hl p1 r1
  obtain ⟨ha'',hb''⟩ := stripe_slot_reconstruction z j a'' b'' lam hz hj hl p2 r2
  have a0 := (eq_div_iff hl.ne').1 ha
  have a1 := (eq_div_iff hl.ne').1 ha'
  have a2 := (eq_div_iff hl.ne').1 ha''
  dsimp
  rw [←a0,←a1,←a2]
  constructor
  · have hsum : (a*lam+a'*lam+a''*lam) = (a+a'+a'')*lam := by ring
    rw [hsum,fa]
    linear_combination (3/2:ℝ)*(fb-hb-hb'-hb'')
  · linear_combination lam^4*heron

theorem cross_slot_symmetric (x y z : ℝ) (hx : x≠0) :
    H z x y = (x*y*z)/x-(x*y+y*z+z*x)/2 := by
  unfold H
  field_simp
  ring

/-- From actual closed overlap triples, literal opposed loops and rank,
the three observed crossing slots satisfy the scalar elimination system. -/
theorem actual_row_stripe_normalized
    {a b c A B C x y z : ℝ}
    (P : BornCross a b c) (Q : BornCross A B C) (R : BornCross x y z)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (J : R.f₀.im≠0)
    (fa : a+b+c=3/2) (fb : A+B+C=3/2)
    (rx : a*A=(2*x-1)^2) (ry : b*B=(2*y-1)^2) (rz : c*C=(2*z-1)^2)
    (T S : Fin 3 → ℂ) (k : Fin 3 → ℝ)
    (op : ∀ i, S i=(k i:ℂ)*star (T i))
    (a0 : ∀ i, cyclicBornFactor P i*(cyclicBornFactor R i*star (cyclicBornFactor R i))=T i)
    (a1 : ∀ i, cyclicBornFactor P i*(cyclicBornFactor R i*star (cyclicBornFactor R i))=star (T i))
    (b0 : ∀ i, cyclicBornFactor Q i*(cyclicBornFactor R i)^2=S i) :
    let U := straightRaw x (H z x y)
    let V := straightRaw y (H x y z)
    let W := straightRaw z (H y z x)
    (U+V+W)*(twistedRaw x (H z x y)+twistedRaw y (H x y z)+twistedRaw z (H y z x))=9/4 ∧
      4*U*V*W*(U+V+W)-(U*V+V*W+W*U)^2=0 := by
  obtain ⟨hP,hQ,h₀,h₁,h₂⟩ := actual_row_stripe_heron P Q R hA hB hC hx hy hz J T S k op a0 a1 b0
  have e : Q.f₀.im≠0 := fun t => hQ ((internal_degeneracy_iff Q).mp t)
  have t (i : Fin 3) : (T i).im=0 := by
    have h := congrArg Complex.im ((a0 i).symm.trans (a1 i))
    simp only [Complex.star_def,Complex.conj_im] at h
    linarith
  have s (i : Fin 3) : (cyclicBornFactor Q i*(cyclicBornFactor R i)^2).im=0 := by
    rw [b0,op,Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_im,t,neg_zero,mul_zero,zero_mul,add_zero]
  obtain ⟨lam,hL,h⟩ := twisted_profile_pressure ![B,C,A] ![y,z,x]
    ![H x y z,H y z x,H z x y] _ _ _ _ (by positivity) (by positivity) e J
    _ _ (cyclicBornFactor_im Q) (cyclicBornFactor_im R)
    (cyclicBornFactor_re R) (cyclicBornFactor_norm Q) (cyclicBornFactor_norm R) s
  exact normalized_stripe_necessary x y z _ _ _ a b c A B C lam hx hy hz h₂ h₀ h₁ hL
    (h 2) (h 0) (h 1) rx ry rz fa fb hP

#print axioms actual_row_stripe_normalized

#print axioms stripe_slot_reconstruction
#print axioms normalized_stripe_necessary
#print axioms cross_slot_symmetric

#print axioms twisted_profile_pressure
#print axioms repeated_twisted_slot_impossible
#print axioms actual_row_repeated_cross_impossible
#print axioms internal_degeneracy_iff
#print axioms row_stripe_transport
#print axioms twisted_squared_pressure
#print axioms actual_row_stripe_heron
#print axioms four_cross_actual_row_stripe
end D5.S3.Quantum.FourierCircuit.MUBCommonStripe
