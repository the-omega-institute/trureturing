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

#print axioms internal_degeneracy_iff
#print axioms row_stripe_transport
#print axioms twisted_squared_pressure
#print axioms actual_row_stripe_heron
#print axioms four_cross_actual_row_stripe
end D5.S3.Quantum.FourierCircuit.MUBCommonStripe
