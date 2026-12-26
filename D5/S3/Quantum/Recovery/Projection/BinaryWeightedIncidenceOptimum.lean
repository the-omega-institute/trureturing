/- GID: D5/S3/Quantum/Recovery/Projection/BinaryWeightedIncidenceOptimum
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/BinaryWeightedIncidenceOptimum
   mirror-E: none(waiver:binary-weighted-incidence-optimum)
   anchors: []
   utility: none
   digest: Actual binary row weighted response and mandatory directed cycle in literal saturated incidence. -/
import D5.S3.Quantum.Recovery.Projection.ReferenceRiskGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.BinaryWeightedIncidenceOptimum
open IncidenceRecoveryCone ReferenceRiskGrowth
noncomputable section

private theorem double_le_add_of_bound (u x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : u^2 ≤ x*y) :
    2*u ≤ x+y := by
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  nlinarith only [h, sq_nonneg (x-y)]

/-- A weighted supporting row inequality for the actual binary cone.
The two cross prices and the two own prices are explicitly exposed. -/
theorem binary_weighted_route_bound
    (t a b c d U V α β lam r : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hr : 0 < r)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hdiag : lam^2 ≤ α*β)
    (hforward : lam/r ≤ α*U) (hreverse : lam*r ≤ β*V)
    (H : rowCone t a b c d) :
    lam*(2-t*(r+1/r)) ≤
      α*(t+a-1+U*c) + β*(t+d-1+V*b) := by
  rcases H with ⟨htb,hx,hy,htc,u,v,hu,hv,hu2,hv2,hscore⟩
  have hA : 0 ≤ lam*r*(t+b) := mul_nonneg (mul_nonneg hlam.le hr.le) htb
  have hB : 0 ≤ lam/r*(t+c) := mul_nonneg (div_nonneg hlam.le hr.le) htc
  have hU : (lam*u)^2 ≤ (lam*r*(t+b))*(lam/r*(t+c)) := by
    have h := mul_le_mul_of_nonneg_left hu2 (sq_nonneg lam)
    calc
      _ ≤ lam^2*((t+b)*(t+c)) := by simpa [mul_pow] using h
      _ = _ := by field_simp [hr.ne'] <;> ring
  have hV : (lam*v)^2 ≤ (α*(t+a-1))*(β*(t+d-1)) := by
    calc
      _ ≤ lam^2*((t+a-1)*(t+d-1)) := by
        simpa [mul_pow] using mul_le_mul_of_nonneg_left hv2 (sq_nonneg lam)
      _ ≤ (α*β)*((t+a-1)*(t+d-1)) :=
        mul_le_mul_of_nonneg_right hdiag (mul_nonneg hx hy)
      _ = _ := by ring
  have hcu := double_le_add_of_bound (lam*u) _ _ hA hB hU
  have hcv := double_le_add_of_bound (lam*v) _ _
    (mul_nonneg hα.le hx) (mul_nonneg hβ.le hy) hV
  have hcu' : 2*(lam*u) ≤
      lam*(t*(r+1/r)) + (lam*r)*b + (lam/r)*c := by
    calc
      _ ≤ _ := hcu
      _ = _ := by ring
  have hbc := mul_le_mul_of_nonneg_right hreverse hb
  have hcc := mul_le_mul_of_nonneg_right hforward hc
  have hs := mul_le_mul_of_nonneg_left hscore (show 0 ≤ 2*lam by positivity)
  linarith only [hcu',hcv,hbc,hcc,hs]

/-- Exact two-way refund in the full binary cone. The two source
amounts are unchanged because own gains are the physical cost ratios. -/
theorem binary_reciprocal_refund
    (t a b c d U V lam : ℝ)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hUV : 1 ≤ U*V)
    (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hb' : 0 ≤ b-lam*(t+b)) (hc' : 0 ≤ c-lam*(t+c))
    (H : rowCone t a b c d) :
    rowCone t (a+U*lam*(t+c)) (b-lam*(t+b))
      (c-lam*(t+c)) (d+V*lam*(t+b)) ∧
    (a+U*lam*(t+c)) + U*(c-lam*(t+c)) = a+U*c ∧
    (d+V*lam*(t+b)) + V*(b-lam*(t+b)) = d+V*b := by
  rcases H with ⟨htb,hx,hy,htc,u,v,hu,hv,hu2,hv2,hscore⟩
  have hbig := mul_le_mul_of_nonneg_right hUV (mul_nonneg htb htc)
  have huv : (u*v)^2 ≤ ((t+a-1)*V*(t+b))*((t+d-1)*U*(t+c)) := by
    calc
      _ ≤ ((t+b)*(t+c))*((t+a-1)*(t+d-1)) := by
        simpa [mul_pow] using mul_le_mul hu2 hv2 (sq_nonneg v) (mul_nonneg htb htc)
      _ ≤ (U*V)*((t+b)*(t+c))*((t+a-1)*(t+d-1)) :=
        mul_le_mul_of_nonneg_right (by simpa using hbig) (mul_nonneg hx hy)
      _ = _ := by ring
  have hmix := double_le_add_of_bound (u*v) _ _
    (mul_nonneg (mul_nonneg hx hV) htb)
    (mul_nonneg (mul_nonneg hy hU) htc) huv
  have hmix' := mul_le_mul_of_nonneg_left hmix hl
  have hu' := mul_le_mul_of_nonneg_left hu2 (sq_nonneg (1-lam))
  have hquad := mul_le_mul_of_nonneg_left (hu2.trans (by simpa using hbig)) (sq_nonneg lam)
  refine ⟨?_,by ring,by ring⟩
  refine ⟨add_nonneg ht hb',?_,?_,add_nonneg ht hc',
    (1-lam)*u,v+lam*u, mul_nonneg (sub_nonneg.mpr hl1) hu,
    add_nonneg hv (mul_nonneg hl hu),?_,?_,?_⟩
  · nlinarith only [hx,mul_nonneg (mul_nonneg hU hl) htc]
  · nlinarith only [hy,mul_nonneg (mul_nonneg hV hl) htb]
  · nlinarith only [hu']
  · nlinarith only [hv2,hmix',hquad]
  · linarith only [hscore]

/-- The weighted Pareto response for the actual binary row.
X,Y are own-only reserves; b,c are the two effective cross coefficients. -/
def response (t U V R : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if R ≤ t/V then (0,V*(1/t-t),1/t-t,0)
  else if R ≤ 1/V then (R-t/V,1/R-V*t,t*(1/(V*R)^2-1),0)
  else if R ≤ U then ((1-t)*R,(1-t)/R,0,0)
  else if R ≤ U/t then (R-U*t,1/R-t/U,0,t*((R/U)^2-1))
  else (U*(1/t-t),0,0,1/t-t)

/-- In each branch the returned cross and own coefficients satisfy the
actual binary cone, and no other actual cone with these costs has
smaller weighted source expenditure. -/
theorem binary_weighted_response_exact (t U V R : ℝ)
    (ht : 0 < t) (ht1 : t < 1) (hU : 0 < U) (hV : 0 < V)
    (hR : 0 < R) (hUV : 1 ≤ U*V) :
    let w := response t U V R
    let X := w.1
    let Y := w.2.1
    let b := w.2.2.1
    let c := w.2.2.2
    0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ 1-t+X-U*c ∧ 0 ≤ 1-t+Y-V*b ∧
    rowCone t (1-t+X-U*c) b c (1-t+Y-V*b) ∧
    (∀ a' b' c' d' : ℝ, 0 ≤ b' → 0 ≤ c' → rowCone t a' b' c' d' →
      X+R^2*Y ≤ (t+a'-1+U*c')+R^2*(t+d'-1+V*b')) := by
  classical
  dsimp only
  have hs : 0 < 1-t := by linarith
  have hsub : 0 ≤ 1/t-t := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ ht).2
    nlinarith only [mul_nonneg ht.le hs.le]
  by_cases h0 : R ≤ t/V
  · simp only [response,h0,ite_true]
    have hRVT : R*V ≤ t := (le_div_iff₀ hV).1 h0
    have hlam : 0 < R^2*V/t := by positivity
    refine ⟨hsub,le_rfl,by linarith,?_,?_,?_⟩
    · ring_nf
      linarith
    · unfold rowCone
      refine ⟨by linarith [one_div_pos.mpr ht],by ring_nf <;> norm_num,?_,by simpa using ht.le,
        1,0,zero_le_one,le_rfl,?_,?_,by norm_num⟩
      · ring_nf <;> norm_num
      · field_simp [ht.ne'] <;> ring_nf <;> norm_num
      · ring_nf <;> norm_num
    · intro a' b' c' d' hb' hc' H
      have h := binary_weighted_route_bound t a' b' c' d' U V 1 (R^2)
        (R^2*V/t) t zero_lt_one (sq_pos_of_pos hR) hlam ht hb' hc'
        (by
          have hh : R*V/t ≤ 1 := (div_le_one ht).2 hRVT
          have hh0 : 0 ≤ R*V/t := by positivity
          have HH := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1+R*V/t by positivity)
          have H2 : (R*V/t)^2 ≤ 1 := by nlinarith only [HH]
          have H3 := mul_le_mul_of_nonneg_left H2 (sq_nonneg R)
          convert H3 using 1 <;> ring)
        (by
          have hh : R*V/t ≤ 1 := (div_le_one ht).2 hRVT
          have hnn : 0 ≤ R*V/t := by positivity
          have H1 := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg zero_le_one hnn)
          have H2 : (R*V/t)^2 ≤ 1 := by nlinarith only [H1]
          have H3 := mul_le_mul_of_nonneg_right H2 (inv_nonneg.mpr hV.le)
          have HH : R^2*V/t/t ≤ 1/V := by
            convert H3 using 1 <;> field_simp [ht.ne',hV.ne'] <;> ring
          have HU : 1/V ≤ U := (div_le_iff₀ hV).2 (by simpa [mul_comm] using hUV)
          simpa using HH.trans HU)
        (by field_simp [ht.ne'] <;> ring_nf <;> norm_num)
        H
      convert h using 1 <;> field_simp [ht.ne'] <;> ring
  · by_cases h1 : R ≤ 1/V
    · simp only [response,h0,h1,ite_false,ite_true]
      have hVR : 0 < V*R := mul_pos hV hR
      have hlo : t ≤ V*R := by
        have hh : t < R*V := (div_lt_iff₀ hV).1 (lt_of_not_ge h0)
        simpa [mul_comm] using hh.le
      have hhi : V*R ≤ 1 := by simpa [mul_comm] using (le_div_iff₀ hV).1 h1
      have hb0 : 0 ≤ t*(1/(V*R)^2-1) := by
        apply mul_nonneg ht.le
        apply sub_nonneg.mpr
        apply (le_div_iff₀ (sq_pos_of_pos hVR)).2
        nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 1+V*R by positivity)]
      have hx : 0 ≤ R-t/V := sub_nonneg.mpr (le_of_lt (lt_of_not_ge h0))
      have hy : 0 ≤ (R-t/V)/R^2 := div_nonneg hx (sq_nonneg R)
      have he : 1/R-V*t-V*(t*(1/(V*R)^2-1))=(R-t/V)/R^2 := by
        field_simp [hV.ne',hR.ne'] <;> ring
      have hsum : t/(V*R)+(R-t/V)/R=1 := by
        field_simp [hV.ne',hR.ne'] <;> ring
      refine ⟨hb0,le_rfl,by linarith,?_,?_,?_⟩
      · rw [show 1-t+(1/R-V*t)-V*(t*(1/(V*R)^2-1)) =
          1-t+(R-t/V)/R^2 by linarith only [he]]
        linarith
      · unfold rowCone
        refine ⟨add_nonneg ht.le hb0,by linarith,?_,by linarith,
          t/(V*R),(R-t/V)/R,div_nonneg ht.le hVR.le,div_nonneg hx hR.le,?_,?_,by linarith only [hsum]⟩
        · linarith only [he,hy]
        · field_simp [hV.ne',hR.ne'] <;> ring_nf <;> norm_num
        · rw [show t+(1-t+(1/R-V*t)-V*(t*(1/(V*R)^2-1)))-1 =
            (R-t/V)/R^2 by linarith only [he]]
          field_simp [hV.ne',hR.ne'] <;> ring_nf <;> norm_num
      · intro a' b' c' d' hb' hc' H
        have h := binary_weighted_route_bound t a' b' c' d' U V 1 (R^2)
          R (V*R) zero_lt_one (sq_pos_of_pos hR) hR hVR hb' hc'
          (by simp) (by
            have HU : 1/V ≤ U := (div_le_iff₀ hV).2 (by simpa [mul_comm] using hUV)
            simpa [show R/(V*R)=1/V by field_simp [hV.ne',hR.ne'] <;> ring] using HU)
          (by ring_nf <;> norm_num) H
        convert h using 1 <;> field_simp [hV.ne',hR.ne'] <;> ring
    · by_cases h2 : R ≤ U
      · simp only [response,h0,h1,h2,ite_false,ite_true]
        have hx := mul_nonneg hs.le hR.le
        have hy := div_nonneg hs.le hR.le
        refine ⟨le_rfl,le_rfl,by linarith,by linarith,?_,?_⟩
        · unfold rowCone
          refine ⟨by linarith,by linarith,by linarith,by linarith,t,1-t,ht.le,hs.le,?_,?_,by linarith⟩
          · ring_nf <;> norm_num
          · field_simp [hR.ne'] <;> ring_nf <;> norm_num
        · intro a' b' c' d' hb' hc' H
          have hh := (div_lt_iff₀ hV).1 (lt_of_not_ge h1)
          have h := binary_weighted_route_bound t a' b' c' d' U V 1 (R^2)
            R 1 zero_lt_one (sq_pos_of_pos hR) hR zero_lt_one hb' hc'
            (by simp) (by simpa using h2) (by nlinarith only [mul_nonneg hR.le (sub_nonneg.mpr hh.le)]) H
          convert h using 1 <;> field_simp [hR.ne'] <;> ring
      · by_cases h3 : R ≤ U/t
        · simp only [response,h0,h1,h2,h3,ite_false,ite_true]
          have hRU : 0 < R/U := div_pos hR hU
          have hhi : 1 ≤ R/U := (le_div_iff₀ hU).2 (by simpa using (le_of_lt (lt_of_not_ge h2)))
          have hlo : t*R/U ≤ 1 := by
            have := (le_div_iff₀ ht).1 h3
            apply (div_le_one hU).2
            simpa [mul_comm] using this
          have hc0 : 0 ≤ t*((R/U)^2-1) :=
            mul_nonneg ht.le (by nlinarith only [hhi,sq_nonneg (R/U-1)])
          have hy : 0 ≤ 1/R-t/U := by
            apply sub_nonneg.mpr
            apply (div_le_iff₀ hU).2
            have hh := (div_le_one hU).1 hlo
            rw [show (1/R)*U=U/R by ring]
            exact (le_div_iff₀ hR).2 hh
          have he : R-U*t-U*(t*((R/U)^2-1))=R^2*(1/R-t/U) := by
            field_simp [hU.ne',hR.ne'] <;> ring
          have hv : 0 ≤ R*(1/R-t/U) := mul_nonneg hR.le hy
          have hsum : t*(R/U)+R*(1/R-t/U)=1 := by
            field_simp [hU.ne',hR.ne'] <;> ring
          refine ⟨le_rfl,hc0,?_,by linarith,?_,?_⟩
          · linarith only [he,hs,mul_nonneg (sq_nonneg R) hy]
          · unfold rowCone
            refine ⟨by linarith,?_,by linarith,add_nonneg ht.le hc0,
              t*(R/U),R*(1/R-t/U),mul_nonneg ht.le hRU.le,hv,?_,?_,by linarith only [hsum]⟩
            · linarith only [he,mul_nonneg (sq_nonneg R) hy]
            · ring_nf <;> norm_num
            · rw [show t+(1-t+(R-U*t)-U*(t*((R/U)^2-1)))-1 =
                R^2*(1/R-t/U) by linarith only [he]]
              ring_nf <;> norm_num
          · intro a' b' c' d' hb' hc' H
            have h := binary_weighted_route_bound t a' b' c' d' U V 1 (R^2)
              R (R/U) zero_lt_one (sq_pos_of_pos hR) hR hRU hb' hc'
              (by simp) (by field_simp [hU.ne',hR.ne'] <;> ring_nf <;> norm_num)
              (by
                have hh : 1/U ≤ V := (div_le_iff₀ hU).2 (by simpa [mul_comm] using hUV)
                convert mul_le_mul_of_nonneg_left hh (sq_nonneg R) using 1 <;> ring)
              H
            convert h using 1 <;> field_simp [hU.ne',hR.ne'] <;> ring
        · simp only [response,h0,h1,h2,h3,ite_false]
          have hRU : U/t < R := lt_of_not_ge h3
          have hlam : 0 < U/t := div_pos hU ht
          refine ⟨le_rfl,hsub,?_,by linarith,?_,?_⟩
          · ring_nf
            linarith
          · unfold rowCone
            refine ⟨by linarith,?_,by ring_nf <;> norm_num,by linarith [one_div_pos.mpr ht],
              1,0,zero_le_one,le_rfl,?_,?_,by norm_num⟩
            · ring_nf <;> norm_num
            · field_simp [ht.ne'] <;> ring_nf <;> norm_num
            · ring_nf <;> norm_num
          · intro a' b' c' d' hb' hc' H
            have h := binary_weighted_route_bound t a' b' c' d' U V 1 (R^2)
              (U/t) (1/t) zero_lt_one (sq_pos_of_pos hR) hlam (one_div_pos.mpr ht) hb' hc'
              (by nlinarith only [mul_nonneg (sub_nonneg.mpr hRU.le) (add_nonneg hlam.le hR.le)])
              (by field_simp [ht.ne'] <;> ring_nf <;> norm_num)
              (by
                have hh := mul_le_mul_of_nonneg_right
                  (show (U/t)^2≤R^2 by nlinarith only [mul_nonneg (sub_nonneg.mpr hRU.le) (add_nonneg hlam.le hR.le)]) hV.le
                have H1 := mul_le_mul_of_nonneg_right hUV (div_nonneg hU.le (sq_nonneg t))
                have H2 : U/t*(1/t) ≤ (U/t)^2*V := by
                  convert H1 using 1 <;> field_simp [ht.ne'] <;> ring
                exact H2.trans hh) H
            convert h using 1 <;> field_simp [ht.ne',hU.ne',hR.ne'] <;> ring


/-- The exposing equal-price bound for a saturated large-to-unit
binary row. Equality forces the literal one-way cross. -/
theorem saturated_cycle_row_price (M t a b c d : ℝ)
    (hM : 0 < M) (ht : 0 < t) (hMt : 1 < M*t^2)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (H : rowCone t a b c d) :
    (M+1)*(1-t)+1/t-t ≤ M*(a+b)+c+d ∧
    (M*(a+b)+c+d=(M+1)*(1-t)+1/t-t →
      a=1-t ∧ b=0 ∧ c=1/t-t ∧ d=1-t) := by
  rcases H with ⟨htb,hx,hy,htc,u,v,hu,hv,hu2,hv2,hscore⟩
  let x := t+a-1
  let y := t+d-1
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hxy : v^2 ≤ x*y := hv2
  have hcoef : 1/t < t*M := (div_lt_iff₀ ht).2 (by nlinarith only [hMt])
  have hU : 2*u ≤ (t+b)/t+t*(t+c) := by
    apply double_le_add_of_bound u _ _ (div_nonneg htb ht.le) (mul_nonneg ht.le htc)
    convert hu2 using 1 <;> field_simp [ht.ne'] <;> ring
  have hU' : 2*u ≤ 1+t^2+b/t+t*c := by
    convert hU using 1 <;> field_simp [ht.ne'] <;> ring
  have he : (t*(M*x+y))^2-4*x*y =
      t^2*(M*x-y)^2+4*(M*t^2-1)*x*y := by ring
  have hnon1 := mul_nonneg (sq_nonneg t) (sq_nonneg (M*x-y))
  have hnon2 := mul_nonneg (by linarith only [hMt] : 0≤4*(M*t^2-1))
    (mul_nonneg hx0 hy0)
  have hV : 2*v ≤ t*(M*x+y) := by
    apply le_of_sq_le_sq _ (mul_nonneg ht.le (add_nonneg (mul_nonneg hM.le hx0) hy0))
    nlinarith only [hxy,he,hnon1,hnon2]
  have hbc : b/t ≤ t*M*b := by
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      mul_le_mul_of_nonneg_right hcoef.le hb
  let D := M*x+y+M*b+c
  have hTD : 1 ≤ t^2+t*D := by
    dsimp only [D]
    nlinarith only [hU',hV,hbc,hscore]
  have hD : 1/t-t ≤ D := by
    have hh : 1/t ≤ D+t := (div_le_iff₀ ht).2 (by nlinarith only [hTD])
    linarith
  refine ⟨?_,?_⟩
  · dsimp [D,x,y] at hD
    linarith
  · intro Htotal
    have hDeq : D=1/t-t := by
      dsimp [D,x,y]
      linarith only [Htotal]
    have htD : t^2+t*D=1 := by
      rw [hDeq]
      field_simp [ht.ne'] <;> ring
    have hb0 : b=0 := by
      by_contra hn
      have hp : 0<b := lt_of_le_of_ne hb (Ne.symm hn)
      have hstrict : b/t<t*M*b := by
        simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
          mul_lt_mul_of_pos_right hcoef hp
      dsimp only [D] at htD
      nlinarith only [hU',hV,hscore,hstrict,htD]
    have hvEq : 2*v=t*(M*x+y) := by
      rw [hb0] at hU'
      dsimp only [D] at htD
      rw [hb0] at htD
      have hh : 2*v≥t*(M*x+y) := by
        norm_num at hU' htD
        nlinarith only [hU',hscore,htD]
      exact le_antisymm hV hh
    have hvSq := congrArg (fun z : ℝ => z^2) hvEq
    have hxy0 : x*y=0 := by
      by_contra hn
      have hp : 0<x*y := lt_of_le_of_ne (mul_nonneg hx0 hy0) (Ne.symm hn)
      have hh := mul_pos (show 0<4*(M*t^2-1) by linarith only [hMt]) hp
      nlinarith only [hvSq,hxy,he,hnon1,hh]
    have hv0 : v=0 := by
      by_contra hn
      have hp := sq_pos_of_ne_zero hn
      rw [hxy0] at hxy
      linarith only [hp,hxy]
    have hsum : M*x+y=0 := by
      rw [hv0, mul_zero] at hvEq
      exact (mul_eq_zero.mp hvEq.symm).resolve_left ht.ne'
    have hxz : x=0 := by
      by_contra hn
      have hp := mul_pos hM (lt_of_le_of_ne hx0 (Ne.symm hn))
      linarith only [hsum,hp,hy0]
    have hyz : y=0 := by simpa [hxz] using hsum
    refine ⟨?_,hb0,?_,?_⟩
    · dsimp [x] at hxz
      linarith
    · simpa [D,hxz,hyz,hb0] using hDeq
    · dsimp [y] at hyz
      linarith

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Literal positive branching M on the outgoing label and one on
the next label of each permutation cycle. -/
def cycleBranch (sigma : Equiv.Perm I) (M : ℕ) (j i : I) : ℕ :=
  if i=j then M else if i=sigma j then 1 else 0

/-- Exact physical allocation, with source index first, row second,
destination third. a,b,c,d are the literal effective binary entries. -/
def cycleAllocation (sigma : Equiv.Perm I) (M : ℕ)
    (a b c d : I → ℝ) (i j l : I) : ℝ :=
  (if i=j then ((if l=j then (M:ℝ)*a j else 0) +
    (if l=sigma j then c j else 0)) else 0) +
  (if i=sigma j then ((if l=j then (M:ℝ)*b j else 0) +
    (if l=sigma j then d j else 0)) else 0)

private theorem cycle_source_sum (sigma : Equiv.Perm I) (M : ℕ)
    (a b c d : I → ℝ) (i : I) :
    (∑ j,∑ l, cycleAllocation sigma M a b c d i j l) =
      (M:ℝ)*a i+c i+((M:ℝ)*b (sigma.symm i)+d (sigma.symm i)) := by
  classical
  have he (j : I) : (∑ l,cycleAllocation sigma M a b c d i j l) =
      (if i=j then (M:ℝ)*a j+c j else 0)+
      (if i=sigma j then (M:ℝ)*b j+d j else 0) := by
    unfold cycleAllocation
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases h : i=j <;> simp [h,Finset.sum_add_distrib]
    · by_cases h : i=sigma j <;> simp [h,Finset.sum_add_distrib]
  simp_rw [he,Finset.sum_add_distrib]
  have hj (j : I) : i=sigma j ↔ sigma.symm i=j := by
    constructor
    · intro h
      simpa using congrArg sigma.symm h
    · intro h
      simpa using congrArg sigma h
  simp_rw [hj]
  simp

private theorem cycle_kernel (sigma : Equiv.Perm I) (M : ℕ)
    (hM : 0 < M) (hsigma : ∀ i, sigma i ≠ i) (a b c d : I → ℝ) (j : I) :
    referenceKernel (cycleBranch sigma M) 1 (cycleAllocation sigma M a b c d) j j j = a j ∧
    referenceKernel (cycleBranch sigma M) 1 (cycleAllocation sigma M a b c d) j j (sigma j) = b j ∧
    referenceKernel (cycleBranch sigma M) 1 (cycleAllocation sigma M a b c d) j (sigma j) j = c j ∧
    referenceKernel (cycleBranch sigma M) 1 (cycleAllocation sigma M a b c d) j (sigma j) (sigma j) = d j := by
  have hM0 : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMnat : 1 ≤ M := hM
  have hM1 : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hMnat
  simp [referenceKernel,referenceDenom,cycleBranch,cycleAllocation,
    hsigma j,Ne.symm (hsigma j),min_eq_right hM1,hM0]

/-- The exact quadratic loss parameter of the literal saturated cycle
satisfies the budget equation and lies in the strict exposed branch. -/
theorem cycle_root_properties (M : ℕ) (hM : 1 < M) :
    let t := ((M:ℝ)+Real.sqrt ((M:ℝ)^2+4*(M:ℝ)+8))/(2*((M:ℝ)+2))
    0<t ∧ t<1 ∧ 1<(M:ℝ)*t^2 ∧ ((M:ℝ)+1)*(1-t)+1/t-t=1 := by
  dsimp only
  let m : ℝ := M
  have hmNat : 2≤M := hM
  have hm : 2≤m := by dsimp [m]; exact_mod_cast hmNat
  have hm2 : 0<m+2 := by linarith
  let z := Real.sqrt (m^2+4*m+8)
  have hz0 : 0≤z := Real.sqrt_nonneg _
  have hz : z^2=m^2+4*m+8 := Real.sq_sqrt (by nlinarith only [sq_nonneg m,hm])
  let t := (m+z)/(2*(m+2))
  have ht : 0<t := div_pos (by linarith) (by positivity)
  have hzlt : z<m+4 := by
    apply (sq_lt_sq₀ hz0 (by linarith)).1
    nlinarith only [hz,hm]
  have ht1 : t<1 := by
    apply (div_lt_iff₀ (show 0<2*(m+2) by positivity)).2
    linarith
  have hnum : 2*(m+2)*t=m+z := by
    dsimp [t]
    field_simp [hm2.ne'] <;> ring
  have hsq : (2*(m+2)*t-m)^2=m^2+4*m+8 := by
    rw [hnum]
    convert hz using 1 <;> ring
  have hprod : (m+2)*((m+2)*t^2-m*t-1)=0 := by
    nlinarith only [hsq]
  have hquad : (m+2)*t^2-m*t-1=0 :=
    (mul_eq_zero.mp hprod).resolve_left hm2.ne'
  have ht34 : (3/4:ℝ)<t := by
    by_contra! h
    have H1 := mul_nonneg hm2.le (mul_nonneg ht.le (sub_nonneg.mpr h))
    have H2 := mul_nonneg (sub_nonneg.mpr hm) ht.le
    nlinarith only [hquad,H1,H2,h]
  have hMt : 1<m*t^2 := by
    have H1 := mul_pos (show 0<t-3/4 by linarith) (show 0<t+3/4 by linarith)
    have H2 := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg t)
    nlinarith only [H1,H2]
  have he : (m+1)*(1-t)+1/t-t=1 := by
    field_simp [ht.ne']
    nlinarith only [hquad]
  exact ⟨ht,ht1,hMt,he⟩

/-- Actual physical budget and protected binary cone attainment on
every supported row of the literal directed permutation cycle. -/
theorem actual_cycle_attainment (sigma : Equiv.Perm I) (M : ℕ)
    (hM : 1<M) (hsigma : ∀ i,sigma i≠i) (t : ℝ)
    (ht : 0<t) (ht1 : t<1)
    (hbalance : ((M:ℝ)+1)*(1-t)+1/t-t=1) :
    let N := cycleBranch sigma M
    let a := cycleAllocation sigma M (fun _=>1-t) (fun _=>0)
      (fun _=>1/t-t) (fun _=>1-t)
    (∀ i j l,0≤a i j l) ∧
    (∀ i j l, (N j i=0 ∨ N j l=0) → a i j l=0) ∧
    (∀ i,∑ j,∑ l,a i j l=1) ∧
    (∀ j,rowCone t (referenceKernel N 1 a j j j)
      (referenceKernel N 1 a j j (sigma j))
      (referenceKernel N 1 a j (sigma j) j)
      (referenceKernel N 1 a j (sigma j) (sigma j))) ∧
    (∀ j,referenceKernel N 1 a j j (sigma j)=0 ∧
      referenceKernel N 1 a j (sigma j) j=1/t-t) := by
  dsimp only
  have hs : 0≤1-t := by linarith
  have hc : 0≤1/t-t := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ ht).2
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
  have hMpos : 0<M := lt_trans Nat.zero_lt_one hM
  have hker := cycle_kernel sigma M hMpos hsigma (fun _=>1-t)
    (fun _=>0) (fun _=>1/t-t) (fun _=>1-t)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j l
    unfold cycleAllocation
    apply add_nonneg
    · split
      · apply add_nonneg
        · split
          · exact mul_nonneg (Nat.cast_nonneg M) hs
          · exact le_rfl
        · split
          · exact hc
          · exact le_rfl
      · exact le_rfl
    · split
      · apply add_nonneg
        · split
          · simp
          · exact le_rfl
        · split
          · exact hs
          · exact le_rfl
      · exact le_rfl
  · intro i j l h
    rcases h with hi|hl
    · have hi1 : i≠j := by intro e; subst i; simp [cycleBranch,hMpos.ne'] at hi
      have hi2 : i≠sigma j := by
        intro e
        subst i
        simp [cycleBranch,hsigma j] at hi
      simp [cycleAllocation,hi1,hi2]
    · have hl1 : l≠j := by intro e; subst l; simp [cycleBranch,hMpos.ne'] at hl
      have hl2 : l≠sigma j := by
        intro e
        subst l
        simp [cycleBranch,hsigma j] at hl
      simp [cycleAllocation,hl1,hl2]
  · intro i
    rw [cycle_source_sum]
    change (M:ℝ)*(1-t)+(1/t-t)+((M:ℝ)*0+(1-t))=1
    linarith only [hbalance]
  · intro j
    rcases hker j with ⟨ha,hb,hc',hd⟩
    rw [ha,hb,hc',hd]
    unfold rowCone
    refine ⟨by linarith,by ring_nf <;> norm_num,by ring_nf <;> norm_num,add_nonneg ht.le hc,
      1,0,zero_le_one,le_rfl,?_,?_,by norm_num⟩
    · field_simp [ht.ne'] <;> ring_nf <;> norm_num
    · ring_nf <;> norm_num
  · intro j
    exact ⟨(hker j).2.1,(hker j).2.2.1⟩

/-- The literal cycle budget forces the exact directed coefficients
at the optimal exposed parameter. This applies to every supported
allocation represented by the four actual row entries. -/
theorem actual_cycle_mandatory (sigma : Equiv.Perm I) (M : ℕ)
    (hM : 1<M) (hsigma : ∀ i,sigma i≠i) (t : ℝ)
    (ht : 0<t) (ht1 : t<1) (hMt : 1<(M:ℝ)*t^2)
    (hbalance : ((M:ℝ)+1)*(1-t)+1/t-t=1)
    (a b c d : I→ℝ) (hb : ∀ j,0≤b j) (hc : ∀ j,0≤c j)
    (hbudget : ∀ i,∑ j,∑ l,cycleAllocation sigma M a b c d i j l=1)
    (H : ∀ j,rowCone t
      (referenceKernel (cycleBranch sigma M) 1 (cycleAllocation sigma M a b c d) j j j)
      (referenceKernel (cycleBranch sigma M) 1 (cycleAllocation sigma M a b c d) j j (sigma j))
      (referenceKernel (cycleBranch sigma M) 1 (cycleAllocation sigma M a b c d) j (sigma j) j)
      (referenceKernel (cycleBranch sigma M) 1 (cycleAllocation sigma M a b c d) j (sigma j) (sigma j))) :
    ∀ j,a j=1-t ∧ b j=0 ∧ c j=1/t-t ∧ d j=1-t := by
  classical
  have hMpos : 0<M := lt_trans Nat.zero_lt_one hM
  have hMc : 0<(M:ℝ) := by exact_mod_cast hMpos
  have hcone (j : I) : rowCone t (a j) (b j) (c j) (d j) := by
    have hh := H j
    rcases cycle_kernel sigma M hMpos hsigma a b c d j with ⟨ha,hb',hc',hd⟩
    simpa only [ha,hb',hc',hd] using hh
  let cost := fun j => (M:ℝ)*(a j+b j)+c j+d j
  have hlow (j : I) : 1≤cost j := by
    have hh := (saturated_cycle_row_price (M:ℝ) t (a j) (b j) (c j) (d j)
      hMc ht hMt (hb j) (hc j) (hcone j)).1
    dsimp [cost]
    linarith only [hh,hbalance]
  have hsource (i : I) :
      (M:ℝ)*a i+c i+((M:ℝ)*b (sigma.symm i)+d (sigma.symm i))=1 := by
    rw [←cycle_source_sum sigma M a b c d i]
    exact hbudget i
  have hsum : (∑ j,cost j)=(Fintype.card I:ℝ) := by
    calc
      _ = (∑ j, ((M:ℝ)*a j+c j))+(∑ j, ((M:ℝ)*b j+d j)) := by
        dsimp [cost]
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ j, ((M:ℝ)*a j+c j))+(∑ j, ((M:ℝ)*b (sigma.symm j)+d (sigma.symm j))) := by
        rw [Equiv.sum_comp sigma.symm (fun j => (M:ℝ)*b j+d j)]
      _ = ∑ j : I,(1:ℝ) := by
        rw [←Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => hsource j)
      _ = _ := by simp
  have hz : (∑ j, (cost j-1))=0 := by
    rw [Finset.sum_sub_distrib,hsum]
    simp
  intro j
  have hnon (i : I) : 0≤cost i-1 := sub_nonneg.mpr (hlow i)
  have Hsingle : cost j-1≤∑ i, (cost i-1) :=
    Finset.single_le_sum (fun i _=>hnon i) (Finset.mem_univ j)
  have he : cost j=1 := by linarith only [hlow j,Hsingle,hz]
  apply (saturated_cycle_row_price (M:ℝ) t (a j) (b j) (c j) (d j)
    hMc ht hMt (hb j) (hc j) (hcone j)).2
  dsimp [cost] at he
  linarith only [he,hbalance]


/-- Every supported allocation on the literal two-slot incidence is
represented by its four actual effective reference-kernel entries. -/
theorem actual_cycle_allocation_representation (sigma : Equiv.Perm I) (M : ℕ)
    (hM : 0<M) (hsigma : ∀ i,sigma i≠i) (A : I→I→I→ℝ)
    (hmask : ∀ i j l, (cycleBranch sigma M j i=0 ∨ cycleBranch sigma M j l=0) → A i j l=0) :
    cycleAllocation sigma M
      (fun j=>referenceKernel (cycleBranch sigma M) 1 A j j j)
      (fun j=>referenceKernel (cycleBranch sigma M) 1 A j j (sigma j))
      (fun j=>referenceKernel (cycleBranch sigma M) 1 A j (sigma j) j)
      (fun j=>referenceKernel (cycleBranch sigma M) 1 A j (sigma j) (sigma j)) = A := by
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  have hMn : 1≤M := hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hMn
  funext i j l
  by_cases hi : i=j
  · subst i
    by_cases hl : l=j
    · subst l
      simp [cycleAllocation,referenceKernel,cycleBranch,referenceDenom,
        hsigma j,Ne.symm (hsigma j),min_eq_right hM1,hM0] <;> field_simp [hM0]
    · by_cases hl' : l=sigma j
      · subst l
        simp [cycleAllocation,referenceKernel,cycleBranch,referenceDenom,
          hsigma j,Ne.symm (hsigma j)]
      · have hz : A j j l=0 := hmask j j l
          (Or.inr (by simp [cycleBranch,hl,hl']))
        simp [cycleAllocation,hl,hl',hsigma j,Ne.symm (hsigma j),hz]
  · by_cases hi' : i=sigma j
    · subst i
      by_cases hl : l=j
      · subst l
        simp [cycleAllocation,referenceKernel,cycleBranch,referenceDenom,
          hsigma j,Ne.symm (hsigma j),hM0] <;> field_simp [hM0]
      · by_cases hl' : l=sigma j
        · subst l
          simp [cycleAllocation,referenceKernel,cycleBranch,referenceDenom,
            hsigma j,Ne.symm (hsigma j)]
        · have hz : A (sigma j) j l=0 := hmask (sigma j) j l
            (Or.inr (by simp [cycleBranch,hl,hl']))
          simp [cycleAllocation,hl,hl',hsigma j,Ne.symm (hsigma j),hz]
    · have hz : A i j l=0 := hmask i j l
        (Or.inl (by simp [cycleBranch,hi,hi']))
      simp [cycleAllocation,hi,hi',hz]

/-- Mandatory directed literal cross return for every actual supported
allocation passing the physical binary row cones and unit budgets. -/
theorem actual_supported_cycle_mandatory (sigma : Equiv.Perm I) (M : ℕ)
    (hM : 1<M) (hsigma : ∀ i,sigma i≠i) (t : ℝ)
    (ht : 0<t) (ht1 : t<1) (hMt : 1<(M:ℝ)*t^2)
    (hbalance : ((M:ℝ)+1)*(1-t)+1/t-t=1)
    (A : I→I→I→ℝ) (hA : ∀ i j l,0≤A i j l)
    (hmask : ∀ i j l, (cycleBranch sigma M j i=0 ∨ cycleBranch sigma M j l=0) → A i j l=0)
    (hbudget : ∀ i,∑ j,∑ l,A i j l=1)
    (H : ∀ j,rowCone t
      (referenceKernel (cycleBranch sigma M) 1 A j j j)
      (referenceKernel (cycleBranch sigma M) 1 A j j (sigma j))
      (referenceKernel (cycleBranch sigma M) 1 A j (sigma j) j)
      (referenceKernel (cycleBranch sigma M) 1 A j (sigma j) (sigma j))) :
    ∀ j,referenceKernel (cycleBranch sigma M) 1 A j j j=1-t ∧
      referenceKernel (cycleBranch sigma M) 1 A j j (sigma j)=0 ∧
      referenceKernel (cycleBranch sigma M) 1 A j (sigma j) j=1/t-t ∧
      referenceKernel (cycleBranch sigma M) 1 A j (sigma j) (sigma j)=1-t := by
  let a := fun j => referenceKernel (cycleBranch sigma M) 1 A j j j
  let b := fun j => referenceKernel (cycleBranch sigma M) 1 A j j (sigma j)
  let c := fun j => referenceKernel (cycleBranch sigma M) 1 A j (sigma j) j
  let d := fun j => referenceKernel (cycleBranch sigma M) 1 A j (sigma j) (sigma j)
  have hMpos : 0<M := lt_trans Nat.zero_lt_one hM
  have hrep : cycleAllocation sigma M a b c d=A :=
    actual_cycle_allocation_representation sigma M hMpos hsigma A hmask
  have hb : ∀ j,0≤b j := by
    intro j
    unfold b referenceKernel
    apply div_nonneg (hA _ _ _)
    simp [referenceDenom,cycleBranch,hsigma j,Ne.symm (hsigma j)]
  have hc : ∀ j,0≤c j := by
    intro j
    unfold c referenceKernel
    apply div_nonneg (hA _ _ _)
    simp [referenceDenom,cycleBranch,hsigma j,Ne.symm (hsigma j)]
  exact actual_cycle_mandatory sigma M hM hsigma t ht ht1 hMt hbalance
    a b c d hb hc (by simpa only [hrep] using hbudget) (by simpa only [hrep] using H)

private theorem rowCone_loss_mono (t t' a b c d : ℝ) (hle : t≤t')
    (H : rowCone t a b c d) : rowCone t' a b c d := by
  rcases H with ⟨htb,hx,hy,htc,u,v,hu,hv,hu2,hv2,hscore⟩
  have htb' : 0≤t'+b := by linarith
  have hx' : 0≤t'+a-1 := by linarith
  have hy' : 0≤t'+d-1 := by linarith
  have htc' : 0≤t'+c := by linarith
  refine ⟨htb',hx',hy',htc',u,v,hu,hv,?_,?_,hscore⟩
  · exact hu2.trans (mul_le_mul (by linarith) (by linarith) htc htb')
  · exact hv2.trans (mul_le_mul (by linarith) (by linarith) hy hx')

/-- Strict optimality of the exposed loss for every supported
allocation in the literal nonempty cycle incidence. -/
theorem actual_supported_cycle_no_smaller [Nonempty I]
    (sigma : Equiv.Perm I) (M : ℕ) (hM : 1<M)
    (hsigma : ∀ i,sigma i≠i) (t t' : ℝ)
    (ht : 0<t) (ht1 : t<1) (hMt : 1<(M:ℝ)*t^2)
    (hbalance : ((M:ℝ)+1)*(1-t)+1/t-t=1) (hlt : t'<t)
    (A : I→I→I→ℝ) (hA : ∀ i j l,0≤A i j l)
    (hmask : ∀ i j l, (cycleBranch sigma M j i=0 ∨ cycleBranch sigma M j l=0) → A i j l=0)
    (hbudget : ∀ i,∑ j,∑ l,A i j l=1)
    (H : ∀ j,rowCone t'
      (referenceKernel (cycleBranch sigma M) 1 A j j j)
      (referenceKernel (cycleBranch sigma M) 1 A j j (sigma j))
      (referenceKernel (cycleBranch sigma M) 1 A j (sigma j) j)
      (referenceKernel (cycleBranch sigma M) 1 A j (sigma j) (sigma j))) :
    False := by
  have hh := actual_supported_cycle_mandatory sigma M hM hsigma t ht ht1 hMt hbalance
    A hA hmask hbudget (fun j=>rowCone_loss_mono _ _ _ _ _ _ hlt.le (H j))
  let j : I := Classical.choice inferInstance
  have hn := (H j).2.1
  rw [(hh j).1] at hn
  linarith

end
end D5.S3.Quantum.Recovery.Projection.BinaryWeightedIncidenceOptimum
