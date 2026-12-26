/- GID: D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk
   mirror-E: none(waiver:nested-star-reference-exact-scalar-risk)
   anchors: []
   utility: none
   digest: Exact closed scalar risk for the arbitrary-reference nested star, including radical-or-floor and canonical phases. -/
import D5.S3.Quantum.Recovery.Projection.NestedStarReferenceOptimum
import D5.S3.Quantum.Recovery.Projection.NestedStarTwirlScalar

namespace NestedStarReferenceOptimum
noncomputable section

theorem rootProduct_monotone (m l k t u : ℝ)
    (hm : 0≤m) (hl : 0<l) (hk : 0<k) (ht : 0<t) (htu : t<u)
    (ha : 0≤aWeight m t) (hb : 0≤bWeight l t) :
    rootProduct m l k t<rootProduct m l k u := by
  have hα : aWeight m t≤aWeight m u := by
    unfold aWeight
    nlinarith [mul_nonneg (show 0≤m+1 by linarith) (sub_nonneg.mpr htu.le)]
  have hβ : bWeight l t≤bWeight l u := by
    unfold bWeight
    nlinarith [mul_nonneg hl.le (sub_nonneg.mpr htu.le)]
  have hc : cWeight m k l t≤cWeight m k l u :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα hk.le) hl.le
  have hd : dWeight l k t≤dWeight l k u := div_le_div_of_nonneg_right hβ hk.le
  have hc0 : 0≤cWeight m k l t := div_nonneg (mul_nonneg hk.le ha) hl.le
  have hd0 : 0≤dWeight l k t := div_nonneg hb hk.le
  unfold rootProduct
  exact mul_lt_mul_of_pos' (by linarith : t+cWeight m k l t<u+cWeight m k l u)
    (by linarith : t+dWeight l k t<u+dWeight l k u)
    (by linarith) (by linarith)

theorem baseObjective_monotone (m l t u : ℝ) (hm : 0≤m) (hl : 0<l)
    (htu : t<u) (ha : 0≤aWeight m t) (hb : 0≤bWeight l t) :
    baseObjective m l t<baseObjective m l u := by
  have hα : aWeight m t≤aWeight m u := by
    unfold aWeight
    nlinarith [mul_nonneg (show 0≤m+1 by linarith) (sub_nonneg.mpr htu.le)]
  have hβ : bWeight l t≤bWeight l u := by
    unfold bWeight
    nlinarith [mul_nonneg hl.le (sub_nonneg.mpr htu.le)]
  have hmul := mul_le_mul hα hβ hb (ha.trans hα)
  unfold baseObjective
  exact add_lt_add_of_lt_of_le htu (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmul hl.le))

theorem cWeight_dWeight_affine (m l k t : ℝ) :
    dWeight l k t-cWeight m k l t =
      (l/k-k*(m+1)/l)*t+(k*m/l-(l-1)/k) := by
  unfold dWeight cWeight aWeight bWeight
  ring

theorem affine_zero_between (A B x y : ℝ) (hxy : x<y)
    (hx : A*x+B<0) (hy : 0<A*y+B) :
    ∃ z, x<z ∧ z<y ∧ A*z+B=0 := by
  have hA : 0<A := by
    by_contra! h
    have hh:=mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hxy.le)
    nlinarith
  let z:=-B/A
  have hz1 : x<z := (lt_div_iff₀ hA).2 (by nlinarith)
  have hz2 : z<y := (div_lt_iff₀ hA).2 (by nlinarith)
  refine ⟨z,hz1,hz2,?_⟩
  unfold z
  field_simp [hA.ne']
  ring

/-- At the branch switch, the clipped expression and unconstrained
product agree exactly. -/
theorem switch_identity (m l k t : ℝ) (hl : 0<l) (hk : 0<k)
    (ha : 0≤aWeight m t) (_hb : 0≤bWeight l t)
    (hswitch : cWeight m k l t=dWeight l k t) :
    rootProduct m l k t = (baseObjective m l t)^2 := by
  let C:=cWeight m k l t
  let D:=dWeight l k t
  have hs : C=D := hswitch
  have hc : 0≤C := div_nonneg (mul_nonneg hk.le ha) hl.le
  have hrec : C*D=aWeight m t*bWeight l t/l := by
    unfold C D cWeight dWeight
    field_simp [hl.ne',hk.ne']
  have he : Real.sqrt (aWeight m t*bWeight l t/l)=C := by
    rw [←hrec,←hs,Real.sqrt_mul_self hc]
  unfold rootProduct baseObjective
  change (t+C)*(t+D)=(t+Real.sqrt (aWeight m t*bWeight l t/l))^2
  rw [he,←hs]
  ring

/-- Exact branch optimality core: given a positive-factor root candidate
saturating the quadratic or the independent lower floor, crossover cannot
invalidate it. This is not an assumption about the matrix channel. -/
theorem below_threshold_optimum
    (R m k tstar tc : ℝ) (hR : 2≤R) (hm : 0<m) (hk : 0<k)
    (ht0 : countFloor R m≤tstar) (htc : tstar<tc) (htc1 : tc<1)
    (hcanon : baseObjective m (R-1) tc=1)
    (hopen : cWeight m k (R-1) tc<dWeight (R-1) k tc)
    (hP : 1≤rootProduct m (R-1) k tstar)
    (hfloor : ∀ t, countFloor R m≤t → t<tstar → rootProduct m (R-1) k t<1) :
    1≤scalarOptimum m (R-1) k tstar ∧
      ∀ t, countFloor R m≤t → t<tstar → scalarOptimum m (R-1) k t<1 := by
  let l:=R-1
  have hl : 0<l := by dsimp [l]; linarith
  have hsdata:=countFloor_parameters R m tstar hR hm ht0 (by linarith)
  have htstarpos : 0<tstar := hsdata.1
  have ha : 0≤aWeight m tstar := hsdata.2.1
  have hb : 0≤bWeight l tstar := hsdata.2.2.1.le
  have hinside : cWeight m k l tstar≤dWeight l k tstar := by
    by_contra! hbad
    let A:=l/k-k*(m+1)/l
    let B:=k*m/l-(l-1)/k
    have hleft : A*tstar+B<0 := by
      change dWeight l k tstar<cWeight m k l tstar at hbad
      change (l/k-k*(m+1)/l)*tstar+(k*m/l-(l-1)/k)<0
      rw [←cWeight_dWeight_affine]
      linarith
    have hright : 0<A*tc+B := by
      change 0<(l/k-k*(m+1)/l)*tc+(k*m/l-(l-1)/k)
      rw [←cWeight_dWeight_affine]
      exact sub_pos.mpr hopen
    obtain ⟨z,hz1,hz2,hzero⟩:=affine_zero_between A B tstar tc htc hleft hright
    have hswitch : cWeight m k l z=dWeight l k z := by
      change (l/k-k*(m+1)/l)*z+(k*m/l-(l-1)/k)=0 at hzero
      rw [←cWeight_dWeight_affine] at hzero
      linarith
    have hzdata:=countFloor_parameters R m z hR hm (ht0.trans hz1.le) (by linarith)
    have hbase : baseObjective m l z<1 := by
      rw [←hcanon]
      exact baseObjective_monotone m l z tc hm.le hl hz2 hzdata.2.1 hzdata.2.2.1.le
    have hbase0 : 0≤baseObjective m l z := by unfold baseObjective; positivity [hzdata.1]
    have hproduct:=rootProduct_monotone m l k tstar z hm.le hl hk htstarpos hz1 ha hb
    rw [switch_identity m l k z hl hk hzdata.2.1 hzdata.2.2.1.le hswitch] at hproduct
    have hsq : (baseObjective m l z)^2<1 := by
      nlinarith [mul_pos (sub_pos.mpr hbase) (show 0<1+baseObjective m l z by linarith)]
    linarith
  constructor
  · unfold scalarOptimum
    rw [ite_eq_left hinside]
    exact Real.le_sqrt_of_sq_le (by simpa using hP)
  · intro t hlo hlt
    unfold scalarOptimum
    by_cases h : cWeight m k l t≤dWeight l k t
    · rw [ite_eq_left h]
      exact (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by simpa using hfloor t hlo hlt)
    · rw [ite_eq_right h]
      have htdata:=countFloor_parameters R m t hR hm hlo (by linarith)
      exact (baseObjective_monotone m l t tc hm.le hl (by linarith) htdata.2.1 htdata.2.2.1.le).trans_eq hcanon


def A1 (m k l : ℝ) : ℝ := 1+k*(m+1)/l
def c1 (m k l : ℝ) : ℝ := k*m/l
def A2 (k l : ℝ) : ℝ := 1+l/k
def c2 (k l : ℝ) : ℝ := (l-1)/k

def radicalPivot (r s δ : ℝ) : ℝ :=
  (r+s+Real.sqrt ((r-s)^2+4*δ))/2
def radicalRisk (m l k : ℝ) : ℝ :=
  radicalPivot (c1 m k l/A1 m k l) (c2 k l/A2 k l) (1/(A1 m k l*A2 k l))

theorem radicalPivot_data (r s δ : ℝ) (hδ : 0<δ) :
    r<radicalPivot r s δ ∧ s<radicalPivot r s δ ∧
      (radicalPivot r s δ-r)*(radicalPivot r s δ-s)=δ := by
  let z:=Real.sqrt ((r-s)^2+4*δ)
  have hz0 : 0≤z := Real.sqrt_nonneg _
  have hz2 : z^2=(r-s)^2+4*δ := Real.sq_sqrt (by positivity)
  have h1 : r-s<z := by
    by_contra! h
    have hh:=mul_nonneg (sub_nonneg.mpr h) (show 0≤r-s+z by linarith)
    nlinarith
  have h2 : s-r<z := by
    by_contra! h
    have hh:=mul_nonneg (sub_nonneg.mpr h) (show 0≤s-r+z by linarith)
    nlinarith
  change r<(r+s+z)/2 ∧ s<(r+s+z)/2 ∧ ((r+s+z)/2-r)*((r+s+z)/2-s)=δ
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith

theorem rootProduct_factor (m l k t : ℝ) :
    rootProduct m l k t=(A1 m k l*t-c1 m k l)*(A2 k l*t-c2 k l) := by
  unfold rootProduct cWeight dWeight aWeight bWeight A1 c1 A2 c2
  ring

theorem radicalRisk_data (m l k : ℝ) (hm : 0≤m) (hl : 0<l) (hk : 0<k) :
    0<A1 m k l*radicalRisk m l k-c1 m k l ∧
    0<A2 k l*radicalRisk m l k-c2 k l ∧
    rootProduct m l k (radicalRisk m l k)=1 := by
  let a:=A1 m k l
  let b:=A2 k l
  let c:=c1 m k l
  let d:=c2 k l
  let r:=c/a
  let s:=d/b
  let z:=radicalRisk m l k
  have ha : 0<a := by dsimp [a,A1]; positivity
  have hb : 0<b := by dsimp [b,A2]; positivity
  have hδ : 0<1/(a*b) := by positivity
  have ⟨hr,hs,hp⟩:=radicalPivot_data r s (1/(a*b)) hδ
  change r<z at hr
  change s<z at hs
  change (z-r)*(z-s)=1/(a*b) at hp
  have he1 : a*(z-r)=a*z-c := by
    unfold r
    field_simp [ha.ne']
  have he2 : b*(z-s)=b*z-d := by
    unfold s
    field_simp [hb.ne']
  refine ⟨?_,?_,?_⟩
  · change 0<a*z-c
    rw [←he1]
    exact mul_pos ha (sub_pos.mpr hr)
  · change 0<b*z-d
    rw [←he2]
    exact mul_pos hb (sub_pos.mpr hs)
  · rw [rootProduct_factor]
    change (a*z-c)*(b*z-d)=1
    rw [←he1,←he2]
    calc
      _ = a*b*((z-r)*(z-s)) := by ring
      _ = 1 := by rw [hp]; field_simp [ha.ne',hb.ne']

theorem rootProduct_positive_factor_strict (m l k t u : ℝ)
    (hm : 0≤m) (hl : 0<l) (hk : 0<k) (htu : t<u)
    (h1 : 0<A1 m k l*t-c1 m k l) (h2 : 0<A2 k l*t-c2 k l) :
    rootProduct m l k t<rootProduct m l k u := by
  have ha : 0<A1 m k l := by unfold A1; positivity
  have hb : 0<A2 k l := by unfold A2; positivity
  have ht1 := mul_lt_mul_of_pos_left htu ha
  have ht2 := mul_lt_mul_of_pos_left htu hb
  simp_rw [rootProduct_factor]
  exact mul_lt_mul_of_pos' (by linarith) (by linarith) h2 (by linarith)

theorem rootProduct_floor_factors (R m k t : ℝ)
    (hR : 2≤R) (hm : 0<m) (hk : 0<k)
    (ht : countFloor R m≤t) (ht' : t<1) :
    let l:=R-1
    0<A1 m k l*t-c1 m k l ∧ 0<A2 k l*t-c2 k l := by
  let l:=R-1
  have hl : 0<l := by dsimp [l]; linarith
  have hh:=countFloor_parameters R m t hR hm ht ht'
  have hc : 0≤cWeight m k l t := div_nonneg (mul_nonneg hk.le hh.2.1) hl.le
  have hd : 0≤dWeight l k t := div_nonneg hh.2.2.1.le hk.le
  have e1 : A1 m k l*t-c1 m k l=t+cWeight m k l t := by unfold A1 c1 cWeight aWeight; ring
  have e2 : A2 k l*t-c2 k l=t+dWeight l k t := by unfold A2 c2 dWeight bWeight; ring
  change 0<A1 m k l*t-c1 m k l ∧ 0<A2 k l*t-c2 k l
  rw [e1,e2]
  exact ⟨add_pos_of_pos_of_nonneg hh.1 hc,add_pos_of_pos_of_nonneg hh.1 hd⟩

/-- Once the canonical point is strictly inside the Cauchy branch and the
unconstrained product there exceeds one, the closed radical and the floor
give the exact optimum of the finite scalar routing problem. -/
theorem radical_branch_optimum (R m k tc : ℝ) (hR : 2≤R) (hm : 0<m) (hk : 0<k)
    (hfloor : countFloor R m<tc) (htc : tc<1)
    (hcanon : baseObjective m (R-1) tc=1)
    (hopen : cWeight m k (R-1) tc<dWeight (R-1) k tc)
    (hP : 1<rootProduct m (R-1) k tc) :
    let l:=R-1
    let tstar:=max (countFloor R m) (radicalRisk m l k)
    tstar<tc ∧ 1≤scalarOptimum m l k tstar ∧
      ∀ t, countFloor R m≤t → t<tstar → scalarOptimum m l k t<1 := by
  let l:=R-1
  let tr:=radicalRisk m l k
  let t0:=countFloor R m
  let tstar:=max t0 tr
  have hl : 0<l := by dsimp [l]; linarith
  have hrad:=radicalRisk_data m l k hm.le hl hk
  have htcdata:=rootProduct_floor_factors R m k tc hR hm hk hfloor.le htc
  have htr : tr<tc := by
    by_contra! hn
    rcases lt_or_eq_of_le hn with hlt|heq
    · have hh:=rootProduct_positive_factor_strict m l k tc tr hm.le hl hk hlt htcdata.1 htcdata.2
      change rootProduct m l k tc<rootProduct m l k tr at hh
      rw [hrad.2.2] at hh
      exact (not_lt_of_ge hP.le) hh
    · have hprd : rootProduct m l k tr=1 := hrad.2.2
      rw [←heq] at hprd
      change 1<rootProduct m l k tc at hP
      rw [hprd] at hP
      exact lt_irrefl _ hP
  have hts : tstar<tc := max_lt hfloor htr
  have hPstar : 1≤rootProduct m l k tstar := by
    rcases lt_or_eq_of_le (le_max_right t0 tr) with hlt|heq
    · have hh:=rootProduct_positive_factor_strict m l k tr tstar hm.le hl hk hlt hrad.1 hrad.2.1
      rw [hrad.2.2] at hh
      exact hh.le
    · change tr=tstar at heq
      rw [←heq,hrad.2.2]
  have hbelow (t : ℝ) (htlo : t0≤t) (htstar : t<tstar) :
      rootProduct m l k t<1 := by
    have httr : t<tr := by
      by_contra! hn
      exact (not_lt_of_ge (max_le htlo hn)) htstar
    have htdata:=rootProduct_floor_factors R m k t hR hm hk htlo (by linarith)
    have hh:=rootProduct_positive_factor_strict m l k t tr hm.le hl hk httr htdata.1 htdata.2
    rwa [hrad.2.2] at hh
  refine ⟨hts,?_⟩
  exact below_threshold_optimum R m k tstar tc hR hm hk (le_max_left _ _) hts htc hcanon hopen hPstar hbelow


/-- Exact parameter normalization at the canonical risk and the reference
threshold test in the new finite scalar criterion. -/
theorem canonical_scalar_data (R m k : ℝ) (hR : 2≤R) (hm : 0<m) (hk : 0<k) :
    let l:=R-1
    let K:=NestedStarTwirlScalar.canonicalK R m
    let tc:=NestedStarTwirlScalar.canonicalError R m
    countFloor R m<tc ∧ tc<1 ∧ baseObjective m l tc=1 ∧
      (cWeight m k l tc<dWeight l k tc ↔ k<K-l) ∧
      (cWeight m k l tc≤dWeight l k tc ↔ k≤K-l) := by
  let l:=R-1
  let K:=NestedStarTwirlScalar.canonicalK R m
  let tc:=NestedStarTwirlScalar.canonicalError R m
  have hK:=NestedStarTwirlScalar.canonicalK_data R m hR hm
  have hKpos : 0<K := by linarith [hK.1]
  have hl : 0<l := by dsimp [l]; linarith
  have hKl : 0<K-l := by dsimp [l]; linarith [hK.1]
  have hq : 0<1/K := by positivity
  have htc : tc=1-1/K := rfl
  have htc1 : tc<1 := by rw [htc]; linarith
  have hrisk : (R-1)/R<tc := by
    rw [htc,div_lt_iff₀ (by linarith : 0<R)]
    have hh : R/K<1 := (div_lt_one hKpos).2 hK.1
    have he : (1-1/K)*R=R-R/K := by ring
    rw [he]
    linarith
  have hmrisk : m/(m+1)<tc:=NestedStarTwirlScalar.canonical_high_strict R m hR hm
  have hfloor : countFloor R m<tc := max_lt hmrisk hrisk
  have hprod : (K-m-1)*(K-l)=l := by
    have hp : K^2-(m+R)*K+m*(R-1)=0 := hK.2.2
    dsimp [l]
    nlinarith
  have ha : aWeight m tc=(K-m-1)/K := by rw [htc]; unfold aWeight; field_simp [hKpos.ne']; ring
  have hb : bWeight l tc=(K-l)/K := by rw [htc]; unfold bWeight; field_simp [hKpos.ne']; ring
  have ha' : aWeight m tc=l/(K*(K-l)) := by
    rw [ha]
    field_simp [hKpos.ne',hKl.ne']
    nlinarith
  have hC : cWeight m k l tc=k/(K*(K-l)) := by
    unfold cWeight
    rw [ha']
    field_simp [hl.ne',hKpos.ne',hKl.ne']
  have hD : dWeight l k tc=(K-l)/(K*k) := by unfold dWeight; rw [hb]; ring
  have hbase : baseObjective m l tc=1 := by
    unfold baseObjective
    rw [ha',hb]
    have he : (l/(K*(K-l)))*((K-l)/K)/l=(1/K)^2 := by
      field_simp [hl.ne',hKpos.ne',hKl.ne']
    rw [he,Real.sqrt_sq hq.le,htc]
    ring
  have hcmp : cWeight m k l tc<dWeight l k tc ↔ k<K-l := by
    rw [hC,hD,div_lt_div_iff₀ (mul_pos hKpos hKl) (mul_pos hKpos hk)]
    constructor
    · intro h
      by_contra! hh
      have hnp := mul_nonneg (sub_nonneg.mpr hh) (show 0≤k+(K-l) by positivity)
      have hmul := mul_nonneg hKpos.le hnp
      nlinarith only [h,hmul]
    · intro h
      have hp := mul_pos (sub_pos.mpr h) (show 0<(K-l)+k by positivity)
      have hh := mul_pos hKpos hp
      nlinarith only [hh]
  have hcmp' : cWeight m k l tc≤dWeight l k tc ↔ k≤K-l := by
    rw [hC,hD,div_le_div_iff₀ (mul_pos hKpos hKl) (mul_pos hKpos hk)]
    constructor
    · intro h
      by_contra! hh
      have hp:=mul_pos (sub_pos.mpr hh) (show 0<k+(K-l) by positivity)
      have hmul:=mul_pos hKpos hp
      nlinarith only [h,hmul]
    · intro h
      have hnp:=mul_nonneg (sub_nonneg.mpr h) (show 0≤(K-l)+k by positivity)
      have hmul:=mul_nonneg hKpos.le hnp
      nlinarith only [hmul]
  exact ⟨hfloor,htc1,hbase,hcmp,hcmp'⟩

theorem rootProduct_minus_base_sq (m l k t : ℝ) (hl : 0<l) (hk : 0<k)
    (ha : 0≤aWeight m t) (hb : 0≤bWeight l t) :
    rootProduct m l k t-(baseObjective m l t)^2 =
      t*(Real.sqrt (cWeight m k l t)-Real.sqrt (dWeight l k t))^2 := by
  let C:=cWeight m k l t
  let D:=dWeight l k t
  have hC : 0≤C := div_nonneg (mul_nonneg hk.le ha) hl.le
  have hD : 0≤D := div_nonneg hb hk.le
  have hrec : C*D=aWeight m t*bWeight l t/l := by
    unfold C D cWeight dWeight
    field_simp [hl.ne',hk.ne']
  unfold rootProduct baseObjective
  change (t+C)*(t+D)-(t+Real.sqrt (aWeight m t*bWeight l t/l))^2 =
    t*(Real.sqrt C-Real.sqrt D)^2
  rw [←hrec,Real.sqrt_mul hC]
  calc
    _ = t*((Real.sqrt C)^2+(Real.sqrt D)^2-2*Real.sqrt C*Real.sqrt D) := by
      rw [Real.sq_sqrt hC,Real.sq_sqrt hD]
      have he : (Real.sqrt C*Real.sqrt D)^2=C*D := by rw [mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hD]
      nlinarith only [he]
    _ = _ := by ring

/-- The exact radical branch of the scalar optimum for reference dimensions
strictly below the canonical threshold. The quantum minimax reduction is
the separate written theorem. -/
theorem reference_radical_branch (R m k : ℝ)
    (hR : 2≤R) (hm : 0<m) (hk : 0<k)
    (hbelow : k<NestedStarTwirlScalar.canonicalK R m-(R-1)) :
    let l:=R-1
    let tc:=NestedStarTwirlScalar.canonicalError R m
    let tstar:=max (countFloor R m) (radicalRisk m l k)
    tstar<tc ∧ 1≤scalarOptimum m l k tstar ∧
      ∀ t, countFloor R m≤t → t<tstar → scalarOptimum m l k t<1 := by
  let l:=R-1
  let tc:=NestedStarTwirlScalar.canonicalError R m
  have hl : 0<l := by dsimp [l]; linarith
  have hd:=canonical_scalar_data R m k hR hm hk
  have hfloor : countFloor R m<tc := hd.1
  have htc : tc<1 := hd.2.1
  have hcanon : baseObjective m l tc=1 := hd.2.2.1
  have hopen : cWeight m k l tc<dWeight l k tc := hd.2.2.2.1.mpr hbelow
  have hparam:=countFloor_parameters R m tc hR hm hfloor.le htc
  have hh:=rootProduct_minus_base_sq m l k tc hl hk hparam.2.1 hparam.2.2.1.le
  have hC : 0≤cWeight m k l tc := div_nonneg (mul_nonneg hk.le hparam.2.1) hl.le
  have hsr : Real.sqrt (cWeight m k l tc) < Real.sqrt (dWeight l k tc) := Real.sqrt_lt_sqrt hC hopen
  have hp : 0<tc*(Real.sqrt (cWeight m k l tc)-Real.sqrt (dWeight l k tc))^2 :=
    mul_pos hparam.1 (sq_pos_of_ne_zero (sub_ne_zero.mpr hsr.ne))
  rw [hcanon] at hh
  have hP : 1<rootProduct m l k tc := by nlinarith
  exact radical_branch_optimum R m k tc hR hm hk hfloor htc hcanon hopen hP

/-- Above the canonical threshold every scalar candidate strictly below
the canonical risk fails. The proof uses the same branch-switch identity. -/
theorem reference_canonical_branch (R m k : ℝ)
    (hR : 2≤R) (hm : 0<m) (hk : 0<k)
    (habove : NestedStarTwirlScalar.canonicalK R m-(R-1)≤k) :
    let l:=R-1
    let tc:=NestedStarTwirlScalar.canonicalError R m
    1≤scalarOptimum m l k tc ∧
      ∀ t, countFloor R m≤t → t<tc → scalarOptimum m l k t<1 := by
  let l:=R-1
  let tc:=NestedStarTwirlScalar.canonicalError R m
  have hl : 0<l := by dsimp [l]; linarith
  have hd:=canonical_scalar_data R m k hR hm hk
  have hfloor : countFloor R m<tc := hd.1
  have htc : tc<1 := hd.2.1
  have hcanon : baseObjective m l tc=1 := hd.2.2.1
  have hclosed : dWeight l k tc≤cWeight m k l tc := by
    by_contra! h
    exact (not_lt_of_ge habove) (hd.2.2.2.1.mp h)
  have hparam:=countFloor_parameters R m tc hR hm hfloor.le htc
  constructor
  · unfold scalarOptimum
    by_cases h : cWeight m k l tc≤dWeight l k tc
    · rw [ite_eq_left h,switch_identity m l k tc hl hk hparam.2.1 hparam.2.2.1.le (le_antisymm h hclosed),hcanon]
      norm_num
    · rw [ite_eq_right h,hcanon]
  · intro t ht hlt
    have htparam:=countFloor_parameters R m t hR hm ht (hlt.trans htc)
    have hb : baseObjective m l t<1 := by
      rw [←hcanon]
      exact baseObjective_monotone m l t tc hm.le hl hlt htparam.2.1 htparam.2.2.1.le
    unfold scalarOptimum
    by_cases h : cWeight m k l t≤dWeight l k t
    · rw [ite_eq_left h]
      by_cases heq : cWeight m k l t=dWeight l k t
      · rw [switch_identity m l k t hl hk htparam.2.1 htparam.2.2.1.le heq,
          Real.sqrt_sq (by unfold baseObjective; positivity [htparam.1])]
        exact hb
      · have hstrict : cWeight m k l t<dWeight l k t := lt_of_le_of_ne h heq
        obtain ⟨z,hz,hzc,hs⟩ : ∃ z, t<z ∧ z≤tc ∧ cWeight m k l z=dWeight l k z := by
          by_cases he : cWeight m k l tc=dWeight l k tc
          · exact ⟨tc,hlt,le_rfl,he⟩
          · let A:=l/k-k*(m+1)/l
            let B:=k*m/l-(l-1)/k
            have h1 : 0<A*t+B := by
              change 0<(l/k-k*(m+1)/l)*t+(k*m/l-(l-1)/k)
              rw [←cWeight_dWeight_affine]
              exact sub_pos.mpr hstrict
            have h2 : A*tc+B<0 := by
              change (l/k-k*(m+1)/l)*tc+(k*m/l-(l-1)/k)<0
              rw [←cWeight_dWeight_affine]
              exact sub_neg.mpr (lt_of_le_of_ne hclosed (Ne.symm he))
            obtain ⟨z,hz1,hz2,hzero⟩ := affine_zero_between (-A) (-B) t tc hlt (by linarith) (by linarith)
            refine ⟨z,hz1,hz2.le,?_⟩
            have hz0 : A*z+B=0 := by linarith
            change (l/k-k*(m+1)/l)*z+(k*m/l-(l-1)/k)=0 at hz0
            rw [←cWeight_dWeight_affine] at hz0
            linarith
        have hzparam:=countFloor_parameters R m z hR hm (ht.trans hz.le) (hzc.trans_lt htc)
        have hbasez : baseObjective m l z≤1 := by
          rcases lt_or_eq_of_le hzc with hzlt|hzeq
          · rw [←hcanon]
            exact (baseObjective_monotone m l z tc hm.le hl hzlt hzparam.2.1 hzparam.2.2.1.le).le
          · rw [hzeq,hcanon]
        have hp:=rootProduct_monotone m l k t z hm.le hl hk htparam.1 hz htparam.2.1 htparam.2.2.1.le
        rw [switch_identity m l k z hl hk hzparam.2.1 hzparam.2.2.1.le hs] at hp
        have hbase0 : 0≤baseObjective m l z := by unfold baseObjective; positivity [hzparam.1]
        have hsquare : (baseObjective m l z)^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hbasez) (show 0≤1+baseObjective m l z by positivity)]
        exact (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by nlinarith)
    · rw [ite_eq_right h]
      exact hb


end
end NestedStarReferenceOptimum
#print axioms NestedStarReferenceOptimum.rootProduct_monotone
#print axioms NestedStarReferenceOptimum.baseObjective_monotone
#print axioms NestedStarReferenceOptimum.cWeight_dWeight_affine
#print axioms NestedStarReferenceOptimum.affine_zero_between
#print axioms NestedStarReferenceOptimum.switch_identity
#print axioms NestedStarReferenceOptimum.below_threshold_optimum
#print axioms NestedStarReferenceOptimum.radicalPivot_data
#print axioms NestedStarReferenceOptimum.rootProduct_factor
#print axioms NestedStarReferenceOptimum.radicalRisk_data
#print axioms NestedStarReferenceOptimum.rootProduct_positive_factor_strict
#print axioms NestedStarReferenceOptimum.rootProduct_floor_factors
#print axioms NestedStarReferenceOptimum.radical_branch_optimum
#print axioms NestedStarReferenceOptimum.canonical_scalar_data
#print axioms NestedStarReferenceOptimum.rootProduct_minus_base_sq
#print axioms NestedStarReferenceOptimum.reference_radical_branch
#print axioms NestedStarReferenceOptimum.reference_canonical_branch
