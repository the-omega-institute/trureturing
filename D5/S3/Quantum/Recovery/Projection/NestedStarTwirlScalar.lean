/- GID: D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar
   mirror-E: none(waiver:nested-star-twirl-scalar-certificates)
   anchors: []
   utility: none
   digest: Exact parametric scalar minimax certificates and strict canonical comparison for arbitrary coherent size and number of singleton branches. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace NestedStarTwirlScalar
noncomputable section

def Q (l e h d p : ℝ) : ℝ :=
  let A := e+h*p+d*(1-p)
  let B := e+(1-d)*(1-p)/l
  A*B-p*B-(1-p)*A

theorem high_factor (l e p : ℝ) (hl : l≠0) :
    Q l e (1-e) (1-l*(1-e)) p = (e*(2-(l+1)*(1-e))-1)*p*(1-p) := by
  unfold Q
  dsimp
  field_simp
  ring

theorem high_parameters (R m : ℝ) (hR : 2≤R) (hm : R+1≤m) :
    let q := 1/(m+1)
    let e := 1-q
    let d := 1-(R-1)*q
    0≤e ∧ 0≤d ∧ d≤1 ∧ 0≤q ∧ q≤1 ∧ 0≤e*(2-R*q)-1 := by
  dsimp
  have hmpos : 0<m+1 := by linarith
  let q : ℝ := 1/(m+1)
  have hq : 0≤q := by positivity
  have hq1 : q≤1 := (div_le_iff₀ hmpos).2 (by linarith)
  have hqR : (R+2)*q≤1 := by
    change (R+2)*(1/(m+1))≤1
    rw [mul_one_div,div_le_iff₀ hmpos]
    linarith
  have hqd : (R-1)*q≤1 := by nlinarith
  have hqd0 := mul_nonneg (show 0≤R-1 by linarith) hq
  have hRqq := mul_nonneg (show 0≤R by linarith) (sq_nonneg q)
  change 0≤1-q ∧ 0≤1-(R-1)*q ∧ 1-(R-1)*q≤1 ∧ 0≤q ∧ q≤1 ∧ 0≤(1-q)*(2-R*q)-1
  exact ⟨by linarith,by linarith,by linarith,hq,hq1,by nlinarith⟩

theorem high_certificate (R m p : ℝ) (hR : 2≤R) (hm : R+1≤m)
    (hp : 0≤p) (hp' : p≤1) :
    let q := 1/(m+1)
    let e := 1-q
    0≤Q (R-1) e q (1-(R-1)*q) p := by
  dsimp
  let q : ℝ := 1/(m+1)
  let e : ℝ := 1-q
  have hh := high_parameters R m hR hm
  have heq : q=1-e := by dsimp [q,e]; ring
  change 0≤Q (R-1) e q (1-(R-1)*q) p
  rw [heq,high_factor _ _ _ (by linarith)]
  rw [← heq]
  have hc : 0≤e*(2-((R-1)+1)*q)-1 := by
    convert hh.2.2.2.2.2 using 2; ring
  exact mul_nonneg (mul_nonneg hc hp) (sub_nonneg.mpr hp')

theorem low_factor (l v p : ℝ) (hl : l≠0) (hv : v≠0) (hden : l+1≠0) :
    let e := (l+v-1)/(l+1)
    let h := 1-(l+1)*e+l/v
    let d := e*(v^2-1)
    Q l e h d p =
      (l+v-1)*(1-(l+v)*(v-1))*((l+v^2)*p-v^2)^2/(l*v*(l+1)^2) := by
  dsimp
  unfold Q
  dsimp
  let a := l+1
  have ha : a≠0 := hden
  change Q l ((l+v-1)/(l+1)) (1-(l+1)*((l+v-1)/(l+1))+l/v) (((l+v-1)/(l+1))*(v^2-1)) p = _
  unfold Q
  dsimp only
  field_simp [hl,hv,hden]
  ring

theorem low_parameters (R m e : ℝ) (hR : 2≤R) (_hm : 0≤m) (hmR : m≤R)
    (he : (R-1)/R≤e) (he' : e≤1)
    (hroot : (R*e-m*(1-e))*(2-R*(1-e))=R-1) :
    let l := R-1
    let v := 2-R*(1-e)
    let d := e*(v^2-1)
    1≤v ∧ v≤2 ∧ 0≤e ∧ 0≤d ∧ d≤1 ∧ 0≤1-m*(1-e) ∧ (l+v)*(v-1)≤1 := by
  let l : ℝ := R-1
  let v : ℝ := 2-R*(1-e)
  let d : ℝ := e*(v^2-1)
  have hRpos : 0<R := by linarith
  have he0 : 0≤e := le_trans (div_nonneg (by linarith) hRpos.le) he
  have ee : R-1≤e*R := (div_le_iff₀ hRpos).1 he
  have hv : 1≤v := by dsimp [v]; nlinarith
  have hv2 : v≤2 := by dsimp [v]; nlinarith [mul_nonneg hRpos.le (sub_nonneg.mpr he')]
  have hq : 0≤1-e := by linarith
  have hmineq : m*(1-e)≤R*(1-e) := mul_le_mul_of_nonneg_right hmR hq
  have hs : l-3+2*v≤R*e-m*(1-e) := by dsimp [l,v]; nlinarith
  have hmul := mul_le_mul_of_nonneg_right hs (show 0≤v by linarith)
  change (R*e-m*(1-e))*v=l at hroot
  rw [hroot] at hmul
  have hh : (l+v)*(v-1)≤1 := by nlinarith [sq_nonneg (v-1)]
  have hvs : 0≤v^2-1 := by nlinarith [mul_nonneg (show 0≤v-1 by linarith) (show 0≤v+1 by linarith)]
  have hvs1 : v^2-1≤1 := by nlinarith [mul_nonneg (show 0≤l-1 by dsimp [l]; linarith) (show 0≤v-1 by linarith)]
  have hd : 0≤d := mul_nonneg he0 hvs
  have hd1 : d≤1 := (mul_le_mul he' hvs1 hvs (by norm_num)).trans_eq (by ring)
  have hh0 : 0≤1-m*(1-e) := by nlinarith
  exact ⟨hv,hv2,he0,hd,hd1,hh0,hh⟩

theorem low_certificate (R m e p : ℝ) (hR : 2≤R) (hm : 0≤m) (hmR : m≤R)
    (he : (R-1)/R≤e) (he' : e≤1)
    (hroot : (R*e-m*(1-e))*(2-R*(1-e))=R-1) :
    let v := 2-R*(1-e)
    0≤Q (R-1) e (1-m*(1-e)) (e*(v^2-1)) p := by
  let l : ℝ := R-1
  let v : ℝ := 2-R*(1-e)
  have h := low_parameters R m e hR hm hmR he he' hroot
  have hl : 0<l := by dsimp [l]; linarith
  have hv : 0<v := by linarith [h.1]
  have hden : 0<l+1 := by linarith
  have heq : e=(l+v-1)/(l+1) := by
    rw [eq_div_iff hden.ne']
    dsimp [l,v]
    ring
  have hs : R*e-m*(1-e)=l/v := (eq_div_iff hv.ne').2 hroot
  have hh : 1-m*(1-e)=1-(l+1)*e+l/v := by dsimp [l] at *; linarith
  change 0≤Q l e (1-m*(1-e)) (e*(v^2-1)) p
  rw [hh,heq,low_factor l v p hl.ne' hv.ne' hden.ne']
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith [h.1]) (sub_nonneg.mpr h.2.2.2.2.2.2)) (sq_nonneg _))
    (by positivity)

def rayleigh (R m p : ℝ) : ℝ :=
  (m*p+(R-2)*(1-p)+2*Real.sqrt ((R-1)*p*(1-p)))/(m*p+R)

theorem coherent_square (l v s p : ℝ) (hroot : s*v=l) :
    (v*(1-p)+s*p)^2-4*l*p*(1-p)=(v*(1-p)-s*p)^2 := by
  rw [←hroot]
  ring

theorem coherent_bound (l v s p : ℝ) (hl : 0≤l) (hv : 0≤v) (hs : 0≤s)
    (hp : 0≤p) (hp' : p≤1) (hroot : s*v=l) :
    2*Real.sqrt (l*p*(1-p))≤v*(1-p)+s*p := by
  have hh := coherent_square l v s p hroot
  have hsq := Real.sq_sqrt (mul_nonneg (mul_nonneg hl hp) (sub_nonneg.mpr hp'))
  have hright : 0≤v*(1-p)+s*p := add_nonneg (mul_nonneg hv (sub_nonneg.mpr hp')) (mul_nonneg hs hp)
  by_contra! h
  have hpos : 0<2*Real.sqrt (l*p*(1-p))+(v*(1-p)+s*p) := by linarith
  have hprod := mul_pos (sub_pos.mpr h) hpos
  nlinarith [sq_nonneg (v*(1-p)-s*p)]

theorem low_rayleigh_upper (R m e p : ℝ) (hR : 2≤R) (hm : 0≤m) (hmR : m≤R)
    (he : (R-1)/R≤e) (he' : e≤1) (hp : 0≤p) (hp' : p≤1)
    (hroot : (R*e-m*(1-e))*(2-R*(1-e))=R-1) :
    rayleigh R m p≤e := by
  let l := R-1
  let v := 2-R*(1-e)
  let s := R*e-m*(1-e)
  have hl : 0<l := by dsimp [l]; linarith
  have h := low_parameters R m e hR hm hmR he he' hroot
  have hv : 0<v := by linarith [h.1]
  change s*v=l at hroot
  have hs : 0<s := pos_of_mul_pos_left (by rw [hroot]; exact hl) hv.le
  have hh := coherent_bound l v s p hl.le hv.le hs.le hp hp' hroot
  unfold rayleigh
  rw [div_le_iff₀ (by positivity)]
  dsimp [l,v,s] at hh
  nlinarith

def pivot (v s : ℝ) : ℝ := v/(v+s)

theorem pivot_range (v s : ℝ) (hv : 0<v) (hs : 0<s) :
    0<pivot v s ∧ pivot v s<1 := by
  unfold pivot
  exact ⟨div_pos hv (add_pos hv hs),(div_lt_one (add_pos hv hs)).2 (by linarith)⟩

theorem coherent_attain (l v s : ℝ) (hl : 0<l) (hv : 0<v) (hs : 0<s)
    (hroot : s*v=l) :
    2*Real.sqrt (l*pivot v s*(1-pivot v s)) =
      v*(1-pivot v s)+s*pivot v s := by
  have hp := pivot_range v s hv hs
  have hsq := Real.sq_sqrt (mul_nonneg (mul_nonneg hl.le hp.1.le) (sub_nonneg.mpr hp.2.le))
  have hright : 0≤v*(1-pivot v s)+s*pivot v s := add_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hp.2.le)) (mul_nonneg hs.le hp.1.le)
  have hz : v*(1-pivot v s)-s*pivot v s=0 := by
    unfold pivot
    field_simp [(add_pos hv hs).ne']
    ring
  have hh := coherent_square l v s (pivot v s) hroot
  rw [hz,zero_pow (by decide)] at hh
  have hleft : 0≤2*Real.sqrt (l*pivot v s*(1-pivot v s)) := by positivity
  nlinarith

theorem low_rayleigh_attain (R m e : ℝ) (hR : 2≤R) (hm : 0≤m) (hmR : m≤R)
    (he : (R-1)/R≤e) (he' : e≤1)
    (hroot : (R*e-m*(1-e))*(2-R*(1-e))=R-1) :
    let p:=pivot (2-R*(1-e)) (R*e-m*(1-e))
    0<p ∧ p<1 ∧ rayleigh R m p=e := by
  let l := R-1
  let v := 2-R*(1-e)
  let s := R*e-m*(1-e)
  have hl : 0<l := by dsimp [l]; linarith
  have h := low_parameters R m e hR hm hmR he he' hroot
  have hv : 0<v := by linarith [h.1]
  change s*v=l at hroot
  have hs : 0<s := pos_of_mul_pos_left (by rw [hroot]; exact hl) hv.le
  have hp := pivot_range v s hv hs
  have hh := coherent_attain l v s hl hv hs hroot
  change 0<pivot v s ∧ pivot v s<1 ∧ rayleigh R m (pivot v s)=e
  refine ⟨hp.1,hp.2,?_⟩
  unfold rayleigh
  rw [div_eq_iff (by positivity [hp.1])]
  change m*pivot v s+(R-2)*(1-pivot v s)+2*Real.sqrt (l*pivot v s*(1-pivot v s))=_
  rw [hh]
  dsimp [v,s]
  ring

def aCoef (R m : ℝ) : ℝ := (R+m)/R
def bCoef (R m : ℝ) : ℝ := R-2*aCoef R m
def vRoot (R m : ℝ) : ℝ :=
  (-bCoef R m+Real.sqrt ((bCoef R m)^2+4*aCoef R m*(R-1)))/(2*aCoef R m)
def lowError (R m : ℝ) : ℝ := 1-(2-vRoot R m)/R

theorem vRoot_data (R m : ℝ) (hR : 2≤R) (hm : 0≤m) (hmR : m≤R) :
    1≤vRoot R m ∧ vRoot R m<2 ∧
    aCoef R m*(vRoot R m)^2+bCoef R m*vRoot R m=R-1 := by
  let a := aCoef R m
  let b := bCoef R m
  let v := vRoot R m
  have hRpos : 0<R := by linarith
  have ha : 0<a := by dsimp [a,aCoef]; positivity
  have ha1 : 1≤a := by dsimp [a,aCoef]; rw [le_div_iff₀ hRpos]; linarith
  have ha2 : a≤2 := by dsimp [a,aCoef]; rw [div_le_iff₀ hRpos]; linarith
  have hb : b=R-2*a := rfl
  have hc : 0<R-1 := by linarith
  have hrad : 0<b^2+4*a*(R-1) := by positivity
  have hn := Real.sq_sqrt hrad.le
  have hsqrt : b < Real.sqrt (b^2+4*a*(R-1)) := by
    by_contra! h
    have hb0 : 0≤b := le_trans (Real.sqrt_nonneg _) h
    have hh := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb0 (Real.sqrt_nonneg (b^2+4*a*(R-1))))
    nlinarith [mul_pos ha hc]
  have hv : 0<v := by
    change 0<(-b+Real.sqrt (b^2+4*a*(R-1)))/(2*a)
    exact div_pos (by linarith) (by positivity)
  have hm' : 2*a*v=-b+Real.sqrt (b^2+4*a*(R-1)) := by
    change 2*a*((-b+Real.sqrt (b^2+4*a*(R-1)))/(2*a))=_
    field_simp
  have hpoly : a*v^2+b*v=R-1 := by
    have hh : (2*a*v+b)^2=b^2+4*a*(R-1) := by
      rw [hm']
      nlinarith
    have hz : (4*a)*(a*v^2+b*v-(R-1))=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))
  have h1 : 1≤v := by
    by_contra! h
    have hh : 0<a*(1+v)+b := by rw [hb]; nlinarith [mul_pos ha hv]
    have ht := mul_pos (sub_pos.mpr h) hh
    rw [hb] at *
    nlinarith
  have h2 : v<2 := by
    by_contra! h
    have hh : 0≤a*(v+2)+b := by rw [hb]; nlinarith [mul_nonneg ha.le hv.le]
    have ht := mul_nonneg (sub_nonneg.mpr h) hh
    rw [hb] at *
    nlinarith
  exact ⟨h1,h2,hpoly⟩

theorem lowError_data (R m : ℝ) (hR : 2≤R) (hm : 0≤m) (hmR : m≤R) :
    (R-1)/R≤lowError R m ∧ lowError R m<1 ∧
    (R*lowError R m-m*(1-lowError R m))*(2-R*(1-lowError R m))=R-1 := by
  let a := aCoef R m
  let v := vRoot R m
  let e := lowError R m
  have hRpos : 0<R := by linarith
  have ⟨hv,hv',hp⟩ := vRoot_data R m hR hm hmR
  change 1≤v at hv
  change v<2 at hv'
  have hE : e=1-(2-v)/R := rfl
  have hV : 2-R*(1-e)=v := by rw [hE]; field_simp; ring
  have hS : R*e-m*(1-e)=a*v+bCoef R m := by
    rw [hE]
    unfold a bCoef aCoef
    field_simp
    ring
  change (R-1)/R≤e ∧ e<1 ∧ (R*e-m*(1-e))*(2-R*(1-e))=R-1
  refine ⟨?_,?_,?_⟩
  · rw [div_le_iff₀ hRpos,hE]
    field_simp
    linarith
  · rw [hE]
    have hh : 0<(2-v)/R := div_pos (by linarith) hRpos
    linarith
  · rw [hV,hS]
    change a*v^2+bCoef R m*v=R-1 at hp
    nlinarith

theorem explicit_low_certificate (R m p : ℝ) (hR : 2≤R) (hm : 0≤m) (hmR : m≤R) :
    let e:=lowError R m
    let v:=2-R*(1-e)
    0≤Q (R-1) e (1-m*(1-e)) (e*(v^2-1)) p := by
  obtain ⟨he,he',hr⟩ := lowError_data R m hR hm hmR
  exact low_certificate R m (lowError R m) p hR hm hmR he he'.le hr

theorem explicit_low_rayleigh_upper (R m p : ℝ) (hR : 2≤R) (hm : 0≤m) (hmR : m≤R)
    (hp : 0≤p) (hp' : p≤1) :
    rayleigh R m p≤lowError R m := by
  obtain ⟨he,he',hr⟩ := lowError_data R m hR hm hmR
  exact low_rayleigh_upper R m (lowError R m) p hR hm hmR he he'.le hp hp' hr

theorem explicit_low_rayleigh_attain (R m : ℝ) (hR : 2≤R) (hm : 0≤m) (hmR : m≤R) :
    ∃ p, 0<p ∧ p<1 ∧ rayleigh R m p=lowError R m := by
  obtain ⟨he,he',hr⟩ := lowError_data R m hR hm hmR
  exact ⟨pivot (2-R*(1-lowError R m)) (R*lowError R m-m*(1-lowError R m)),
    low_rayleigh_attain R m (lowError R m) hR hm hmR he he'.le hr⟩

def canonicalK (R m : ℝ) : ℝ :=
  (m+R+Real.sqrt ((m+R)^2-4*m*(R-1)))/2
def canonicalError (R m : ℝ) : ℝ := 1-1/canonicalK R m

theorem high_error_lower (m : ℕ) (t : ℝ) (u : Fin (m+1)→ℝ)
    (hm : (∑ i,u i)≤1) (ht : ∀ i,1-t≤u i) : (m:ℝ)/(m+1)≤t := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m+1)))) (fun i _ => ht i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem canonicalK_data (R m : ℝ) (hR : 2≤R) (hm : 0<m) :
    R<canonicalK R m ∧ m+1<canonicalK R m ∧
    canonicalK R m^2-(m+R)*canonicalK R m+m*(R-1)=0 := by
  let D := (m+R)^2-4*m*(R-1)
  have hD : 0<D := by dsimp [D]; nlinarith [sq_nonneg (m-R)]
  have hsq := Real.sq_sqrt hD.le
  have hs := Real.sqrt_nonneg D
  have h1 : R-m<Real.sqrt D := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0≤R-m+Real.sqrt D by linarith)
    dsimp [D] at hsq
    nlinarith
  have h2 : m+2-R<Real.sqrt D := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0≤m+2-R+Real.sqrt D by linarith)
    dsimp [D] at hsq
    nlinarith
  change R<(m+R+Real.sqrt D)/2 ∧ m+1<(m+R+Real.sqrt D)/2 ∧
   ((m+R+Real.sqrt D)/2)^2-(m+R)*((m+R+Real.sqrt D)/2)+m*(R-1)=0
  refine ⟨by linarith,by linarith,?_⟩
  dsimp [D] at hsq ⊢
  nlinarith

theorem canonical_high_strict (R m : ℝ) (hR : 2≤R) (hm : 0<m) :
    m/(m+1)<canonicalError R m := by
  have h := canonicalK_data R m hR hm
  have hk : 0<canonicalK R m := by linarith [h.1]
  unfold canonicalError
  rw [div_lt_iff₀ (by linarith)]
  have hh : (m+1)/canonicalK R m<1 := (div_lt_one hk).2 h.2.1
  have he : (1-1/canonicalK R m)*(m+1)=m+1-(m+1)/canonicalK R m := by ring
  rw [he]
  linarith

theorem canonical_residual (R m : ℝ) (hR : 2≤R) (hm : 0<m) :
    let K := canonicalK R m
    let t := canonicalError R m
    (R*t-m*(1-t))*(2-R*(1-t))-(R-1) =
      (R-1)*m*(K-1)*(K-R)/K^3 := by
  let K := canonicalK R m
  have hb := canonicalK_data R m hR hm
  have hk : 0<K := by linarith [hb.1]
  have hK : K^2-(m+R)*K+m*(R-1)=0 := hb.2.2
  change (R*(1-1/K)-m*(1-(1-1/K)))*(2-R*(1-(1-1/K)))-(R-1)=(R-1)*m*(K-1)*(K-R)/K^3
  have hs : R*(1-1/K)-m*(1-(1-1/K))=(R-1)*(1-m/K^2) := by
    field_simp [hk.ne']
    nlinarith
  rw [hs]
  have h1 : K*(K-R)=m*(K-R+1) := by nlinarith
  field_simp [hk.ne']
  calc
    _ = (R-1)*(K^2*(K-R)-m*(2*K-R)) := by ring
    _ = (R-1)*(K*(K*(K-R))-m*(2*K-R)) := by ring
    _ = _ := by rw [h1]; ring

theorem canonical_low_strict (R m : ℝ) (hR : 2≤R) (hm : 0<m) (hmR : m≤R) :
    lowError R m<canonicalError R m := by
  let e := lowError R m
  let t := canonicalError R m
  let K := canonicalK R m
  have h := canonicalK_data R m hR hm
  have hk : 0<K := by linarith [h.1]
  have ⟨he,he',hr⟩ := lowError_data R m hR hm.le hmR
  change (R*e-m*(1-e))*(2-R*(1-e))=R-1 at hr
  have hh := canonical_residual R m hR hm
  change (R*t-m*(1-t))*(2-R*(1-t))-(R-1)=(R-1)*m*(K-1)*(K-R)/K^3 at hh
  have hpos : 0<(R-1)*m*(K-1)*(K-R)/K^3 :=
    div_pos (mul_pos (mul_pos (mul_pos (by linarith) hm) (by linarith [h.1])) (sub_pos.mpr h.1)) (by positivity)
  have ht : (R-1)<(R*t-m*(1-t))*(2-R*(1-t)) := by linarith
  have hvt : 0<2-R*(1-t) := by
    change 0<2-R*(1-(1-1/K))
    have hr' : R/K<1 := (div_lt_one hk).2 h.1
    have hrewrite : 2-R*(1-(1-1/K))=2-R/K := by ring
    rw [hrewrite]
    linarith
  have hst : 0<R*t-m*(1-t) := pos_of_mul_pos_left (by linarith) hvt.le
  by_contra! hn
  have hs : R*t-m*(1-t)≤R*e-m*(1-e) := by
    have hh' := mul_nonneg (show 0≤e-t by linarith) (show 0≤R+m by linarith)
    nlinarith
  have hv : 2-R*(1-t)≤2-R*(1-e) := by
    have hh' := mul_nonneg (show 0≤e-t by linarith) (show 0≤R by linarith)
    nlinarith
  have hh' := mul_le_mul hs hv hvt.le (hst.le.trans hs)
  linarith

theorem threshold_polynomial (R m : ℝ) (hm : 0<m+1) :
    let q:=1/(m+1)
    (1-q)*(2-R*q)-1=(m^2-R*m-1)/(m+1)^2 := by
  dsimp
  field_simp [hm.ne']
  ring

theorem threshold_low (R m : ℕ) (hmR : m≤R) :
    let q:=1/((m:ℝ)+1)
    (1-q)*(2-R*q)-1<0 := by
  dsimp
  rw [threshold_polynomial (R:ℝ) (m:ℝ) (by positivity)]
  have hmR' : (m:ℝ)≤R := by exact_mod_cast hmR
  exact div_neg_of_neg_of_pos (by nlinarith [mul_nonneg (show 0≤(m:ℝ) by positivity) (sub_nonneg.mpr hmR')]) (by positivity)

theorem threshold_high (R m : ℕ) (hR : 2≤R) (hmR : R+1≤m) :
    let q:=1/((m:ℝ)+1)
    0<(1-q)*(2-R*q)-1 := by
  dsimp
  rw [threshold_polynomial (R:ℝ) (m:ℝ) (by positivity)]
  have hR' : (2:ℝ)≤R := by exact_mod_cast hR
  have hmR' : (R:ℝ)+1≤m := by exact_mod_cast hmR
  have h := mul_nonneg (show 0≤(m:ℝ) by positivity) (show 0≤(m:ℝ)-R-1 by linarith)
  exact div_pos (by nlinarith) (by positivity)


section ReferenceTransition
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- Each actual instrument output route is bounded by the input spectral
weight. Off-label routes are attenuated by the inverse reference size. -/
theorem weighted_route_bound
    (v : I→ℝ) (w : I→J→ℝ) (target : J→I) (K k : ℝ)
    (hK : 0<K) (hk : 0<k) (hv : ∀ i,0≤v i) (hv2 : ∑ i,(v i)^2=1)
    (hw : ∀ i j,0≤w i j) (hrow : ∀ i,∑ j,w i j≤1)
    (hratio : ∀ i l,v l≤k*v i) :
    (∑ i,∑ j, v i*v (target j)*w i j/K*
      (if target j=i then 1 else 1/k)) ≤ 1/K := by
  have hpoint (i : I) (j : J) :
      v i*v (target j)*w i j/K*(if target j=i then 1 else 1/k) ≤
        (v i)^2/K*w i j := by
    by_cases h : target j=i
    · rw [ite_eq_left h,h]
      ring_nf
      exact le_rfl
    · rw [ite_eq_right h]
      have hh : v (target j)/k≤v i := (div_le_iff₀ hk).2 (by simpa [mul_comm] using hratio i (target j))
      have hh' := mul_le_mul_of_nonneg_right hh (show 0≤v i*w i j/K by positivity [hv i,hw i j])
      have h1 : v i*v (target j)*w i j/K*(1/k)=v (target j)/k*(v i*w i j/K) := by ring
      have h2 : (v i)^2/K*w i j=v i*(v i*w i j/K) := by ring
      rwa [h1,h2]
  calc
    _ ≤ ∑ i,∑ j,(v i)^2/K*w i j := Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hpoint i j))
    _ = ∑ i,(v i)^2/K*(∑ j,w i j) := by simp_rw [Finset.mul_sum]
    _ ≤ ∑ i,(v i)^2/K*1 := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hrow i) (div_nonneg (sq_nonneg _) hK.le))
    _ = 1/K := by simp_rw [mul_one,div_eq_mul_inv,←Finset.sum_mul,hv2]
end ReferenceTransition

def pertA (m k p α β : ℝ) : ℝ := -α*(1+m*p)+β*(1-p)/k
def pertB (l p α β : ℝ) : ℝ := -α-β*(1-p)/l
def slope (m l k p α β : ℝ) : ℝ :=
  α*(1+m*p^2)+β*((1-p)^2/l-p*(1-p)/k)
def perturb (p a b ε : ℝ) : ℝ := p/(1+ε*a)+(1-p)/(1+ε*b)

/-- Exact finite difference identity at the canonical maximizing input,
not merely an asymptotic expansion. Both canonical denominators are one. -/
theorem perturb_numerator (m l k p α β ε : ℝ)
    (ha : 1+ε*pertA m k p α β≠0) (hb : 1+ε*pertB l p α β≠0) :
    let a:=pertA m k p α β
    let b:=pertB l p α β
    perturb p a b ε-1 =
      ε*(slope m l k p α β-ε*a*b)/((1+ε*a)*(1+ε*b)) := by
  let a:=pertA m k p α β
  let b:=pertB l p α β
  change perturb p a b ε-1=ε*(slope m l k p α β-ε*a*b)/((1+ε*a)*(1+ε*b))
  have hs : slope m l k p α β= -p*a-(1-p)*b := by
    unfold slope a b pertA pertB
    ring
  change 1+ε*a≠0 at ha
  change 1+ε*b≠0 at hb
  rw [hs]
  unfold perturb
  field_simp [ha,hb]
  ring

theorem reference_negative_slope (R m k : ℝ) (hR : 2≤R) (hm : 0<m) (hk : 0<k)
    (hbelow : k<canonicalK R m-(R-1)) :
    let K:=canonicalK R m
    let p:=(K-(R-1))/K
    ∃ β>0, slope m (R-1) k p 1 β<0 := by
  let K:=canonicalK R m
  let l:=R-1
  let p:=(K-l)/K
  have hK := canonicalK_data R m hR hm
  have hKpos : 0<K := by linarith [hK.1]
  have hl : 0<l := by dsimp [l]; linarith
  have hp : 0<p := div_pos (by linarith [hK.1]) hKpos
  have hp' : p<1 := (div_lt_one hKpos).2 (by linarith)
  have hcoeff : p/k>1/K := by
    change 1/K < p/k
    rw [lt_div_iff₀ hk,show 1/K*k=k/K by ring]
    exact (div_lt_div_iff_of_pos_right hKpos).2 hbelow
  have hq : (1-p)/l=1/K := by
    dsimp [p]
    field_simp [hKpos.ne',hl.ne']
    ring
  have hneg : 0<(1-p)*(p/k-1/K) := mul_pos (sub_pos.mpr hp') (sub_pos.mpr hcoeff)
  let c:=(1-p)*(p/k-1/K)
  let β:=(1+m*p^2)/c+1
  have hc : 0<c := hneg
  have hβ : 0<β := by dsimp [β]; positivity
  refine ⟨β,hβ,?_⟩
  change slope m l k p 1 β<0
  have he : (1-p)^2/l-p*(1-p)/k= -c := by
    change _=-( (1-p)*(p/k-1/K))
    calc
      _ = (1-p)*((1-p)/l-p/k) := by ring
      _ = _ := by rw [hq]; ring
  unfold slope
  rw [he]
  have hmul : β*c=1+m*p^2+c := by
    dsimp [β]
    field_simp [hc.ne']
  nlinarith

theorem reference_point_improves (m l k p α β ε : ℝ)
    (hε : 0<ε)
    (ha : 0<1+ε*pertA m k p α β) (hb : 0<1+ε*pertB l p α β)
    (hmargin : ε*|pertA m k p α β*pertB l p α β| < -slope m l k p α β) :
    perturb p (pertA m k p α β) (pertB l p α β) ε<1 := by
  have h := perturb_numerator m l k p α β ε ha.ne' hb.ne'
  dsimp only at h
  have hmul := mul_le_mul_of_nonneg_left (neg_abs_le (pertA m k p α β*pertB l p α β)) hε.le
  have hn : slope m l k p α β-ε*pertA m k p α β*pertB l p α β<0 := by nlinarith
  have hh : perturb p (pertA m k p α β) (pertB l p α β) ε-1<0 := by
    rw [h]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε hn) (mul_pos ha hb)
  linarith

/-- The exact tangent gap gives strict concavity at positive weights,
including the uniqueness property needed in the paper compactness argument. -/
theorem positive_resolvent_tangent_gap (t w x y : ℝ)
    (ht : 0<t) (hw : 0<w) (hx : 0≤x) (hy : 0≤y) :
    y/(t+w*y)+t/(t+w*y)^2*(x-y)-x/(t+w*x) =
      t*w*(x-y)^2/((t+w*x)*(t+w*y)^2) := by
  have h1 : 0<t+w*x := by positivity
  have h2 : 0<t+w*y := by positivity
  field_simp [h1.ne',h2.ne']
  ring

theorem positive_resolvent_tangent_strict (t w x y : ℝ)
    (ht : 0<t) (hw : 0<w) (hx : 0≤x) (hy : 0≤y) (hne : x≠y) :
    x/(t+w*x)<y/(t+w*y)+t/(t+w*y)^2*(x-y) := by
  have h := positive_resolvent_tangent_gap t w x y ht hw hx hy
  have hh : 0<t*w*(x-y)^2/((t+w*x)*(t+w*y)^2) :=
    div_pos (mul_pos (mul_pos ht hw) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (by positivity)
  linarith

theorem canonical_reference_pivot (R m : ℝ) (hR : 2≤R) (hm : 0<m) :
    let K:=canonicalK R m
    let q:=1/K
    let w:=1-m*q
    let p:=(K-(R-1))/K
    0<q ∧ q<1 ∧ 0<w ∧ 0<p ∧ p<1 ∧ w*p=q ∧ (1-p)/(R-1)=q := by
  let K:=canonicalK R m
  let q:=1/K
  let w:=1-m*q
  let l:=R-1
  let p:=(K-l)/K
  have h:=canonicalK_data R m hR hm
  have hK : 0<K := by linarith [h.1]
  have hl : 0<l := by dsimp [l]; linarith
  have hp : 0<p := div_pos (by linarith [h.1]) hK
  have hp' : p<1 := (div_lt_one hK).2 (by linarith)
  have hq : 0<q := by unfold q; positivity
  have hq' : q<1 := (div_lt_one hK).2 (by linarith [h.1])
  have hw : 0<w := by
    unfold w q
    have hh : m/K<1 := (div_lt_one hK).2 (by linarith [h.2.1])
    have he : m*(1/K)=m/K := by ring
    rw [he]
    linarith
  have hwp : w*p=q := by
    unfold w p q
    field_simp [hK.ne']
    dsimp [l]
    have hp'': K^2-(m+R)*K+m*(R-1)=0 := h.2.2
    nlinarith
  have hother : (1-p)/l=q := by
    unfold p q
    field_simp [hK.ne',hl.ne']
    ring
  exact ⟨hq,hq',hw,hp,hp',hwp,hother⟩

theorem reference_neg_slope_has_step (m l k p α β : ℝ)
    (hD : slope m l k p α β<0) :
    ∃ ε>0, 0<1+ε*pertA m k p α β ∧ 0<1+ε*pertB l p α β ∧
      perturb p (pertA m k p α β) (pertB l p α β) ε<1 := by
  let a:=pertA m k p α β
  let b:=pertB l p α β
  let D:=slope m l k p α β
  let δ:=1/(2*(|a|+|b|+1))
  let η:=(-D)/(2*(|a*b|+1))
  let ε:=min δ η
  have hδ : 0<δ := by unfold δ; positivity
  have hη : 0<η := by unfold η; exact div_pos (by dsimp [D]; linarith) (by positivity)
  have hε : 0<ε := lt_min hδ hη
  have h1 : ε*(2*(|a|+|b|+1))≤1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_left δ η)
  have h2 : ε*(2*(|a*b|+1))≤-D :=
    (le_div_iff₀ (by positivity)).1 (min_le_right δ η)
  have ha : 0<1+ε*a := by
    have ha1 := mul_le_mul_of_nonneg_left (neg_abs_le a) hε.le
    have ha2 := mul_nonneg hε.le (abs_nonneg a)
    have hb2 := mul_nonneg hε.le (abs_nonneg b)
    nlinarith
  have hb : 0<1+ε*b := by
    have hb1 := mul_le_mul_of_nonneg_left (neg_abs_le b) hε.le
    have ha2 := mul_nonneg hε.le (abs_nonneg a)
    have hb2 := mul_nonneg hε.le (abs_nonneg b)
    nlinarith
  have hmargin : ε*|a*b| < -D := by nlinarith [mul_nonneg hε.le (abs_nonneg (a*b))]
  exact ⟨ε,hε,ha,hb,reference_point_improves m l k p α β ε hε ha hb hmargin⟩

end
end NestedStarTwirlScalar

#print axioms NestedStarTwirlScalar.high_factor
#print axioms NestedStarTwirlScalar.high_parameters
#print axioms NestedStarTwirlScalar.high_certificate
#print axioms NestedStarTwirlScalar.low_factor
#print axioms NestedStarTwirlScalar.low_parameters
#print axioms NestedStarTwirlScalar.low_certificate
#print axioms NestedStarTwirlScalar.coherent_square
#print axioms NestedStarTwirlScalar.coherent_bound
#print axioms NestedStarTwirlScalar.low_rayleigh_upper
#print axioms NestedStarTwirlScalar.pivot_range
#print axioms NestedStarTwirlScalar.coherent_attain
#print axioms NestedStarTwirlScalar.low_rayleigh_attain
#print axioms NestedStarTwirlScalar.vRoot_data
#print axioms NestedStarTwirlScalar.lowError_data
#print axioms NestedStarTwirlScalar.explicit_low_certificate
#print axioms NestedStarTwirlScalar.explicit_low_rayleigh_upper
#print axioms NestedStarTwirlScalar.explicit_low_rayleigh_attain
#print axioms NestedStarTwirlScalar.high_error_lower
#print axioms NestedStarTwirlScalar.canonicalK_data
#print axioms NestedStarTwirlScalar.canonical_high_strict
#print axioms NestedStarTwirlScalar.canonical_residual
#print axioms NestedStarTwirlScalar.canonical_low_strict
#print axioms NestedStarTwirlScalar.threshold_polynomial
#print axioms NestedStarTwirlScalar.threshold_low
#print axioms NestedStarTwirlScalar.threshold_high
#print axioms NestedStarTwirlScalar.weighted_route_bound
#print axioms NestedStarTwirlScalar.perturb_numerator
#print axioms NestedStarTwirlScalar.reference_negative_slope
#print axioms NestedStarTwirlScalar.reference_point_improves
#print axioms NestedStarTwirlScalar.positive_resolvent_tangent_gap
#print axioms NestedStarTwirlScalar.positive_resolvent_tangent_strict
#print axioms NestedStarTwirlScalar.canonical_reference_pivot
#print axioms NestedStarTwirlScalar.reference_neg_slope_has_step
