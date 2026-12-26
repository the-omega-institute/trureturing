/- GID: D5/S3/Quantum/Recovery/Projection/EssentialAdversaryMixtures
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/EssentialAdversaryMixtures
   mirror-E: none(waiver:actual-shared-private-essential-mixture-family)
   anchors: []
   utility: none
   digest: Infinite actual incidence family where every single dual adversary passes but the common route cone fails. -/
import D5.S3.Quantum.Recovery.Projection.SharedPrivateAdversaryDual
import D5.S3.Quantum.Recovery.Projection.SingletonBottleneckPeeling
import Mathlib.Tactic

open Set
open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.EssentialAdversaryMixtures
open IncidenceRecoveryCone SharedPrivateAdversaryDual SingletonBottleneckPeeling
noncomputable section
set_option autoImplicit false

abbrev FamilyLabel (K : ℕ) := Option (Option (Fin K))

/-- One actual shared row, K ordinary sources with K−4 private
rows, one exceptional source with 2K−4, one high source with 2K−1. -/
def familyDegrees (K : ℕ) : FamilyLabel K → ℕ
  | none => 2*K-1
  | some none => 2*K-4
  | some (some _) => K-4

def familySuccess (K : ℕ) : ℝ := 1/(2*(K:ℝ))

private def f (a s x : ℝ) : ℝ := x/(a+s*x)

private theorem diff_f (a s u v : ℝ)
    (ha : 0<a) (hs : 0≤s) (hu : 0≤u) (hv : 0≤v) :
    f a s v-f a s u=a*(v-u)/((a+s*u)*(a+s*v)) := by
  have h1 : 0<a+s*u := by positivity
  have h2 : 0<a+s*v := by positivity
  unfold f
  field_simp [h1.ne',h2.ne'] <;> ring

private theorem loss_le (a s u v : ℝ) (ha : 0<a) (hs : 0≤s)
    (hu : 0≤u) (huv : u≤v) :
    f a s v-f a s u≤(v-u)/a := by
  have hv : 0≤v := hu.trans huv
  have h1 : 0<a+s*u := by positivity
  have h2 : 0<a+s*v := by positivity
  rw [diff_f a s u v ha hs hu hv]
  have hp : a*a≤(a+s*u)*(a+s*v) :=
    mul_le_mul (le_add_of_nonneg_right (mul_nonneg hs hu))
      (le_add_of_nonneg_right (mul_nonneg hs hv)) ha.le h1.le
  have hh := div_le_div_of_nonneg_left (mul_nonneg ha.le (sub_nonneg.mpr huv))
    (mul_pos ha ha) hp
  have he : a*(v-u)/(a*a)=(v-u)/a := by field_simp [ha.ne'] <;> ring
  simpa only [he] using hh

private theorem gain_ge (a s u v : ℝ) (ha : 0<a) (hs : 0≤s)
    (has : s≤a) (hu : 0≤u) (huv : u≤v) (hv1 : v≤1) :
    (v-u)/(a+3*s)≤f a s v-f a s u := by
  have hv : 0≤v := hu.trans huv
  have h1 : 0<a+s*u := by positivity
  have h2 : 0<a+s*v := by positivity
  have h3 : 0<a+3*s := by positivity
  rw [diff_f a s u v ha hs hu hv]
  have hu1 : u≤1 := huv.trans hv1
  have hp : (a+s*u)*(a+s*v)≤a*(a+3*s) := by
    calc
      _≤(a+s)*(a+s) := mul_le_mul
        (by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hu1)])
        (by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hv1)]) h2.le (by positivity)
      _≤_ := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr has)]
  have hh := div_le_div_of_nonneg_left (mul_nonneg ha.le (sub_nonneg.mpr huv))
    (mul_pos h1 h2) hp
  have he : a*(v-u)/(a*(a+3*s))=(v-u)/(a+3*s) := by
    field_simp [ha.ne',h3.ne'] <;> ring
  simpa only [he] using hh

private theorem tangent_f (a s u v : ℝ) (ha : 0<a) (hs : 0≤s)
    (hu : 0≤u) (hv : 0≤v) :
    f a s u≤f a s v+a/(a+s*v)^2*(u-v) := by
  have h1 : 0<a+s*u := by positivity
  have h2 : 0<a+s*v := by positivity
  have he : f a s v+a/(a+s*v)^2*(u-v)-f a s u =
      a*s*(u-v)^2/((a+s*u)*(a+s*v)^2) := by
    unfold f
    field_simp [h1.ne',h2.ne'] <;> ring
  apply sub_nonneg.mp
  rw [he]
  positivity

/-- Ordinary coordinates are collapsed without losing their exact
single-adversary upper bound. -/
private theorem ordinary_sum_le (K : ℕ) (hK : 0<K) (a s : ℝ)
    (ha : 0<a) (hs : 0≤s) (x : Fin K → ℝ) (hx : ∀ i,0≤x i) :
    (∑ i,f a s (x i))≤f a (s/(K:ℝ)) (∑ i,x i) := by
  let k : ℝ := K
  let z : ℝ := ∑ i,x i
  have hk : 0<k := by
    change 0<(K:ℝ)
    exact_mod_cast hK
  have hz : 0≤z := Finset.sum_nonneg fun i _=>hx i
  let v := z/k
  have hv : 0≤v := div_nonneg hz hk.le
  let c := a/(a+s*v)^2
  have ht := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>tangent_f a s (x i) v ha hs (hx i) hv)
  have hsum : (∑ i : Fin K,(f a s v+c*(x i-v)))=k*f a s v := by
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change k*f a s v+c*(z-k*v)=_
    have hv' : k*v=z := by dsimp [v]; field_simp [hk.ne']
    rw [hv',sub_self,mul_zero,add_zero]
  have hscale : k*f a s v=f a (s/k) z := by
    have h1 : 0<a+s*v := by positivity
    have h2 : 0<a+(s/k)*z := by positivity
    unfold f
    dsimp [v] at *
    field_simp [hk.ne',h1.ne',h2.ne'] <;> ring
  rw [hsum,hscale] at ht
  exact ht

/-- Exact finite mass transfer: at fixed total R, the two low-cost
coordinates fill first, then the K ordinary coordinates share equally.
The inequalities use no derivative or numerical optimizer. -/
private theorem normalized_bound (k a s x y z R : ℝ)
    (hk : 4≤k) (hs : 0<s) (ha : s<a)
    (hx : 0≤x) (hx1 : x≤1) (hy : 0≤y) (hy1 : y≤1)
    (hz : 0≤z) (hzK : z≤k) (hR : R=x+y+z)
    (hR1 : 1≤R) :
    f a s x+f (a+3*s) s y+f (a+(k+3)*s) (s/k) z ≤
      f a s 1+f (a+3*s) s (min 1 (R-1))+
        f (a+(k+3)*s) (s/k) (R-1-min 1 (R-1)) := by
  have ha0 : 0<a := hs.trans ha
  have hk0 : 0<k := by linarith only [hk]
  have hb : 0<a+3*s := by positivity
  have hc : 0<a+(k+3)*s := by positivity
  let dy := min y (1-x)
  let dz := 1-x-dy
  have hdy : 0≤dy := le_min hy (by linarith only [hx1])
  have hdyY : dy≤y := min_le_left _ _
  have hdz : 0≤dz := sub_nonneg.mpr (min_le_right _ _)
  have hdzZ : dz≤z := by
    dsimp [dz,dy]
    rcases le_total y (1-x) with hh|hh
    · rw [min_eq_left hh]; linarith only [hR,hR1]
    · rw [min_eq_right hh]; linarith only [hz]
  let y1 := y-dy
  let z1 := z-dz
  have hy10 : 0≤y1 := sub_nonneg.mpr hdyY
  have hy11 : y1≤1 := by dsimp [y1]; linarith only [hdy,hy1]
  have hz10 : 0≤z1 := sub_nonneg.mpr hdzZ
  have hR' : y1+z1=R-1 := by dsimp [y1,z1,dz]; linarith only [hR]
  have hg := gain_ge a s x 1 ha0 hs.le ha.le hx hx1 le_rfl
  have hlY := loss_le (a+3*s) s y1 y hb hs.le hy10
    (by dsimp [y1]; linarith only [hdy])
  have hlZ := loss_le (a+(k+3)*s) (s/k) z1 z hc (div_nonneg hs.le hk0.le) hz10
    (by dsimp [z1]; linarith only [hdz])
  have hlZ' : (z-z1)/(a+(k+3)*s)≤(z-z1)/(a+3*s) :=
    div_le_div_of_nonneg_left (by dsimp [z1]; linarith only [hdz]) hb
      (by nlinarith only [mul_nonneg hk0.le hs.le])
  have hmass : (y-y1)/(a+3*s)+(z-z1)/(a+3*s)=(1-x)/(a+3*s) := by
    rw [←add_div]
    congr 1
    dsimp [y1,z1,dz]
    ring
  have hstep : f a s x+f (a+3*s) s y+f (a+(k+3)*s) (s/k) z ≤
      f a s 1+f (a+3*s) s y1+f (a+(k+3)*s) (s/k) z1 := by
    linarith only [hg,hlY,hlZ,hlZ',hmass]
  let y2 := min 1 (R-1)
  let z2 := R-1-y2
  have hy2 : y1≤y2 := le_min hy11 (by linarith only [hR',hz10])
  have hy21 : y2≤1 := min_le_left _ _
  have hz20 : 0≤z2 := sub_nonneg.mpr (min_le_right _ _)
  have hz21 : z2≤z1 := by dsimp [z2]; linarith only [hR',hy2]
  have hg2 := gain_ge (a+3*s) s y1 y2 hb hs.le (by linarith only [ha,hs])
    hy10 hy2 hy21
  have hl2 := loss_le (a+(k+3)*s) (s/k) z2 z1 hc (div_nonneg hs.le hk0.le)
    hz20 hz21
  have hcmp : (z1-z2)/(a+(k+3)*s)≤(z1-z2)/(a+3*s+3*s) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hz21) (by positivity)
      (by nlinarith only [mul_nonneg (show 0≤k-3 by linarith only [hk]) hs.le])
  have hmass2 : (y2-y1)/(a+3*s+3*s)=(z1-z2)/(a+3*s+3*s) := by
    congr 1
    dsimp [z2]
    linarith only [hR']
  exact hstep.trans (by linarith only [hg2,hl2,hcmp,hmass2])

private theorem allR_bound (k R : ℝ) (hk : 4≤k) (hR1 : 1≤R) (hR2 : R≤k+2) :
    let s := 1/(2*k)
    let t := 1-s
    f (t*R) s 1+f (t*R+3*s) s (min 1 (R-1))+
      f (t*R+(k+3)*s) (s/k) (R-1-min 1 (R-1))≤1 := by
  dsimp only
  let s : ℝ := 1/(2*k)
  let t : ℝ := 1-s
  have hk0 : 0<k := by linarith only [hk]
  have hs : 0<s := by dsimp [s]; positivity
  have hs1 : s≤1/8 := by
    dsimp [s]
    apply (div_le_iff₀ (by positivity : 0<2*k)).2
    linarith only [hk]
  have ht : 0<t := by dsimp [t]; linarith only [hs1]
  change f (t*R) s 1+f (t*R+3*s) s (min 1 (R-1))+
    f (t*R+(k+3)*s) (s/k) (R-1-min 1 (R-1))≤1
  by_cases hR : R≤2
  · rw [min_eq_right (by linarith only [hR])]
    unfold f
    simp only [sub_self,mul_zero,add_zero,zero_div,mul_one]
    have he : t*R+3*s+s*(R-1)=R+2*s := by dsimp [t]; ring
    rw [he]
    have h1 : 0<t*R+s := by positivity
    have h2 : 0<R+2*s := by positivity
    apply sub_nonneg.mp
    have hf : 1-(1/(t*R+s)+(R-1)/(R+2*s))=
        (R-1)*s*(2*t-1)/((t*R+s)*(R+2*s)) := by
      field_simp [h1.ne',h2.ne'] <;> dsimp [t] <;> ring
    rw [hf]
    positivity [sub_nonneg.mpr hR1,show 0≤2*t-1 by dsimp [t]; linarith only [hs1]]
  · rw [min_eq_left (by linarith only [hR])]
    let z : ℝ := R-2
    have hz : 0≤z := by dsimp [z]; linarith only [hR]
    have hzK : z≤k := by dsimp [z]; linarith only [hR2]
    let A : ℝ := (2*k-1)*(z+2)+1
    let B : ℝ := (2*k-1)*(z+2)+4
    let C : ℝ := (2*k-1)*(z+2)+k+3+z/k
    have hA : 0<A := by dsimp [A]; positivity [show 0<2*k-1 by linarith only [hk]]
    have hB : 0<B := by dsimp [B]; positivity [show 0<2*k-1 by linarith only [hk]]
    have hC : 0<C := by dsimp [C]; positivity [show 0<2*k-1 by linarith only [hk]]
    have he : f (t*R) s 1+f (t*R+3*s) s 1+
        f (t*R+(k+3)*s) (s/k) (R-1-1)=2*k*(1/A+1/B+z/C) := by
      have h1 : 0<t*R+s := by positivity
      have h2 : 0<t*R+3*s+s := by positivity
      have h3 : 0<t*R+(k+3)*s+(s/k)*(R-1-1) := by
        positivity [show 0≤R-1-1 by linarith only [hR]]
      unfold f
      -- Clear the positive scaled denominators by their literal identities.
      have e1 : (t*R+s)*(2*k)=A := by
        dsimp [t,s,A,z]; field_simp [hk0.ne'] <;> ring
      have e2 : (t*R+3*s+s)*(2*k)=B := by
        dsimp [t,s,B,z]; field_simp [hk0.ne'] <;> ring
      have e3 : (t*R+(k+3)*s+(s/k)*(R-1-1))*(2*k)=C := by
        dsimp [t,s,C,z]; field_simp [hk0.ne'] <;> ring
      simp only [mul_one]
      rw [show t*R+s=A/(2*k) from (eq_div_iff (by positivity : (2*k:ℝ)≠0)).2 e1,
          show t*R+3*s+s=B/(2*k) from (eq_div_iff (by positivity : (2*k:ℝ)≠0)).2 e2,
          show t*R+(k+3)*s+(s/k)*(R-1-1)=C/(2*k) from
            (eq_div_iff (by positivity : (2*k:ℝ)≠0)).2 e3]
      dsimp only [z]
      field_simp [hk0.ne',hA.ne',hB.ne',hC.ne'] <;> ring
    rw [he]
    let P : ℝ := A*B*C-2*k*(B*C+A*C+z*A*B)
    have hp : P=
      (1-z/k)*2*(k-1)*(5*k+1)+(z/k)*2*(k^2-3*k-2)+
      z*(k-z)*(2*k-1)/k*((2*k^2-3*k+1)*z+4*k^2-k-1) := by
      dsimp [P,A,B,C]; field_simp [hk0.ne'] <;> ring
    have hb1 : 0≤k^2-3*k-2 := by nlinarith only [hk,sq_nonneg (k-4)]
    have hb2 : 0≤2*k^2-3*k+1 := by nlinarith only [hk,sq_nonneg (k-4)]
    have hb3 : 0≤4*k^2-k-1 := by nlinarith only [hk,sq_nonneg (k-4)]
    have hzdiv : 0≤1-z/k := sub_nonneg.mpr ((div_le_one hk0).2 hzK)
    have hp0 : 0≤P := by
      rw [hp]
      have hkm : 0≤k-1 := by linarith only [hk]
      have hkp : 0≤5*k+1 := by linarith only [hk]
      have h2k : 0≤2*k-1 := by linarith only [hk]
      exact add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hzdiv (by norm_num)) hkm) hkp)
          (mul_nonneg (mul_nonneg (div_nonneg hz hk0.le) (by norm_num)) hb1))
        (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hzK)) h2k) hk0.le)
          (by nlinarith only [mul_nonneg hb2 hz,hb3]))
    have hidentity : 1-2*k*(1/A+1/B+z/C)=P/(A*B*C) := by
      dsimp [P]; field_simp [hA.ne',hB.ne',hC.ne'] <;> ring
    apply sub_nonneg.mp
    rw [hidentity]
    positivity

private theorem residual_shape (K : ℕ) (hK : 4≤K) (i : FamilyLabel K) :
    residual (familyDegrees K) (familySuccess K) i =
      match i with
      | none => 0
      | some none => 3*familySuccess K
      | some (some _) => ((K:ℝ)+3)*familySuccess K := by
  have hk : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  cases i with
  | none =>
    simp [SharedPrivateAdversaryDual.residual,familyDegrees,familySuccess,Nat.cast_sub (show 1≤2*K by omega)]
    field_simp [hk.ne'] <;> ring
  | some i =>
    cases i with
    | none =>
      simp [SharedPrivateAdversaryDual.residual,familyDegrees,familySuccess,Nat.cast_sub (show 4≤2*K by omega)]
      field_simp [hk.ne'] <;> ring
    | some i =>
      simp [SharedPrivateAdversaryDual.residual,familyDegrees,familySuccess,Nat.cast_sub hK]
      field_simp [hk.ne'] <;> ring

private theorem actual_pure_tests (K : ℕ) (hK : 4≤K)
    (p q : FamilyLabel K → ℝ) (hp : prob p) (hq : prob q) :
    dualTest (familyDegrees K) (familySuccess K) (pureMoment p q) := by
  classical
  let k : ℝ := K
  let s := familySuccess K
  let t := 1-s
  let h := residual (familyDegrees K) s
  have hk : 4≤k := by
    change 4≤(K:ℝ)
    exact_mod_cast hK
  have hk0 : 0<k := by linarith only [hk]
  have hs : 0<s := by dsimp [s,familySuccess]; positivity
  have hs8 : s≤1/8 := by
    change 1/(2*k)≤1/8
    exact (div_le_iff₀ (by positivity : 0<2*k)).2 (by linarith only [hk])
  have ht : 0<t := by dsimp [t]; linarith only [hs8]
  have hh0 (i) : 0≤h i := by
    change 0≤residual (familyDegrees K) (familySuccess K) i
    rw [residual_shape K hK]
    cases i with
    | none => norm_num
    | some i =>
      cases i <;> change 0≤_ <;> positivity
  let Q : ℝ := Finset.univ.sup' Finset.univ_nonempty q
  have hQ (i) : q i≤Q := Finset.le_sup' q (Finset.mem_univ i)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  change Q=q j at hj
  have hQ0 : 0<Q := by
    by_contra! he
    have hz (i) : q i=0 := le_antisymm ((hQ i).trans he) (hq.1 i)
    have hh := hq.2
    simp_rw [hz,Finset.sum_const_zero] at hh
    norm_num at hh
  let x : FamilyLabel K → ℝ := fun i=>q i/Q
  let R : ℝ := ∑ i,x i
  have hx (i) : 0≤x i := div_nonneg (hq.1 i) hQ0.le
  have hx1 (i) : x i≤1 := (div_le_one hQ0).2 (hQ i)
  have hxj : x j=1 := by dsimp [x]; rw [←hj,div_self hQ0.ne']
  have hR1 : 1≤R := by
    rw [←hxj]
    exact Finset.single_le_sum (fun i _=>hx i) (Finset.mem_univ j)
  have hR2 : R≤k+2 := by
    calc
      _≤∑ _i : FamilyLabel K,(1:ℝ) := Finset.sum_le_sum fun i _=>hx1 i
      _=_ := by simp [FamilyLabel,k,Fintype.card_option] <;> ring
  have hRQ : R=1/Q := by dsimp [R,x]; rw [←Finset.sum_div,hq.2]
  have hnorm : s<t*R := by
    have hh : t≤t*R := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hR1)]
    exact (show s<t by dsimp [t]; linarith only [hs8]).trans_le hh
  let z := ∑ i : Fin K,x (some (some i))
  have hz : 0≤z := Finset.sum_nonneg fun i _=>hx _
  have hzK : z≤k := by
    calc
      _≤∑ _i : Fin K,(1:ℝ) := Finset.sum_le_sum fun i _=>hx1 _
      _=_ := by simp [k]
  have hRsplit : R=x none+x (some none)+z := by
    simp [R,z,Fintype.sum_option,add_assoc]
  have hord := ordinary_sum_le K (by omega)
    (t*R+(k+3)*s) s (by positivity) hs.le (fun i=>x (some (some i))) (fun i=>hx _)
  have hmax := normalized_bound k (t*R) s (x none) (x (some none)) z R
    hk hs hnorm (hx _) (hx1 _) (hx _) (hx1 _) hz hzK hRsplit hR1
  have hall := allR_bound k R hk hR1 hR2
  change f (t*R) s 1+f (t*R+3*s) s (min 1 (R-1))+
    f (t*R+(k+3)*s) (s/k) (R-1-min 1 (R-1))≤1 at hall
  have hsums : (∑ i : FamilyLabel K,f (t*R+h i) s (x i))≤1 := by
    rw [Fintype.sum_option,Fintype.sum_option]
    change f (t*R+h none) s (x none)+
      (f (t*R+h (some none)) s (x (some none))+
        ∑ i : Fin K,f (t*R+h (some (some i))) s (x (some (some i))))≤1
    have h0 : h none=0 := residual_shape K hK none
    have h1 : h (some none)=3*s := residual_shape K hK (some none)
    have ho (i : Fin K) : h (some (some i))=(k+3)*s :=
      residual_shape K hK (some (some i))
    simp only [h0,h1,ho,add_zero]
    change f (t*R) s (x none)+(f (t*R+3*s) s (x (some none))+
      ∑ i : Fin K,f (t*R+(k+3)*s) s (x (some (some i))))≤1
    change (∑ i : Fin K,f (t*R+(k+3)*s) s (x (some (some i))))≤
      f (t*R+(k+3)*s) (s/k) z at hord
    linarith only [hord,hmax,hall]
  let c : FamilyLabel K → ℝ := fun i=>t+s*q i+Q*h i
  have hc (i) : 0<c i := by dsimp [c]; positivity [hq.1 i,hh0 i]
  have hscale (i) : q i/c i=f (t*R+h i) s (x i) := by
    have he : (t*R+h i+s*x i)*Q=c i := by
      rw [hRQ]
      dsimp [c,x]
      field_simp [hQ0.ne'] <;> ring
    have hd : 0<t*R+h i+s*x i := by positivity [hh0 i,hx i]
    unfold f
    rw [show t*R+h i+s*x i=c i/Q from (eq_div_iff hQ0.ne').2 he]
    dsimp [x]
    field_simp [hQ0.ne',(hc i).ne'] <;> ring
  have hrec : (∑ i,q i/c i)≤1 := by simp_rw [hscale]; exact hsums
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i=>Real.sqrt (p i*c i)) (fun i=>Real.sqrt (q i/c i))
  have hroot (i) : Real.sqrt (p i*c i)*Real.sqrt (q i/c i)=Real.sqrt (p i*q i) := by
    rw [←Real.sqrt_mul (mul_nonneg (hp.1 i) (hc i).le)]
    congr 1
    field_simp [(hc i).ne'] <;> ring
  simp_rw [hroot,Real.sq_sqrt (mul_nonneg (hp.1 _) (hc _).le),
    Real.sq_sqrt (div_nonneg (hq.1 _) (hc _).le)] at hC
  have hf : fidelity p q≤∑ i,p i*c i :=
    hC.trans (mul_le_of_le_one_right
      (Finset.sum_nonneg fun i _=>mul_nonneg (hp.1 i) (hc i).le) hrec)
  have hmaxQ (i) : columnMax (pureMoment p q) i=Q*p i := by
    unfold columnMax
    change Finset.univ.sup' Finset.univ_nonempty (fun l=>q l*p i)=Q*p i
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun l _=>mul_le_mul_of_nonneg_right (hQ l) (hp.1 i)
    · rw [hj]
      exact Finset.le_sup' (fun l=>q l*p i) (Finset.mem_univ j)
  have hscore : (∑ i,p i*c i)=
      t+s*diagonalMoment (pureMoment p q)+∑ i,h i*columnMax (pureMoment p q) i := by
    have he (i) : p i*c i=t*p i+s*(q i*p i)+h i*(Q*p i) := by dsimp [c]; ring
    simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,hp.2,mul_one,hmaxQ]
    rfl
  rw [hscore] at hf
  apply (dualTest_iff _ _ _).2
  exact hf

private theorem no_common_route (K : ℕ) (hK : 4≤K) :
    ¬∃ B : FamilyLabel K → FamilyLabel K → ℝ,
      actualSharedCone (familyDegrees K) (familySuccess K) B := by
  classical
  let k : ℝ := K
  let s := familySuccess K
  let t := 1-s
  let H : FamilyLabel K → ℝ := fun i=>1-(familyDegrees K i:ℝ)*s
  have hk : 4≤k := by
    change 4≤(K:ℝ)
    exact_mod_cast hK
  have hk0 : 0<k := by linarith only [hk]
  have hs : 0<s := by dsimp [s,familySuccess]; positivity
  have hs8 : s≤1/8 := by
    change 1/(2*k)≤1/8
    exact (div_le_iff₀ (by positivity : 0<2*k)).2 (by linarith only [hk])
  have ht : 0<t := by dsimp [t]; linarith only [hs8]
  have ht1 : t≤1 := by dsimp [t]; linarith only [hs]
  have hH : H none=1-t := by
    have hh := residual_shape K hK none
    change 1-((familyDegrees K none:ℝ)+1)*s=0 at hh
    dsimp [H,t]
    linarith only [hh]
  rintro ⟨B,hB,hd,hcol,hrow⟩
  have hF : sharedFeasible t H B := ⟨hB,hcol,hrow⟩
  obtain ⟨C,hC,hCcol,hCrow⟩ :=
    (actual_singleton_bottleneck_peel t H ht ht1 hH).1 ⟨B,hF⟩
  let n : ℝ := k+1
  let c := inwardMass t
  let cap : Option (Fin K)→ℝ := fun i=>n*t+H (some i)-c
  let co : ℝ := (2*k^3+k^2-1)/(k*(2*k-1))
  let ce : ℝ := (4*k^3+k-2)/(2*k*(2*k-1))
  have hk2 : 0<2*k-1 := by linarith only [hk]
  have hcoN : 0<2*k^3+k^2-1 := by
    nlinarith only [hk,sq_nonneg (k-4),mul_nonneg hk0.le (sq_nonneg (k-4))]
  have hceN : 0<4*k^3+k-2 := by
    nlinarith only [hk,sq_nonneg (k-4),mul_nonneg hk0.le (sq_nonneg (k-4))]
  have hco : 0<co := by dsimp [co]; positivity
  have hce : 0<ce := by dsimp [ce]; positivity
  have htForm : t=(2*k-1)/(2*k) := by
    dsimp [t,s,familySuccess,k]; field_simp [show (K:ℝ)≠0 by exact hk0.ne'] <;> ring
  have hHshape (i : FamilyLabel K) : H i=residual (familyDegrees K) s i+s := by
    dsimp [H,SharedPrivateAdversaryDual.residual]; ring
  have hcapE : cap none=ce := by
    have hr := residual_shape K hK (some none)
    change residual (familyDegrees K) s (some none)=3*s at hr
    dsimp [cap,c,inwardMass]
    rw [hHshape,hr,htForm]
    change n*((2*k-1)/(2*k))+(3*s+s)-(1/((2*k-1)/(2*k))-(2*k-1)/(2*k))=ce
    dsimp [n,s,familySuccess,ce,k]
    field_simp [show (K:ℝ)≠0 by exact hk0.ne',
      show (2*(K:ℝ)-1)≠0 by exact hk2.ne'] <;> ring_nf <;>
      field_simp [show -1+(K:ℝ)*2≠0 by change -1+k*2≠0; linarith only [hk2]] <;> ring
  have hcapO (i : Fin K) : cap (some i)=co := by
    have hr := residual_shape K hK (some (some i))
    change residual (familyDegrees K) s (some (some i))=(k+3)*s at hr
    dsimp [cap,c,inwardMass]
    rw [hHshape,hr,htForm]
    change n*((2*k-1)/(2*k))+((k+3)*s+s)-(1/((2*k-1)/(2*k))-(2*k-1)/(2*k))=co
    dsimp [n,s,familySuccess,co,k]
    field_simp [show (K:ℝ)≠0 by exact hk0.ne',
      show (2*(K:ℝ)-1)≠0 by exact hk2.ne'] <;> ring_nf <;>
      field_simp [show -1+(K:ℝ)*2≠0 by change -1+k*2≠0; linarith only [hk2]] <;> ring
  have hcap (i : Option (Fin K)) : 0<cap i := by
    cases i with
    | none => rwa [hcapE]
    | some i => rwa [hcapO]
  let w : Option (Fin K)→ℝ := fun i=>1/cap i
  have hw (i) : 0<w i := one_div_pos.mpr (hcap i)
  have hws : (∑ i,w i)=1/ce+k/co := by
    simp only [Fintype.sum_option,w,hcapE,hcapO,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    dsimp [k]
    rw [mul_one_div]
  have hgamma : 1/ce+k/co-1=
      (3*k-2)/((2*k^3+k^2-1)*(4*k^3+k-2)) := by
    dsimp [co,ce]
    have hcoN' : -1+k^2+k^3*2≠0 := by linarith only [hcoN]
    have hceN' : -2+k+k^3*4≠0 := by linarith only [hceN]
    have hprod : 2-k-k^2*2-k^3*7+k^4*2+k^5*4+k^6*8≠0 := by
      convert mul_ne_zero hcoN.ne' hceN.ne' using 1 <;> ring
    field_simp [hk0.ne',hk2.ne',hcoN.ne',hceN.ne'] <;> ring_nf <;>
      field_simp [hcoN',hceN',hprod] <;> ring
  have hws1 : 1<∑ i,w i := by
    rw [hws]
    apply sub_pos.mp
    rw [hgamma]
    positivity [show 0<3*k-2 by linarith only [hk]]
  have hquad := (quartic_all_iff_probability t C).mpr hCrow w (fun _=>1)
  have hcweighted :
      (∑ l,∑ i,C l i*(w i)^2)≤∑ i,(H (some i)-c)*(w i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hCcol i) (sq_nonneg _)
  have hcapweighted : (∑ i,cap i*(w i)^2)=∑ i,w i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    field_simp [(hcap i).ne'] <;> ring
  have hn : (∑ _i : Option (Fin K),(1:ℝ))=n := by
    simp [n,k,Fintype.card_option]
  have htest : (∑ i,w i)^2≤t*(∑ i,(w i)^2)*n+(∑ l,∑ i,C l i*(w i)^2) := by
    unfold rowQuartic at hquad
    simp only [one_pow,mul_one,hn] at hquad
    exact sub_nonneg.mp hquad
  have hsplit : (∑ i,cap i*(w i)^2)=
      t*(∑ i,(w i)^2)*n+(∑ i,(H (some i)-c)*(w i)^2) := by
    have he (i) : cap i*(w i)^2=n*t*(w i)^2+(H (some i)-c)*(w i)^2 := by
      dsimp [cap]; ring
    simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  have hbad : (∑ i,w i)^2≤∑ i,w i := by
    linarith only [htest,hcweighted,hcapweighted,hsplit]
  nlinarith only [hws1,hbad,mul_pos (show 0<∑ i,w i by linarith only [hws1])
    (sub_pos.mpr hws1)]

/-- The infinite actual shared-private family needs genuine finite
adversary mixtures. Every pure moment satisfies the exact decoder-free
dual inequality at singleton success; the common physical scalar route
cone is infeasible. The final finite-mixture obstruction uses the
actual complete finite-adversary theorem, not an auxiliary proxy. -/
theorem actual_essential_adversary_mixture_family (K : ℕ) (hK : 4≤K) :
    (∀ p q : FamilyLabel K→ℝ,prob p→prob q→
      dualTest (familyDegrees K) (familySuccess K) (pureMoment p q)) ∧
    (¬∃ B : FamilyLabel K→FamilyLabel K→ℝ,
      actualSharedCone (familyDegrees K) (familySuccess K) B) ∧
    ¬ (∀ (S : Finset (Moment (FamilyLabel K))) (a : Moment (FamilyLabel K)→ℝ),
      (↑S : Set (Moment (FamilyLabel K)))⊆pureMoments (FamilyLabel K) →
      S.card≤Fintype.card (FamilyLabel K)^2+1 →
      (∀ u∈S,0≤a u) → (∑ u∈S,a u)=1 →
      dualTest (familyDegrees K) (familySuccess K) (∑ u∈S,a u•u)) := by
  refine ⟨actual_pure_tests K hK,no_common_route K hK,?_⟩
  intro H
  have hs : 0≤familySuccess K := by unfold familySuccess; positivity
  apply no_common_route K hK
  apply (actual_shared_cone_iff_finite_dual _ _ hs).2
  refine ⟨?_,H⟩
  intro i
  rw [residual_shape K hK]
  cases i with
  | none => norm_num
  | some i =>
    cases i <;> positivity

#print axioms actual_essential_adversary_mixture_family
end
end D5.S3.Quantum.Recovery.Projection.EssentialAdversaryMixtures
