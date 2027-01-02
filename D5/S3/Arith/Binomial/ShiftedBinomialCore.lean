/- GID: D5/S3/Arith/Binomial/ShiftedBinomialCore
   generality: G
   mirror-B: D5/B/S3/Arith/Binomial/ShiftedBinomialCore
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Actual signed digit recurrence, subgroup negation and the paired minimal-residue obstruction imply reachability of every interior core point. -/
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Binomial.ShiftedBinomialCore

def Cong (m x y : ℤ) : Prop := ∃ q : ℤ, x - y = m*q

def Step (a b p z w : ℤ) : Prop :=
  ∃ s t : ℤ, 0 ≤ s ∧ 0 ≤ t ∧ s+t < p ∧ p*w=z+a*s+b*t

def Interior (a z : ℤ) : Prop := 0 < z ∧ z < a

def Closed (a b p : ℤ) (B : ℤ → Prop) : Prop :=
  ∀ z w, B z → Step a b p z w → B w

theorem cong_refl (m x : ℤ) : Cong m x x := ⟨0, by ring⟩

theorem cong_symm {m x y : ℤ} (h : Cong m x y) : Cong m y x := by
  obtain ⟨q,hq⟩ := h
  exact ⟨-q, by linear_combination -hq⟩

theorem cong_trans {m x y z : ℤ} (h : Cong m x y) (h' : Cong m y z) :
    Cong m x z := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨r,hr⟩ := h'
  exact ⟨q+r, by linear_combination hq+hr⟩

theorem cong_mul {m x y : ℤ} (c : ℤ) (h : Cong m x y) :
    Cong m (c*x) (c*y) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨c*q, by linear_combination c*hq⟩

theorem cong_cancel {m p x y u v : ℤ} (hbez : p*u+m*v=1)
    (h : Cong m (p*x) (p*y)) : Cong m x y := by
  obtain ⟨q,hq⟩ := h
  exact ⟨u*q+v*(x-y), by linear_combination u*hq - (x-y)*hbez⟩

theorem cong_interior_eq {a z w : ℤ} (hz : Interior a z) (hw : Interior a w)
    (h : Cong a z w) : z = w := by
  obtain ⟨q,hq⟩ := h
  rcases hz with ⟨hz0,hza⟩
  rcases hw with ⟨hw0,hwa⟩
  have ha : 0 < a := by omega
  by_cases h0 : q = 0
  · simp [h0] at hq
    omega
  · rcases lt_or_gt_of_ne h0 with hq0 | hq0
    · have hq1 : q ≤ -1 := by omega
      nlinarith
    · have hq1 : 1 ≤ q := by omega
      nlinarith

theorem no_interior_cong_zero {a z : ℤ} (hz : Interior a z) :
    ¬Cong a z 0 := by
  obtain ⟨hz0,hza⟩ := hz
  intro h
  obtain ⟨q,hq⟩ := h
  have ha : 0 < a := by omega
  have hq0 : 0 < q := by
    by_contra hc
    have hq1 : q ≤ 0 := by omega
    nlinarith
  have hq1 : 1 ≤ q := by omega
  nlinarith

theorem step_interior {a b p z w : ℤ} (hp : 1<p) (hb : 0<b) (hba:b<a)
    (hz : Interior a z) (h : Step a b p z w) : Interior a w := by
  obtain ⟨s,t,hs,ht,hst,he⟩ := h
  obtain ⟨hz0,hza⟩ := hz
  have ha : 0 < a := by omega
  have hst' : s+t ≤ p-1 := by omega
  constructor
  · by_contra hc
    have hw : w ≤ 0 := by omega
    nlinarith
  · by_contra hc
    have hw : a ≤ w := by omega
    nlinarith

theorem signed_digit_step {a b p x x' s r : ℤ}
    (hs:0≤s) (hr:0≤r) (hsr:s+r<p)
    (he:p*x'=x-(a-b)*s+b*r) :
    Step a b p (b-x) (b-x') := by
  refine ⟨s,p-1-s-r,hs,by omega,by omega,?_⟩
  linear_combination -he

theorem core_step_exists {a b p z t u v : ℤ}
    (hp : 1<p) (_ht : 0≤t) (_htp:t<p) (hbez:a*u+p*v=1) :
    ∃ s w : ℤ, 0≤s ∧ s<p ∧ p*w=z+a*s+b*t := by
  let q := -u*(z+b*t)
  let s := q%p
  have hs0 : 0≤s := Int.emod_nonneg _ (by omega)
  have hsp : s<p := Int.emod_lt_of_pos _ (by omega)
  refine ⟨s,v*(z+b*t)-a*(q/p),hs0,hsp,?_⟩
  have hq : s+p*(q/p)=q := Int.emod_add_mul_ediv q p
  dsimp [q] at hq ⊢
  linear_combination -a*hq + (z+b*t)*hbez

theorem step_full {a b p z u v : ℤ} (hp:1<p) (hbez:a*u+p*v=1) :
    ∃ w, Step a b p z w ∧ Cong a (p*w) z := by
  obtain ⟨s,w,hs,hsp,he⟩ := core_step_exists (z:=z) (b:=b) (t:=0) hp (by omega) (by omega) hbez
  refine ⟨w,⟨s,0,hs,by omega,by omega,he⟩,⟨s,?_⟩⟩
  linarith


theorem bad_full_iter {a b p u v z : ℤ} {B : ℤ→Prop}
    (hp:1<p) (hb:0<b) (hba:b<a) (hbez:a*u+p*v=1)
    (hcl:Closed a b p B) (hz:Interior a z) (hzB:B z) (n:ℕ) :
    ∃ w, Interior a w ∧ B w ∧ Cong a (p^n*w) z := by
  induction n with
  | zero => exact ⟨z,hz,hzB,by simpa using cong_refl a z⟩
  | succ n ih =>
    obtain ⟨w,hw,hwB,hwc⟩ := ih
    obtain ⟨y,hy,hyc⟩ := step_full (z:=w) (b:=b) hp hbez
    refine ⟨y,step_interior hp hb hba hw hy,hcl w y hwB hy,?_⟩
    have hh := cong_trans (cong_mul (p^n) hyc) hwc
    convert hh using 1; ring

theorem subgroup_symmetry {a b p u v z : ℤ} {B : ℤ→Prop}
    (hp:1<p) (hb:0<b) (hba:b<a) (hbez:a*u+p*v=1)
    (hcl:Closed a b p B) (hz:Interior a z) (hzB:B z)
    (n:ℕ) (hminus:Cong a (p^n) (-1)) : B (a-z) := by
  obtain ⟨w,hw,hwB,⟨q,hq⟩⟩ := bad_full_iter hp hb hba hbez hcl hz hzB n
  obtain ⟨r,hr⟩ := hminus
  have hza : Interior a (a-z) := by
    obtain ⟨h1,h2⟩:=hz
    exact ⟨by omega,by omega⟩
  have hc : Cong a w (a-z) := ⟨r*w-q-1, by linear_combination w*hr-hq⟩
  rw [←cong_interior_eq hw hza hc]
  exact hwB

def Marked (a b : ℤ) (B:ℤ→Prop) (k:ℕ) : Prop :=
  0<k ∧ (k:ℤ)<a ∧ ∃ z, Interior a z ∧ B z ∧ Cong a z (b*(k:ℤ))

theorem marked_exists {a b u v z : ℤ} {B:ℤ→Prop}
    (hbbez:b*u+a*v=1) (hz:Interior a z) (hzB:B z) :
    ∃ k:ℕ, Marked a b B k := by
  have ha : 0<a := lt_trans hz.1 hz.2
  let k := (u*z)%a
  have hk0 : 0≤k := Int.emod_nonneg _ (by omega)
  have hka : k<a := Int.emod_lt_of_pos _ ha
  have hq : k+a*(u*z/a)=u*z := Int.emod_add_mul_ediv _ _
  have hc : Cong a z (b*k) := ⟨v*z+b*(u*z/a),by linear_combination -b*hq-z*hbbez⟩
  have hkpos : 0<k := by
    by_contra hn
    have hkz:k=0:=by omega
    rw [hkz,mul_zero] at hc
    exact no_interior_cong_zero hz hc
  refine ⟨k.toNat,by omega,by omega,z,hz,hzB,?_⟩
  simpa [Int.toNat_of_nonneg hk0] using hc

theorem marked_smaller {a b : ℤ} {B:ℤ→Prop} {k:ℕ}
    (hmin:∀ j:ℕ, Marked a b B j → k≤j) {j z:ℤ}
    (hj:0<j) (hjk:j<(k:ℤ)) (hka:(k:ℤ)<a)
    (hz:Interior a z) (hzB:B z) (hc:Cong a z (b*j)) : False := by
  have hmark : Marked a b B j.toNat := by
    refine ⟨by omega,by omega,z,hz,hzB,?_⟩
    simpa [Int.toNat_of_nonneg (le_of_lt hj)] using hc
  have := hmin j.toNat hmark
  omega

theorem paired_digit_sum {a p u v z b s s' w w' t t':ℤ}
    (hp:1<p) (hbez:a*u+p*v=1)
    (hs:0≤s) (hsp:s<p) (hs':0≤s') (hsp':s'<p)
    (htt:t+t'=p)
    (he:p*w=z+a*s+b*t) (he':p*w'=a-z+a*s'+b*t') :
    s+s'=p-1 := by
  have H : p*(w+w'-b)=a*(s+s'+1) := by
    linear_combination he+he'+b*htt
  let q := u*(w+w'-b)+v*(s+s'+1)
  have Hq : s+s'+1=p*q := by
    dsimp [q]
    linear_combination -u*H-(s+s'+1)*hbez
  have hqpos:0<q:=by
    by_contra hn
    have hn':q≤0:=by omega
    nlinarith
  have hqle:q≤1:=by
    by_contra hn
    have hn':2≤q:=by omega
    nlinarith
  have hq1:q=1:=by omega
  rw [hq1,mul_one] at Hq
  omega

theorem no_symmetric_bad_interior {a b p u v ub vb : ℤ} {B : ℤ→Prop}
    (hp:1<p) (hb:0<b) (hba:b<a)
    (hbez:a*u+p*v=1) (hbbez:b*ub+a*vb=1)
    (hcl:Closed a b p B) (hgood:¬B b)
    (hsym:∀ z, Interior a z → B z → B (a-z)) :
    ∀ z, Interior a z → ¬B z := by
  intro z hz hzB
  classical
  have hex := marked_exists hbbez hz hzB
  let k := Nat.find hex
  have hk : Marked a b B k := Nat.find_spec hex
  have hmin : ∀ j, Marked a b B j → k≤j := by
    intro j hj
    exact Nat.find_min' hex hj
  obtain ⟨hkpos,hka,z,hzi,hzB,hzc⟩ := hk
  have hkb:1<k := by
    by_contra hn
    have hk1:k=1:=by omega
    rw [hk1] at hzc
    simp at hzc
    have hbI : Interior a b := ⟨hb,hba⟩
    have hzb := cong_interior_eq hzi hbI hzc
    exact hgood (hzb ▸ hzB)
  let r := (k:ℤ)%p
  let q := (k:ℤ)/p
  have hr0:0≤r:=Int.emod_nonneg _ (by omega)
  have hrp:r<p:=Int.emod_lt_of_pos _ (by omega)
  have hqk:r+p*q=(k:ℤ):=Int.emod_add_mul_ediv _ _
  have hq0:0≤q:=by
    by_contra hn
    have hn':q≤(-1:ℤ):=by omega
    nlinarith
  have hqsm:q<(k:ℤ):=by
    have hkp:0<(k:ℤ):=by omega
    by_contra hn
    have hn':(k:ℤ)≤q:=by omega
    nlinarith
  have hrpos:0<r:=by
    by_contra hn
    have hrz:r=0:=by omega
    have hqpos:0<q:=by
      by_contra hnq
      have hqz:q=0:=by omega
      simp [hrz,hqz] at hqk
      omega
    obtain ⟨w,hw,hcw⟩ := step_full (z:=z) (b:=b) hp hbez
    have hwI:=step_interior hp hb hba hzi hw
    have hwB:=hcl z w hzB hw
    have h1:=cong_trans hcw hzc
    have heq:b*(k:ℤ)=p*(b*q):=by linear_combination -b*hqk+b*hrz
    rw [heq] at h1
    exact marked_smaller hmin hqpos hqsm hka hwI hwB (cong_cancel (u:=v) (v:=u) (by linarith [hbez]) h1)
  have hznegI:Interior a (a-z):= by
    obtain ⟨h1,h2⟩:=hzi
    exact ⟨by omega,by omega⟩
  have hznegB := hsym z hzi hzB
  obtain ⟨s,w,hs,hsp,he⟩ := core_step_exists (z:=z) (b:=b) (t:=p-r) hp (by omega) (by omega) hbez
  obtain ⟨s',w',hs',hsp',he'⟩ := core_step_exists (z:=a-z) (b:=b) (t:=r) hp hr0 hrp hbez
  have hss := paired_digit_sum hp hbez hs hsp hs' hsp' (by ring : p-r+r=p) he he'
  obtain ⟨c,hc⟩ := hzc
  have hbez' : p*v+a*u=1 := by linarith
  by_cases hf:s+(p-r)<p
  · have step : Step a b p z w := ⟨s,p-r,hs,by omega,hf,he⟩
    have hwI:=step_interior hp hb hba hzi step
    have hwB:=hcl z w hzB step
    have hc' : Cong a (p*w) (p*(b*(q+1))) := ⟨s+c,by linear_combination he+hc-b*hqk⟩
    have hpos:0<q+1:=by omega
    have hsm:q+1<(k:ℤ):=by
      by_contra hn
      have hn':(k:ℤ)≤q+1:=by omega
      have hq1:1≤q:=by omega
      nlinarith
    exact marked_smaller hmin hpos hsm hka hwI hwB (cong_cancel hbez' hc')
  · have hf':s'+r<p:=by omega
    have step : Step a b p (a-z) w' := ⟨s',r,hs',hr0,hf',he'⟩
    have hwI:=step_interior hp hb hba hznegI step
    have hwB:=hcl (a-z) w' hznegB step
    have hc' : Cong a (p*w') (p*(b*(-q))) := ⟨s'+1-c,by linear_combination he'-hc+b*hqk⟩
    have hcw := cong_cancel hbez' hc'
    have hqpos:0<q:=by
      by_contra hn
      have hqz:q=0:=by omega
      rw [hqz,neg_zero,mul_zero] at hcw
      exact no_interior_cong_zero hwI hcw
    have hnI:Interior a (a-w'):=by
      obtain ⟨h1,h2⟩:=hwI
      exact ⟨by omega,by omega⟩
    obtain ⟨cc,hcc⟩:=hcw
    have hnC:Cong a (a-w') (b*q):=⟨1-cc,by linear_combination -hcc⟩
    exact marked_smaller hmin hqpos hqsm hka hnI (hsym w' hwI hwB) hnC

theorem subgroup_no_bad_interior {a b p u v ub vb : ℤ} {B:ℤ→Prop}
    (hp:1<p) (hb:0<b) (hba:b<a) (hbez:a*u+p*v=1)
    (hbbez:b*ub+a*vb=1) (hcl:Closed a b p B) (hgood:¬B b)
    (n:ℕ) (hminus:Cong a (p^n) (-1)) :
    ∀ z, Interior a z → ¬B z := by
  exact no_symmetric_bad_interior hp hb hba hbez hbbez hcl hgood
    (fun z hz hzB=>subgroup_symmetry hp hb hba hbez hcl hz hzB n hminus)


inductive Reach (a b p : ℤ) : ℤ→Prop
  | target : Reach a b p b
  | prepend {z w : ℤ} : Step a b p z w → Reach a b p w → Reach a b p z

inductive SignedRep (a b p : ℤ) : ℤ→Prop
  | zero : SignedRep a b p 0
  | digit {x s r:ℤ} : SignedRep a b p x → 0≤s → 0≤r → s+r<p →
      SignedRep a b p (p*x+(a-b)*s-b*r)

theorem reach_bad_closed (a b p : ℤ) :
    Closed a b p (fun z=>¬Reach a b p z) := by
  intro z w hz he hw
  exact hz (Reach.prepend he hw)

theorem signedRep_reach {a b p x : ℤ} (h:SignedRep a b p x) :
    Reach a b p (b-x) := by
  induction h with
  | zero => simpa using (Reach.target : Reach a b p b)
  | @digit x s r hx hs hr hsr ih =>
    apply Reach.prepend _ ih
    apply signed_digit_step hs hr hsr
    ring

theorem reach_signedRep {a b p z : ℤ} (h:Reach a b p z) :
    SignedRep a b p (b-z) := by
  induction h with
  | target => simpa using (SignedRep.zero : SignedRep a b p 0)
  | @prepend z w he hw ih =>
    obtain ⟨s,t,hs,ht,hst,he⟩ := he
    have h := SignedRep.digit (s:=s) (r:=p-1-s-t) ih hs (by omega) (by omega)
    convert h using 1
    linear_combination he

theorem signedRep_iff_reach {a b p x : ℤ} :
    SignedRep a b p x ↔ Reach a b p (b-x) := by
  constructor
  · exact signedRep_reach
  · intro h
    have h' := reach_signedRep h
    convert h' using 1
    ring

theorem subgroup_reach_interior {a b p u v ub vb : ℤ}
    (hp:1<p) (hb:0<b) (hba:b<a) (hbez:a*u+p*v=1)
    (hbbez:b*ub+a*vb=1) (n:ℕ) (hminus:Cong a (p^n) (-1)) :
    ∀ z, Interior a z → Reach a b p z := by
  intro z hz
  classical
  by_contra h
  exact subgroup_no_bad_interior hp hb hba hbez hbbez
    (reach_bad_closed a b p) (by simp [Reach.target]) n hminus z hz h

theorem subgroup_signedRep_interior {a b p u v ub vb x : ℤ}
    (hp:1<p) (hb:0<b) (hba:b<a) (hbez:a*u+p*v=1)
    (hbbez:b*ub+a*vb=1) (n:ℕ) (hminus:Cong a (p^n) (-1))
    (hlo:b-a<x) (hhi:x<b) :
    SignedRep a b p x := by
  apply signedRep_iff_reach.mpr
  exact subgroup_reach_interior hp hb hba hbez hbbez n hminus _ ⟨by omega,by omega⟩

theorem subgroup_signedRep_interior_gcd {a b p x : ℤ}
    (hp:1<p) (hb:0<b) (hba:b<a)
    (hag:a.gcd p=1) (hbg:b.gcd a=1)
    (n:ℕ) (hminus:Cong a (p^n) (-1))
    (hlo:b-a<x) (hhi:x<b) :
    SignedRep a b p x := by
  have h1 := Int.gcd_eq_gcd_ab a p
  have h2 := Int.gcd_eq_gcd_ab b a
  rw [hag] at h1
  rw [hbg] at h2
  exact subgroup_signedRep_interior hp hb hba (by exact h1.symm) (by exact h2.symm)
    n hminus hlo hhi

end D5.S3.Arith.Binomial.ShiftedBinomialCore
