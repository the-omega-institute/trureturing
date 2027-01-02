/- GID: D5/S3/Arith/Binomial/ShiftedBinomialKummer
   generality: G
   mirror-B: D5/B/S3/Arith/Binomial/ShiftedBinomialKummer
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Actual Kummer binomial nondivisibility, signed digit pair and shift normalization, unbounded block padding, exact global boundary and exterior closure under subgroup negation. -/
import D5.S3.Arith.Binomial.ShiftedBinomialCore
import D5.S3.Arith.Binomial.ShiftedBinomialMersenne
import Mathlib.NumberTheory.Padics.PadicVal.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Binomial.ShiftedBinomialKummer
open D5.S3.Arith.Binomial.ShiftedBinomialCore

def CarryFree (p K R:ℕ) : Prop := ∀ i:ℕ, 0<i → K%p^i+R%p^i<p^i

theorem carryFree_iff_nondiv {p K R:ℕ} [Fact p.Prime] :
    CarryFree p K R ↔ ¬p ∣ (K+R).choose K := by
  have hnz: (K+R).choose K ≠ 0 := Nat.choose_ne_zero (by omega)
  have hp:1<p:=(Fact.out : p.Prime).one_lt
  rw [dvd_iff_padicValNat_ne_zero hnz,not_not]
  constructor
  · intro hc
    rw [Nat.add_comm K R,padicValNat_choose' (p:=p) (n:=R) (k:=K) (b:=Nat.log p (R+K)+1) (by omega)]
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [Finset.mem_filter,Finset.mem_Ico,Finset.notMem_empty,iff_false]
    intro hi
    have hh:=hc i (by omega)
    omega
  · intro hv i hi
    let d:=max (Nat.log p (R+K)+1) (i+1)
    have hd:Nat.log p (R+K)<d:=by dsimp [d];omega
    have he:=padicValNat_choose' (p:=p) (n:=R) (k:=K) (b:=d) hd
    rw [Nat.add_comm R K,hv] at he
    by_contra hn
    have hmem:i∈(Finset.Ico 1 d).filter (fun i=>p^i≤K%p^i+R%p^i):=by
      simp only [Finset.mem_filter,Finset.mem_Ico]
      exact ⟨⟨by omega,by dsimp [d];omega⟩,by omega⟩
    have hpos:=Finset.card_pos.mpr ⟨i,hmem⟩
    omega

theorem digit_prefix_mod {p K s i:ℕ} (hp:1<p) (hs:s<p) :
    (p*K+s)%p^(i+1)=p*(K%p^i)+s := by
  have hpow:0<p^i:=pow_pos (by omega) _
  have hmod:K%p^i<p^i:=Nat.mod_lt _ hpow
  have hbound:p*(K%p^i)+s<p^(i+1):=by
    rw [pow_succ]
    nlinarith
  have hsplit:K%p^i+p^i*(K/p^i)=K:=Nat.mod_add_div _ _
  have he:p*K+s=(p*(K%p^i)+s)+p^(i+1)*(K/p^i):=calc
    p*K+s = p*(K%p^i+p^i*(K/p^i))+s := by rw [hsplit]
    _ = _ := by rw [pow_succ];ring
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hbound]

theorem carryFree_cons {p K R s t:ℕ} (hp:1<p) (hst:s+t<p)
    (h:CarryFree p K R) : CarryFree p (p*K+s) (p*R+t) := by
  intro i hi
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [digit_prefix_mod hp (by omega : s<p),digit_prefix_mod hp (by omega : t<p)]
  cases j with
  | zero => simpa [Nat.mod_one] using hst
  | succ j =>
    have hh:=h (j+1) (by omega)
    rw [show p^((j+1).succ)=p^(j+1)*p by rfl]
    nlinarith

theorem carryFree_uncons {p K R s t:ℕ} (hp:1<p) (hs:s<p) (ht:t<p)
    (h:CarryFree p (p*K+s) (p*R+t)) : s+t<p∧CarryFree p K R := by
  constructor
  · have h1:=h 1 (by omega)
    rw [show (1:ℕ)=0+1 by omega,digit_prefix_mod hp hs,digit_prefix_mod hp ht] at h1
    simpa [Nat.mod_one] using h1
  · intro i hi
    have hh:=h (i+1) (by omega)
    rw [digit_prefix_mod hp hs,digit_prefix_mod hp ht,pow_succ] at hh
    nlinarith

theorem signedRep_has_pair {p:ℕ} {a b x:ℤ} (hp:1<p) (h:SignedRep a b (p:ℤ) x) :
    ∃ K R:ℕ, CarryFree p K R ∧ x=(a-b)*(K:ℤ)-b*(R:ℤ) := by
  induction h with
  | zero =>
    refine ⟨0,0,?_ ,by ring⟩
    intro i hi
    simp [pow_pos (by omega : 0<p) i]
  | @digit x s t hx hs ht hst ih =>
    obtain ⟨K,R,hcf,he⟩:=ih
    have hstN:s.toNat+t.toNat<p:=by omega
    refine ⟨p*K+s.toNat,p*R+t.toNat,carryFree_cons hp hstN hcf,?_⟩
    rw [he]
    push_cast
    rw [Int.toNat_of_nonneg hs,Int.toNat_of_nonneg ht]
    ring

theorem carryFree_pair_signedRep {p:ℕ} {a b:ℤ} (hp:1<p) (K R:ℕ)
    (h:CarryFree p K R) : SignedRep a b (p:ℤ) ((a-b)*(K:ℤ)-b*(R:ℤ)) := by
  by_cases hz:K=0∧R=0
  · rcases hz with ⟨rfl,rfl⟩
    simpa using (SignedRep.zero : SignedRep a b (p:ℤ) 0)
  · let k:=K/p
    let r:=R/p
    let s:=K%p
    let t:=R%p
    have hs:s<p:=Nat.mod_lt _ (by omega)
    have ht:t<p:=Nat.mod_lt _ (by omega)
    have hK:p*k+s=K:=Nat.div_add_mod _ _
    have hR:p*r+t=R:=Nat.div_add_mod _ _
    have h':CarryFree p (p*k+s) (p*r+t):=by rw [hK,hR];exact h
    obtain ⟨hst,hcf⟩:=carryFree_uncons hp hs ht h'
    have ih:=carryFree_pair_signedRep (a:=a) (b:=b) hp k r hcf
    have hsd:SignedRep a b (p:ℤ) ((p:ℤ)*((a-b)*(k:ℤ)-b*(r:ℤ))+(a-b)*(s:ℤ)-b*(t:ℤ)):=
      SignedRep.digit ih (by omega) (by omega) (by omega)
    rw [←hK,←hR]
    push_cast
    convert hsd using 1
    ring
termination_by K+R
decreasing_by
  have hk: k≤K:=Nat.div_le_self _ _
  have hr:r≤R:=Nat.div_le_self _ _
  rcases (show 0<K∨0<R by omega) with hKpos|hRpos
  · have hklt:k<K:=Nat.div_lt_self hKpos hp
    omega
  · have hrlt:r<R:=Nat.div_lt_self hRpos hp
    omega

theorem signedRep_iff_actual_choose {p:ℕ} {a b x:ℤ} [Fact p.Prime] :
    SignedRep a b (p:ℤ) x ↔
      ∃ K R:ℕ, ¬p∣(K+R).choose K ∧ x=(a-b)*(K:ℤ)-b*(R:ℤ) := by
  have hp:1<p:=(Fact.out : p.Prime).one_lt
  constructor
  · intro h
    obtain ⟨K,R,hcf,he⟩:=signedRep_has_pair hp h
    exact ⟨K,R,carryFree_iff_nondiv.mp hcf,he⟩
  · rintro ⟨K,R,hnd,he⟩
    rw [he]
    exact carryFree_pair_signedRep hp K R (carryFree_iff_nondiv.mpr hnd)


def ShiftNonzero (a b c d : ℤ) (p:ℕ) (n:ℤ) : Prop :=
  ∃ K R:ℕ, (K:ℤ)=b*n+d ∧ (R:ℤ)=(a-b)*n+c-d ∧ ¬p∣(K+R).choose K

theorem signedRep_iff_shift_integer {p:ℕ} {a b c d:ℤ} [Fact p.Prime]
    (hab:a.gcd b=1) :
    SignedRep a b (p:ℤ) (a*d-b*c) ↔ ∃ n:ℤ, ShiftNonzero a b c d p n := by
  constructor
  · intro h
    obtain ⟨K,R,hnd,he⟩:=signedRep_iff_actual_choose.mp h
    have hbez:=Int.gcd_eq_gcd_ab a b
    rw [hab] at hbez
    have hbez' : a*a.gcdA b+b*a.gcdB b=1:=by simpa using hbez.symm
    let n:=a.gcdA b*((K:ℤ)+R-c)+a.gcdB b*((K:ℤ)-d)
    have hd:a*((K:ℤ)-d)=b*((K:ℤ)+R-c):=by linear_combination -he
    have hk:(K:ℤ)=b*n+d:=by
      dsimp [n]
      linear_combination a.gcdA b*hd-((K:ℤ)-d)*hbez'
    have hs:(K:ℤ)+R=a*n+c:=by
      dsimp [n]
      linear_combination -a.gcdB b*hd-((K:ℤ)+R-c)*hbez'
    exact ⟨n,K,R,hk,by linarith,hnd⟩
  · rintro ⟨n,K,R,hK,hR,hnd⟩
    apply signedRep_iff_actual_choose.mpr
    exact ⟨K,R,hnd,by linear_combination -(a-b)*hK+b*hR⟩

theorem append_prefix_mod {p K U h i:ℕ} (hp:1<p) (hK:K<p^h) :
    (K+p^h*U)%p^(h+i)=K+p^h*(U%p^i) := by
  have hpi:0<p^i:=pow_pos (by omega) _
  have hrem:U%p^i<p^i:=Nat.mod_lt _ hpi
  have hbound:K+p^h*(U%p^i)<p^(h+i):=by
    rw [pow_add]
    nlinarith
  have hsplit:U%p^i+p^i*(U/p^i)=U:=Nat.mod_add_div _ _
  have he:K+p^h*U=(K+p^h*(U%p^i))+p^(h+i)*(U/p^i):=calc
    K+p^h*U=K+p^h*(U%p^i+p^i*(U/p^i)):=by rw [hsplit]
    _=_:=by rw [pow_add];ring
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hbound]

theorem carryFree_append {p K R U V h:ℕ} (hp:1<p) (hKR:K+R<p^h)
    (h1:CarryFree p K R) (h2:CarryFree p U V) :
    CarryFree p (K+p^h*U) (R+p^h*V) := by
  intro i hi
  by_cases hle:i≤h
  · obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hle
    rw [hj,pow_add]
    have heK:K+(p^i*p^j)*U=K+p^i*(p^j*U):=by ring
    have heR:R+(p^i*p^j)*V=R+p^i*(p^j*V):=by ring
    rw [heK,heR,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
    exact h1 i hi
  · have hgt:h<i:=by omega
    obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (by omega : h≤i)
    have hjpos:0<j:=by omega
    rw [hj,append_prefix_mod hp (by omega : K<p^h),append_prefix_mod hp (by omega : R<p^h),pow_add]
    have hh:=h2 j hjpos
    nlinarith

theorem allones_carryFree {p K R h:ℕ} (hp:1<p) (hKR:K+R+1=p^h) :
    CarryFree p K R := by
  intro i hi
  by_cases hle:i≤h
  · obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hle
    have hpos:0<p^i:=pow_pos (by omega) _
    have hk:K%p^i<p^i:=Nat.mod_lt _ hpos
    have hr:R%p^i<p^i:=Nat.mod_lt _ hpos
    have he : (K%p^i+R%p^i+1)%p^i=0:=by
      rw [Nat.add_mod (K%p^i+R%p^i) 1,←Nat.add_mod K R,←Nat.add_mod, hKR,hj,pow_add]
      simp
    have hlt : K%p^i+R%p^i+1 < 2*p^i:=by omega
    have hnz : 0<K%p^i+R%p^i+1:=Nat.zero_lt_succ _
    have hd := Nat.mod_add_div (K%p^i+R%p^i+1) (p^i)
    rw [he,zero_add] at hd
    have hq : (K%p^i+R%p^i+1)/p^i=1:=by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h0|h2
      · have hq0:(K%p^i+R%p^i+1)/p^i=0:=Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h0)
        rw [hq0,mul_zero] at hd
        exact (Nat.ne_of_gt hnz hd.symm)
      · have hq2:2≤(K%p^i+R%p^i+1)/p^i:=by omega
        nlinarith
    rw [hq,mul_one] at hd
    omega
  · have hh:h≤i:=by omega
    have hp_le:p^h≤p^i:=Nat.pow_le_pow_right (by omega) hh
    rw [Nat.mod_eq_of_lt (by omega : K<p^i),Nat.mod_eq_of_lt (by omega : R<p^i)]
    omega

theorem shift_pad {p:ℕ} {a b c d n:ℤ} [Fact p.Prime] {q U V:ℕ}
    (hU:(U:ℤ)=b*q) (hV:(V:ℤ)=(a-b)*q)
    (hcf:CarryFree p U V) (h:ShiftNonzero a b c d p n) (N:ℤ)
    (hq:0<q) :
    ∃ n':ℤ, N≤n'∧ShiftNonzero a b c d p n' := by
  obtain ⟨K,R,hK,hR,hnd⟩:=h
  have hp:1<p:=(Fact.out : p.Prime).one_lt
  let h := Nat.log p (K+R)+(N-n).toNat+1
  have hhlog:Nat.log p (K+R)<h:=by dsimp [h];omega
  have hhpow:K+R<p^h:=Nat.lt_pow_of_log_lt hp hhlog
  have hNpow:(N-n).toNat≤p^h:=by
    have hhN:(N-n).toNat≤h:=by dsimp [h];omega
    have hpow:h≤p^h:=by
      induction h using Nat.strong_induction_on with
      | h h ih =>
        cases h with
        | zero => simp
        | succ h =>
          have hh:=ih h (by omega)
          rw [pow_succ]
          have hpos:0<p^h:=pow_pos (by omega) _
          nlinarith
    exact le_trans hhN hpow
  let n':ℤ:=n+(q:ℤ)*((p^h:ℕ):ℤ)
  have hn':N≤n':=by
    have hq1:1≤(q:ℤ):=by omega
    have hp1:0≤((p^h:ℕ):ℤ):=by omega
    have hdiff:N-n≤((p^h:ℕ):ℤ):=by
      by_cases hnon:0≤N-n
      · have hcast:((N-n).toNat:ℤ)≤((p^h:ℕ):ℤ):=by exact_mod_cast hNpow
        rw [Int.toNat_of_nonneg hnon] at hcast
        exact hcast
      · omega
    have hmul:((p^h:ℕ):ℤ)≤(q:ℤ)*((p^h:ℕ):ℤ):=by
      simpa using (mul_le_mul_of_nonneg_right hq1 hp1)
    exact le_trans (by omega : N≤n+((p^h:ℕ):ℤ)) (by simpa [n',add_comm] using (add_le_add_left hmul n))
  refine ⟨n',hn',K+p^h*U,R+p^h*V,?_ ,?_ ,carryFree_iff_nondiv.mp (carryFree_append hp hhpow (carryFree_iff_nondiv.mpr hnd) hcf)⟩
  · dsimp [n']
    rw [hK,hU]
    ring
  · dsimp [n']
    rw [hR,hV]
    ring


theorem positive_period_padding {p:ℕ} {a b:ℤ} (hp:1<p) (hb:0<b) (hba:b<a)
    (L:ℕ) (hL:0<L) (hperiod:Cong a ((p:ℤ)^L) 1) :
    ∃ q U V:ℕ, 0<q∧(U:ℤ)=b*q∧(V:ℤ)=(a-b)*q∧CarryFree p U V := by
  obtain ⟨r,hr⟩:=hperiod
  have hpL:1<(p:ℤ)^L:=one_lt_pow₀ (by omega) (by omega)
  have ha:0<a:=by omega
  have hrpos:0<r:=by
    by_contra hn
    have hr0:r≤0:=by omega
    nlinarith
  let q:=r.toNat
  have hq:0<q:=by omega
  let U:ℕ:=(b*(q:ℤ)).toNat
  let V:ℕ:=((a-b)*(q:ℤ)).toNat
  have hU:(U:ℤ)=b*q:=Int.toNat_of_nonneg (by positivity)
  have hV:(V:ℤ)=(a-b)*q:=Int.toNat_of_nonneg (by
    have hab:0<a-b:=by omega
    positivity)
  have hsum:U+V+1=p^L:=by
    have he:(U:ℤ)+(V:ℤ)+1=(p:ℤ)^L:=by
      rw [hU,hV]
      have hqr:(q:ℤ)=r:=Int.toNat_of_nonneg (le_of_lt hrpos)
      rw [hqr]
      linear_combination -hr
    exact_mod_cast he
  exact ⟨q,U,V,hq,hU,hV,allones_carryFree hp hsum⟩

theorem minus_one_positive_period {a p:ℤ} {L:ℕ} (h:Cong a (p^L) (-1)) :
    Cong a (p^(L+L)) 1 := by
  obtain ⟨r,hr⟩:=h
  refine ⟨r*(p^L-1),?_⟩
  rw [pow_add]
  linear_combination (p^L-1)*hr

theorem signedRep_iff_unbounded_shift {p:ℕ} {a b c d:ℤ} [Fact p.Prime]
    (hb:0<b) (hba:b<a) (hab:a.gcd b=1)
    (L:ℕ) (hL:0<L) (hperiod:Cong a ((p:ℤ)^L) 1) :
    SignedRep a b (p:ℤ) (a*d-b*c) ↔
      ∀ N:ℤ, ∃ n:ℤ, N≤n∧ShiftNonzero a b c d p n := by
  have hp:1<p:=(Fact.out : p.Prime).one_lt
  constructor
  · intro h N
    obtain ⟨n,hn⟩:=signedRep_iff_shift_integer hab |>.mp h
    obtain ⟨q,U,V,hq,hU,hV,hcf⟩:=positive_period_padding hp hb hba L hL hperiod
    exact shift_pad hU hV hcf hn N hq
  · intro h
    obtain ⟨n,_,hn⟩:=h 0
    exact (signedRep_iff_shift_integer hab).mpr ⟨n,hn⟩

theorem shiftNonzero_iff_actual {p:ℕ} {a b c d n:ℤ}
    (hK:0≤b*n+d) (hR:0≤(a-b)*n+c-d) :
    ShiftNonzero a b c d p n ↔ ¬p∣((a*n+c).toNat).choose ((b*n+d).toNat) := by
  have htop:0≤a*n+c:=by nlinarith
  have hsum: (b*n+d).toNat+((a-b)*n+c-d).toNat=(a*n+c).toNat:=by
    have heq:((b*n+d).toNat:ℤ)+(((a-b)*n+c-d).toNat:ℤ)=((a*n+c).toNat:ℤ):=by
      rw [Int.toNat_of_nonneg hK,Int.toNat_of_nonneg hR,Int.toNat_of_nonneg htop]
      ring
    exact_mod_cast heq
  constructor
  · rintro ⟨K,R,hk,hr,hnd⟩
    have heK:K=(b*n+d).toNat:=by omega
    have heR:R=((a-b)*n+c-d).toNat:=by omega
    rw [heK,heR,hsum] at hnd
    exact hnd
  · intro h
    refine ⟨(b*n+d).toNat,((a-b)*n+c-d).toNat,Int.toNat_of_nonneg hK,Int.toNat_of_nonneg hR,?_⟩
    simpa [hsum] using h

theorem subgroup_interior_unbounded_actual_shift {p:ℕ} {a b c d:ℤ} [Fact p.Prime]
    (hb:0<b) (hba:b<a) (hab:a.gcd b=1) (hap:a.gcd (p:ℤ)=1)
    (L:ℕ) (hL:0<L) (hminus:Cong a ((p:ℤ)^L) (-1))
    (hlo:b-a<a*d-b*c) (hhi:a*d-b*c<b) :
    ∀ N:ℤ, ∃ n:ℤ, N≤n∧0≤b*n+d∧0≤(a-b)*n+c-d∧
      ¬p∣((a*n+c).toNat).choose ((b*n+d).toNat) := by
  have hp:1<(p:ℤ):=by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hbg:b.gcd a=1:=by simpa [Int.gcd_comm] using hab
  have hrep:=subgroup_signedRep_interior_gcd hp hb hba hap hbg L hminus hlo hhi
  have hperiod:=minus_one_positive_period hminus
  intro N
  obtain ⟨n,hn,hnz⟩:=(signedRep_iff_unbounded_shift hb hba hab (L+L) (by omega) hperiod).mp hrep N
  obtain ⟨K,R,hK,hR,hnd⟩:=hnz
  have hk:0≤b*n+d:=by omega
  have hr:0≤(a-b)*n+c-d:=by omega
  exact ⟨n,hn,hk,hr,(shiftNonzero_iff_actual hk hr).mp ⟨K,R,hK,hR,hnd⟩⟩

end D5.S3.Arith.Binomial.ShiftedBinomialKummer


namespace D5.S3.Arith.Binomial.ShiftedBinomialKummer
open D5.S3.Arith.Binomial.ShiftedBinomialCore

theorem step_reflect {a b p z w:ℤ} (h:Step a b p z w) :
    Step a (a-b) p (a-z) (a-w) := by
  obtain ⟨s,t,hs,ht,hst,he⟩:=h
  exact ⟨p-1-s-t,t,by omega,ht,by omega,by linear_combination -he⟩

theorem reach_reflect {a b p z:ℤ} (h:Reach a b p z) :
    Reach a (a-b) p (a-z) := by
  induction h with
  | target => exact Reach.target
  | prepend he hw ih => exact Reach.prepend (step_reflect he) ih

theorem step_zero_loop {a b p u v w:ℤ} (hp:1<p) (hbez:a*u+p*v=1)
    (hd:p∣a-b) (h:Step a b p 0 w) : w=0 := by
  obtain ⟨r,hr⟩:=hd
  obtain ⟨s,t,hs,ht,hst,he⟩:=h
  have hsum:p*(w+r*t)=a*(s+t):=by linear_combination he-t*hr
  let q:=u*(w+r*t)+v*(s+t)
  have hq:s+t=p*q:=by dsimp [q];linear_combination -u*hsum-(s+t)*hbez
  have hq0:0≤q:=by
    by_contra hn
    have hn':q≤(-1:ℤ):=by omega
    nlinarith
  have hq1:q=0:=by
    by_contra hn
    have hn':1≤q:=by omega
    nlinarith
  rw [hq1,mul_zero] at hq
  have hs0:s=0:=by omega
  have ht0:t=0:=by omega
  rw [hs0,ht0] at he
  nlinarith

theorem reach_ne_zero_of_dvd {a b p u v z:ℤ} (hp:1<p) (hb:0<b)
    (hbez:a*u+p*v=1) (hd:p∣a-b) (h:Reach a b p z) : z≠0 := by
  induction h with
  | target => exact ne_of_gt hb
  | @prepend z w he hw ih =>
    intro hz
    subst z
    exact ih (step_zero_loop hp hbez hd he)

theorem reach_ne_upper_of_dvd {a b p u v z:ℤ} (hp:1<p) (hba:b<a)
    (hbez:a*u+p*v=1) (hd:p∣b) (h:Reach a b p z) : z≠a := by
  intro hz
  have hd':p∣a-(a-b):=by
    convert hd using 1
    ring
  have hn:=reach_ne_zero_of_dvd hp (by omega : 0<a-b) hbez hd' (reach_reflect h)
  exact hn (by omega)

theorem endpoint_zero_good {a b p u v ub vb:ℤ} (hp:1<p) (hb:0<b) (hba:b<a)
    (hbez:a*u+p*v=1) (hbbez:b*ub+a*vb=1)
    (L:ℕ) (hminus:Cong a (p^L) (-1))
    (hd:¬p∣a-b) : Reach a b p 0 := by
  obtain ⟨s,w,hs,hsp,he⟩:=core_step_exists (z:=0) (b:=b) (t:=1) hp (by omega) (by omega) hbez
  have hst:s+1<p:=by
    by_contra hn
    have hs1:s=p-1:=by omega
    apply hd
    refine ⟨a-w,?_⟩
    rw [hs1] at he
    linear_combination he
  have hwI:Interior a w:=by
    have ha:0<a:=by omega
    have hsle:s≤p-2:=by omega
    constructor
    · by_contra hn
      have hw0:w≤0:=by omega
      nlinarith
    · by_contra hn
      have hw1:a≤w:=by omega
      nlinarith
  exact Reach.prepend ⟨s,1,hs,by omega,hst,he⟩
    (subgroup_reach_interior hp hb hba hbez hbbez L hminus w hwI)

theorem endpoint_upper_good {a b p u v ub vb:ℤ} (hp:1<p) (hb:0<b) (hba:b<a)
    (hbez:a*u+p*v=1) (hbbez:b*ub+a*vb=1)
    (L:ℕ) (hminus:Cong a (p^L) (-1))
    (hd:¬p∣b) : Reach a b p a := by
  have hbbez':(a-b)*(-ub)+a*(vb+ub)=1:=by linear_combination hbbez
  have hd':¬p∣a-(a-b):=by
    convert hd using 1
    ring
  have h:=endpoint_zero_good hp (by omega : 0<a-b) (by omega : a-b<a)
    hbez hbbez' L hminus hd'
  have hr:=reach_reflect h
  convert hr using 1 <;> ring

theorem step_avoid_zero {a b p u v z:ℤ} (hp:1<p) (hba:b<a)
    (hbez:a*u+p*v=1) (hd:p∣a-b) (hz:z≠0) :
    ∃ w, Step a b p z w∧w≠0 := by
  obtain ⟨s,w,hs,hsp,he⟩:=core_step_exists (z:=z) (b:=b) (t:=0) hp (by omega) (by omega) hbez
  by_cases hw:w=0
  · obtain ⟨q,hq⟩:=hd
    have hspos:0<s:=by
      by_contra hn
      have hs0:s=0:=by omega
      rw [hs0,hw] at he
      exact hz (by simpa using he.symm)
    have hqpos:0<q:=by
      by_contra hn
      have hq0:q≤0:=by omega
      nlinarith
    refine ⟨-q,⟨s-1,1,by omega,by omega,by omega,?_⟩,by omega⟩
    rw [hw] at he
    linear_combination he+hq
  · exact ⟨w,⟨s,0,hs,by omega,by omega,he⟩,hw⟩

theorem step_avoid_upper {a b p u v z:ℤ} (hp:1<p) (hb:0<b)
    (hbez:a*u+p*v=1) (hd:p∣b) (hz:z≠a) :
    ∃ w, Step a b p z w∧w≠a := by
  have hd':p∣a-(a-b):=by convert hd using 1;ring
  obtain ⟨w,he,hw⟩:=step_avoid_zero hp (by omega : a-b<a) hbez hd' (by omega : a-z≠0)
  have hr:=step_reflect he
  refine ⟨a-w,?_ ,by omega⟩
  convert hr using 1 <;> ring

theorem not_dvd_upper {a p u v:ℤ} (hp:1<p) (hbez:a*u+p*v=1) :
    ¬p∣a := by
  rintro ⟨q,hq⟩
  have hq1:p*(q*u+v)=1:=by linear_combination hbez-u*hq
  by_cases hnon:0<q*u+v
  · have h1:1≤q*u+v:=by omega
    nlinarith
  · have h0:q*u+v≤0:=by omega
    nlinarith

def Allowed (a b p z:ℤ) : Prop :=
  (z=0→¬p∣a-b) ∧ (z=a→¬p∣b)

theorem allowed_successor {a b p u v z:ℤ} (hp:1<p) (hb:0<b) (hba:b<a)
    (hbez:a*u+p*v=1) (hz:Allowed a b p z) :
    ∃ w, Step a b p z w ∧ Allowed a b p w := by
  have hnd:=not_dvd_upper hp hbez
  by_cases hd:p∣a-b
  · have hndb:¬p∣b:=by
      intro hdb
      apply hnd
      have hh:=dvd_add hd hdb
      convert hh using 1
      ring
    have hz0:z≠0:=fun he=>hz.1 he hd
    obtain ⟨w,he,hw⟩:=step_avoid_zero hp hba hbez hd hz0
    exact ⟨w,he,fun h=>False.elim (hw h),fun _=>hndb⟩
  · by_cases hdb:p∣b
    · have hza:z≠a:=fun he=>hz.2 he hdb
      obtain ⟨w,he,hw⟩:=step_avoid_upper hp hb hbez hdb hza
      exact ⟨w,he,fun _=>hd,fun h=>False.elim (hw h)⟩
    · obtain ⟨w,he,_⟩:=step_full (z:=z) (b:=b) hp hbez
      exact ⟨w,he,fun _=>hd,fun _=>hdb⟩

def distance (a z:ℤ) : ℕ := (max (-z) (z-a)).toNat

theorem exterior_step_distance {a b p z w:ℤ} (hp:1<p) (hb:0<b) (hba:b<a)
    (hz:z<0∨a<z) (he:Step a b p z w) : distance a w<distance a z := by
  obtain ⟨s,t,hs,ht,hst,h⟩:=he
  have ha:0<a:=by omega
  have hst':s+t≤p-1:=by omega
  rcases hz with hz|hz
  · have hwa:w<a:=by
      by_contra hn
      have hn':a≤w:=by omega
      nlinarith
    have hwz:z<w:=by
      by_contra hn
      have hn':w≤z:=by omega
      nlinarith
    unfold distance
    have hmax:max (-z) (z-a)=-z:=max_eq_left (by omega)
    rw [hmax]
    omega
  · have hw0:0<w:=by
      by_contra hn
      have hn':w≤0:=by omega
      nlinarith
    have hwz:w<z:=by
      by_contra hn
      have hn':z≤w:=by omega
      nlinarith
    unfold distance
    have hmax:max (-z) (z-a)=z-a:=max_eq_right (by omega)
    rw [hmax]
    omega

theorem subgroup_reach_allowed {a b p u v ub vb:ℤ} (hp:1<p) (hb:0<b) (hba:b<a)
    (hbez:a*u+p*v=1) (hbbez:b*ub+a*vb=1)
    (L:ℕ) (hminus:Cong a (p^L) (-1)) (z:ℤ) (hz:Allowed a b p z) : Reach a b p z := by
  by_cases hz0:z=0
  · subst z
    exact endpoint_zero_good hp hb hba hbez hbbez L hminus (hz.1 rfl)
  by_cases hza:z=a
  · subst z
    exact endpoint_upper_good hp hb hba hbez hbbez L hminus (hz.2 rfl)
  by_cases hzI:Interior a z
  · exact subgroup_reach_interior hp hb hba hbez hbbez L hminus z hzI
  · have hzext:z<0∨a<z:=by unfold Interior at hzI;omega
    obtain ⟨w,he,hw⟩:=allowed_successor hp hb hba hbez hz
    exact Reach.prepend he (subgroup_reach_allowed hp hb hba hbez hbbez L hminus w hw)
termination_by distance a z
decreasing_by exact exterior_step_distance hp hb hba hzext he

theorem subgroup_reach_iff_allowed {a b p u v ub vb:ℤ} (hp:1<p) (hb:0<b) (hba:b<a)
    (hbez:a*u+p*v=1) (hbbez:b*ub+a*vb=1)
    (L:ℕ) (hminus:Cong a (p^L) (-1)) (z:ℤ) :
    Reach a b p z ↔ Allowed a b p z := by
  constructor
  · intro h
    constructor
    · intro hz hd
      exact reach_ne_zero_of_dvd hp hb hbez hd h hz
    · intro hz hd
      exact reach_ne_upper_of_dvd hp hba hbez hd h hz
  · exact subgroup_reach_allowed hp hb hba hbez hbbez L hminus z

theorem subgroup_signedRep_iff_allowed {a b p x:ℤ} (hp:1<p) (hb:0<b) (hba:b<a)
    (hap:a.gcd p=1) (hab:a.gcd b=1)
    (L:ℕ) (hminus:Cong a (p^L) (-1)) :
    SignedRep a b p x ↔ Allowed a b p (b-x) := by
  have h1:=Int.gcd_eq_gcd_ab a p
  rw [hap] at h1
  have h2:=Int.gcd_eq_gcd_ab b a
  rw [Int.gcd_comm b a,hab] at h2
  exact signedRep_iff_reach.trans
    (subgroup_reach_iff_allowed hp hb hba (by exact h1.symm) (by exact h2.symm) L hminus _)


def EventuallyVanishes (a b c d:ℤ) (p:ℕ) : Prop :=
  ∃ N:ℤ, ∀ n:ℤ, N≤n→0≤b*n+d→0≤(a-b)*n+c-d→
      p∣((a*n+c).toNat).choose ((b*n+d).toNat)

theorem eventual_iff_not_signedRep {p:ℕ} {a b c d:ℤ} [Fact p.Prime]
    (hb:0<b) (hba:b<a) (hab:a.gcd b=1)
    (L:ℕ) (hL:0<L) (hperiod:Cong a ((p:ℤ)^L) 1) :
    EventuallyVanishes a b c d p ↔ ¬SignedRep a b (p:ℤ) (a*d-b*c) := by
  classical
  constructor
  · rintro ⟨N,hN⟩ hrep
    obtain ⟨n,hn,hnz⟩:=(signedRep_iff_unbounded_shift hb hba hab L hL hperiod).mp hrep N
    obtain ⟨K,R,hK,hR,hnd⟩:=hnz
    have hk:0≤b*n+d:=by omega
    have hr:0≤(a-b)*n+c-d:=by omega
    exact (shiftNonzero_iff_actual hk hr).mp ⟨K,R,hK,hR,hnd⟩ (hN n hn hk hr)
  · intro hrep
    by_contra h
    apply hrep
    apply (signedRep_iff_unbounded_shift hb hba hab L hL hperiod).mpr
    intro N
    by_contra hN
    apply h
    refine ⟨N,?_⟩
    intro n hn hk hr
    by_contra hnd
    exact hN ⟨n,hn,(shiftNonzero_iff_actual hk hr).mpr hnd⟩

theorem subgroup_shifted_vanishing_iff {p:ℕ} {a b c d:ℤ} [Fact p.Prime]
    (hb:0<b) (hba:b<a) (hab:a.gcd b=1) (hap:a.gcd (p:ℤ)=1)
    (L:ℕ) (hL:0<L) (hminus:Cong a ((p:ℤ)^L) (-1)) :
    EventuallyVanishes a b c d p ↔
      (a*d=b*(c+1)∧(p:ℤ)∣a-b) ∨ (a*(d+1)=b*(c+1)∧(p:ℤ)∣b) := by
  have hp:1<(p:ℤ):=by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [eventual_iff_not_signedRep hb hba hab (L+L) (by omega) (minus_one_positive_period hminus),
    subgroup_signedRep_iff_allowed hp hb hba hap hab L hminus]
  unfold Allowed
  classical
  constructor
  · intro h
    by_cases h0 : b-(a*d-b*c)=0 ∧ (p:ℤ)∣a-b
    · exact Or.inl ⟨by linear_combination -h0.1,h0.2⟩
    · right
      by_contra h1
      apply h
      constructor
      · intro he hd
        exact h0 ⟨he,hd⟩
      · intro he hd
        exact h1 ⟨by linear_combination -he,hd⟩
  · rintro (⟨he,hd⟩|⟨he,hd⟩) h
    · exact h.1 (by linear_combination -he) hd
    · exact h.2 (by linear_combination -he) hd

end D5.S3.Arith.Binomial.ShiftedBinomialKummer

namespace D5.S3.Arith.Binomial.ShiftedBinomialKummer
open D5.S3.Arith.Binomial.ShiftedBinomialCore

theorem mersenne_slopes_coprime (r:ℕ) :
    (D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper r).gcd
      (D5.S3.Arith.Binomial.ShiftedBinomialMersenne.lower r)=1 := by
  let a := D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper r
  let b := D5.S3.Arith.Binomial.ShiftedBinomialMersenne.lower r
  have hd1:(a.gcd b:ℤ)∣a:=Int.gcd_dvd_left a b
  have hd2:(a.gcd b:ℤ)∣b:=Int.gcd_dvd_right a b
  have hdiff:a-2*b=1:=by
    dsimp [a,b,D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper,D5.S3.Arith.Binomial.ShiftedBinomialMersenne.lower]
    rw [pow_succ]
    ring
  have hd:(a.gcd b:ℤ)∣1:=by
    rw [←hdiff]
    exact dvd_sub hd1 (dvd_mul_of_dvd_right hd2 2)
  have hnat:a.gcd b∣1:=by exact_mod_cast hd
  exact Nat.dvd_one.mp hnat

theorem mersenne_actual_interior_vanishing_iff (r:ℕ) (c d:ℤ)
    (z:ℤ)
    (hz:z=D5.S3.Arith.Binomial.ShiftedBinomialMersenne.lower r-
      (D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper r*d-
       D5.S3.Arith.Binomial.ShiftedBinomialMersenne.lower r*c))
    (hz0:0<z)
    (hza:z<D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper r) :
    EventuallyVanishes
      (D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper r)
      (D5.S3.Arith.Binomial.ShiftedBinomialMersenne.lower r) c d 2 ↔
    D5.S3.Arith.Binomial.ShiftedBinomialMersenne.weight (r+2) z.toNat < r+1 := by
  let a:=D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper r
  let b:=D5.S3.Arith.Binomial.ShiftedBinomialMersenne.lower r
  let _ : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  have hab:a.gcd b=1:=mersenne_slopes_coprime r
  obtain ⟨hb,hba⟩:=D5.S3.Arith.Binomial.ShiftedBinomialMersenne.slopes_pos r
  have hperiod:Cong a ((2:ℤ)^(r+2)) 1:=by
    refine ⟨1,?_⟩
    dsimp [a,D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper]
    ring
  have hnat:z.toNat<2^(r+2)-1:=by
    unfold D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper at hza
    omega
  have hnat0:0<z.toNat:=by omega
  have hreach:=D5.S3.Arith.Binomial.ShiftedBinomialMersenne.mersenne_interior_iff_weight (r:=r) hnat0 hnat
  rw [Int.toNat_of_nonneg (le_of_lt hz0)] at hreach
  change EventuallyVanishes a b c d 2 ↔ _
  rw [eventual_iff_not_signedRep hb hba hab (r+2) (by omega) hperiod,signedRep_iff_reach,←hz]
  change ¬Reach (D5.S3.Arith.Binomial.ShiftedBinomialMersenne.upper r)
    (D5.S3.Arith.Binomial.ShiftedBinomialMersenne.lower r) 2 z ↔ _
  rw [hreach]
  have hle:=D5.S3.Arith.Binomial.ShiftedBinomialMersenne.weight_le (r+2) z.toNat
  have hne:D5.S3.Arith.Binomial.ShiftedBinomialMersenne.weight (r+2) z.toNat≠r+2:=by
    intro he
    have :=D5.S3.Arith.Binomial.ShiftedBinomialMersenne.weight_max_eq (by omega : z.toNat<2^(r+2)) he
    omega
  omega


theorem eventual_nat_iff {p:ℕ} {a b c d:ℤ} (hb:0<b) (hba:b<a) :
    EventuallyVanishes a b c d p ↔
      ∃ N:ℕ, ∀ n:ℕ, N≤n→p∣((a*(n:ℤ)+c).toNat).choose ((b*(n:ℤ)+d).toNat) := by
  constructor
  · rintro ⟨N,hN⟩
    let M:=max N.toNat (max (-d).toNat (d-c).toNat)
    refine ⟨M,?_⟩
    intro n hn
    have hnN:N≤(n:ℤ):=by dsimp [M] at hn;omega
    have hnd:-d≤(n:ℤ):=by dsimp [M] at hn;omega
    have hnr:d-c≤(n:ℤ):=by dsimp [M] at hn;omega
    have hb1:1≤b:=by omega
    have hab1:1≤a-b:=by omega
    have hn0:0≤(n:ℤ):=by omega
    have h1:(n:ℤ)≤b*(n:ℤ):=by simpa using (mul_le_mul_of_nonneg_right hb1 hn0)
    have h2:(n:ℤ)≤(a-b)*(n:ℤ):=by simpa using (mul_le_mul_of_nonneg_right hab1 hn0)
    exact hN _ hnN (by omega) (by omega)
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro n hn _ _
    have hn0:0≤n:=by omega
    have he:(n.toNat:ℤ)=n:=Int.toNat_of_nonneg hn0
    have hn':N≤n.toNat:=by omega
    have h:=hN n.toNat hn'
    simpa [he] using h

theorem subgroup_shifted_vanishing_nat_iff {p:ℕ} {a b c d:ℤ} [Fact p.Prime]
    (hb:0<b) (hba:b<a) (hab:a.gcd b=1) (hap:a.gcd (p:ℤ)=1)
    (L:ℕ) (hL:0<L) (hminus:Cong a ((p:ℤ)^L) (-1)) :
    (∃ N:ℕ, ∀ n:ℕ,N≤n→p∣((a*(n:ℤ)+c).toNat).choose ((b*(n:ℤ)+d).toNat)) ↔
      (a*d=b*(c+1)∧(p:ℤ)∣a-b) ∨ (a*(d+1)=b*(c+1)∧(p:ℤ)∣b) :=
  (eventual_nat_iff hb hba).symm.trans (subgroup_shifted_vanishing_iff hb hba hab hap L hL hminus)

end D5.S3.Arith.Binomial.ShiftedBinomialKummer
