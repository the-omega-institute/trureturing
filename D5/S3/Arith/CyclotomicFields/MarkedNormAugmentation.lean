/- GID: D5/S3/Arith/CyclotomicFields/MarkedNormAugmentation
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/MarkedNormAugmentation
   mirror-E: none(waiver:marked-norm-augmentation)
   anchors: []
   utility: none
   digest: Norm-zero cyclic class action with prime-power sharp weighted upper bound. -/
import D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.MarkedNormAugmentation

/-- A descending-degree recurrence whose coefficient divisibility
preserves degree-plus-weight gives an exact uniform vanishing bound.
The proof is strong induction in the actual (possibly noncommutative)
ring, not a repeated scalar estimate. -/
private theorem weighted_recurrence_nilpotent {R : Type*} [Ring R]
    (p n w a : ℕ) (ha : 0<a) (x : R) (v : ℕ → ℕ) (c : ℕ → R)
    (hkill : (p:R)^a=0)
    (hrec : x^n=∑ k ∈ Finset.range n,(p:R)^(v k)*c k*x^k)
    (hweight : ∀ k<n,n≤v k*w+k) :
    x^(n+(a-1)*w)=0 := by
  let N := n+(a-1)*w
  have H : ∀ m b : ℕ,N≤b*w+m → (p:R)^b*x^m=0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro b hbW
      by_cases hm : m<n
      · have hb : a≤b := by
          by_contra! h
          have h' : b≤a-1 := by omega
          have hw := Nat.mul_le_mul_right w h'
          unfold N at hbW
          omega
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
        rw [pow_add,hkill,zero_mul,zero_mul]
      · have hn : n≤m := by omega
        calc
          (p:R)^b*x^m =
              (p:R)^b*(x^n*x^(m-n)) := by
            rw [←pow_add,Nat.add_sub_of_le hn]
          _ = ∑ k ∈ Finset.range n,
              (p:R)^b*(((p:R)^(v k)*c k*x^k)*x^(m-n)) := by
            rw [hrec,Finset.sum_mul,Finset.mul_sum]
          _ = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            have hk' : k<n := Finset.mem_range.mp hk
            have hsmall : k+(m-n)<m := by omega
            have hnew : N≤(b+v k)*w+(k+(m-n)) := by
              have hw := hweight k hk'
              rw [Nat.add_mul]
              omega
            have hz := ih _ hsmall (b+v k) hnew
            have hcomm : Commute ((p:R)^(b+v k)) (c k) :=
              (Nat.cast_commute p (c k)).pow_left _
            calc
              (p:R)^b*(((p:R)^(v k)*c k*x^k)*x^(m-n)) =
                  ((p:R)^b*(p:R)^(v k))*c k*(x^k*x^(m-n)) := by
                simp only [mul_assoc]
              _=(p:R)^(b+v k)*c k*x^(k+(m-n)) := by
                simp only [pow_add]
              _=c k*((p:R)^(b+v k)*x^(k+(m-n))) := by
                rw [hcomm.eq,mul_assoc]
              _=0 := by rw [hz,mul_zero]
  have hz := H N 0 (by simp)
  simpa [N] using hz


-- The polynomial evaluation into a noncommutative ring needs additional elaboration heartbeats.
set_option maxHeartbeats 2000000 in
/-- Prove the binomial form of the norm polynomial in the integral
polynomial domain first. Cancellation there is legitimate; evaluation
then works in an endomorphism ring even with zero divisors. -/
private theorem norm_coefficients {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (x+1)^i) =
      ∑ k ∈ Finset.range (n+1), ((n+1).choose (k+1):R)*x^k := by
  let X : Polynomial ℤ := Polynomial.X
  let P : Polynomial ℤ := ∑ i ∈ Finset.range (n+1), (X+1)^i
  let Q : Polynomial ℤ := ∑ k ∈ Finset.range (n+1), ((n+1).choose (k+1):Polynomial ℤ)*X^k
  have hP : P*X+1=(X+1)^(n+1) := geom_sum_mul_add X (n+1)
  have hQ : Q*X+1=(X+1)^(n+1) := by
    rw [add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    dsimp only [Q]
    rw [Finset.sum_mul]
    apply congrArg (fun z : Polynomial ℤ => z+1)
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_succ X]
    ac_rfl
  have hPQ : P=Q :=
    mul_right_cancel₀ (show X≠0 by exact Polynomial.X_ne_zero)
      (add_right_cancel (hP.trans hQ.symm))
  let f : Polynomial ℤ →+* R :=
    Polynomial.eval₂RingHom' (Int.castRingHom R) x (fun a => Int.cast_commute a x)
  have hf : f X=x := by
    change X.eval₂ (Int.castRingHom R) x=x
    simp [X]
  have he := congrArg f hPQ
  simpa only [P,Q,map_sum,map_add,map_one,map_pow,map_mul,map_natCast,hf] using he

private theorem norm_recurrence {R : Type*} [Ring R] (S : R) (n : ℕ)
    (hn : (∑ i ∈ Finset.range (n+1), S^i)=0) :
    (S-1)^n=-(∑ k ∈ Finset.range n, ((n+1).choose (k+1):R)*(S-1)^k) := by
  have h := norm_coefficients (S-1) n
  rw [sub_add_cancel,hn,Finset.sum_range_succ] at h
  simp only [Nat.choose_self,Nat.cast_one,one_mul] at h
  calc
    (S-1)^n = (∑ k ∈ Finset.range n, ((n+1).choose (k+1):R)*(S-1)^k) + (S-1)^n -
      (∑ k ∈ Finset.range n, ((n+1).choose (k+1):R)*(S-1)^k) := by abel
    _ = _ := by rw [←h,zero_sub]

/-- The exact coefficient weights follow directly from the frozen Mathlib
prime-power binomial factorization theorem, not a supplied inequality. -/
private theorem prime_norm_weights (p s j : ℕ) (hp : p.Prime)
    (hj : j<p^(s+1)-1) :
    p^(s+1)-1 ≤ ((p^(s+1)).choose (j+1)).factorization p *
      ((p-1)*p^s)+j := by
  let m := p^(s+1)
  let h := p^s
  let w := (p-1)*h
  let v := (m.choose (j+1)).factorization p
  let t := (j+1).factorization p
  change m-1≤v*w+j
  have hjm : j+1<m := by dsimp [m] at *; omega
  have hsum : v+t=s+1 :=
    Nat.factorization_choose_prime_pow_add_factorization hp hjm.le (by omega)
  have hd : p^t ∣ j+1 :=
    (hp.pow_dvd_iff_le_factorization (by omega : j+1≠0)).2 le_rfl
  have hle : p^t≤j+1 := Nat.le_of_dvd (by omega) hd
  have hmW : m=h+w := by
    dsimp [m,h,w]
    rw [pow_succ]
    calc
      p^s*p = p^s*(p-1+1) := by rw [Nat.sub_add_cancel hp.pos]
      _ = p^s+(p-1)*p^s := by ring
  have hw : h≤w := by
    dsimp [w]
    have hh := Nat.mul_le_mul_right h (show 1≤p-1 by have := hp.two_le; omega)
    simpa using hh
  have hv : 0<v := by
    by_contra! hz
    have ht : t=s+1 := by omega
    rw [ht] at hle
    exact (not_le_of_gt hjm) hle
  by_cases hv1 : v=1
  · have ht : t=s := by omega
    rw [ht] at hle
    change h≤j+1 at hle
    rw [hv1,one_mul]
    omega
  · have hv2 : 2≤v := by omega
    have hmul := Nat.mul_le_mul_right w hv2
    omega

/-- Actual norm-zero ring action at a prime-power index: the prime
factorization of all coefficients is derived, not an input. The upper
bound is one lower than the full cyclic group-ring augmentation bound. -/
private theorem norm_zero_power {R : Type*} [Ring R] (p s a : ℕ)
    (hp : p.Prime) (ha : 0<a) (S : R) (hkill : (p:R)^a=0)
    (hnorm : (∑ i ∈ Finset.range (p^(s+1)), S^i)=0) :
    (S-1)^(p^(s+1)-1+(a-1)*((p-1)*p^s))=0 := by
  let n := p^(s+1)-1
  let w := (p-1)*p^s
  let v : ℕ → ℕ := fun j => ((p^(s+1)).choose (j+1)).factorization p
  let c : ℕ → R := fun j => -((((p^(s+1)).choose (j+1)) / p^(v j)):R)
  have hn : n+1=p^(s+1) := by
    dsimp [n]
    have : 0 < p^(s+1) := Nat.pow_pos hp.pos
    omega
  have hrec0 := norm_recurrence S n (by rw [hn]; exact hnorm)
  rw [hn] at hrec0
  have hrec : (S-1)^n=∑ k ∈ Finset.range n, (p:R)^(v k)*c k*(S-1)^k := by
    rw [hrec0, ←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k+1≤p^(s+1) := by
      have := Finset.mem_range.mp hk
      dsimp [n] at this
      omega
    have hchoose : ((p^(s+1)).choose (k+1))≠0 := Nat.choose_ne_zero hkm
    have hd : p^(v k) ∣ (p^(s+1)).choose (k+1) :=
      (hp.pow_dvd_iff_le_factorization hchoose).2 le_rfl
    have hm := Nat.mul_div_cancel' hd
    dsimp only [c]
    rw [mul_neg,neg_mul,←Nat.cast_pow,←Nat.cast_mul,hm]
  have hw : ∀ k<n,n≤v k*w+k := fun k hk => prime_norm_weights p s k hp hk
  exact weighted_recurrence_nilpotent p n w a ha (S-1) v c hkill hrec hw

/-- Actual class-action endomorphism input: extension of the class norm
to the base is zero, represented by the sum of all cyclic iterates.
Then the augmentation iterate has the sharp universal norm-quotient
upper bound. No separate coefficient hypotheses. -/
theorem norm_zero_augmentation_iterate {A : Type*} [AddCommGroup A]
    (p s a : ℕ) (hp : p.Prime) (ha : 0<a) (S : AddMonoid.End A)
    (hkill : ∀ x : A,p^a • x=0)
    (hnorm : ∀ x : A,(∑ i ∈ Finset.range (p^(s+1)), S^[i] x)=0) :
    ∀ x : A,((S-1 : AddMonoid.End A) : A→A)^[p^(s+1)-1+(a-1)*((p-1)*p^s)] x=0 := by
  have hk : (p : AddMonoid.End A)^a=0 := by
    rw [←Nat.cast_pow]
    apply AddMonoid.End.ext
    intro x
    rw [AddMonoid.End.natCast_apply]
    exact hkill x
  have hpow (T : AddMonoid.End A) (n : ℕ) (x : A) :
      (T^n) x=T^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Function.iterate_succ_apply']
      change T ((T^n) x)=T (T^[n] x)
      rw [ih]
  have hN : (∑ i ∈ Finset.range (p^(s+1)), S^i)=0 := by
    apply AddMonoid.End.ext
    intro x
    classical
    have happ (F : Finset ℕ) : (∑ i ∈ F,S^i) x=∑ i ∈ F,S^[i] x := by
      induction F using Finset.induction_on with
      | empty => simp
      | @insert i F hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        change (S^i) x+(∑ k ∈ F,S^k) x=S^[i] x+∑ k ∈ F,S^[k] x
        rw [hpow,ih]
    rw [happ,AddMonoid.End.zero_apply]
    exact hnorm x
  have hz := norm_zero_power p s a hp ha S hk hN
  intro x
  rw [←hpow,hz,AddMonoid.End.zero_apply]

/-- Fixed marked class hitting the genus quotient generates the actual
class action, using the pre-existing frozen fixed_hits_quotient theorem
and the new norm-zero augmentation bound. -/
theorem marked_generation_of_norm_zero_action {A : Type*} [AddCommGroup A]
    (p s a : ℕ) (hp : p.Prime) (ha : 0<a) (S : AddMonoid.End A)
    (hkill : ∀ x : A,p^a • x=0)
    (hnorm : ∀ x : A,(∑ i ∈ Finset.range (p^(s+1)), S^[i] x)=0)
    (b : A) (hb : (S-1) b=0)
    (hgen : ∀ x : A,∃ j : ℤ,∃ y : A,x=j • b+(S-1) y) :
    ∀ x : A,∃ j : ℤ,x=j • b := by
  let T : AddMonoid.End A := S-1
  let H : AddSubgroup A := AddSubgroup.zmultiples b
  have hf : ∀ x ∈ H,T x=0 := by
    intro x hx
    change x ∈ AddSubgroup.zmultiples b at hx
    obtain ⟨j,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [map_zsmul,hb,zsmul_zero]
  have hn : ∃ m : ℕ,∀ x : A,T^[m] x=0 :=
    ⟨p^(s+1)-1+(a-1)*((p-1)*p^s),norm_zero_augmentation_iterate p s a hp ha S hkill hnorm⟩
  have hr : ∀ x : A,∃ z ∈ H,∃ y,x=z+T y := by
    intro x
    obtain ⟨j,y,hy⟩ := hgen x
    exact ⟨j • b,AddSubgroup.zsmul_mem_zmultiples b j,y,hy⟩
  have htop : H=⊤ :=
    ReflectionIdealDescent.RamifiedPrimeUnitNorm.fixed_hits_quotient T H hf hn hr
  intro x
  have hx : x ∈ H := by rw [htop]; simp
  change x ∈ AddSubgroup.zmultiples b at hx
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  exact ⟨j,hj.symm⟩

#print axioms norm_zero_augmentation_iterate
#print axioms marked_generation_of_norm_zero_action
end D5.S3.Arith.CyclotomicFields.MarkedNormAugmentation
