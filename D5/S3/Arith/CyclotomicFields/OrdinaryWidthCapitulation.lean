/- GID: D5/S3/Arith/CyclotomicFields/OrdinaryWidthCapitulation
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/OrdinaryWidthCapitulation
   mirror-E: none(waiver:ordinary-split-golden-capitulation)
   anchors: []
   utility: none
   digest: Exact p-power transfer beyond the strict width bound from the ordinary cyclotomic genus coordinate. -/
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.OrdinaryWidthCapitulation

open scoped BigOperators
open Finset

section Ring
variable {R : Type*} [CommRing R]

def phase (p a : ℕ) (x : R) : R := (x + 1) ^ p ^ a - 1

def step (p a : ℕ) (x : R) : R :=
  ∑ i ∈ range p, (phase p a x + 1)^i

private theorem cast_geom_binomial (y : R) (n : ℕ) :
    (∑ i ∈ range n, (y + 1)^i) =
      ∑ i ∈ range n, ((n.choose (i+1) : ℕ) : R) * y^i := by
  have h := congrArg (Polynomial.eval y)
    (Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R := R) n)
  simpa only [Polynomial.eval_comp, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_natCast] using h

private theorem middle_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hlt : k < p) :
    p ∣ p.choose k := by
  have h := Nat.add_one_mul_choose_eq (p-1) (k-1)
  rw [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel hk] at h
  have hcop : p.Coprime k := hp.coprime_iff_not_dvd.mpr
    (fun h₀ => (not_le.mpr hlt) (Nat.le_of_dvd hk h₀))
  exact hcop.dvd_of_dvd_mul_right ⟨_, h.symm⟩

/-- The highest degree is the only term not visibly divisible by p; all
nonconstant lower terms also have a factor of the phase defect. -/
theorem prime_trace_split (p : ℕ) (hp : p.Prime) (y : R) :
    ∃ z : R, (∑ i ∈ range p, (y+1)^i) = (p : R)*(1+y*z) + y^(p-1) := by
  rw [cast_geom_binomial]
  have ep : p-1+1=p := Nat.sub_add_cancel hp.pos
  have ep' : p-2+1=p-1 := by have := hp.two_le; omega
  let f := fun i : ℕ => ((p.choose (i+1) : ℕ) : R) * y^i
  change ∃ z : R, (∑ i ∈ range p, f i) = _
  have hs : (∑ i ∈ range p, f i) =
      (∑ i ∈ range (p-2), f (i+1)) + f 0 + f (p-1) := by
    calc
      _ = (∑ i ∈ range (p-1), f i) + f (p-1) := by
        rw [← sum_range_succ f (p-1), ep]
      _ = _ := by rw [← sum_range_succ' f (p-2),ep']
  rw [hs]
  have hlast : f (p-1) = y^(p-1) := by simp [f,ep]
  have hfirst : f 0 = (p : R) := by simp [f]
  rw [hfirst,hlast]
  let z := ∑ i ∈ range (p-2), ((p.choose (i+2) / p : ℕ) : R) * y^i
  have hint : (∑ i ∈ range (p-2), f (i+1)) = (p : R)*y*z := by
    dsimp only [z]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hlt : i+2 < p := by have := mem_range.mp hi; omega
    have hq := Nat.div_mul_cancel (middle_dvd hp (k:=i+2) (by omega) hlt)
    have hq' := congrArg (fun n : ℕ => (n : R)) hq
    push_cast at hq'
    dsimp [f]
    rw [← hq',pow_succ]
    ring
  exact ⟨z, by rw [hint]; ring⟩

private theorem pow_congruence (a q b : R) (n : ℕ) :
    ∃ c : R, (a+q*b)^n=a^n+q*c := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨a^n*b+c*a+q*c*b,?_⟩
      rw [pow_succ,pow_succ,hc]
      ring

/-- A width at most the first relative cyclotomic degree forces the terminal
phase monomial, not just an arbitrarily supplied correction, into pR. -/
theorem phase_top_divisible (p a r : ℕ) (hp : p.Prime) (x : R)
    (hr : r ≤ p^a*(p-1)) (hwidth : ∃ u : R, x^r=(p:R)*u) :
    ∃ c : R, (phase p a x)^(p-1)=(p:R)*c := by
  obtain ⟨u,hu⟩ := hwidth
  have hf := add_pow_prime_pow_eq hp x (1:R) a
  simp only [one_pow] at hf
  have hturn : ∃ v : R, phase p a x=x^(p^a)+(p:R)*v := by
    refine ⟨x*∑ k ∈ Ioo 0 (p^a), x^(k-1) * (1:R)^(p^a-k-1) *
      ↑((p^a).choose k / p), ?_⟩
    unfold phase
    rw [hf]
    simp only [one_pow]
    ring
  obtain ⟨v,hv⟩ := hturn
  obtain ⟨w,hw⟩ := pow_congruence (x^(p^a)) (p:R) v (p-1)
  rw [hv,hw,← pow_mul]
  let l := p^a*(p-1)-r
  have hl : r+l=p^a*(p-1) := by dsimp [l]; omega
  rw [← hl,pow_add,hu]
  exact ⟨u*x^l+w,by ring⟩

private theorem genus_annihilator (p n : ℕ) (hp : p.Prime) (hn : 2 ≤ n)
    (c : ZMod (p^n)) (hc : (p : ZMod (p^n))*c=0) :
    ∃ u : ℕ, c=(p : ZMod (p^n))*(u : ZMod (p^n)) := by
  let _ : NeZero (p^n) := NeZero.of_pos (Nat.pow_pos hp.pos)
  have h : p^n ∣ p*c.val := by
    apply (ZMod.natCast_eq_zero_iff (p*c.val) (p^n)).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val] using hc
  have h₂ : p^2 ∣ p*c.val := (Nat.pow_dvd_pow p hn).trans h
  have h₃ : p ∣ c.val := Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa [pow_two] using h₂)
  obtain ⟨a,ha⟩ := h₃
  refine ⟨a,?_⟩
  rw [← ZMod.natCast_zmod_val c,ha,Nat.cast_mul]

/-- At ordinary genus depth at least two, a p-division ambiguity for a
genus-zero class still lies in the nilpotent maximal ideal. -/
theorem corrected_quotient_nilpotent (p n : ℕ) (hp : p.Prime) (hn : 2≤n)
    (x c : R) (hpNil : IsNilpotent (p:R)) (hxNil : IsNilpotent x)
    (π : R →+* ZMod (p^n))
    (hker : ∀ v : R, π v=0 → ∃ t : R, v=x*t)
    (h : π ((p:R)*c)=0) : IsNilpotent c := by
  rw [map_mul,map_natCast] at h
  obtain ⟨a,ha⟩ := genus_annihilator p n hp hn (π c) h
  have hz : π (c-(p:R)*(a:R))=0 := by
    rw [map_sub,map_mul,map_natCast,map_natCast,ha,sub_self]
  obtain ⟨t,ht⟩ := hker _ hz
  have he : c=(p:R)*(a:R)+x*t := by
    calc
      c = (p:R)*(a:R)+(c-(p:R)*(a:R)) := by ring
      _ = _ := by rw [ht]
  rw [he]
  exact (Commute.all _ _).isNilpotent_add
    ((Commute.all _ _).isNilpotent_mul_right hpNil)
    ((Commute.all _ _).isNilpotent_mul_right hxNil)

/-- At the ordinary cyclotomic genus, the endpoint of the width interval is
included: a p-divisible prime step is p times a unit, not merely divisible. -/
theorem prime_step_unit (p a r n : ℕ) (hp : p.Prime) (hn : 2≤n) (x : R)
    (hpNil : IsNilpotent (p:R)) (hxNil : IsNilpotent x)
    (π : R →+* ZMod (p^n)) (hπx : π x=0)
    (hker : ∀ v : R, π v=0 → ∃ t : R, v=x*t)
    (hr : r≤p^a*(p-1)) (hwidth : ∃ u : R, x^r=(p:R)*u) :
    ∃ u : R, IsUnit u ∧ step p a x=(p:R)*u := by
  obtain ⟨c,hc⟩ := phase_top_divisible p a r hp x hr hwidth
  have hp1 : p-1 ≠ 0 := by have := hp.two_le; omega
  have ht : π (phase p a x)=0 := by
    simp [phase,hπx]
  have hpc : π ((p:R)*c)=0 := by
    rw [← hc,map_pow,ht,zero_pow hp1]
  have hcn := corrected_quotient_nilpotent p n hp hn x c hpNil hxNil π hker hpc
  obtain ⟨w,hw⟩ := hker _ ht
  have hyn : IsNilpotent (phase p a x) := by
    rw [hw]
    exact (Commute.all _ _).isNilpotent_mul_right hxNil
  obtain ⟨z,hz⟩ := prime_trace_split p hp (phase p a x)
  refine ⟨1+(phase p a x*z+c), ?_, ?_⟩
  · exact ((Commute.all _ _).isNilpotent_add
      ((Commute.all _ _).isNilpotent_mul_right hyn) hcn).isUnit_one_add
  · unfold step
    rw [hz,hc]
    ring


/-- Exact nonunit obstruction: the reduction of the prime step at level a
is the monomial of degree φ(p^(a+1)), in any ordinary phase ring. -/
theorem prime_step_mod_p (p a : ℕ) (hp : p.Prime) (x : R) :
    ∃ c : R, step p a x=x^(p^a*(p-1))+(p:R)*c := by
  have hf := add_pow_prime_pow_eq hp x (1:R) a
  simp only [one_pow] at hf
  let K := ∑ k ∈ Ioo 0 (p^a), x^(k-1) * (1:R)^(p^a-k-1) *
      ↑((p^a).choose k / p)
  have ht : phase p a x=x^(p^a)+(p:R)*(x*K) := by
    unfold phase K
    rw [hf]
    simp only [one_pow]
    ring
  obtain ⟨c,hc⟩ := pow_congruence (x^(p^a)) (p:R) (x*K) (p-1)
  obtain ⟨z,hz⟩ := prime_trace_split p hp (phase p a x)
  refine ⟨1+phase p a x*z+c,?_⟩
  have htop : (phase p a x)^(p-1)=x^(p^a*(p-1))+(p:R)*c := by
    rw [ht,hc,← pow_mul]
  unfold step
  rw [hz,htop]
  ring

theorem prime_step_divisible_iff (p a : ℕ) (hp : p.Prime) (x : R) :
    (∃ c : R, step p a x=(p:R)*c) ↔
    (∃ c : R, x^(p^a*(p-1))=(p:R)*c) := by
  obtain ⟨c,hc⟩ := prime_step_mod_p p a hp x
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t-c,?_⟩
    calc
      _ = step p a x-(p:R)*c := by rw [hc]; ring
      _ = _ := by rw [ht]; ring
  · rintro ⟨t,ht⟩
    refine ⟨t+c,?_⟩
    rw [hc,ht]
    ring

def geom (x : R) (n : ℕ) : R := ∑ i ∈ range n, x^i

private theorem geom_mul_index (x : R) (k d : ℕ) :
    geom x (k*d)=geom x k*geom (x^k) d := by
  induction d with
  | zero => simp [geom]
  | succ d ih =>
      have hi : (∑ i ∈ range (k*d), x^i) =
          (∑ i ∈ range k, x^i) * ∑ i ∈ range d, (x^k)^i := ih
      unfold geom
      rw [Nat.mul_succ,sum_range_add,sum_range_succ,mul_add,hi,add_right_inj]
      simp_rw [pow_add]
      rw [← mul_sum,← pow_mul,mul_comm]

def relativeTrace (p a d : ℕ) (x : R) : R :=
  geom ((x+1)^(p^a)) (p^d)

private theorem relativeTrace_succ (p a d : ℕ) (x : R) :
    relativeTrace p a (d+1) x =
      relativeTrace p a d x * step p (a+d) x := by
  unfold relativeTrace
  rw [pow_succ,geom_mul_index,← pow_mul,← pow_add]
  simp [step,geom,phase]

/-- All actual relative rotations beyond the width cutoff have exact
p-power trace image. This is stronger than finite-modulus divisibility. -/
theorem relative_trace_unit (p a d r n : ℕ) (hp : p.Prime) (hn : 2≤n) (x : R)
    (hpNil : IsNilpotent (p:R)) (hxNil : IsNilpotent x)
    (π : R →+* ZMod (p^n)) (hπx : π x=0)
    (hker : ∀ v : R, π v=0 → ∃ t : R, v=x*t)
    (hr : r≤p^a*(p-1)) (hwidth : ∃ u : R, x^r=(p:R)*u) :
    ∃ u : R, IsUnit u ∧ relativeTrace p a d x=(p:R)^d*u := by
  induction d with
  | zero => exact ⟨1,isUnit_one,by simp [relativeTrace,geom]⟩
  | succ d ih =>
      obtain ⟨u,hu,he⟩ := ih
      have hpow := Nat.pow_le_pow_right hp.pos (show a≤a+d by omega)
      have hwide : r≤p^(a+d)*(p-1) :=
        hr.trans (Nat.mul_le_mul_right (p-1) hpow)
      obtain ⟨v,hv,hf⟩ := prime_step_unit p (a+d) r n hp hn x hpNil hxNil π hπx
        hker hwide hwidth
      refine ⟨u*v,hu.mul hv,?_⟩
      rw [relativeTrace_succ,he,hf,pow_succ]
      ring

/-- A cyclic genus quotient at depth n witnesses the exact last exponent
digit once the transfer upper bound has killed everything at depth n. -/
theorem genus_last_digit (p n : ℕ) (hp : p.Prime) (hn : 0<n)
    (π : R →+* ZMod (p^n)) : (p:R)^(n-1) ≠ 0 := by
  intro h
  have hh := congrArg π h
  rw [map_pow,map_natCast,map_zero,← Nat.cast_pow] at hh
  have hd := (ZMod.natCast_eq_zero_iff (p^(n-1)) (p^n)).mp hh
  exact (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (by omega)))
    (Nat.le_of_dvd (Nat.pow_pos hp.pos) hd)

end Ring

section Transfer
variable {R A : Type*} [CommRing R] [AddCommGroup A]

/-- With actual surjective norm N and extension J, the subgroup trace
identity identifies the full capitulating preimage and exact extension image. -/
theorem extension_image_and_preimage (p d : ℕ)
    (N : R →+ A) (J : A →+ R) (hN : Function.Surjective N)
    (u : R) (hu : IsUnit u) (hJN : ∀ z, J (N z)=(p:R)^d*u*z) :
    (∀ y : R, (∃ a, J a=y) ↔ ∃ z : R, y=(p:R)^d*z) ∧
    (∀ z : R, J (N z)=0 ↔ (p:R)^d*z=0) := by
  constructor
  · intro y; constructor
    · rintro ⟨a,ha⟩
      obtain ⟨z,rfl⟩ := hN a
      exact ⟨u*z,by rw [← ha,hJN,mul_assoc]⟩
    · rintro ⟨z,rfl⟩
      rcases hu with ⟨v,rfl⟩
      refine ⟨N ((↑v⁻¹ : R)*z),?_⟩
      rw [hJN,mul_assoc ((p:R)^d),← mul_assoc (↑v : R),Units.mul_inv,one_mul]
  · intro z
    rw [hJN,show (p:R)^d*u*z=u*((p:R)^d*z) by ring]
    simpa only [mul_zero] using
      (hu.mul_right_inj (b := (p:R)^d*z) (c := 0))

/-- The lower class exponent gives an exact upper bound on the number of
available upper digits once the ordinary width cutoff is met. -/
theorem upper_exponent_bound (p d e : ℕ)
    (N : R →+ A) (J : A →+ R)
    (u : R) (hu : IsUnit u) (hJN : ∀ z, J (N z)=(p:R)^d*u*z)
    (hbase : ∀ a : A, p^e • a=0) (z : R) : (p:R)^(d+e)*z=0 := by
  have he := hbase (N z)
  have hz : N ((p:R)^e*z)=0 := by
    rw [← Nat.cast_pow,← nsmul_eq_mul,N.map_nsmul,he]
  have ht := hJN ((p:R)^e*z)
  rw [hz,J.map_zero] at ht
  have h : u*((p:R)^(d+e)*z)=0 := by
    rw [pow_add]
    calc
      _ = (p:R)^d*u*((p:R)^e*z) := by ring
      _ = _ := ht.symm
  rwa [← mul_zero u,hu.mul_right_inj] at h

/-- Intersecting the actual image with either reflection sign is the
image of the corresponding signed classes. The averaging uses unique halving. -/
theorem signed_lifts (J : A →+ R) (s : A →+ A) (t : R →+ R)
    (hs : ∀ a, s (s a)=a) (hcomm : ∀ a, t (J a)=J (s a))
    (hA : Function.Bijective (fun x : A => 2 • x))
    (hR : Function.Injective (fun x : R => 2 • x)) :
    (∀ {a : A}, t (J a)=J a → ∃ b, J b=J a ∧ s b=b) ∧
    (∀ {a : A}, t (J a) = -(J a) → ∃ b, J b=J a ∧ s b= -b) := by
  constructor
  · intro a ha
    obtain ⟨b,hb⟩ := hA.2 (a+s a)
    change (2 : ℕ) • b = a+s a at hb
    refine ⟨b,?_ ,?_⟩
    · apply hR
      calc
        2 • J b = J (2 • b) := (J.map_nsmul _ _).symm
        _ = J a + J (s a) := by rw [hb,map_add]
        _ = 2 • J a := by rw [← hcomm,ha,two_nsmul]
    · apply hA.1
      calc
        2 • s b = s (2 • b) := (s.map_nsmul _ _).symm
        _ = 2 • b := by rw [hb,map_add,hs,add_comm]
  · intro a ha
    obtain ⟨b,hb⟩ := hA.2 (a-s a)
    change (2 : ℕ) • b = a-s a at hb
    refine ⟨b,?_ ,?_⟩
    · apply hR
      calc
        2 • J b = J (2 • b) := (J.map_nsmul _ _).symm
        _ = J a - J (s a) := by rw [hb,map_sub]
        _ = 2 • J a := by rw [← hcomm,ha,two_nsmul,sub_neg_eq_add]
    · apply hA.1
      calc
        2 • s b = s (2 • b) := (s.map_nsmul _ _).symm
        _ = 2 • (-b) := by rw [hb,map_sub,hs,neg_nsmul,hb,neg_sub]

end Transfer

end D5.S3.Arith.CyclotomicFields.OrdinaryWidthCapitulation


