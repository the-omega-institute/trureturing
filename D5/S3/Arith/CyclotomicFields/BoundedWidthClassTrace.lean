/- GID: D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/BoundedWidthClassTrace
   mirror-E: none(waiver:ordinary-split-golden-trace-filtration)
   anchors: []
   utility: none
   digest: A logarithmic width bound gives sufficient p-power precision in ordinary norm trace quotients. -/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.End
import Mathlib.Order.Interval.Finset.Nat

namespace D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace

open scoped BigOperators

private theorem one_add_le_pow (p : ℕ) (hp : 2≤p) (t : ℕ) :
    t+1≤p^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    calc
      t+1+1 ≤ (t+1)*2 := by omega
      _ ≤ p^t * 2 := Nat.mul_le_mul_right _ ih
      _ ≤ p^t * p := Nat.mul_le_mul_left _ hp

/-- The valuation of k beyond the width breakpoint costs at least one full
nilpotent block per extra valuation digit. -/
theorem width_compensates (p r s a k : ℕ) (hp : 2≤p)
    (hr : r < p^(s+1)) (ha : p^a ∣ k) (hk : 0<k) :
    r*(a-s) ≤ k-1 := by
  by_cases h : a≤s
  · rw [Nat.sub_eq_zero_of_le h,mul_zero]
    exact Nat.zero_le _
  have hsa : s+1≤a := by omega
  let t := a-(s+1)
  have e : a=s+1+t := by dsimp [t]; omega
  have e' : a-s=t+1 := by omega
  have h₂ : (t+1)*r + 1 ≤ (t+1)*p^(s+1) := by
    have hh := Nat.mul_le_mul_left (t+1) (show r+1≤p^(s+1) by omega)
    rw [Nat.mul_add,mul_one] at hh
    omega
  have h₃ : (t+1)*p^(s+1) ≤ p^a := by
    calc
      (t+1)*p^(s+1) ≤ p^t*p^(s+1) := Nat.mul_le_mul_right _ (one_add_le_pow p hp t)
      _ = p^a := by rw [← pow_add]; congr 1; omega
  rw [e',Nat.mul_comm]
  have h₄ := Nat.le_of_dvd hk ha
  omega

private theorem factor_at_p (p k : ℕ) (hp : 2≤p) (hk : 0<k) :
    ∃ a v, k=p^a*v ∧ ¬p∣v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hd : p∣k
    · obtain ⟨v,rfl⟩ := hd
      have hv : 0<v := Nat.pos_of_ne_zero (fun h => by subst v; simp at hk)
      have hlt : v<p*v := by
        calc
          v < 2*v := by omega
          _ ≤ p*v := Nat.mul_le_mul_right _ hp
      obtain ⟨a,w,hw,hwd⟩ := ih v hlt hv
      refine ⟨a+1,w, ?_,hwd⟩
      rw [hw,pow_succ',mul_assoc]
    · exact ⟨0,k,by simp,hd⟩

/-- Binomial carry supplies all but the valuation of the term index. -/
theorem binomial_trace_divisibility (p j k a v : ℕ) [Fact p.Prime]
    (hk : 0<k) (he : k=p^a*v) (hv : ¬p∣v) :
    p^(j-a) ∣ (p^j).choose k := by
  have hp := (Fact.out : p.Prime).pos
  have hpj : 0 < p^j := Nat.pow_pos hp
  by_cases haj : a≤j
  · have heq : p^j * (p^j-1).choose (k-1) = (p^j).choose k * k := by
      have h := Nat.add_one_mul_choose_eq (p^j-1) (k-1)
      rwa [Nat.sub_add_cancel hpj,Nat.sub_add_cancel hk] at h
    have heq2 : p^a*(p^(j-a)*(p^j-1).choose (k-1)) =
        p^a*((p^j).choose k*v) := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le haj,heq,he]
      ac_rfl
    have heq3 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) heq2
    have hcop : Nat.Coprime (p^(j-a)) v :=
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hv).pow_left _
    exact hcop.dvd_of_dvd_mul_right ⟨_,heq3.symm⟩
  · simp [Nat.sub_eq_zero_of_le (by omega : j≤a)]

section Filtration
variable {A : Type*} [AddCommMonoid A]

def PowMultiple (p h : ℕ) (x : A) : Prop := ∃ y : A, p^h • y=x

private theorem powMultiple_add {p h : ℕ} {x y : A}
    (hx : PowMultiple p h x) (hy : PowMultiple p h y) : PowMultiple p h (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,nsmul_add _ _ _⟩

private theorem multiple_weaken {p h k : ℕ} {x : A}
    (hh : h≤k) (hx : PowMultiple p k x) : PowMultiple p h x := by
  obtain ⟨a,rfl⟩ := hx
  refine ⟨p^(k-h) • a,?_⟩
  rw [smul_smul,← pow_add,Nat.add_sub_of_le hh]

private theorem width_blocks (p r a : ℕ) (u : AddMonoid.End A)
    (step : ∀ x, ∃ y : A, p • y = (u^r) x) (x : A) :
    PowMultiple p a ((u^(r*a)) x) := by
  induction a with
  | zero => exact ⟨x,by simp⟩
  | succ a ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := step y
      refine ⟨z,?_⟩
      rw [Nat.mul_succ,pow_add u,show (u^(r*a)*u^r)=(u^r*u^(r*a)) from (Commute.pow_pow (Commute.refl u) _ _).eq]
      change p^(a+1) • z = (u^r) ((u^(r*a)) x)
      rw [← hy,map_nsmul,← hz,smul_smul,pow_succ]

/-- Each binomial term of the trace separately contains the uniform
precision, after its coefficient and its nilpotent depth are combined. -/
theorem one_trace_term (p r s j k : ℕ) [Fact p.Prime]
    (hr : r < p^(s+1)) (hk : 0<k)
    (u : AddMonoid.End A) (step : ∀ x, ∃ y : A, p • y=(u^r) x)
    (x : A) :
    PowMultiple p (j-s) ((p^j).choose k • (u^(k-1)) x) := by
  obtain ⟨a,v,hav,hv⟩ := factor_at_p p k (Fact.out : Nat.Prime p).two_le hk
  have hpk : p^a∣k := ⟨v,hav⟩
  have hh := width_compensates p r s a k (Fact.out : Nat.Prime p).two_le hr hpk hk
  obtain ⟨c,hc⟩ := binomial_trace_divisibility p j k a v hk hav hv
  obtain ⟨y,hy⟩ := width_blocks p r (a-s) u step x
  let d := k-1-r*(a-s)
  have he : k-1=d+r*(a-s) := by dsimp [d]; omega
  apply multiple_weaken (k:=j-a+(a-s)) (by omega)
  refine ⟨c • (u^d) y,?_⟩
  rw [pow_add,smul_smul,hc,he,pow_add]
  change (p^(j-a)*p^(a-s)*c) • (u^d) y =
    (p^(j-a)*c) • (u^d) ((u^(r*(a-s))) x)
  rw [← hy,map_nsmul]
  repeat rw [smul_smul]
  congr 1
  ac_rfl

/-- For the exact binomial trace, no cancellation between terms is needed
for the width logarithm. -/
theorem whole_trace_precision (p r s j : ℕ) [Fact p.Prime] (hr : r < p^(s+1))
    (u : AddMonoid.End A) (step : ∀ x, ∃ y : A, p • y=(u^r) x) (x : A) :
    PowMultiple p (j-s)
      (∑ k ∈ Finset.Icc 1 (p^j), (p^j).choose k • (u^(k-1)) x) := by
  classical
  have h {K : Finset ℕ} (hk : ∀ k∈K, 0<k ∧ k≤p^j) :
      PowMultiple p (j-s) (∑ k ∈ K, (p^j).choose k • (u^(k-1)) x) := by
    induction K using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert a K ha ih =>
      rw [Finset.sum_insert ha]
      have hka := hk a (Finset.mem_insert_self a K)
      exact powMultiple_add (one_trace_term p r s j a hr hka.1 u step x)
        (ih (fun k hkm => hk k (Finset.mem_insert_of_mem hkm)))
  apply h
  intro k hk
  simpa only [Finset.mem_Icc,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using hk

end Filtration
section Norm
variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]

/-- For a surjective norm, a deep kernel makes all mod-p-power readouts
exact on the lower class quotient. -/
theorem norm_preimage_pow_multiple (p h : ℕ) (N : C →+ D)
    (surj : Function.Surjective N)
    (kernel : ∀ x, N x=0 → PowMultiple p h x) (x : C) :
    PowMultiple p h (N x) ↔ PowMultiple p h x := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := surj z
    have hz' : N (x-p^h • y)=0 := by rw [map_sub,map_nsmul,hz,sub_self]
    have hx := powMultiple_add (kernel _ hz') (show PowMultiple p h (p^h • y) from ⟨y,rfl⟩)
    simpa using hx
  · rintro ⟨y,rfl⟩
    exact ⟨N y,(map_nsmul N _ y).symm⟩

/-- Once the precision plus the width logarithm is reached, ordinary norm
induces an exact mod-p-power comparison. The supplied trace kernel is the
arithmetic class-field/norm input, not an unproved divisibility assertion. -/
theorem norm_precision_core (p r s j h : ℕ) [Fact p.Prime]
    (hr : r<p^(s+1)) (hj : h+s≤j)
    (u : AddMonoid.End C) (step : ∀ x, ∃ y : C, p • y=(u^r) x)
    (N : C →+ D) (surj : Function.Surjective N)
    (ker : ∀ x, N x=0 → ∃ y, x=∑ k ∈ Finset.Icc 1 (p^j), (p^j).choose k • (u^(k-1)) y)
    (x : C) : PowMultiple p h (N x) ↔ PowMultiple p h x := by
  apply norm_preimage_pow_multiple p h N surj _ x
  intro y hy
  obtain ⟨z,rfl⟩ := ker y hy
  exact multiple_weaken (by omega : h≤j-s) (whole_trace_precision p r s j hr u step z)

/-- A finite p-primary group cannot hide an extra exponent once its
next digit has vanished. -/
theorem exponent_detected_at_next_digit (p b e : ℕ)
    (finite : ∀ x : C, p^e • x=0)
    (collapse : ∀ x : C, PowMultiple p (b+1) (p^b • x)) (x : C) :
    p^b • x=0 := by
  have descend : ∀ i : ℕ, ∃ y : C, p^(b+i) • y=p^b • x := by
    intro i
    induction i with
    | zero => exact ⟨x,by simp⟩
    | succ i ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := collapse y
      refine ⟨z,?_⟩
      calc
        p^(b+(i+1)) • z = p^i • (p^(b+1) • z) := by
          rw [smul_smul,←pow_add]
          rw [show b+(i+1)=i+(b+1) by omega]
        _ = p^(b+i) • y := by rw [hz,smul_smul,←pow_add,Nat.add_comm i b]
        _ = p^b • x := hy
  obtain ⟨y,hy⟩ := descend e
  rw [←hy,pow_add,←smul_smul,finite,nsmul_zero]

/-- Applied separately to the reflection-minus classes, this detects
complete stabilization from one adequate lower exponent bound. -/
theorem norm_stops_if_lower_exponent (p b e : ℕ) (N : C →+ D)
    (finite : ∀ x : C, p^e • x=0) (lower : ∀ x : D, p^b • x=0)
    (precision : ∀ x : C, PowMultiple p (b+1) (N x) ↔ PowMultiple p (b+1) x) :
    ∀ x, N x=0 → x=0 := by
  have he (x : C) : p^b • x=0 := by
    apply exponent_detected_at_next_digit p b e finite _ x
    intro y
    apply (precision _).mp
    exact ⟨0,by rw [map_nsmul,lower,nsmul_zero]⟩
  intro x hx
  obtain ⟨y,hy⟩ := (precision x).mp ⟨0,by simp [hx]⟩
  rw [←hy,pow_succ',←smul_smul,he,nsmul_zero]

end Norm

end D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace

#print axioms D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace.width_compensates
#print axioms D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace.binomial_trace_divisibility
#print axioms D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace.one_trace_term
#print axioms D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace.whole_trace_precision

#print axioms D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace.norm_preimage_pow_multiple
#print axioms D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace.norm_precision_core

#print axioms D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace.exponent_detected_at_next_digit
#print axioms D5.S3.Arith.CyclotomicFields.BoundedWidthClassTrace.norm_stops_if_lower_exponent
