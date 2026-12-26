/- GID: D5/S3/Arith/CyclotomicFields/MarkedNormPolynomialKernel
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/MarkedNormPolynomialKernel
   mirror-E: none(waiver:cyclotomic-marked-polynomial-kernel)
   anchors: []
   utility: none
   digest: Actual composite trace-polynomial kernels become cyclic fixed marked kernels without a source exponent cutoff. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.MarkedNormPolynomialKernel
open OrdinaryGoldenGenus

/-- The literal norm polynomial evaluated in the additive endomorphism ring. -/
def normPoly {A : Type*} [AddCommGroup A] (S : AddMonoid.End A) (m : ℕ) :
    AddMonoid.End A := ∑ i ∈ Finset.range m,S^i

private theorem normPoly_comm_pow {A : Type*} [AddCommGroup A]
    (S : AddMonoid.End A) (m k : ℕ) :
    normPoly S m * S^k = S^k * normPoly S m := by
  unfold normPoly
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←pow_add,←pow_add,Nat.add_comm i k]

private theorem normPoly_add {A : Type*} [AddCommGroup A]
    (S : AddMonoid.End A) (m n : ℕ) :
    normPoly S (m+n)=normPoly S m+normPoly S n*S^m := by
  unfold normPoly
  rw [Finset.sum_range_add,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←pow_add,Nat.add_comm]

private theorem normPoly_mul_factor {A : Type*} [AddCommGroup A]
    (S : AddMonoid.End A) (m n : ℕ) :
    ∃ V : AddMonoid.End A,normPoly S (m*n)=normPoly S m*V := by
  induction n with
  | zero => exact ⟨0,by simp [normPoly]⟩
  | succ n ih =>
      obtain ⟨V,hV⟩ := ih
      refine ⟨V+S^(m*n),?_⟩
      rw [Nat.mul_succ,normPoly_add,hV,mul_add]

private theorem normPoly_natural {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (S : AddMonoid.End A) (T : AddMonoid.End B) (q : A→+B)
    (h : ∀ a,q (S a)=T (q a)) (n : ℕ) (a : A) :
    q (normPoly S n a)=normPoly T n (q a) := by
  have hp (i : ℕ) : ∀ a : A,q ((S^i) a)=(T^i) (q a) := by
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ',pow_succ']
      change q (S ((S^i) a))=T ((T^i) (q a))
      rw [h,ih]
  induction n with
  | zero => simp [normPoly]
  | succ n ih =>
      simp only [normPoly,Finset.sum_range_succ] at ih ⊢
      change q ((∑ i ∈ Finset.range n,S^i) a+(S^n) a)=
        (∑ i ∈ Finset.range n,T^i) (q a)+(T^n) (q a)
      rw [map_add,ih,hp]

/-- Actual consecutive class-model norms whose kernels are cyclic trace
images compose to the shorter norm-polynomial image. This uses exact
polynomial factorization, not a scalar p-power kernel assumption. -/
theorem norm_polynomial_composite_kernel {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : AddMonoid.End A) (T : AddMonoid.End B) (q : A→+B) (r : B→+C)
    (p t b : ℕ) (htb : t≤b)
    (honto : Function.Surjective q) (hcomm : ∀ a,q (S a)=T (q a))
    (hq : ∀ a : A,q a=0 ↔ ∃ x : A,a=normPoly S (p^b) x)
    (hr : ∀ a : B,r a=0 ↔ ∃ x : B,a=normPoly T (p^t) x)
    (a : A) :
    r (q a)=0 ↔ ∃ x : A,a=normPoly S (p^t) x := by
  constructor
  · intro ha
    obtain ⟨z,hz⟩ := (hr _).mp ha
    obtain ⟨v,hv⟩ := honto z
    have hd : q (a-normPoly S (p^t) v)=0 := by
      rw [map_sub,normPoly_natural S T q hcomm,hv,hz,sub_self]
    obtain ⟨w,hw⟩ := (hq _).mp hd
    have hp : p^b=p^t*p^(b-t) := by rw [←pow_add,Nat.add_sub_of_le htb]
    obtain ⟨V,hV⟩ := normPoly_mul_factor S (p^t) (p^(b-t))
    have he : normPoly S (p^b)=normPoly S (p^t)*V := by rw [hp,hV]
    refine ⟨v+V w,?_⟩
    rw [map_add]
    change a=normPoly S (p^t) v+(normPoly S (p^t)*V) w
    rw [←he,←hw]
    abel
  · rintro ⟨x,rfl⟩
    apply (hr _).mpr
    exact ⟨q x,normPoly_natural S T q hcomm _ _⟩

private theorem normPoly_orbitWord {A : Type*} [AddCommGroup A]
    (S : AddMonoid.End A) (m : ℕ) (u P : A)
    (hP : normPoly S m u=P) (hfix : S P=P)
    (w : List (ℕ × ℤ)) :
    normPoly S m (orbitWord S u w)=aug w • P := by
  have hcomm (a : A) :
      normPoly S m (S a)=S (normPoly S m a) := by
    have h := congrArg (fun E : AddMonoid.End A => E a) (normPoly_comm_pow S m 1)
    rw [pow_one] at h
    change normPoly S m (S a)=S (normPoly S m a) at h
    exact h
  have hpow (k : ℕ) : normPoly S m (power S k u)=P := by
    induction k with
    | zero => exact hP
    | succ k ih =>
      change normPoly S m (S (power S k u))=P
      rw [hcomm,ih,hfix]
  induction w with
  | nil => simp [orbitWord,aug]
  | cons a w ih =>
    simp only [orbitWord,aug,List.map_cons,List.sum_cons] at ih ⊢
    rw [map_add,map_zsmul,hpow,ih,add_zsmul]

private theorem normPoly_fixed_multiple {A : Type*} [AddCommGroup A]
    (S : AddMonoid.End A) (m n : ℕ) (a : A)
    (hfix : S (normPoly S m a)=normPoly S m a) :
    normPoly S (m*n) a=n • normPoly S m a := by
  have hp (k : ℕ) : (S^k) (normPoly S m a)=normPoly S m a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change S ((S^k) (normPoly S m a))=normPoly S m a
      rw [ih,hfix]
  induction n with
  | zero => simp [normPoly]
  | succ n ih =>
      rw [Nat.mul_succ,normPoly_add,normPoly_comm_pow]
      change normPoly S (m*n) a+(S^(m*n)) (normPoly S m a)=
        (n+1) • normPoly S m a
      rw [ih,hp,succ_nsmul]

/-- A genuine fixed mark obtained by the shorter norm polynomial from an
orbit generator makes the entire composite norm kernel cyclic, fixed,
and killed by the relative degree. No annihilation by p^s of the source
class group is required; the absolute norm polynomial alone vanishes.
The field argument supplies the orbit generator from exact marked genus
depth and identifies the actual consecutive norm kernels. -/
theorem marked_norm_polynomial_kernel {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : AddMonoid.End A) (T : AddMonoid.End B) (q : A→+B) (r : B→+C)
    (p t b s : ℕ) (htb : t≤b) (hts : t≤s)
    (honto : Function.Surjective q) (hcomm : ∀ a,q (S a)=T (q a))
    (hq : ∀ a : A,q a=0 ↔ ∃ x : A,a=normPoly S (p^b) x)
    (hr : ∀ a : B,r a=0 ↔ ∃ x : B,a=normPoly T (p^t) x)
    (habs : ∀ a : A,normPoly S (p^s) a=0)
    (u P : A) (hP : normPoly S (p^t) u=P) (hfix : S P=P)
    (hcyclic : ∀ a : A,∃ w : List (ℕ × ℤ),a=orbitWord S u w) :
    (∀ a : A,r (q a)=0 ↔ ∃ j : ℤ,a=j • P) ∧
    (∀ a : A,r (q a)=0 → S a=a ∧ p^(s-t) • a=0) := by
  have hgen (a : A) : ∃ j : ℤ,normPoly S (p^t) a=j • P := by
    obtain ⟨w,rfl⟩ := hcyclic a
    exact ⟨aug w,normPoly_orbitWord S _ u P hP hfix w⟩
  have hmain (a : A) : r (q a)=0 ↔ ∃ j : ℤ,a=j • P := by
    rw [norm_polynomial_composite_kernel S T q r p t b htb honto hcomm hq hr]
    constructor
    · rintro ⟨x,rfl⟩
      exact hgen x
    · rintro ⟨j,rfl⟩
      exact ⟨j • u,by rw [map_zsmul,hP]⟩
  refine ⟨hmain,?_⟩
  intro a ha
  obtain ⟨j,hj⟩ := (hmain a).mp ha
  have hfixed : S a=a := by rw [hj,map_zsmul,hfix]
  refine ⟨hfixed,?_⟩
  obtain ⟨x,hx⟩ := (norm_polynomial_composite_kernel S T q r p t b htb
    honto hcomm hq hr a).mp ha
  have hb : S (normPoly S (p^t) x)=normPoly S (p^t) x := by simpa only [←hx] using hfixed
  have he := normPoly_fixed_multiple S (p^t) (p^(s-t)) x hb
  have hp : p^t*p^(s-t)=p^s := by rw [←pow_add,Nat.add_sub_of_le hts]
  rw [hp,habs,←hx] at he
  exact he.symm

#print axioms norm_polynomial_composite_kernel
#print axioms marked_norm_polynomial_kernel
end D5.S3.Arith.CyclotomicFields.MarkedNormPolynomialKernel
