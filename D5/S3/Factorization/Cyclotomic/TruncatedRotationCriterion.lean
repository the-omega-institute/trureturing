/- GID: D5/S3/Factorization/Cyclotomic/TruncatedRotationCriterion
   generality: G
   mirror-B: D5/B/S3/Factorization/Cyclotomic/TruncatedRotationCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One exact shifted cyclotomic depth detects prime-power rotation in a nilpotent chain ring. -/
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Algebra.Field.ZMod

namespace ShiftedCyclotomic

variable {R : Type*} [CommRing R]

private def exactPower (t : R) (a : ℕ) (x : R) : Prop := ∃ u : Rˣ, x = t^a * (u : R)

private theorem exactPower_mul {t x y : R} {a b : ℕ}
    (hx : exactPower t a x) (hy : exactPower t b y) :
    exactPower t (a+b) (x*y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨u*v, ?_⟩
  rw [Units.val_mul, pow_add]
  ring

private theorem exactPower_prod {ι : Type*} (s : Finset ι) (t : R) (a : ι → ℕ) (f : ι → R)
    (h : ∀ i ∈ s, exactPower t (a i) (f i)) :
    exactPower t (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact exactPower_mul (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem pow_zero_from {t : R} {a b : ℕ} (h : t^a=0) (hab : a≤b) : t^b=0 := by
  rw [← Nat.add_sub_of_le hab, pow_add, h, zero_mul]

private theorem exactPower_eq_zero_iff {t x : R} {a m : ℕ}
    (ht : t^m=0) (hn : ∀ i<m, t^i≠0) (hx : exactPower t a x) :
    x=0 ↔ m≤a := by
  obtain ⟨u, rfl⟩ := hx
  constructor
  · intro h
    by_contra hh
    apply hn a (by omega)
    have h' := congrArg (fun z : R => z * (↑u⁻¹ : R)) h
    simpa [mul_assoc] using h'
  · intro h
    rw [pow_zero_from ht h, zero_mul]

/-- In a t-primary truncated chain, each residue is zero or a unit times an
exact power of t. The only needed local input is "outside tR implies unit". -/
private theorem normalForm (t x : R) (m : ℕ) (ht : t^m=0)
    (hl : ∀ z : R, IsUnit z ∨ ∃ y : R, z=t*y) :
    x=0 ∨ ∃ d<m, exactPower t d x := by
  have go (r : ℕ) : ∀ (k : ℕ) (z : R), k+r=m → t^k*z=x →
      x=0 ∨ ∃ d<m, exactPower t d x := by
    induction r with
    | zero =>
      intro k z hk hz
      have hm : k=m := by omega
      subst k
      left
      rw [← hz, ht, zero_mul]
    | succ r ih =>
      intro k z hk hz
      rcases hl z with ⟨u, hu⟩ | ⟨y, hy⟩
      · exact Or.inr ⟨k, by omega, u, by rw [← hz, hu]⟩
      · apply ih (k+1) y (by omega)
        rw [pow_succ, mul_assoc, ← hy, hz]
  exact go m 0 x (by simp) (by simp)

/-- The exact-depth cutoff is the same as divisibility by the corresponding
power of t, using the typed normalization rather than an assumed valuation. -/
private theorem exactPower_dvd_iff {t x : R} {a m r : ℕ} (ht : t^m=0)
    (hn : ∀ i<m, t^i≠0)
    (hl : ∀ z : R, IsUnit z ∨ ∃ y : R, z=t*y)
    (hd : a<m) (hx : exactPower t a x) :
    t^r ∣ x ↔ r≤a := by
  constructor
  · rintro ⟨y, hy⟩
    rcases normalForm t y m ht hl with hzero | ⟨b, hb, hby⟩
    · have hz : x=0 := by simp [hy,hzero]
      have ha := (exactPower_eq_zero_iff ht hn hx).mp hz
      omega
    · by_contra hle
      have hpos : a<r+b := by omega
      obtain ⟨v, hv0⟩ := hby
      have hv : x=t^(r+b)*(v:R) := by rw [hy,hv0,pow_add,mul_assoc]
      obtain ⟨u, hu⟩ := hx
      have hL : exactPower t (m-a-1+a) (t^(m-a-1)*x) := by
        apply exactPower_mul
        · exact ⟨1, by simp⟩
        · exact ⟨u, hu⟩
      have hR : exactPower t (m-a-1+(r+b)) (t^(m-a-1)*x) := by
        apply exactPower_mul
        · exact ⟨1, by simp⟩
        · exact ⟨v, hv⟩
      have hz := (exactPower_eq_zero_iff ht hn hR).mpr (by omega)
      have hc := (exactPower_eq_zero_iff ht hn hL).mp hz
      omega
  · intro hr
    obtain ⟨u, hu⟩ := hx
    exact ⟨t^(a-r)*(u:R), by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hr, ← hu]⟩


/-- For a twisted product with known normalized factors, vanishing is equivalent
to the exceptional factor being divisible by the exact residual power. -/
private theorem productVanish_iff {ι : Type*} (s : Finset ι) (t x : R) (a : ι → ℕ)
    (f : ι → R) (m : ℕ) (ht : t^m=0) (hn : ∀ i<m, t^i≠0)
    (hl : ∀ z : R, IsUnit z ∨ ∃ y : R, z=t*y)
    (h : ∀ i ∈ s, exactPower t (a i) (f i)) :
    t * (∏ i ∈ s, f i) * x = 0 ↔ t^(m-(1+∑ i ∈ s, a i)) ∣ x := by
  have hp : exactPower t (1+∑ i ∈ s, a i) (t * (∏ i ∈ s, f i)) :=
    exactPower_mul ⟨1, by simp⟩ (exactPower_prod s t a f h)
  rcases normalForm t x m ht hl with hx | ⟨d, hd, hx⟩
  · simp [hx]
  · rw [exactPower_eq_zero_iff ht hn (exactPower_mul hp hx), exactPower_dvd_iff ht hn hl hd hx]
    omega


private theorem unitAdd_t (t y : R) (u : Rˣ) (m : ℕ) (ht : t^m=0) :
    IsUnit ((u:R)+t*y) := by
  have hnil : IsNilpotent (t*(y*(↑u⁻¹ : R))) := by
    refine ⟨m, ?_⟩
    rw [mul_pow, ht, zero_mul]
  have H := u.isUnit.mul hnil.isUnit_one_add
  convert H using 1
  rw [mul_add, mul_one]
  congr 1
  calc
    t*y = ((u:R)*(↑u⁻¹:R))*(t*y) := by simp
    _ = (u:R)*(t*(y*(↑u⁻¹:R))) := by ring

private theorem splitPower {t : R} {a b : ℕ} (h : a<b) :
    t^b = t^a*t*t^(b-a-1) := by
  rw [← pow_succ, ← pow_add]
  congr 1
  omega

/-- Non-tied shifted cyclotomic factor: its supplied coefficient shape is exactly
constant P plus monic t^d plus a multiple of P*t. -/
private theorem untiedFactor (t P c : R) (e d m : ℕ) (ht : t^m=0)
    (hp : exactPower t e P) (hne : d≠e) :
    exactPower t (min e d) (P+t^d+P*t*c) := by
  obtain ⟨u, hu⟩ := hp
  by_cases h : e<d
  · rw [min_eq_left (Nat.le_of_lt h), hu, splitPower h]
    obtain ⟨v, hv⟩ := unitAdd_t t (t^(d-e-1)+(u:R)*c) u m ht
    refine ⟨v, ?_⟩
    rw [hv]
    ring
  · have hd : d<e := by omega
    rw [min_eq_right (Nat.le_of_lt hd), hu, splitPower hd]
    obtain ⟨v, hv⟩ := unitAdd_t t (t^(e-d-1)*(u:R)*(1+t*c)) (1:Rˣ) m ht
    refine ⟨v, ?_⟩
    rw [hv]
    simp only [Units.val_one]
    ring

/-- Consumed endpoint: after the polynomial factorization has been supplied,
the rotation relation is precisely one divisibility test at the exceptional
shifted cyclotomic factor, with every nonexceptional depth derived. -/
private theorem exceptionalCriterion {ι : Type*} (s : Finset ι) (t P F : R)
    (d : ι → ℕ) (c : ι → R) (e m : ℕ)
    (ht : t^m=0) (hn : ∀ i<m, t^i≠0)
    (hl : ∀ z : R, IsUnit z ∨ ∃ y : R, z=t*y)
    (hp : exactPower t e P) (hne : ∀ i∈s,d i≠e) :
    t * (∏ i ∈ s, (P+t^(d i)+P*t*(c i))) * F = 0 ↔
      t^(m-(1+∑ i ∈ s,min e (d i))) ∣ F :=
  productVanish_iff s t F (fun i => min e (d i))
    (fun i => P+t^(d i)+P*t*(c i)) m ht hn hl
    (fun i hi => untiedFactor t P (c i) e (d i) m ht hp (hne i hi))


private def factor (t : R) (p i : ℕ) : R :=
  ∑ j ∈ Finset.range p, ((1+t)^(p^i))^j

private theorem shiftFactorization (t : R) (p n : ℕ) :
    (1+t)^(p^n)-1 = t * (∏ i ∈ Finset.range n, factor t p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, pow_mul, ← geom_sum_mul, Finset.prod_range_succ, ← mul_assoc, ← ih]
    exact mul_comm _ _

/-- Literal rotation equation, supplied only with the non-tied coefficient
shape of the prime-cyclotomic evaluations and the chain-ring hypotheses. -/
private theorem rotationCriterion (t : R) (p n k e m : ℕ)
    (hk : k<n)
    (ht : t^m=0) (hn : ∀ i<m, t^i≠0)
    (hl : ∀ z : R, IsUnit z ∨ ∃ y : R, z=t*y)
    (d : ℕ → ℕ) (c : ℕ → R)
    (hp : exactPower t e (p:R))
    (hne : ∀ i ∈ (Finset.range n).erase k, d i≠e)
    (hcoeff : ∀ i ∈ (Finset.range n).erase k,
      factor t p i = (p:R)+t^(d i)+(p:R)*t*(c i)) :
    (1+t)^(p^n)=1 ↔
      t^(m-(1+∑ i ∈ (Finset.range n).erase k,min e (d i))) ∣ factor t p k := by
  have hmem : k ∈ Finset.range n := Finset.mem_range.mpr hk
  have hprod : (∏ i ∈ (Finset.range n).erase k, factor t p i) =
      ∏ i ∈ (Finset.range n).erase k, ((p:R)+t^(d i)+(p:R)*t*(c i)) :=
    Finset.prod_congr rfl hcoeff
  rw [← sub_eq_zero, shiftFactorization, ← Finset.prod_erase_mul _ _ hmem,
    ← mul_assoc, hprod]
  exact exceptionalCriterion _ t (p:R) (factor t p k) d c e m ht hn hl hp hne

end ShiftedCyclotomic

open Polynomial
open scoped BigOperators

namespace PrimeShift

private noncomputable def G (R : Type*) [CommRing R] (p i : ℕ) : R[X] :=
  ∑ j ∈ Finset.range p, ((1 + X)^(p^i))^j

private theorem modP (p i : ℕ) (hp : p.Prime) :
    G (ZMod p) p i = X^(p^i*(p-1)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hm : ¬p ∣ (1 : ℕ) := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hc := cyclotomic_mul_prime_pow_eq (ZMod p) hm (k := i+1) (Nat.succ_pos i)
  rw [Nat.mul_one, cyclotomic_one] at hc
  have hdeg : p^(i+1)-p^i = p^i*(p-1) := by rw [pow_succ, Nat.mul_sub_left_distrib, Nat.mul_one]
  simp only [Nat.add_sub_cancel] at hc
  rw [hdeg] at hc
  have hcomp := congrArg (fun f : (ZMod p)[X] => f.comp (1+X)) hc
  rw [cyclotomic_prime_pow_eq_geom_sum hp] at hcomp
  simpa [G, Polynomial.sum_comp, add_comm] using hcomp

private theorem shape (p i : ℕ) (hp : p.Prime) :
    ∃ C0 : ℤ[X], G ℤ p i = C (p:ℤ) + X^(p^i*(p-1)) + C (p:ℤ)*X*C0 := by
  let d := p^i*(p-1)
  let A : ℤ[X] := G ℤ p i - (C (p:ℤ) + X^d)
  let f : ℤ →+* ZMod p := Int.castRingHom _
  have hG : (G ℤ p i).map f = G (ZMod p) p i := by
    rw [G, G, Polynomial.map_sum]
    simp
  have hmap : A.map f = 0 := by
    simp [A, hG, modP p i hp, f, d]
  have hpA : C (p:ℤ) ∣ A := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (A.coeff j) p).mp
    simpa [coeff_map, f] using congrArg (fun q : (ZMod p)[X] => q.coeff j) hmap
  obtain ⟨Q,hQ⟩ := hpA
  have hd : d ≠ 0 := by
    dsimp [d]; exact Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt)
  have hz : A.eval 0 = 0 := by
    simp [A,G,zero_pow hd, eval_finsetSum]
  have hq : Q.eval 0 = 0 := by
    have hh := congrArg (Polynomial.eval 0) hQ
    rw [hz, eval_mul, eval_C] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast hp.ne_zero)
  have hX : (X : ℤ[X]) ∣ Q := by
    rw [X_dvd_iff]; simpa [coeff_zero_eq_eval_zero] using hq
  obtain ⟨U,hU⟩ := hX
  refine ⟨U,?_⟩
  change G ℤ p i = C (p:ℤ)+X^d+C (p:ℤ)*X*U
  rw [hU, ← mul_assoc] at hQ
  change G ℤ p i - (C (p:ℤ)+X^d) = C (p:ℤ)*X*U at hQ
  simpa [add_comm] using sub_eq_iff_eq_add.mp hQ

end PrimeShift

namespace ShiftedCyclotomic
open Polynomial
variable {R : Type*} [CommRing R]

private theorem evaluatedShape (t : R) (p i : ℕ) (hp : p.Prime) :
    ∃ c : R, factor t p i = (p:R)+t^(p^i*(p-1))+(p:R)*t*c := by
  obtain ⟨Q,hQ⟩ := PrimeShift.shape p i hp
  refine ⟨Q.eval₂ (Int.castRingHom R) t,?_⟩
  have he := congrArg (Polynomial.eval₂ (Int.castRingHom R) t) hQ
  simpa [PrimeShift.G, factor, eval₂_finsetSum, eval₂_pow, eval₂_add, eval₂_one, eval₂_X] using he

/-- For a prime in a nilpotent chain ring, when its uniformizer depth equals
the degree of one shifted prime-power cyclotomic factor, the rotation relation
is precisely a divisibility condition on that factor. -/
theorem primeRotationCriterion (t : R) (p n k m : ℕ) (hprime : p.Prime)
    (hk : k < n) (ht : t^m = 0) (hn : ∀ i<m, t^i ≠ 0)
    (hl : ∀ z : R, IsUnit z ∨ ∃ y : R, z=t*y)
    (hp : ∃ u : Rˣ, (p:R)=t^(p^k*(p-1))*(u:R)) :
    (1+t)^(p^n)=1 ↔
      t^(m-(1+∑ i ∈ (Finset.range n).erase k,min (p^k*(p-1)) (p^i*(p-1)))) ∣
        (cyclotomic (p^(k+1)) R).eval (1+t) := by
  rw [cyclotomic_prime_pow_eq_geom_sum hprime, eval_finsetSum]
  simp only [eval_pow, eval_X]
  change (1+t)^(p^n)=1 ↔ _ ∣ factor t p k
  classical
  choose c hc using fun i => evaluatedShape t p i hprime
  refine rotationCriterion t p n k (p^k*(p-1)) m hk ht hn hl
    (fun i => p^i*(p-1)) c hp (fun i hi => ?_) (fun i _ => hc i)
  have hne := Finset.ne_of_mem_erase hi
  have hpos : 0 < p-1 := Nat.sub_pos_of_lt hprime.one_lt
  have hmono : StrictMono (fun i : ℕ => p^i*(p-1)) := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_right ((pow_right_strictMono₀ hprime.one_lt) hij) hpos
  exact fun h => hne (hmono.injective h)

#print axioms ShiftedCyclotomic.primeRotationCriterion
end ShiftedCyclotomic
