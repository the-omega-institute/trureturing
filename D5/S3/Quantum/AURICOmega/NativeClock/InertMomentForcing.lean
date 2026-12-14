/- GID: D5/S3/Quantum/AURICOmega/NativeClock/InertMomentForcing
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each inert prime at least seven divides every native address count at its obstruction degree. -/

import D5.S3.Quantum.AURICOmega.NativeClock.InertMomentEndpointAlgebra

/-!
The residue obstruction vanishes on the native circle.

Its target moment functional is nonzero by an exact endpoint calculation.

The opposite direction requires the separate lower-order construction.

[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901).
[Author's proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528).
-/

namespace D5.S3.Quantum.AURICOmega.NativeClock

noncomputable section

open Polynomial Polynomial.Chebyshev


open QuadraticAlgebra NativeCircleEndpointTable NativeCircleEndpointPhases

namespace NativeCircleFourCases

variable (p : ℕ) [Fact p.Prime]

private abbrev K := ZMod p

private theorem small_nonzero (h7 : 7 < p) (n : ℕ) (hn : 0 < n) (h : n ≤ 7) :
    (n : K p) ≠ 0 := by
  intro hz
  exact (by omega : ¬p ≤ n) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp hz))

private theorem of_nonzero_factor {n : ℕ} {c : K p} (hc : c ≠ 0)
    (h : c*(n : K p) = 0) : p ∣ n :=
  (ZMod.natCast_eq_zero_iff n p).mp ((mul_eq_zero.mp h).resolve_left hc)

private theorem cubic_observation (h7 : 7 < p) (u v : Space p)
    (h : (u*(W p*Wquad p)+v*(V p*Vquad p)).im = 0) :
    -6140*u.im-603*u.re + (1396*v.im-475*v.re) = 0 := by
  obtain ⟨hW,hV,_,_⟩ := table_coefficients p h7
  let C := fun x : K p => (QuadraticAlgebra.C x : Space p)
  have h' : (u*(C 7680*(W p*Wquad p))+v*(C 7680*(V p*Vquad p))).im = 0 := by
    rw [show u*(C 7680*(W p*Wquad p))+v*(C 7680*(V p*Vquad p)) =
      C 7680*(u*(W p*Wquad p)+v*(V p*Vquad p)) by ring]
    simp only [C,QuadraticAlgebra.im_mul,QuadraticAlgebra.C,h,mul_zero,zero_mul,add_zero]
  change (u*(QuadraticAlgebra.C 7680*(W p*Wquad p))+
    v*(QuadraticAlgebra.C 7680*(V p*Vquad p))).im = 0 at h'
  rw [hW,hV] at h'
  simp only [QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul,zero_mul,add_zero] at h'
  linear_combination h'

private theorem quadratic_observation (h7 : 7 < p) (u v : Space p)
    (h : (u*Wquad p+v*Vquad p).im = 0) :
    -507*u.im-8*u.re + (-251*v.im+56*v.re) = 0 := by
  obtain ⟨_,_,hW,hV⟩ := table_coefficients p h7
  let C := fun x : K p => (QuadraticAlgebra.C x : Space p)
  have h' : (u*(C 480*Wquad p)+v*(C 480*Vquad p)).im = 0 := by
    rw [show u*(C 480*Wquad p)+v*(C 480*Vquad p) =
      C 480*(u*Wquad p+v*Vquad p) by ring]
    simp only [C,QuadraticAlgebra.im_mul,QuadraticAlgebra.C,h,mul_zero,zero_mul,add_zero]
  change (u*(QuadraticAlgebra.C 480*Wquad p)+
    v*(QuadraticAlgebra.C 480*Vquad p)).im = 0 at h'
  rw [hW,hV] at h'
  simp only [QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul,zero_mul,add_zero] at h'
  linear_combination h'

/-- The two real-Frobenius cases yield the first two exceptional numerators. -/
private theorem cubic_zero_forces (h7 : 7 < p) (u v : Space p)
    (hu : u^2 = 1) (hv : v^2 = 1) (hvstar : star v = v)
    (h : (u*(W p*Wquad p)+v*(V p*Vquad p)).im = 0) :
    (star u = u → p ∣ 539) ∧ (star u = -u → p ∣ 481603) := by
  have hv1 : v^2 = QuadraticAlgebra.C (1 : K p) := hv
  have hu1 : u^2 = QuadraticAlgebra.C (1 : K p) := hu
  obtain ⟨hvi,hvr⟩ := (pieces p h7 v 1 hv1).1 hvstar
  have he := cubic_observation p h7 u v h
  have h2 : (2 : K p) ≠ 0 := small_nonzero p h7 2 (by decide) (by decide)
  have h3 : (3 : K p) ≠ 0 := small_nonzero p h7 3 (by decide) (by decide)
  have h5 : (5 : K p) ≠ 0 := small_nonzero p h7 5 (by decide) (by decide)
  constructor
  · intro hstar
    obtain ⟨hui,hur⟩ := (pieces p h7 u 1 hu1).1 hstar
    have eq : (603*u.re)^2 = (475*v.re)^2 := by
      have lin : 603*u.re = -(475*v.re) := by simp only [hui,hvi,mul_zero] at he; linear_combination -he
      rw [lin]; ring
    apply of_nonzero_factor p (c := 256) (by simpa only [show (256 : K p) = 2^8 by norm_num] using pow_ne_zero 8 h2)
    linear_combination eq -603^2*hur+475^2*hvr
  · intro hstar
    obtain ⟨hur,hui⟩ := (pieces p h7 u 1 hu1).2 hstar
    have eq : (6140*u.im)^2 = (475*v.re)^2 := by
      have lin : 6140*u.im = -(475*v.re) := by simp only [hur,hvi,mul_zero,sub_zero,zero_sub] at he; linear_combination -he
      rw [lin]; ring
    have h75 : (75 : K p) ≠ 0 := by rw [show (75 : K p) = 3*5^2 by norm_num]; exact mul_ne_zero h3 (pow_ne_zero _ h5)
    apply of_nonzero_factor p (c := 75) h75
    linear_combination 7*eq-6140^2*hui+7*475^2*hvr

/-- The two conjugating-Frobenius cases yield the last two numerators. -/
private theorem quadratic_zero_forces (h7 : 7 < p) (u v : Space p)
    (hu : u^2 = QuadraticAlgebra.C (137/256 : K p))
    (hv : v^2 = QuadraticAlgebra.C (9/256 : K p))
    (hvstar : star v = v) (h : (u*Wquad p+v*Vquad p).im = 0) :
    (star u = u → p ∣ 19) ∧ (star u = -u → p ∣ 778181) := by
  obtain ⟨hvi,hvr⟩ := (pieces p h7 v (9/256) hv).1 hvstar
  have he := quadratic_observation p h7 u v h
  have h2 : (2 : K p) ≠ 0 := small_nonzero p h7 2 (by decide) (by decide)
  have h3 : (3 : K p) ≠ 0 := small_nonzero p h7 3 (by decide) (by decide)
  have h5 : (5 : K p) ≠ 0 := small_nonzero p h7 5 (by decide) (by decide)
  have h256 : (256 : K p) ≠ 0 := by rw [show (256 : K p) = 2^8 by norm_num]; exact pow_ne_zero _ h2
  have hvn : 256*v.re^2 = 9 := by rw [hvr, mul_div_cancel₀ _ h256]
  constructor
  · intro hstar
    obtain ⟨hui,hur⟩ := (pieces p h7 u (137/256) hu).1 hstar
    have hun : 256*u.re^2 = 137 := by rw [hur, mul_div_cancel₀ _ h256]
    have eq : (8*u.re)^2 = (56*v.re)^2 := by
      have lin : 8*u.re = 56*v.re := by simp only [hui,hvi,mul_zero,zero_sub,zero_add] at he; linear_combination -he
      rw [lin]
    have h1024 : (1024 : K p) ≠ 0 := by rw [show (1024 : K p) = 2^10 by norm_num]; exact pow_ne_zero _ h2
    apply of_nonzero_factor p (c := 1024) h1024
    linear_combination -256*eq+8^2*hun-56^2*hvn
  · intro hstar
    obtain ⟨hur,hui⟩ := (pieces p h7 u (137/256) hu).2 hstar
    have hun : 256*(7*u.im^2) = 137 := by rw [hui, mul_div_cancel₀ _ h256]
    have eq : (507*u.im)^2 = (56*v.re)^2 := by
      have lin : 507*u.im = 56*v.re := by simp only [hur,hvi,mul_zero,zero_add,sub_zero] at he; linear_combination -he
      rw [lin]
    have h45 : (45 : K p) ≠ 0 := by rw [show (45 : K p) = 3^2*5 by norm_num]; exact mul_ne_zero (pow_ne_zero _ h3) h5
    apply of_nonzero_factor p (c := 45) h45
    linear_combination 256*7*eq-507^2*hun+7*56^2*hvn


end NativeCircleFourCases

open QuadraticAlgebra NativeCircleEndpointTable NativeCircleEndpointPhases
open NativeCircleEndpointFrobenius

namespace NativeCircleEndpointPowerLaws

variable (p : ℕ) [Fact p.Prime]
private abbrev K := ZMod p

private theorem C_pow (a : K p) (n : ℕ) :
    (QuadraticAlgebra.C a : Space p)^n = QuadraticAlgebra.C (a^n) := by
  simp only [QuadraticAlgebra.C_eq_algebraMap, map_pow]

private theorem C_one : (QuadraticAlgebra.C (1 : K p) : Space p) = 1 := rfl

private theorem power_norm (a : Space p) (N : K p) (h : a*star a = QuadraticAlgebra.C N)
    (n : ℕ) : a^n*star (a^n) = QuadraticAlgebra.C (N^n) := by
  rw [star_pow, ← mul_pow, h, C_pow]

/-- Powers of an invertible endpoint factor have opposite conjugation signs
exactly when their Euler norm power is negative. -/
private theorem power_sign_data (hodd : p % 2 = 1) (a : Space p) (N ε : K p) (hN : N ≠ 0)
    (ha : a*star a = QuadraticAlgebra.C N) (he : N^((p-1)/2) = ε) :
    let k := (p-1)/2
    let m := k+1
    (a^p = a → (a^k)^2 = 1 ∧ star (a^k) = QuadraticAlgebra.C ε*a^k) ∧
      (a^p = star a →
        (a^m)^2 = QuadraticAlgebra.C N ∧ star (a^m) = QuadraticAlgebra.C ε*a^m) := by
  let k := (p-1)/2
  let m := k+1
  have hkp : k+k = p-1 := by dsimp [k]; omega
  have hmp : m+m = p+1 := by dsimp [m,k]; omega
  have hnp : p-1+1=p := by have := (Fact.out : p.Prime).one_le; omega
  have hun : a*(star a*QuadraticAlgebra.C N⁻¹) = 1 := by
    rw [← mul_assoc,ha,← QuadraticAlgebra.C_mul, mul_inv_cancel₀ hN,C_one]
  have hunit : IsUnit a :=
    ⟨⟨a,star a*QuadraticAlgebra.C N⁻¹,hun,by simpa only [mul_comm] using hun⟩,rfl⟩
  constructor
  · intro h
    have hpower : a^(p-1) = 1 := by
      apply hunit.mul_right_cancel
      rw [← pow_succ,hnp,h,one_mul]
    have hs : (a^k)^2 = 1 := by
      rw [pow_two, ← pow_add, hkp,hpower]
    have hnorm := power_norm p a N ha k
    rw [show N^k = ε from he] at hnorm
    refine ⟨hs, star_of_square_norm p (a^k) 1 ε one_ne_zero ?_ ?_⟩
    · rw [hs,C_one]
    · simpa only [one_mul] using hnorm
  · intro h
    have hs : (a^m)^2 = QuadraticAlgebra.C N := by
      rw [pow_two, ← pow_add,hmp,pow_succ',h,ha]
    have hnorm := power_norm p a N ha m
    rw [show N^m = N*ε by rw [show m=k+1 from rfl,pow_succ',show N^k=ε from he]] at hnorm
    exact ⟨hs, star_of_square_norm p (a^m) N ε hN hs hnorm⟩


end NativeCircleEndpointPowerLaws

open Polynomial QuadraticAlgebra NativeCircleEndpointTable NativeCircleFourCases
open NativeCircleEndpointFrobenius NativeCircleEndpointPowerLaws NativeCircleShiftedPrimitive


namespace NativeCircleGeneralEndpoint

variable (p : ℕ) [Fact p.Prime]
private abbrev K := ZMod p

private theorem nonzero_of_lt (n : ℕ) (hn : 0 < n) (h : n < p) : (n : K p) ≠ 0 := by
  intro hz
  exact (not_le_of_gt h) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp hz))

private theorem two_ne (h7 : 7 < p) : (2 : K p) ≠ 0 :=
  nonzero_of_lt p 2 (by decide) (by omega)
private theorem sixteen_ne (h7 : 7 < p) : (16 : K p) ≠ 0 := by
  rw [show (16 : K p) = 2^4 by norm_num]
  exact pow_ne_zero _ (two_ne p h7)
private theorem twoFiftySix_ne (h7 : 7 < p) : (256 : K p) ≠ 0 := by
  rw [show (256 : K p) = 16^2 by norm_num]
  exact pow_ne_zero _ (sixteen_ne p h7)

private theorem norms (h7 : 7 < p) :
    W p * star (W p) = QuadraticAlgebra.C (137/256 : K p) ∧
    V p * star (V p) = QuadraticAlgebra.C (9/256 : K p) := by
  have h16 := sixteen_ne p h7
  have h256 := twoFiftySix_ne p h7
  constructor <;> ext <;>
    simp [-mk_zero_eq_C,W,V, QuadraticAlgebra.C] <;>
    field_simp [h16,h256] <;> ring

def endpoint : Space p := ⟨1/2,1/8⟩

private theorem evaluated_shifts (h7 : 7 < p) :
    (plusCoordinate p).eval₂ (algebraMap _ _) (endpoint p) = W p ∧
    (minusCoordinate p).eval₂ (algebraMap _ _) (endpoint p) = V p := by
  have h2 := two_ne p h7
  have h16 := sixteen_ne p h7
  have h8 : (8 : K p) ≠ 0 := by
    rw [show (8 : K p) = 2^3 by norm_num]
    exact pow_ne_zero _ h2
  constructor <;> ext <;>
    simp [-mk_zero_eq_C,plusCoordinate,minusCoordinate,Polynomial.eval₂_mul,Polynomial.eval₂_add,
      Polynomial.eval₂_sub,endpoint,W,V,← QuadraticAlgebra.C_eq_algebraMap,
      QuadraticAlgebra.C,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;>
    field_simp [h2,h8,h16] <;> ring

private theorem evaluated_primitive (h7 : 7 < p) :
    let m := (p+1)/2
    (shiftedPrimitive p).eval₂ (algebraMap _ _) (endpoint p) =
      (W p)^m * Wquad p + (V p)^m * Vquad p := by
  obtain ⟨hw,hv⟩ := evaluated_shifts p h7
  unfold shiftedPrimitive
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_C,hw,hv, ← QuadraticAlgebra.C_eq_algebraMap, Wquad,Vquad]
  simp only [pow_succ]
  ring

/-- A zero in the explicit antiderivative at any unramified inert prime
forces divisibility by one of the four integer numerators. -/
private theorem endpoint_zero_forces_exception (h7 : 7 < p) (hinert : p % 4 = 3)
    (hz : ((shiftedPrimitive p).eval₂ (algebraMap _ _) (endpoint p)).im = 0) :
    p ∣ 539 ∨ p ∣ 481603 ∨ p ∣ 19 ∨ p ∣ 778181 := by
  let k := (p-1)/2
  let m := k+1
  have hodd : p%2=1 := by omega
  have hkm : (p+1)/2 = m := by dsimp [m,k]; omega
  have hkk : k+k = p-1 := by dsimp [k]; omega
  have h137 : (137 : K p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 137 p).mp he
    have hp : p.Prime := Fact.out
    have h := (Nat.dvd_prime_two_le (by norm_num : (137:ℕ).Prime) hp.two_le).mp hd
    omega
  have h3 := nonzero_of_lt p 3 (by decide) (by omega : 3 < p)
  change (3 : K p) ≠ 0 at h3
  have h9 : (9 : K p) ≠ 0 := by rw [show (9 : K p)=3^2 by norm_num]; exact pow_ne_zero _ h3
  have h7n : (7 : K p) ≠ 0 := nonzero_of_lt p 7 (by decide) (by omega)
  have h256 := twoFiftySix_ne p h7
  have hP (a : K p) : (a/256)^k = a^k := by
    rw [div_pow, show (256 : K p)=16^2 by norm_num, ← pow_mul,
      show 2*k = p-1 by omega, ZMod.pow_card_sub_one_eq_one (sixteen_ne p h7),div_one]
  have hVnorm : ((9/256 : K p)^k) = 1 := by
    rw [hP,show (9 : K p)=3^2 by norm_num,← pow_mul,show 2*k=p-1 by omega,
      ZMod.pow_card_sub_one_eq_one h3]
  obtain ⟨hW,hV⟩ := norms p h7
  have hwpow := power_sign_data p hodd (W p) (137/256) ((137 : K p)^k)
    (div_ne_zero h137 h256) hW (hP 137)
  have hvpow := power_sign_data p hodd (V p) (9/256) 1 (div_ne_zero h9 h256) hV hVnorm
  change ((W p)^p = W p → ((W p)^k)^2 = 1 ∧
      star ((W p)^k) = QuadraticAlgebra.C ((137 : K p)^k)*(W p)^k) ∧
    ((W p)^p = star (W p) → ((W p)^m)^2 = QuadraticAlgebra.C (137/256 : K p) ∧
      star ((W p)^m) = QuadraticAlgebra.C ((137 : K p)^k)*(W p)^m) at hwpow
  have hCpos : (QuadraticAlgebra.C (1 : K p) : Space p) = 1 := rfl
  simp only [hCpos,one_mul] at hvpow
  change ((V p)^p = V p → ((V p)^k)^2 = 1 ∧
      star ((V p)^k) = (V p)^k) ∧
    ((V p)^p = star (V p) → ((V p)^m)^2 = QuadraticAlgebra.C (9/256 : K p) ∧
      star ((V p)^m) = (V p)^m) at hvpow
  rw [evaluated_primitive p h7,hkm] at hz
  have hCneg : (QuadraticAlgebra.C (-1 : K p) : Space p) = -1 := by
    simp only [QuadraticAlgebra.C_eq_algebraMap,map_neg,map_one]
  rcases euler_sign p hodd 7 h7n with δ | δ
  · have hall (z : Space p) : z^p = z := by rw [endpoint_power p hodd z,δ,mul_one]
    obtain ⟨hs,ht⟩ := hwpow.1 (hall (W p))
    obtain ⟨hs',ht'⟩ := hvpow.1 (hall (V p))
    have h := cubic_zero_forces p h7 ((W p)^k) ((V p)^k) hs hs' ht' (by
      simpa only [m,pow_succ,mul_assoc] using hz)
    rcases euler_sign p hodd 137 h137 with ε | ε
    · exact Or.inl (h.1 (by simpa only [k,ε,hCpos,one_mul] using ht))
    · exact Or.inr (Or.inl (h.2 (by simpa only [k,ε,hCneg,neg_one_mul] using ht)))
  · have hall (z : Space p) : z^p = star z := by
      rw [endpoint_power p hodd z,δ,mul_neg_one]
      rcases z with ⟨x,y⟩
      simp [QuadraticAlgebra.star_mk]
    obtain ⟨hs,ht⟩ := hwpow.2 (hall (W p))
    obtain ⟨hs',ht'⟩ := hvpow.2 (hall (V p))
    have h := quadratic_zero_forces p h7 ((W p)^m) ((V p)^m) hs hs' ht' hz
    rcases euler_sign p hodd 137 h137 with ε | ε
    · exact Or.inr (Or.inr (Or.inl (h.1 (by simpa only [k,ε,hCpos,one_mul] using ht))))
    · exact Or.inr (Or.inr (Or.inr (h.2 (by simpa only [k,ε,hCneg,neg_one_mul] using ht))))


end NativeCircleGeneralEndpoint

open Polynomial Polynomial.Chebyshev QuadraticAlgebra NativeCircleEndpointTable
open NativeCircleShiftedPrimitive NativeCirclePrimitiveComparison NativeCircleGeneralEndpoint
open NativeCircleExceptionalResidues NativeCircleExceptionalPrimeList


namespace NativeCirclePrimitiveNonzero

variable (p : ℕ) [Fact p.Prime]
private abbrev K := ZMod p

private theorem two_ne (h7 : 7 ≤ p) : (2 : K p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hd
  omega

/-- The primitive has degree at most one higher than the first obstruction. -/
private theorem shifted_degree_le : (shiftedPrimitive p).natDegree ≤ (p+1)/2+2 := by
  have hw : (plusCoordinate p).natDegree ≤ 1 := by
    unfold plusCoordinate
    have hx : (X+1 : (K p)[X]).natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans
      simp
    apply natDegree_mul_le.trans
    simpa only [natDegree_C,add_zero] using hx
  have hv : (minusCoordinate p).natDegree ≤ 1 := by
    unfold minusCoordinate
    have hx : (X-1 : (K p)[X]).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      simp
    apply natDegree_mul_le.trans
    simpa only [natDegree_C,add_zero] using hx
  have hpow (Y : (K p)[X]) (hy : Y.natDegree ≤ 1) (c : K p) (i : ℕ) :
      (Polynomial.C c*Y^i).natDegree ≤ i := by
    apply (natDegree_C_mul_le _ _).trans
    simpa only [mul_one] using natDegree_pow_le_of_le i hy
  unfold shiftedPrimitive
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_sub_le _ _).trans
    exact max_le (hpow _ hw _ _) ((hpow _ hw _ _).trans (by omega))
  · apply (natDegree_add_le _ _).trans
    exact max_le (hpow _ hv _ _) ((hpow _ hv _ _).trans (by omega))

private theorem recurrence_degree (h7 : 7 ≤ p) : (recurrencePrimitive p).natDegree < p := by
  let m := (p+1)/2
  have hm : m+2 < p := by dsimp [m]; omega
  let : NeZero (2 : K p) := ⟨two_ne p h7⟩
  have hscaled (i : ℕ) :
      (Polynomial.C ((i : K p)⁻¹)*T (K p) (i : ℤ)).natDegree ≤ i :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_T]; simp)
  unfold recurrencePrimitive
  apply lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans _) hm
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_sub_le _ _).trans
    apply max_le (hscaled _)
    rw [show (2 : (K p)[X]) = Polynomial.C (2 : K p) from (C_eq_natCast 2).symm]
    exact (natDegree_C_mul_le _ _).trans ((hscaled m).trans (by omega))
  · exact (hscaled (m-2)).trans (by omega)

private theorem recurrence_endpoint (h7 : 7 ≤ p) :
    8*((recurrencePrimitive p).eval₂ (algebraMap _ _) (endpoint p)).im =
      primitiveCoefficient p := by
  let f : K p →+* Space p := algebraMap _ _
  have ht : (4 : K p) ≠ 0 := by
    rw [show (4 : K p) = 2^2 by norm_num]
    exact pow_ne_zero _ (two_ne p h7)
  have h4 : (8 : K p)*4⁻¹=2 := by field_simp [ht]; ring
  have hscaled (q : Space p) (c : K p) : (f c * q).im = c*q.im := by
    rw [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.im_mul]
    simp only [QuadraticAlgebra.C,zero_mul,add_zero]
  have heval (i : ℤ) :
      (T (K p) i).eval₂ f (endpoint p) = (T (Space p) i).eval (endpoint p) := by
    rw [← Polynomial.eval_map, map_T]
  rw [primitiveCoefficient_spec_coords]
  change 8*((recurrencePrimitive p).eval₂ f (endpoint p)).im = _
  unfold recurrencePrimitive
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    show (2 : (K p)[X]) = Polynomial.C (2 : K p) from (C_eq_natCast 2).symm,
    hscaled,QuadraticAlgebra.im_add,QuadraticAlgebra.im_sub,heval]
  rw [← mul_assoc,h4]
  simp only [endpoint, one_div]
  ring

private theorem nat_cast_nonzero_below (q n : ℕ) (h₀ : 0 < n) (h : n < q) :
    (n : ZMod q) ≠ 0 := fun hz =>
  (not_le_of_gt h) (Nat.le_of_dvd h₀ ((ZMod.natCast_eq_zero_iff n q).mp hz))

private theorem six_nonzero
    (h : p=7 ∨ p=11 ∨ p=19 ∨ p=331 ∨ p=2351 ∨ p=16607) :
    primitiveCoefficient p ≠ 0 := by
  have exceptional_values :
      @primitiveCoefficient 7 ⟨by norm_num⟩ = 6 ∧
      @primitiveCoefficient 11 ⟨by norm_num⟩ = 8 ∧
      @primitiveCoefficient 19 ⟨by norm_num⟩ = 10 ∧
      @primitiveCoefficient 331 ⟨by norm_num⟩ = 50 ∧
      @primitiveCoefficient 2351 ⟨by norm_num⟩ = 55 ∧
      @primitiveCoefficient 16607 ⟨by norm_num⟩ = 15328 := by
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    · decide +kernel
  obtain ⟨h7,h11,h19,h331,h2351,h16607⟩ := exceptional_values
  rcases h with h | h | h | h | h | h <;> subst p
  · rw [h7]; exact nat_cast_nonzero_below 7 6 (by decide) (by decide)
  · rw [h11]; exact nat_cast_nonzero_below 11 8 (by decide) (by decide)
  · rw [h19]; exact nat_cast_nonzero_below 19 10 (by decide) (by decide)
  · rw [h331]; exact nat_cast_nonzero_below 331 50 (by decide) (by decide)
  · rw [h2351]; exact nat_cast_nonzero_below 2351 55 (by decide) (by decide)
  · rw [h16607]; exact nat_cast_nonzero_below 16607 15328 (by decide) (by decide)

/-- The formal primitive of the native circle obstruction has a nonzero
normalized endpoint difference at every inert prime at least seven. -/
private theorem primitive_nonzero (h7 : 7 ≤ p) (hinert : p % 4 = 3) :
    ((shiftedPrimitive p).eval₂ (algebraMap _ _) (endpoint p)).im ≠ 0 := by
  intro hn
  have hcases : p=7 ∨ p∣539 ∨ p∣481603 ∨ p∣19 ∨ p∣778181 := by
    rcases eq_or_lt_of_le h7 with he | hl
    · exact Or.inl he.symm
    · exact Or.inr (endpoint_zero_forces_exception p hl hinert hn)
  have hprime : p.Prime := Fact.out
  have hpossible := candidate_prime p hprime hinert hcases
  have hds := shiftedPrimitive_derivative p h7 (by omega : p%2=1)
  have hdr := recurrencePrimitive_derivative p h7
  have hdeg := shifted_degree_le p
  have hIm := same_imaginary_endpoint p (by omega) (recurrence_degree p h7)
    (hds.trans hdr.symm) (endpoint p)
  have hr := recurrence_endpoint p h7
  rw [← hIm, hn, mul_zero] at hr
  exact six_nonzero p hpossible hr.symm


end NativeCirclePrimitiveNonzero

open Finset QuadraticAlgebra NativeCircleEndpointTable NativeCircleGeneralEndpoint

namespace NativeCircleEndpointMomentExpansion

variable (p : ℕ) [Fact p.Prime]
private abbrev K := ZMod p

private def scalar : K p →+* Space p := algebraMap _ _
private def component : Space p →+ K p where
  toFun := QuadraticAlgebra.im
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem im_scalar (a : K p) (x : Space p) :
    (scalar p a*x).im = a*x.im := by
  rw [show scalar p a = (QuadraticAlgebra.C a : Space p) from rfl,QuadraticAlgebra.im_mul]
  simp only [QuadraticAlgebra.C,zero_mul,add_zero]

private theorem omega_square : (QuadraticAlgebra.omega : Space p)^2 = scalar p 7 := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  simp only [zero_smul,add_zero,← QuadraticAlgebra.C_mul_eq_smul,mul_one]
  rfl

private theorem component_omega (i : ℕ) :
    ((QuadraticAlgebra.omega : Space p)^i).im =
      if i%2=1 then (7 : K p)^(i/2) else 0 := by
  let t : Space p := QuadraticAlgebra.omega
  have base : t^(2*(i/2)) = scalar p ((7 : K p)^(i/2)) := by
    rw [pow_mul,show t^2=scalar p 7 from omega_square p,map_pow]
  by_cases h : i%2=1
  · change (t^i).im = _
    rw [if_pos h]
    have hp : t^i = scalar p ((7 : K p)^(i/2))*t := by
      rw [← base,← pow_succ]
      congr 1 <;> omega
    rw [hp, im_scalar]
    simp [t]
  · change (t^i).im = _
    rw [if_neg h]
    have hp : t^i = scalar p ((7 : K p)^(i/2)) := by
      rw [← base]
      congr 1 <;> omega
    rw [hp]
    rfl

/-- Binomial expansion of the imaginary coefficient at a quadratic endpoint,
keeping exactly the odd powers of the square root. -/
private theorem imaginary_affine_power (a : K p) (n : ℕ) :
    ((scalar p a + (QuadraticAlgebra.omega : Space p))^n).im =
      ∑ i ∈ range (n+1), if i%2=1 then
        ((n.choose i : ℕ) : K p) * a^(n-i) * (7 : K p)^(i/2) else 0 := by
  have h := _root_.add_pow (QuadraticAlgebra.omega : Space p) (scalar p a) n
  rw [add_comm (QuadraticAlgebra.omega : Space p) (scalar p a)] at h
  rw [h]
  change component p (∑ i ∈ range (n+1), (QuadraticAlgebra.omega : Space p)^i *
        (scalar p a)^(n-i) * (n.choose i : Space p)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((QuadraticAlgebra.omega : Space p)^i*(scalar p a)^(n-i))*(n.choose i : Space p)).im = _
  rw [← map_pow, ← map_natCast (scalar p)]
  have hp : (QuadraticAlgebra.omega : Space p)^i *
          scalar p (a^(n-i)) * scalar p (n.choose i : K p) =
      scalar p ((n.choose i : K p)*a^(n-i))*(QuadraticAlgebra.omega : Space p)^i := by
    rw [map_mul]
    ring
  rw [hp, im_scalar, component_omega]
  split <;> simp


end NativeCircleEndpointMomentExpansion

open Finset QuadraticAlgebra NativeCircleEndpointTable NativeCircleGeneralEndpoint
open NativeCircleEndpointMomentExpansion

namespace NativeCircleEndpointMomentValue

variable (p : ℕ) [Fact p.Prime]
private abbrev K := ZMod p

/-- The prescribed rational binomial moment formula with its denominators
read directly in the finite field. -/
def targetInField (k : ℕ) : K p :=
  ∑ j ∈ range (k/2+1), ((k.choose (2*j) : ℕ) : K p) *
    (4 : K p)^(k-2*j)*(7 : K p)^j / ((8 : K p)^k*(↑(2*j+1) : K p))

private theorem nat_ne_of_lt (n : ℕ) (h₀ : 0 < n) (h : n < p) : (n : K p) ≠ 0 := by
  intro hz
  exact (not_le_of_gt h) (Nat.le_of_dvd h₀ ((ZMod.natCast_eq_zero_iff n p).mp hz))

private theorem affine_odd_reindex (k : ℕ) :
    (∑ i ∈ range (k+1+1), if i%2=1 then
      ((k+1).choose i : K p) * (4 : K p)^(k+1-i)*(7 : K p)^(i/2) else 0) =
    ∑ j ∈ range (k/2+1),
      ((k+1).choose (2*j+1) : K p) * (4 : K p)^(k-2*j)*(7 : K p)^j := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => 2*j+1) ?_ ?_ ?_ ?_
  · intro j hj
    have hm := mem_range.mp hj
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega),by omega⟩
  · intro a ha b hb he
    omega
  · intro i hi
    obtain ⟨ht,ho⟩ := mem_filter.mp hi
    have hlt := mem_range.mp ht
    exact ⟨i/2,mem_range.mpr (by omega),by omega⟩
  · intro j _
    simp only [show (2*j+1)/2 = j by omega,show k+1-(2*j+1)=k-2*j by omega]

/-- The normalized endpoint difference for a monomial primitive equals the
corresponding prescribed target moment in characteristic p. -/
private theorem endpoint_monomial_moment (h7 : 7 ≤ p) (k : ℕ) (hk : k ≤ (p+3)/2) :
    8*((endpoint p)^(k+1)).im / (↑(k+1) : K p) = targetInField p k := by
  let f : K p →+* Space p := algebraMap _ _
  let t : Space p := QuadraticAlgebra.omega
  have h2 : (2 : K p) ≠ 0 := nat_ne_of_lt p 2 (by decide) (by omega)
  have h8 : (8 : K p) ≠ 0 := by rw [show (8 : K p)=2^3 by norm_num]; exact pow_ne_zero _ h2
  have he : endpoint p = f ((8 : K p)⁻¹)*(f 4+t) := by
    ext <;> simp [-mk_zero_eq_C,endpoint,f,t,← QuadraticAlgebra.C_eq_algebraMap,
      QuadraticAlgebra.C,QuadraticAlgebra.omega,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;>
      field_simp [h2,h8] <;> ring
  have him (a : K p) (z : Space p) : (f a*z).im = a*z.im := by
    rw [← QuadraticAlgebra.C_eq_algebraMap,QuadraticAlgebra.im_mul]
    simp only [QuadraticAlgebra.C,zero_mul,add_zero]
  rw [he,mul_pow,← map_pow,him]
  have ha := imaginary_affine_power p (4 : K p) (k+1)
  change ((f 4+t)^(k+1)).im = _ at ha
  rw [ha,affine_odd_reindex p k]
  have h8pow : 8*((8 : K p)⁻¹)^(k+1) = ((8 : K p)⁻¹)^k := by
    rw [pow_succ',← mul_assoc,mul_inv_cancel₀ h8,one_mul]
  rw [← mul_assoc,h8pow]
  unfold targetInField
  conv_lhs => simp only [Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hJ := mem_range.mp hj
  have hm : (↑(k+1) : K p) ≠ 0 := nat_ne_of_lt p (k+1) (by omega) (by omega)
  have hjc : (↑(2*j+1) : K p) ≠ 0 := nat_ne_of_lt p (2*j+1) (by omega) (by omega)
  have hchoose : ((k+1).choose (2*j+1) : K p)/(↑(k+1) : K p) =
      (k.choose (2*j) : K p)/(↑(2*j+1) : K p) := by
    apply (div_eq_div_iff hm hjc).mpr
    have h := congrArg (fun n : ℕ => (n : K p)) (Nat.add_one_mul_choose_eq k (2*j))
    simp only [Nat.cast_mul] at h
    linear_combination -h
  calc
    _ = (((k+1).choose (2*j+1) : K p)/(↑(k+1) : K p)) *
        (((8 : K p)⁻¹)^k * (4 : K p)^(k-2*j)*(7 : K p)^j) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hchoose,inv_pow]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring


end NativeCircleEndpointMomentValue

open Finset
open PrimeLocalCircle NativeCircleEndpointMomentValue

namespace NativeCircleTargetReduction

variable (p : ℕ) [Fact p.Prime]

private theorem denominator_not_dvd (h7 : 7 ≤ p) (k j : ℕ)
    (hk : k ≤ (p+3)/2) (hj : j < k/2+1) : ¬p ∣ 8^k*(2*j+1) := by
  have hp : p.Prime := Fact.out
  have h8 : ¬p ∣ 8 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < (8:ℕ)) hd
    have hcases : p=7 ∨ p=8 := by omega
    rcases hcases with he|he
    · rw [he] at hd
      norm_num at hd
    · rw [he] at hp
      exact (by decide : ¬Nat.Prime 8) hp
  intro hd
  rcases hp.dvd_mul.mp hd with ho|ht
  · exact h8 (hp.dvd_of_dvd_pow ho)
  · have hsmall : 2*j+1 < p := by omega
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd (by omega) ht)

private theorem rational_local_term (n d : ℕ) (h : ¬p ∣ d) :
    ((n : ℚ)/(d : ℚ)) ∈ localRationals p Fact.out := by
  have hd := Rat.den_dvd (n : ℤ) (d : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at hd
  change ¬p ∣ ((n : ℚ)/(d : ℚ)).den
  intro hn
  exact h (Int.ofNat_dvd.mp ((Int.ofNat_dvd.mpr hn).trans hd))

/-- Reduction of the exact rational target moment agrees term by term with
the target formula used by the characteristic-p endpoint argument. -/
private theorem reduce_native_target_moment (h7 : 7 ≤ p) (k : ℕ) (hk : k ≤ (p+3)/2) :
    reduce (⟨nativeTargetMoment k, nativeTargetMoment_prime_local p Fact.out h7 k hk⟩ :
      localRationals p Fact.out) = targetInField p k := by
  let R := localRationals p (Fact.out : p.Prime)
  let num (j : ℕ) := k.choose (2*j)*4^(k-2*j)*7^j
  let den (j : ℕ) := 8^k*(2*j+1)
  let term (j : Fin (k/2+1)) : R :=
    ⟨(num j : ℚ)/(den j : ℚ), rational_local_term p (num j) (den j)
      (denominator_not_dvd p h7 k j hk j.isLt)⟩
  let x : R := ⟨nativeTargetMoment k,nativeTargetMoment_prime_local p (Fact.out : p.Prime) h7 k hk⟩
  have hx : x = ∑ j, term j := by
    apply Subtype.ext
    change nativeTargetMoment k = R.subtype (∑ j, term j)
    rw [map_sum]
    change nativeTargetMoment k = ∑ j : Fin (k/2+1), (num j : ℚ)/(den j : ℚ)
    exact (Fin.sum_univ_eq_sum_range (fun j => (num j : ℚ)/(den j : ℚ)) _).symm
  change reduce x = _
  rw [hx,map_sum]
  unfold targetInField
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h := reduce_of_ratio (term j) (num j : ℤ) (den j)
    (denominator_not_dvd p h7 k j hk j.isLt) (by change _ = _; rw [Int.cast_natCast])
  rw [h]
  change ((Int.ofNat (num j) : ℤ) : ZMod p)/(den j : ZMod p) = _
  have hcast : ((Int.ofNat (num j) : ℤ) : ZMod p) = (num j : ZMod p) :=
    Int.cast_natCast _
  rw [hcast]
  simp only [num,den,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]


end NativeCircleTargetReduction

open Finset Polynomial QuadraticAlgebra
open NativeCircleEndpointTable NativeCircleGeneralEndpoint NativeCircleEndpointMomentValue

namespace NativeCircleObstructionMoment

variable (p : ℕ) [Fact p.Prime]
private abbrev K := ZMod p

private def imHom : Space p →+ K p where
  toFun := QuadraticAlgebra.im
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem im_scalar (a : K p) (z : Space p) :
    ((algebraMap (K p) (Space p)) a*z).im = a*z.im := by
  rw [← QuadraticAlgebra.C_eq_algebraMap,QuadraticAlgebra.im_mul]
  simp only [QuadraticAlgebra.C,zero_mul,add_zero]

/-- The expected raw polynomial value computed from the exact target moments. -/
def targetAverage (d : ℕ) (P : (K p)[X]) : K p :=
  ∑ k ∈ range (d+1), P.coeff k * targetInField p k

/-- Finite-field endpoint evaluation of a primitive exactly computes the
moment functional of its derivative through its full degree. -/
private theorem endpoint_primitive_average (h7 : 7 ≤ p) (d : ℕ) (hd : d ≤ (p+3)/2)
    (F : (K p)[X]) (hF : F.natDegree ≤ d+1) :
    8*(F.eval₂ (algebraMap _ _) (endpoint p)).im = targetAverage p d F.derivative := by
  let f : K p →+* Space p := algebraMap _ _
  have hsum := eval₂_eq_sum_range' f (by omega : F.natDegree < d+2) (endpoint p)
  change 8*(F.eval₂ f (endpoint p)).im = _
  rw [hsum]
  change 8*imHom p (∑ i ∈ range (d+2), f (F.coeff i)*(endpoint p)^i) = _
  rw [map_sum,Finset.sum_range_succ']
  have hzero : imHom p (f (F.coeff 0)*(endpoint p)^0) = 0 := by
    change (f (F.coeff 0)*(endpoint p)^0).im = 0
    rw [im_scalar,pow_zero]
    change F.coeff 0 * (0 : K p) = 0
    exact mul_zero _
  rw [hzero,add_zero,mul_sum]
  unfold targetAverage
  apply Finset.sum_congr rfl
  intro k hk
  have hkr := mem_range.mp hk
  have hh := endpoint_monomial_moment p h7 k (by omega)
  have hn : (↑(k+1) : K p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff (k+1) p).mp h
    have hle := Nat.le_of_dvd (by omega : 0 < k+1) hdiv
    omega
  have he := (div_eq_iff hn).mp hh
  change 8*((f (F.coeff (k+1))*(endpoint p)^(k+1)).im) = _
  rw [im_scalar,coeff_derivative]
  push_cast at he ⊢
  linear_combination (F.coeff (k+1))*he


end NativeCircleObstructionMoment

open Polynomial Polynomial.Chebyshev
open NativeCircleObstructionMoment NativeCirclePrimitiveNonzero NativeCircleShiftedPrimitive

namespace NativeCircleObstructionAverage

variable (p : ℕ) [Fact p.Prime]

/-- Obstruction degree for an inert prime. -/
def obstructionDegree : ℕ := (p+3)/2

/-- This polynomial vanishes at the reduced first coordinates of the native circle. -/
noncomputable def obstruction : (ZMod p)[X] :=
  (X^2-1) * U (ZMod p) (↑((p-1)/2) : ℤ)

private theorem obstruction_degree_le (h7 : 7 ≤ p) :
    (obstruction p).natDegree ≤ obstructionDegree p := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  let : NeZero (2 : ZMod p) := ⟨h2⟩
  have hU : (U (ZMod p) (↑((p-1)/2) : ℤ)).natDegree ≤ (p-1)/2 := by
    rw [natDegree_U]
    generalize (p-1)/2 = k
    exact le_rfl
  have hX : (X^2-1 : (ZMod p)[X]).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    simp
  unfold obstruction obstructionDegree
  exact (natDegree_mul_le.trans (Nat.add_le_add hX hU)).trans (by omega)

/-- The prescribed target moments give a nonzero average to the residue obstruction. -/
private theorem obstruction_average_nonzero (h7 : 7 ≤ p) (hinert : p % 4 = 3) :
    targetAverage p (obstructionDegree p) (obstruction p) ≠ 0 := by
  have hdeg := shifted_degree_le p
  have hderivative := shiftedPrimitive_derivative p h7 (by omega : p % 2 = 1)
  have hsame : (p+1)/2-1 = (p-1)/2 := by omega
  rw [hsame] at hderivative
  have hcomputed := endpoint_primitive_average p h7 (obstructionDegree p) le_rfl
    (shiftedPrimitive p) (by unfold obstructionDegree; omega)
  rw [hderivative] at hcomputed
  change _ = targetAverage p (obstructionDegree p) (obstruction p) at hcomputed
  rw [← hcomputed]
  have h8 : (8 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < (8 : ℕ)) hd
    have hp : p=7 := by omega
    subst p
    norm_num at hd
  exact mul_ne_zero h8 (primitive_nonzero p h7 hinert)


end NativeCircleObstructionAverage

open Finset Polynomial
open D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation
open PrimeLocalCircle
open NativeCircleTargetReduction NativeCircleObstructionAverage NativeCircleObstructionMoment
open NativeCircleEndpointMomentValue

namespace NativeCircleInertOnset

variable (p : ℕ) [Fact p.Prime]
private abbrev Local := localRationals p (Fact.out : p.Prime)

private theorem clock_local (hinert : p % 4 = 3) {x : ℚ} (hx : Native x) :
    x ∈ Local p := by
  obtain ⟨a, b, _, _, hcoprime, rfl⟩ := hx
  let n := (b : ℤ)^2 - (a : ℤ)^2
  let den := b^2 + a^2
  have hden : ¬p ∣ den := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff den p).mpr hd
    apply (inert_reduced_aperture p a b hinert hcoprime).1
    simpa only [den, Nat.cast_add, Nat.cast_pow] using hz
  have hratio : clock a b = (n : ℚ)/den := by
    unfold clock n den
    push_cast
    rfl
  have hquot := Rat.den_dvd n (den : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, ← hratio] at hquot
  intro hd
  exact hden (Int.ofNat_dvd.mp ((Int.ofNat_dvd.mpr hd).trans hquot))

private theorem clock_eval_zero (hinert : p % 4 = 3) {x : ℚ} (hx : Native x) :
    (obstruction p).eval (reduce (⟨x, clock_local p hinert hx⟩ : Local p)) = 0 := by
  obtain ⟨a, b, _, _, hcoprime, rfl⟩ := hx
  let n := (b : ℤ)^2 - (a : ℤ)^2
  let den := b^2 + a^2
  have hw := inert_reduced_aperture p a b hinert hcoprime
  have hden : ¬p ∣ den := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff den p).mpr hd
    exact hw.1 (by simpa only [den, Nat.cast_add, Nat.cast_pow] using hz)
  have hratio : clock a b = (n : ℚ)/den := by
    unfold clock n den
    push_cast
    rfl
  rw [reduce_of_ratio _ n den hden hratio]
  unfold n den obstruction
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Nat.cast_add, Nat.cast_pow,
    eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  exact hw.2

/-- At the obstruction degree, exact native-circle moments force an inert prime
to divide the number of equally weighted observations. -/
private theorem dvd_of_exact_moments (h7 : 7 ≤ p) (hinert : p % 4 = 3)
    {N : ℕ} (x : Fin N → ℚ) (hnative : ∀ i, Native (x i))
    (hexact : ∀ k ≤ obstructionDegree p,
      (∑ i, x i ^ k) = (N : ℚ) * nativeTargetMoment k) :
    p ∣ N := by
  classical
  let d := obstructionDegree p
  let reduced (i : Fin N) : Local p := ⟨x i, clock_local p hinert (hnative i)⟩
  let z (i : Fin N) := reduce (reduced i)
  have hmoment (k : ℕ) (hk : k ≤ d) :
      (∑ i, z i ^ k) = (N : ZMod p) * targetInField p k := by
    let target : Local p := ⟨nativeTargetMoment k,
      nativeTargetMoment_prime_local p Fact.out h7 k hk⟩
    have hlocal : (∑ i, reduced i ^ k) = (N : Local p) * target := by
      apply Subtype.ext
      change (Local p).subtype (∑ i, reduced i ^ k) = (Local p).subtype (↑N * target)
      rw [map_sum, map_mul, map_natCast]
      simp only [map_pow]
      exact hexact k hk
    have hfield := congrArg (reduce : Local p →+* ZMod p) hlocal
    simpa only [map_sum, map_pow, map_mul, map_natCast, z, target,
      reduce_native_target_moment p h7 k hk] using hfield
  let H := obstruction p
  have hdeg : H.natDegree < d+1 := Nat.lt_succ_of_le (obstruction_degree_le p h7)
  have hsum : ∑ i, H.eval (z i) = 0 := sum_eq_zero fun i _ => clock_eval_zero p hinert (hnative i)
  simp only [eval_eq_sum_range' hdeg] at hsum
  rw [sum_comm] at hsum
  have hzero : (N : ZMod p) * targetAverage p d H = 0 := by
    rw [targetAverage, mul_sum, ← hsum]
    apply sum_congr rfl
    intro k hk
    rw [← mul_sum, hmoment k (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_left_comm]
  exact (ZMod.natCast_eq_zero_iff N p).mp
    ((mul_eq_zero.mp hzero).resolve_right (obstruction_average_nonzero p h7 hinert))


end NativeCircleInertOnset

open D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation
open PrimeLocalCircle

open NativeMomentPopulations

namespace InertMomentForcing

/-- At or above the obstruction degree, every exact interior native population
has a number of addresses divisible by the inert prime. -/
theorem inert_dvd_of_address_count (p d N : ℕ) (hp : p.Prime)
    (hinert : p % 4 = 3) (h7 : 7 ≤ p) (hd : (p+3)/2 ≤ d) (hN : N ∈ addressCounts d) :
    p ∣ N := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨xs,rfl,hx,hxs⟩ := hN
  apply NativeCircleInertOnset.dvd_of_exact_moments p h7 hinert
    (fun i => xs[i.val]) (fun i => (hx _ (List.getElem_mem i.isLt)).1)
  intro k hk
  rw [← List.sum_ofFn]
  rw [List.ofFn_getElem_eq_map xs (fun x : ℚ => x^k)]
  exact hxs k (hk.trans hd)

end InertMomentForcing

end

end D5.S3.Quantum.AURICOmega.NativeClock
