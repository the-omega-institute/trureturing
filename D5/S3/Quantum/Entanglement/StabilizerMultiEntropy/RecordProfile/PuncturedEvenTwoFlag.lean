/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PuncturedEvenTwoFlag
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PuncturedEvenTwoFlag
   mirror-E: none(waiver:symbolic-dyadic-walsh-rigidity)
   anchors: []
   utility: none
   digest: The attained total punctured Walsh mass of an even-binary two-record router, with all equality cases. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.PuncturedEvenBentRigidity

open scoped BigOperators
open Finset
namespace BentPunctured

instance cubeFinite : (n : ℕ) → Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := cubeFinite n; inferInstanceAs (Fintype (Bool × Cube n))

instance cubeDecEq : (n : ℕ) → DecidableEq (Cube n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => letI := cubeDecEq n; inferInstanceAs (DecidableEq (Bool × Cube n))

def zeroMask : (n : ℕ) → Cube n
  | 0 => ()
  | n+1 => (false, zeroMask n)

private theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show Fintype.card (Cube (n+1)) = Fintype.card (Bool × Cube n) from rfl,
      Fintype.card_prod, ih, pow_succ]
    simp [Nat.mul_comm]

private theorem sum_split {A : Type*} [AddCommMonoid A]
    (n : ℕ) (g : Cube (n+1) → A) :
    (∑ x, g x) = (∑ x : Cube n, g (false,x)) + ∑ x : Cube n, g (true,x) := by
  let g' : Bool × Cube n → A := fun x => g x
  change (∑ x : Bool × Cube n, g' x) = _
  refine (Fintype.sum_prod_type g').trans ?_
  have h : (univ : Finset Bool) = {false,true} := by decide
  rw [h]
  simp [g']

private theorem total_sum (n : ℕ) (g : Cube n → ℕ) : total n g = ∑ x, g x := by
  induction n with
  | zero =>
    let g' : Unit → ℕ := fun x => g x
    change g () = ∑ x : Unit, g' x
    rw [show (univ : Finset Unit) = {()} by decide, sum_singleton]
  | succ n ih => simp only [total, ih, sum_split]

/-- Parseval over integer-valued input vectors with unnormalised Walsh. -/
private theorem walsh_parseval (n : ℕ) (f : Cube n → ℤ) :
    (∑ w, transform n f w ^ 2) = (2 : ℤ)^n * ∑ x, (f x)^2 := by
  induction n with
  | zero =>
    change (∑ x : Unit, f () ^ 2) = (2 : ℤ)^0 * ∑ x : Unit, f x ^ 2
    simp
  | succ n ih =>
    rw [sum_split n (fun w => transform (n+1) f w ^ 2),
        sum_split n (fun x => f x ^ 2)]
    simp only [transform]
    rw [ih, ih, ← mul_add, ← sum_add_distrib, pow_succ, mul_assoc, mul_sum]
    rw [← sum_add_distrib]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring

private lemma abs_square (z : ℤ) : (z.natAbs : ℤ)^2 = z^2 := by
  have hh := Int.natAbs_eq_natAbs_iff.mp (show ((z.natAbs : ℤ).natAbs = z.natAbs) from by rfl)
  rcases hh with h | h
  · rw [h]
  · rw [h]
    ring

/-- Parseval for magnitudes, over finite signs. -/
private theorem walsh_sign_energy (n : ℕ) (f : Cube n → ℤ) (h : ∀ x, f x = 1 ∨ f x = -1) :
    (∑ w, (transform n f w).natAbs ^ 2) = (2^n)^2 := by
  have hh : (∑ x, f x ^ 2) = (2 : ℤ)^n := by
    calc
      _ = ∑ _x : Cube n, (1 : ℤ) := by
        refine sum_congr rfl fun x _ => ?_
        rcases h x with h' | h' <;> simp [h']
      _ = _ := by simp [card_cube]
  have hp := walsh_parseval n f
  rw [hh, ← pow_two] at hp
  simp only [← abs_square (transform n f _)] at hp
  exact_mod_cast hp

end BentPunctured

open scoped BigOperators
open Finset
namespace BentPunctured

def puncturedMass (n : ℕ) (f : Cube n → ℤ) :=
  ∑ w ∈ univ.erase (zeroMask n), (transform n f w).natAbs

private theorem defect_formula (m : ℕ) (f : Cube (2*m) → ℤ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (normDefect (2*m) (transform (2*m) f) (2^m) : ℤ) =
    2 * (2:ℤ)^m * ((2:ℤ)^(2*m) * (2:ℤ)^m - (puncturedMass (2*m) f : ℤ) -
        ((transform (2*m) f (zeroMask (2*m))).natAbs : ℤ)) := by
  let n := 2*m
  let s := 2^m
  let W : Cube n → ℤ := transform n f
  let μ : Cube n → ℕ := fun x => (W x).natAbs
  have he : (∑ x, (μ x : ℤ)^2) = ((2 : ℤ)^n)^2 := by
    exact_mod_cast walsh_sign_energy n f hf
  have hs : (s : ℤ)^2 = (2 : ℤ)^n := by
    dsimp [s,n]
    rw [← pow_mul, Nat.mul_comm m 2]
  have hs' : (s : ℤ) = (2:ℤ)^m := by simp [s]
  have hP : (∑ x, (μ x : ℤ)) = (puncturedMass n f : ℤ) + (μ (zeroMask n) : ℤ) := by
    rw [show puncturedMass n f = ∑ x ∈ univ.erase (zeroMask n), μ x from rfl, Nat.cast_sum]
    exact (sum_erase_add (s := univ) (f := fun x => (μ x : ℤ)) (mem_univ (zeroMask n))).symm
  change (normDefect n W s : ℤ) = _
  calc
    _ = ∑ x, ((μ x : ℤ) - (s : ℤ))^2 := by
      rw [normDefect, total_sum, Nat.cast_sum]
      refine sum_congr rfl (fun x _ => ?_)
      rw [Nat.cast_pow]
      exact abs_square _
    _ = (∑ x, (μ x : ℤ)^2) + (2 : ℤ)^n * (s : ℤ)^2 - 2*(s:ℤ)*(∑ x, (μ x : ℤ)) := by
      have fml (x y : ℤ) : (x-y)^2 = x^2 + y^2 - (2*y)*x := by ring
      simp only [fml, sum_sub_distrib, sum_add_distrib, ← mul_sum,
        sum_const, nsmul_eq_mul, card_univ, card_cube, Nat.cast_pow, Nat.cast_ofNat]
    _ = _ := by rw [he, hP, hs, hs']; ring

/-- A deterministic sign tying or beating the bilinear bent value cannot
have any nonconstant or constant magnitude different from the bent one. -/
private theorem even_walsh_competitive_is_bent
    (m : ℕ) (f : Cube (2*m) → ℤ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hc : ((2^(2*m):ℕ)-1) * 2^m ≤ puncturedMass (2*m) f) :
    ∀ w, (transform (2*m) f w).natAbs = 2^m := by
  let n := 2*m
  let N : ℕ := 2^n
  let s : ℕ := 2^m
  let T : Finset (Cube n) := univ.erase (zeroMask n)
  let W : Cube n → ℤ := transform n f
  let U : Cube n → ℕ := fun x => (W x).natAbs
  have hs : 0 < s := by dsimp [s]; positivity
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  have hSN : s^2 = N := by dsimp [s,N,n]; rw [← pow_mul, Nat.mul_comm m 2]
  have hT : T.card = N-1 := by simp [T,N,card_cube]
  have hh := defect_formula m f hf
  change (normDefect n W s : ℤ) =
    2*(s:ℤ)*((N:ℤ)*(s:ℤ) - (puncturedMass n f : ℤ) - (U (zeroMask n) : ℤ)) at hh
  have hm : ((N:ℤ)-1)*(s:ℤ) ≤ (puncturedMass n f : ℤ) := by
    have hn := Int.ofNat_sub hN
    exact_mod_cast (show (N-1)*s ≤ puncturedMass n f from hc)
  have hdef : normDefect n W s ≤ N * 2 := by
    apply Int.ofNat_le.mp
    push_cast
    rw [hh]
    have ha : (N:ℤ)*(s:ℤ) - (puncturedMass n f : ℤ) - (U (zeroMask n) : ℤ) ≤ (s:ℤ) := by linarith
    have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*(s:ℤ))
    have hs' : (s:ℤ)^2 = (N:ℤ) := by exact_mod_cast hSN
    nlinarith
  have hodd (x : Cube n) : (2:ℤ) ∣ f x - 1 := by
    rcases hf x with h | h <;> rw [h] <;> decide
  have hd := walsh_divisible_of_small_defect n m (by dsimp [n]; omega) f hodd hdef
  choose q hq using hd
  let Q : Cube n → ℕ := fun x => (q x).natAbs
  have hU (x : Cube n) : U x = s * Q x := by
    dsimp [U,W,s,Q]
    rw [hq x, Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have he : (∑ i ∈ T, Q i^2) + (Q (zeroMask n))^2 = T.card + 1 := by
    rw [sum_erase_add (s := univ) (f := fun i => Q i^2) (mem_univ (zeroMask n))]
    have he' : (∑ i, (U i)^2) = N^2 := walsh_sign_energy n f hf
    simp only [hU, mul_pow, ← mul_sum] at he'
    rw [hT]
    apply Nat.mul_left_cancel (n := s^2) (by positivity)
    rw [he', hSN]
    have ht : N-1+1=N := by omega
    rw [ht, pow_two]
  have hl : T.card ≤ ∑ i ∈ T, Q i := by
    have h' : (N-1)*s ≤ ∑ i ∈ T, s*Q i := by
      have h0 : (N-1)*s ≤ ∑ i ∈ T, U i := hc
      simpa only [hU] using h0
    rw [hT]
    apply Nat.le_of_mul_le_mul_right (c := s) _ hs
    simpa only [← mul_sum, Nat.mul_comm s (∑ i ∈ T, Q i)] using h'
  have hflat := normalized_integer_rigidity T Q (Q (zeroMask n)) he hl
  intro x
  change U x = s
  by_cases hx : x = zeroMask n
  · rw [hx, hU, hflat.1, mul_one]
  · rw [hU, hflat.2 x (mem_erase.mpr ⟨hx,mem_univ x⟩), mul_one]


/-- Exact upper bound for every deterministic sign, with all equality
cases characterized by the unpunctured flat spectrum. -/
private theorem even_walsh_bound_and_equality
    (m : ℕ) (f : Cube (2*m) → ℤ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    puncturedMass (2*m) f ≤ (2^(2*m)-1) * 2^m ∧
    (puncturedMass (2*m) f = (2^(2*m)-1) * 2^m ↔
      ∀ x, (transform (2*m) f x).natAbs = 2^m) := by
  have backward (h : ∀ x, (transform (2*m) f x).natAbs = 2^m) :
      puncturedMass (2*m) f = (2^(2*m)-1)*2^m := by
    simp [puncturedMass, h, card_cube, Nat.mul_comm]
  constructor
  · by_contra! h
    have hh := even_walsh_competitive_is_bent m f hf h.le
    exact (not_lt_of_ge (backward hh).le) h
  · exact ⟨fun h => even_walsh_competitive_is_bent m f hf h.ge, backward⟩

end BentPunctured

open scoped BigOperators
namespace BentPunctured

/-- Bilinear sign (one paired quadratic term per two bits). -/
def bilinearSign : (m : ℕ) → Cube (2*m) → ℤ
  | 0, _ => 1
  | m+1, (a,b,x) => if a && b then -bilinearSign m x else bilinearSign m x

private theorem bilinear_is_sign (m : ℕ) (x : Cube (2*m)) :
    bilinearSign m x = 1 ∨ bilinearSign m x = -1 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    obtain ⟨a,b,x⟩ := x
    have hh := ih x
    cases a <;> cases b
    · exact hh
    · exact hh
    · exact hh
    · rcases hh with h | h
      · right
        change -bilinearSign m x = -1
        rw [h]
      · left
        change -bilinearSign m x = 1
        rw [h]
        decide

private lemma paired_spectrum (m : ℕ) (a b : Bool) (w : Cube (2*m)) :
    transform (2*(m+1)) (bilinearSign (m+1)) (a,b,w) =
    (if a && b then -2 else 2)*transform (2*m) (bilinearSign m) w := by
  let g := bilinearSign m
  cases a <;> cases b
  · change transform (2*m) (fun x => (g x+g x)+(g x+-g x)) w = 2*transform (2*m) g w
    rw [← transform_scaled]
    congr 1
    funext x
    ring
  · change transform (2*m) (fun x => (g x+g x)-(g x+-g x)) w = 2*transform (2*m) g w
    rw [← transform_scaled]
    congr 1
    funext x
    ring
  · change transform (2*m) (fun x => (g x-g x)+(g x- -g x)) w = 2*transform (2*m) g w
    rw [← transform_scaled]
    congr 1
    funext x
    ring
  · change transform (2*m) (fun x => (g x-g x)-(g x- -g x)) w = (-2)*transform (2*m) g w
    rw [← transform_scaled]
    congr 1
    funext x
    ring

/-- In every even dimension the bilinear routing sign is bent. -/
private theorem bilinear_attains_flat_spectrum (m : ℕ) (w : Cube (2*m)) :
    (transform (2*m) (bilinearSign m) w).natAbs = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨a,b,x⟩ := w
    rw [paired_spectrum, Int.natAbs_mul, ih x, pow_succ]
    cases a <;> cases b <;> simp [Nat.mul_comm]

private theorem exists_even_walsh_optimum (m : ℕ) :
    ∃ f : Cube (2*m) → ℤ, (∀ x, f x = 1 ∨ f x = -1) ∧
      puncturedMass (2*m) f = (2^(2*m)-1)*2^m :=
  ⟨bilinearSign m, bilinear_is_sign m,
    (even_walsh_bound_and_equality m _ (bilinear_is_sign m)).2.2
      (bilinear_attains_flat_spectrum m)⟩

end BentPunctured

open Finset
open scoped BigOperators
namespace BentPunctured

variable {X V : Type*} [Fintype X] [Fintype V]

noncomputable def signChoice (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

private lemma signChoice_cases (v : ℝ) : signChoice v = 1 ∨ signChoice v = -1 := by
  unfold signChoice
  split <;> simp

private lemma signChoice_abs (v : ℝ) : signChoice v * v = |v| := by
  rcases le_or_gt 0 v with hv | hv
  · simp [signChoice, hv, abs_of_nonneg hv]
  · simp [signChoice, hv.not_ge, abs_of_neg hv]

def routeSpectrum (K : V → X → ℝ) (f : X → ℝ) (v : V) := ∑ x, K v x * f x
def routeMass (K : V → X → ℝ) (f : X → ℝ) := ∑ v, |routeSpectrum K f v|

private lemma test_adjoint (K : V → X → ℝ) (e : V → ℝ) (f : X → ℝ) :
    (∑ v, e v * routeSpectrum K f v) =
    ∑ x, (∑ v, e v * K v x) * f x := by
  unfold routeSpectrum
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  simp [mul_assoc]

private lemma test_le (e r : ℝ) (he : e = 1 ∨ e = -1) : e*r ≤ |r| := by
  rcases he with he | he
  · simpa [he] using le_abs_self r
  · simpa [he] using neg_le_abs r

private lemma point_le (r t : ℝ) (ht : |t| ≤ 1) : r*t ≤ |r| := by
  have h := mul_le_mul_of_nonneg_left ht (abs_nonneg r)
  rw [← abs_mul, mul_one] at h
  exact (le_abs_self _).trans h

private lemma point_sat (r t : ℝ) (hr : r ≠ 0) (he : r*t = |r|) :
    t = 1 ∨ t = -1 := by
  rcases lt_or_gt_of_ne hr with h | h
  · right
    rw [abs_of_neg h] at he
    exact mul_left_cancel₀ hr (by rw [he]; ring)
  · left
    rw [abs_of_pos h] at he
    exact mul_left_cancel₀ hr (by rw [he]; ring)

/-- If every maximizing Boolean sign has the same flat absolute retained
spectrum and no output is insensitive to any input, the relaxed router
cannot attain with genuinely stochastic input at any label. -/
private theorem stochastic_rigidity [Nonempty V]
    (K : V → X → ℝ) (B S : ℝ) (hK : ∀ v x, K v x ≠ 0)
    (hB : ∀ f : X → ℝ, (∀ x, f x = 1 ∨ f x = -1) → routeMass K f ≤ B)
    (hS : ∀ f : X → ℝ, (∀ x, f x = 1 ∨ f x = -1) → routeMass K f = B →
      ∀ v, |routeSpectrum K f v| = S)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    routeMass K f ≤ B ∧ (routeMass K f = B → ∀ x, f x = 1 ∨ f x = -1) := by
  classical
  let e : V → ℝ := fun v => signChoice (routeSpectrum K f v)
  let z : X → ℝ := fun x => ∑ v, e v * K v x
  let g : X → ℝ := fun x => signChoice (z x)
  have hg (x : X) : g x = 1 ∨ g x = -1 := signChoice_cases _
  have ht (u : X → ℝ) : (∑ x, z x*u x) ≤ routeMass K u := by
    rw [← test_adjoint K e u]
    exact sum_le_sum fun v _ => test_le (e v) _ (signChoice_cases _)
  have ha : routeMass K f = ∑ x, z x * f x := by
    rw [← test_adjoint K e f]
    unfold routeMass
    exact sum_congr rfl fun _ _ => (signChoice_abs _).symm
  have hb : (∑ x, z x * g x) = ∑ x, |z x| := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm]
    exact signChoice_abs _
  have H (u : X → ℝ) (hu : ∀ x, u x=1 ∨ u x = -1)
      (hu' : ∑ x, z x * u x = B) (v : V) :
      e v * routeSpectrum K u v = S := by
    have hr : routeMass K u = B := le_antisymm (hB u hu) (hu' ▸ ht u)
    have hz : (∑ v, e v * routeSpectrum K u v) = routeMass K u := by
      rw [test_adjoint K e u, hu', hr]
    have hpt : e v * routeSpectrum K u v = |routeSpectrum K u v| := by
      by_contra h
      have hp : ∀ v, e v * routeSpectrum K u v ≤ |routeSpectrum K u v| :=
        fun v => test_le (e v) _ (signChoice_cases _)
      have ht' := sum_lt_sum (fun v _ => hp v)
        ⟨v, mem_univ _, lt_of_le_of_ne (hp _) h⟩
      exact (not_lt_of_ge hz.ge) ht'
    rw [hpt, hS u hu hr v]
  have h1 : (∑ x, z x * f x) ≤ ∑ x, |z x| :=
    sum_le_sum fun x _ => point_le _ _ (hf x)
  have h2 : (∑ x, |z x|) ≤ B := hb.symm ▸ (ht g).trans (hB g hg)
  refine ⟨ha.trans_le (h1.trans h2), fun he x => ?_⟩
  have hz : (∑ x, |z x|) = B := le_antisymm h2 ((ha.symm ▸ he) ▸ h1)
  have hZ : z x ≠ 0 := by
    intro hzero
    let g' : X → ℝ := fun y => if y = x then - g x else g y
    have hG (y : X) : g' y = 1 ∨ g' y = -1 := by
      by_cases hy : y=x
      · rcases hg x with h|h <;> simp [g',hy,h]
      · simpa [g',hy] using hg y
    have hG' : (∑ y, z y*g' y) = B := by
      rw [← hz, ← hb]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y=x
      · simp [g',hy,hzero]
      · simp [g',hy]
    let v : V := Classical.choice inferInstance
    have a := H g hg (hb.trans hz) v
    have b := H g' hG hG' v
    have hproj : routeSpectrum K g' v = routeSpectrum K g v := by
      apply mul_left_cancel₀ (a := e v)
      · rcases signChoice_cases (routeSpectrum K f v) with h|h <;> simp [e,h]
      · rw [a,b]
    unfold routeSpectrum at hproj
    rw [← sum_erase_add (s := univ) (f := fun y => K v y*g' y) (mem_univ x),
      ← sum_erase_add (s := univ) (f := fun y => K v y*g y) (mem_univ x)] at hproj
    have hor : (∑ y ∈ univ.erase x, K v y*g' y) = ∑ y ∈ univ.erase x, K v y*g y := by
      refine sum_congr rfl fun y hy => ?_
      simp [g',(mem_erase.mp hy).1]
    rw [hor, add_right_inj] at hproj
    simp only [g', ite_true] at hproj
    have hn := mul_left_cancel₀ (hK v x) hproj
    rcases hg x with h | h <;> linarith
  have hs : z x*f x = |z x| := by
    by_contra h
    have ht' := sum_lt_sum (fun x _ => point_le _ _ (hf x))
      ⟨x, mem_univ _, lt_of_le_of_ne (point_le _ _ (hf x)) h⟩
    rw [hz, ← ha, he] at ht'
    exact (lt_irrefl B) ht'
  exact point_sat _ _ hZ hs

end BentPunctured

open Finset
open scoped BigOperators
namespace BentPunctured

/-- The SYLVESTER Fourier matrix with its exact integer entries. -/
def char : (n : ℕ) → Cube n → Cube n → ℤ
  | 0, _, _ => 1
  | n+1, (a,w), (b,x) => if a && b then -char n w x else char n w x

private theorem char_sign (n : ℕ) (w x : Cube n) : char n w x=1 ∨ char n w x= -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    obtain ⟨b,x⟩ := x
    have hh := ih w x
    cases a <;> cases b
    · exact hh
    · exact hh
    · exact hh
    · rcases hh with h | h
      · right; change -char n w x = -1; rw [h]
      · left; change -char n w x = 1; rw [h]; decide

private theorem char_transform (n : ℕ) (f : Cube n → ℤ) (w : Cube n) :
    transform n f w = ∑ x, char n w x * f x := by
  induction n with
  | zero =>
    change f () = ∑ x : Unit, char 0 w x * f x
    rw [show (univ : Finset Unit) = {()} by decide, sum_singleton]
    simp [char]
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [sum_split n (fun x => char (n+1) (a,w) x*f x)]
    cases a
    · change transform n (fun x => f (false,x)+f (true,x)) w = _
      rw [ih]
      simp only [char, Bool.false_and, Bool.false_eq_true, ite_false, mul_add, sum_add_distrib]
    · change transform n (fun x => f (false,x)-f (true,x)) w = _
      rw [ih]
      simp [char, sub_eq_add_neg, mul_add, sum_add_distrib]

abbrev NonzeroMask (n : ℕ) := { w : Cube n // w ≠ zeroMask n }

noncomputable def puncturedKernel (n : ℕ) (w : NonzeroMask n) (x : Cube n) : ℝ :=
  char n w.val x

private lemma int_real_abs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  norm_num

private lemma punctured_real_sign_mass (n : ℕ) (f : Cube n → ℤ) :
    routeMass (puncturedKernel n) (fun x => f x) = puncturedMass n f := by
  unfold routeMass routeSpectrum puncturedKernel puncturedMass
  rw [Nat.cast_sum]
  have h (w : NonzeroMask n) :
      (∑ x, (char n w.val x : ℝ) * (f x : ℝ)) = (transform n f w.val : ℝ) := by
    rw [char_transform]; push_cast; rfl
  simp only [h, int_real_abs]
  rw [← Finset.filter_ne' univ (zeroMask n), ← Finset.sum_subtype_eq_sum_filter]
  have hu : (univ : Finset (NonzeroMask n)) = univ.subtype (fun w => w ≠ zeroMask n) := by ext; simp
  rw [hu]

private lemma cast_sign (n : ℕ) (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∃ g : Cube n → ℤ, (∀ x, g x = 1 ∨ g x = -1) ∧ ∀ x, (g x : ℝ) = f x := by
  classical
  refine ⟨fun x => if f x=1 then 1 else -1, ?_, ?_⟩
  · intro x
    by_cases h : f x=1 <;> simp [h]
  · intro x; rcases hf x with h|h <;> norm_num [h]

/-- All stochastic two-record routing signs are bounded by the same
even-dimensional optimum. Every optimal one is Boolean and has a flat
integer Walsh transform. -/
private theorem even_binary_router_bound (m : ℕ) (hm : 0 < m)
    (f : Cube (2*m) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    let B : ℝ := ((2^(2*m):ℕ)-1) * 2^m
    routeMass (puncturedKernel (2*m)) f ≤ B ∧
    (routeMass (puncturedKernel (2*m)) f = B →
      ∃ g : Cube (2*m) → ℤ, (∀ x, (g x : ℝ) = f x) ∧
        (∀ x, g x = 1 ∨ g x = -1) ∧
        ∀ w, (transform (2*m) g w).natAbs = 2^m) := by
  dsimp
  let n := 2*m
  let B : ℝ := ((2^n : ℕ)-1) * 2^m
  let K := puncturedKernel n
  let S : ℝ := 2^m
  have hN : 1 ≤ (2^n : ℕ) := Nat.one_le_pow _ _ (by decide)
  have hBnat : B = (((2^n:ℕ)-1)*2^m : ℕ) := by
    dsimp [B]
    rw [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_pow]
    norm_num
  have hfull (g : Cube n → ℤ) (v : NonzeroMask n) :
      routeSpectrum K (fun x => (g x:ℝ)) v = (transform n g v.val : ℝ) := by
    dsimp [routeSpectrum,K,puncturedKernel]
    rw [char_transform]
    push_cast
    rfl
  have hk (v : NonzeroMask n) (x : Cube n) : K v x ≠ 0 := by
    rcases char_sign n v.val x with h | h <;> simp [K,puncturedKernel,h]
  have hsign (f : Cube n → ℝ) (hf : ∀ x, f x=1 ∨ f x = -1) :
      routeMass K f ≤ B := by
    obtain ⟨g,hg,hf'⟩ := cast_sign n f hf
    rw [← funext hf', punctured_real_sign_mass, hBnat]
    exact_mod_cast (even_walsh_bound_and_equality m g hg).1
  have hflat (f : Cube n → ℝ) (hf : ∀ x, f x=1 ∨ f x = -1)
      (h : routeMass K f = B) :
      ∀ v, |routeSpectrum K f v| = S := by
    obtain ⟨g,hg,hf'⟩ := cast_sign n f hf
    rw [← funext hf', punctured_real_sign_mass, hBnat] at h
    have ht := (even_walsh_bound_and_equality m g hg).2.1 (by exact_mod_cast h)
    intro v
    rw [← funext hf', hfull]
    rw [int_real_abs, ht]
    simp [S]
  have : Nonempty (NonzeroMask n) := by
    cases m with
    | zero => omega
    | succ m =>
      refine ⟨⟨(true, false, zeroMask (2*m)), ?_⟩⟩
      intro h
      cases h
  obtain ⟨hle, hrig⟩ := stochastic_rigidity K B S hk hsign hflat f hf
  refine ⟨hle, fun h => ?_⟩
  obtain ⟨g,hg,hf'⟩ := cast_sign n f (hrig h)
  change routeMass K f = B at h
  rw [← funext hf', punctured_real_sign_mass, hBnat] at h
  have hft := (even_walsh_bound_and_equality m g hg).2.1 (by exact_mod_cast h)
  exact ⟨g,hf',hg,hft⟩

end BentPunctured

open Finset
open scoped BigOperators
namespace BentPunctured

private lemma transform_zero (n : ℕ) (w : Cube n) : transform n (fun _ => 0) w = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b <;> exact ih w

private lemma transform_const_punctured (n : ℕ) (c : ℤ) (w : Cube n) (hw : w ≠ zeroMask n) :
    transform n (fun _ => c) w = 0 := by
  induction n generalizing c with
  | zero => cases w; exact (hw rfl).elim
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · change transform n (fun _ => c+c) w = 0
      apply ih
      intro h
      exact hw (by rw [h]; rfl)
    · change transform n (fun _ => c-c) w = 0
      simpa using transform_zero n w

private lemma punctured_zero_sum (n : ℕ) (v : NonzeroMask n) :
    (∑ x, puncturedKernel n v x) = 0 := by
  have hh := transform_const_punctured n 1 v.val v.property
  rw [char_transform] at hh
  dsimp [puncturedKernel]
  exact_mod_cast (show ∑ x, char n v.val x = 0 by simpa using hh)

noncomputable def twoFlagMass (n : ℕ) (q r : Cube n → ℝ) :=
   ∑ v, (|routeSpectrum (puncturedKernel n) q v| + |routeSpectrum (puncturedKernel n) r v|)

/-- For two stochastic records, subtracting the routing columns recovers
the total punctured mass exactly, without changing the normalization. -/
private theorem two_flag_mass_eq_routing_sign (n : ℕ) (q r : Cube n → ℝ) (hr : ∀ x, q x + r x = 1) :
    twoFlagMass n q r = routeMass (puncturedKernel n) (fun x => q x-r x) := by
  unfold twoFlagMass routeMass
  refine sum_congr rfl fun v _ => ?_
  let K := puncturedKernel n
  let A := routeSpectrum K q v
  let B := routeSpectrum K r v
  have hab : A+B=0 := by
    dsimp [A,B,routeSpectrum]
    rw [← sum_add_distrib]
    simpa only [← mul_add, hr, mul_one] using punctured_zero_sum n v
  have hC : routeSpectrum K (fun x => q x-r x) v = A-B := by
    simp [A,B,routeSpectrum,mul_sub,sum_sub_distrib]
  change |A|+|B| = _
  rw [hC, show B = -A by linarith, abs_neg]
  rw [sub_neg_eq_add, show A+A = 2*A by ring, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  ring

/-- The optimal two-record stochastic router is deterministic with a
bent sign; this is the bound and all equality cases on the exact two-row
frequency profile. -/
theorem two_flag_bent_bound (m : ℕ) (hm : 0 < m) (q r : Cube (2*m) → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hr : ∀ x, 0 ≤ r x) (hs : ∀ x, q x+r x=1) :
    let B : ℝ := ((2^(2*m):ℕ)-1) * 2^m
    twoFlagMass (2*m) q r ≤ B ∧
    (twoFlagMass (2*m) q r = B ↔
      ∃ g : Cube (2*m) → ℤ, (∀ x, (g x : ℝ) = q x-r x) ∧
        (∀ x, g x = 1 ∨ g x = -1) ∧
        ∀ w, (transform (2*m) g w).natAbs = 2^m) := by
  have hb (x : Cube (2*m)) : |q x-r x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hq x, hr x, hs x]
  rw [two_flag_mass_eq_routing_sign (2*m) q r hs]
  obtain ⟨hle, hrig⟩ := even_binary_router_bound m hm _ hb
  refine ⟨hle, hrig, ?_⟩
  rintro ⟨g,hg,hg',hh⟩
  rw [← funext hg, punctured_real_sign_mass,
    (even_walsh_bound_and_equality m g hg').2.2 hh]
  have hN : 1 ≤ (2^(2*m) : ℕ) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_pow]
  norm_num


/-- The optimal mass is attained on two stochastic rows, even when the
optimizer is required to be an actual probability router. -/
theorem two_flag_sharp (m : ℕ) (hm : 0 < m) :
    ∃ q r : Cube (2*m) → ℝ, (∀ x, 0 ≤ q x) ∧ (∀ x, 0 ≤ r x) ∧
       (∀ x, q x+r x=1) ∧
       twoFlagMass (2*m) q r = ((2^(2*m):ℕ)-1) * 2^m := by
  let g := bilinearSign m
  let q : Cube (2*m) → ℝ := fun x => (1+g x)/2
  let r : Cube (2*m) → ℝ := fun x => (1-g x)/2
  have hg (x : Cube (2*m)) : g x = 1 ∨ g x = -1 := bilinear_is_sign m x
  have hq (x : Cube (2*m)) : 0 ≤ q x := by rcases hg x with h|h <;> norm_num [q,h]
  have hr (x : Cube (2*m)) : 0 ≤ r x := by rcases hg x with h|h <;> norm_num [r,h]
  have ht (x : Cube (2*m)) : q x+r x=1 := by dsimp [q,r]; ring
  refine ⟨q,r,hq,hr,ht,(two_flag_bent_bound m hm q r hq hr ht).2.2 ?_⟩
  refine ⟨g,?_,hg,bilinear_attains_flat_spectrum m⟩
  intro x
  dsimp [q,r]
  ring

end BentPunctured
