/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PuncturedEvenBentRigidity
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PuncturedEvenBentRigidity
   mirror-E: none(waiver:symbolic-dyadic-walsh-rigidity)
   anchors: []
   utility: none
   digest: Dyadic divisibility of a punctured Walsh optimizer follows from Boolean degree and defect cost. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BentPunctured

/-- Boolean cube, with one coordinate split off at each stage. -/
def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

/-- Number of nonzero values on the cube. -/
def weight : (n : ℕ) → (Cube n → ZMod 2) → ℕ
  | 0, f => if f () = 0 then 0 else 1
  | n+1, f => weight n (fun x => f (false,x)) + weight n (fun x => f (true,x))

/-- Total multilinear degree at most d, via the low slice and its finite
difference with the high slice. A degree-zero polynomial has no difference. -/
def degLE : (n : ℕ) → (Cube n → ZMod 2) → ℕ → Prop
  | 0, _, _ => True
  | n+1, f, 0 =>
    degLE n (fun x => f (false,x)) 0 ∧ ∀ x : Cube n, f (true,x) = f (false,x)
  | n+1, f, d+1 =>
    degLE n (fun x => f (false,x)) (d+1) ∧
    degLE n (fun x => f (true,x) - f (false,x)) d

private lemma weight_sub_le (n : ℕ) (a b : Cube n → ZMod 2) :
    weight n (fun x => a x - b x) ≤ weight n a + weight n b := by
  induction n with
  | zero =>
    by_cases ha : a () = 0 <;> by_cases hb : b () = 0 <;>
      simp only [weight, ha, hb, ite_true, ite_false, sub_zero, zero_le, le_add_iff_nonneg_left,
        zero_sub, neg_eq_zero]
    all_goals split_ifs <;> omega
  | succ n ih =>
    rw [weight, weight, weight]
    have f := ih (fun x => a (false,x)) (fun x => b (false,x))
    have t := ih (fun x => a (true,x)) (fun x => b (true,x))
    omega

/-- A nonzero binary multilinear polynomial has the finite support lower
bound of its degree; no condition d ≤ n is needed. -/
private theorem degree_support_bound (n : ℕ) (f : Cube n → ZMod 2) (d : ℕ)
    (hdeg : degLE n f d) (hnz : ∃ x, f x ≠ 0) :
    2^n ≤ weight n f * 2^d := by
  induction n generalizing d with
  | zero =>
    obtain ⟨x, hx⟩ := hnz
    cases x
    simpa [weight, hx] using (Nat.one_le_pow d 2 (by decide))
  | succ n ih =>
    let a : Cube n → ZMod 2 := fun x => f (false,x)
    let b : Cube n → ZMod 2 := fun x => f (true,x)
    have hw : weight (n+1) f = weight n a + weight n b := rfl
    by_cases hdiff : ∃ x, b x - a x ≠ 0
    · cases d with
      | zero =>
        obtain ⟨x,hx⟩ := hdiff
        have hsame := hdeg.2 x
        exact (hx (sub_eq_zero.mpr hsame)).elim
      | succ d =>
        have hp := ih (fun x => b x - a x) d hdeg.2 hdiff
        have hsum := weight_sub_le n b a
        rw [hw, pow_succ, pow_succ]
        have hm := hp.trans (Nat.mul_le_mul_right (2^d) hsum)
        rw [add_comm (weight n b) (weight n a)] at hm
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right 2 hm
    · push Not at hdiff
      have hab : b = a := funext (fun x => sub_eq_zero.mp (hdiff x))
      have ha : ∃ x, a x ≠ 0 := by
        obtain ⟨⟨w,x⟩, hx⟩ := hnz
        cases w
        · exact ⟨x, hx⟩
        · exact ⟨x, by rw [← hab]; exact hx⟩
      have hda : degLE n a d := by
        cases d with
        | zero => exact hdeg.1
        | succ d => exact hdeg.1
      have hh := Nat.mul_le_mul_right 2 (ih a d hda ha)
      rw [hw, hab, pow_succ]
      simpa [Nat.add_mul, Nat.mul_two] using hh

end BentPunctured

open scoped BigOperators
open Finset
namespace BentPunctured

/-- Once Walsh magnitudes are divisible by the balanced amplitude,
    Parseval and punctured competitiveness force every normalized
    magnitude (including the one discarded) to be one. -/
theorem normalized_integer_rigidity {I : Type*} [DecidableEq I]
    (t : Finset I) (k : I → ℕ) (bias : ℕ)
    (hEnergy : (∑ i ∈ t, k i ^ 2) + bias ^ 2 = t.card + 1)
    (hMass : t.card ≤ ∑ i ∈ t, k i) :
    bias = 1 ∧ ∀ i ∈ t, k i = 1 := by
  have point (i : I) : k i ≤ k i ^ 2 := by
    rcases Nat.eq_zero_or_pos (k i) with h | h
    · simp [h]
    · simpa [pow_two] using Nat.mul_le_mul_left (k i) h
  have hi : ∀ i ∈ t, k i ≤ 1 := by
    intro i hit
    by_contra! h
    have h₂ : 2 ≤ k i := by omega
    have hm := Nat.mul_le_mul_left (k i) h₂
    have big : k i + 2 ≤ k i ^ 2 := by
      rw [Nat.mul_two] at hm
      rw [pow_two]
      omega
    have others : (∑ j ∈ t.erase i, k j) ≤ ∑ j ∈ t.erase i, k j ^ 2 :=
      sum_le_sum fun j _ => point j
    have tt := sum_erase_add (s := t) (f := k) hit
    have tt₂ := sum_erase_add (s := t) (f := fun j => k j ^ 2) hit
    omega
  have hSq : (∑ i ∈ t, k i^2) = ∑ i ∈ t, k i := by
    refine sum_congr rfl fun i hit => ?_
    have hh := hi i hit
    have hr : k i = 0 ∨ k i = 1 := by omega
    rcases hr with hr | hr <;> simp [hr]
  have head : ∀ i ∈ t, k i = 1 := by
    intro i hit
    by_contra! h
    have hz : k i = 0 := by have := hi i hit; omega
    have others : (∑ j ∈ t.erase i, k j) ≤ (t.erase i).card := by
      simpa using
        (sum_le_sum (s := t.erase i) (g := fun _ => (1 : ℕ)) fun j hj => hi j (mem_of_mem_erase hj))
    have tt := sum_erase_add (s := t) (f := k) hit
    have ht : (t.erase i).card + 1 = t.card := card_erase_add_one hit
    omega
  have hs : (∑ i ∈ t, k i) = t.card := by
    calc
      _ = ∑ _i ∈ t, (1 : ℕ) := sum_congr rfl head
      _ = _ := by simp
  rw [hSq, hs] at hEnergy
  have hb : bias ^ 2 = 1 := by omega
  have hb2 : bias = 1 := by
    have hc : bias ≠ 0 := by intro h; simp [h] at hb
    by_contra h
    have hn : 2 ≤ bias := by omega
    have hm := Nat.mul_le_mul hn hn
    simp only [← pow_two] at hm
    omega
  exact ⟨hb2, head⟩

end BentPunctured

namespace BentPunctured

def degreeOfMask : (n : ℕ) → Cube n → ℕ
  | 0, _ => 0
  | n+1, (w,x) => (if w then 1 else 0) + degreeOfMask n x

/-- Integer Boolean Möbius coefficient, or the coefficient over any additive
group, computed by restriction and finite differences. -/
def coefficient {A : Type*} [AddGroup A] :
    (n : ℕ) → (Cube n → A) → Cube n → A
  | 0, f, _ => f ()
  | n+1, f, (false,x) => coefficient n (fun y => f (false,y)) x
  | n+1, f, (true,x) => coefficient n (fun y => f (true,y) - f (false,y)) x

private theorem coefficient_zero_detection {A : Type*} [AddGroup A]
    (n : ℕ) (f : Cube n → A) (h : ∀ x, coefficient n f x = 0) (x : Cube n) :
    f x = 0 := by
  induction n with
  | zero =>
    cases x
    exact h ()
  | succ n ih =>
    obtain ⟨w,x⟩ := x
    have lo := ih (fun y => f (false,y)) (fun y => h (false,y)) x
    have df := ih (fun y => f (true,y) - f (false,y)) (fun y => h (true,y)) x
    cases w
    · exact lo
    · exact (sub_eq_zero.mp df).trans lo

private theorem degree_of_zero_high_coefficients (n : ℕ) (f : Cube n → ZMod 2)
    (d : ℕ) (h : ∀ x, d < degreeOfMask n x → coefficient n f x = 0) :
    degLE n f d := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    have lo : degLE n (fun y => f (false,y)) d := by
      apply ih
      intro x hx
      exact h (false,x) (by simpa [degreeOfMask] using hx)
    cases d with
    | zero =>
      refine ⟨lo, fun x => sub_eq_zero.mp ?_⟩
      apply coefficient_zero_detection n (fun y => f (true,y) - f (false,y))
      intro y
      exact h (true,y) (by simp [degreeOfMask])
    | succ d =>
      refine ⟨lo, ?_⟩
      apply ih
      intro x hx
      exact h (true,x) (by simp only [degreeOfMask, ite_true]; omega)

private lemma coefficient_scaled (n : ℕ) (a : ℤ) (f : Cube n → ℤ)
    (x : Cube n) : coefficient n (fun y => a * f y) x = a * coefficient n f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,x⟩ := x
    cases w
    · exact ih (fun y => f (false,y)) x
    · simp only [coefficient, ← mul_sub]
      exact ih (fun y => f (true,y) - f (false,y)) x

private lemma coefficient_cast_mod_two (n : ℕ) (f : Cube n → ℤ) (x : Cube n) :
    coefficient n (fun y => (f y : ZMod 2)) x = (Int.cast (coefficient n f x) : ZMod 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,x⟩ := x
    cases w
    · exact ih (fun y => f (false,y)) x
    · simp only [coefficient, ← Int.cast_sub]
      exact ih (fun y => f (true,y) - f (false,y)) x

/-- A high-order double-divisibility bound on integer coefficients transfers
to Boolean polynomial degree of the first remaining bit. -/
private theorem degree_of_first_bit (n d : ℕ) (a : ℤ) (ha : a ≠ 0)
    (f : Cube n → ℤ)
    (h : ∀ x, d < degreeOfMask n x →
      2 * a ∣ coefficient n (fun y => a * f y) x) :
    degLE n (fun y => (f y : ZMod 2)) d := by
  apply degree_of_zero_high_coefficients
  intro x hx
  obtain ⟨r, hr⟩ := h x hx
  rw [coefficient_scaled] at hr
  have hh : coefficient n f x = 2 * r := by
    apply mul_left_cancel₀ ha
    rw [hr]
    simp [mul_comm, mul_left_comm]
  rw [coefficient_cast_mod_two, hh]
  simp [show (2 : ZMod 2) = 0 from by decide]


/-- Recursive, integer, unnormalised Walsh transform of the Boolean cube. -/
def transform : (n : ℕ) → (Cube n → ℤ) → Cube n → ℤ
  | 0, f, _ => f ()
  | n+1, f, (false,w) => transform n (fun x => f (false,x) + f (true,x)) w
  | n+1, f, (true,w) => transform n (fun x => f (false,x) - f (true,x)) w

/-- Sum of entries whose coordinates in the mask are all one, without divisions. -/
def faceSum : (n : ℕ) → (Cube n → ℤ) → Cube n → ℤ
  | 0, f, _ => f ()
  | n+1, f, (false,w) => faceSum n (fun x => f (false,x) + f (true,x)) w
  | n+1, f, (true,w) => faceSum n (fun x => f (true,x)) w

private lemma transform_sub (n : ℕ) (f g : Cube n → ℤ) (w : Cube n) :
    transform n (fun x => f x-g x) w = transform n f w-transform n g w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · simp only [transform]
      have hh : (fun x => f (false,x) - g (false,x) + (f (true,x) - g (true,x))) =
        (fun x => (f (false,x) + f (true,x)) - (g (false,x) + g (true,x))) := by
          funext x
          omega
      rw [hh]
      exact ih _ _ w
    · simp only [transform]
      have hh : (fun x => f (false,x) - g (false,x) - (f (true,x) - g (true,x))) =
        (fun x => (f (false,x) - f (true,x)) - (g (false,x) - g (true,x))) := by
          funext x
          omega
      rw [hh]
      exact ih _ _ w

lemma transform_scaled (n : ℕ) (a : ℤ) (f : Cube n → ℤ) (w : Cube n) :
    transform n (fun x => a*f x) w = a*transform n f w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · simp only [transform, ← mul_add]; exact ih _ w
    · simp only [transform, ← mul_sub]; exact ih _ w

/-- All integer Möbius coefficients of the Walsh output are explicitly
a signed power of two times a Boolean face sum of the input. -/
private theorem walsh_mobius (n : ℕ) (f : Cube n → ℤ) (w : Cube n) :
    coefficient n (transform n f) w = (-2)^degreeOfMask n w * faceSum n f w := by
  induction n with
  | zero => simp [coefficient, transform, faceSum, degreeOfMask]
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · simpa [coefficient, transform, faceSum, degreeOfMask] using ih (fun x => f (false,x) + f (true,x)) w
    · simp only [coefficient, transform, faceSum, degreeOfMask, ite_true]
      have hh : (fun x => transform n (fun y => f (false,y) - f (true,y)) x -
          transform n (fun y => f (false,y) + f (true,y)) x) =
          (fun x => (-2) * transform n (fun y => f (true,y)) x) := by
        funext x
        rw [← transform_sub, ← transform_scaled]
        congr 1
        funext y
        omega
      rw [hh, coefficient_scaled, ih, pow_add]
      simp [Int.mul_assoc]


private lemma dvd_faceSum (n : ℕ) (a : ℤ) (f : Cube n → ℤ)
    (h : ∀ x, a ∣ f x) (w : Cube n) : a ∣ faceSum n f w := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · exact ih _ (fun x => dvd_add (h (false,x)) (h (true,x))) w
    · exact ih _ (fun x => h (true,x)) w

private lemma faceSum_even (n : ℕ) (c : ℤ) (f : Cube n → ℤ)
    (h : ∀ x, (2 : ℤ) ∣ f x - c) (w : Cube n) (hw : degreeOfMask n w < n) :
    (2 : ℤ) ∣ faceSum n f w := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hw).elim
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · apply dvd_faceSum n
      intro x
      obtain ⟨u,hu⟩ := h (false,x)
      obtain ⟨v,hv⟩ := h (true,x)
      exact ⟨u+v+c, by omega⟩
    · apply ih (fun x => f (true,x)) (fun x => h (true,x)) w
      simp only [degreeOfMask, ite_true] at hw
      omega

/-- For actual Walsh spectra of odd-valued inputs, the first surviving
quotient bit has strictly smaller degree than the power removed. -/
private theorem walsh_quotient_bit_degree (n j : ℕ) (hj : 0 < j) (hjn : j < n)
    (f quotient : Cube n → ℤ)
    (hodd : ∀ x, (2 : ℤ) ∣ f x - 1)
    (hq : ∀ x, transform n f x = (2 : ℤ)^j * quotient x) :
    degLE n (fun x => (quotient x : ZMod 2)) (j-1) := by
  have ha : (2 : ℤ)^j ≠ 0 := pow_ne_zero _ (by decide)
  apply degree_of_first_bit n (j-1) ((2 : ℤ)^j) ha quotient
  intro x hx
  rw [← funext hq, walsh_mobius]
  have hr : j ≤ degreeOfMask n x := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hr
  have hh : (-2 : ℤ)^j = (-1)^j * 2^j := by
    rw [← mul_pow]
    norm_num
  rw [hk, pow_add, hh]
  cases k with
  | zero =>
    have hD : degreeOfMask n x < n := by omega
    obtain ⟨v,hv⟩ := faceSum_even n 1 f hodd x hD
    rw [hv]
    exact ⟨(-1)^j * v, by ring⟩
  | succ k =>
    rw [pow_succ]
    exact ⟨-((-1)^j) * (-2)^k * faceSum n f x, by ring⟩

end BentPunctured

namespace BentPunctured

def total : (n : ℕ) → (Cube n → ℕ) → ℕ
  | 0, f => f ()
  | n+1, f => total n (fun x => f (false,x)) + total n (fun x => f (true,x))

private lemma weight_charge (n : ℕ) (f : Cube n → ZMod 2) (v : Cube n → ℕ) (r : ℕ)
    (h : ∀ x, f x ≠ 0 → r ≤ v x) : weight n f * r ≤ total n v := by
  induction n with
  | zero =>
    by_cases hx : f () = 0
    · simp [weight, total, hx]
    · simpa [weight, total, hx] using h () hx
  | succ n ih =>
    simp only [weight, total, Nat.add_mul]
    exact Nat.add_le_add (ih _ _ (fun x => h (false,x))) (ih _ _ (fun x => h (true,x)))

/-- Squared integer deviations of all Walsh magnitudes, including DC. -/
def normDefect (n : ℕ) (W : Cube n → ℤ) (center : ℕ) :=
  total n (fun x => (((W x).natAbs : ℤ) - center).natAbs^2)

/-- A nonzero low quotient bit has a squared defect cost exponential in
its depth, not merely a coordinatewise divisibility loss. -/
private theorem walsh_first_bit_cost (n j : ℕ) (hj : 0 < j) (hjn : j < n)
    (f q : Cube n → ℤ) (s : ℕ) (hs : 2 ∣ s)
    (hf : ∀ x, (2 : ℤ) ∣ f x - 1)
    (hq : ∀ x, transform n f x = (2 : ℤ)^j * q x)
    (hbit : ∃ x, (q x : ZMod 2) ≠ 0) :
    2^n * 2^(j+1) ≤ normDefect n (transform n f) (2^j*s) := by
  let b : Cube n → ZMod 2 := fun x => (q x : ZMod 2)
  have hdeg := walsh_quotient_bit_degree n j hj hjn f q hf hq
  have hb := degree_support_bound n b (j-1) hdeg hbit
  have loc (x : Cube n) (hx : b x ≠ 0) :
      (2^j)^2 ≤ ((((transform n f x).natAbs : ℤ) - ↑(2^j*s : ℕ)).natAbs)^2 := by
    have hd : (q x).natAbs ≠ s := by
      intro hh
      apply hx
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2
      apply Int.natAbs_dvd_natAbs.mp
      simpa [hh] using hs
    have hpos : 1 ≤ (((q x).natAbs : ℤ) - (s : ℤ)).natAbs := by
      apply Int.natAbs_pos.mpr
      exact sub_ne_zero.mpr (by exact_mod_cast hd)
    have heq : (((transform n f x).natAbs : ℤ) - ↑(2^j*s : ℕ)).natAbs =
        2^j * (((q x).natAbs : ℤ) - (s : ℤ)).natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_pow]
      simp only [show (2 : ℤ).natAbs = 2 from rfl, Int.natCast_mul, Int.natCast_pow]
      rw [← mul_sub, Int.natAbs_mul, Int.natAbs_pow]
      rfl
    rw [heq]
    exact Nat.pow_le_pow_left
      (by simpa using Nat.mul_le_mul_left (2^j) hpos) 2
  have hcharge := weight_charge n b _ ((2^j)^2) loc
  apply le_trans (Nat.mul_le_mul_right (2^(j+1)) hb) ?_
  have hexp : (j - 1) + (j + 1) = j * 2 := by omega
  simpa only [Nat.mul_assoc, ← pow_add, hexp, pow_mul, normDefect] using hcharge


private lemma dvd_transform (n : ℕ) (a : ℤ) (f : Cube n → ℤ)
    (h : ∀ x, a ∣ f x) (w : Cube n) : a ∣ transform n f w := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    cases b
    · exact ih _ (fun x => dvd_add (h (false,x)) (h (true,x))) w
    · exact ih _ (fun x => dvd_sub (h (false,x)) (h (true,x))) w

private lemma walsh_even (n : ℕ) (f : Cube (n+1) → ℤ)
    (h : ∀ x, (2 : ℤ) ∣ f x - 1) (w : Cube (n+1)) :
    (2 : ℤ) ∣ transform (n+1) f w := by
  obtain ⟨b,w⟩ := w
  cases b
  · apply dvd_transform n
    intro x
    obtain ⟨u,hu⟩ := h (false,x)
    obtain ⟨v,hv⟩ := h (true,x)
    exact ⟨u+v+1, by omega⟩
  · apply dvd_transform n
    intro x
    obtain ⟨u,hu⟩ := h (false,x)
    obtain ⟨v,hv⟩ := h (true,x)
    exact ⟨u-v, by omega⟩

/-- A Walsh output close enough in squared spectral defect to the dyadic
center has every coefficient divisible by that center. -/
theorem walsh_divisible_of_small_defect (n m : ℕ) (hmn : m ≤ n)
    (f : Cube n → ℤ) (hf : ∀ x, (2 : ℤ) ∣ f x - 1)
    (hdef : normDefect n (transform n f) (2^m) ≤ 2^n * 2) :
    ∀ x, (2 : ℤ)^m ∣ transform n f x := by
  have aux : ∀ j, j ≤ m → ∀ x, (2 : ℤ)^j ∣ transform n f x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hjm
      by_cases hj : j = 0
      · subst j
        cases n with
        | zero => omega
        | succ n => simpa using walsh_even n f hf
      · have hjp : 0 < j := by omega
        have hjn : j < n := by omega
        have hpre := ih (by omega)
        let q : Cube n → ℤ := fun x => transform n f x / (2 : ℤ)^j
        have hh (x : Cube n) : transform n f x = (2 : ℤ)^j * q x :=
          (Int.mul_ediv_cancel' (hpre x)).symm
        let s : ℕ := 2^(m-j)
        have htwo : 2 ∣ s := by
          dsimp [s]
          rw [show m-j = (m-j-1)+1 by omega, pow_succ]
          exact dvd_mul_left 2 _
        have hs : 2^j * s = 2^m := by
          dsimp [s]
          rw [← pow_add, show j+(m-j)=m by omega]
        have hbit (x : Cube n) : (q x : ZMod 2) = 0 := by
          by_contra hz
          have hc := walsh_first_bit_cost n j hjp hjn f q s htwo hf hh ⟨x,hz⟩
          rw [hs] at hc
          have hp : (2 : ℕ) ≤ 2^j := by
            simpa using Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hjp
          have hl : (2 : ℕ) < 2^(j+1) := by rw [pow_succ]; omega
          exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < (2 : ℕ)^n))) (hc.trans hdef)
        intro x
        obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (hbit x)
        rw [hh, hr, pow_succ]
        exact ⟨r, by ring⟩
  exact aux m (Nat.le_refl m)

end BentPunctured
