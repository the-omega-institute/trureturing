/- GID: D5/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/Discrimination/WalshMomentClassifier
   mirror-E: none(waiver:commuting-weighted-walsh-exact-classifier)
   anchors: []
   utility: none
   digest: A signed finite-difference transform classifies equality of the literal Walsh readouts and computes their first separating even moment. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Measurement.Discrimination.WalshMomentClassifier
noncomputable section
open scoped BigOperators
open Finset

/-- Unnormalized sum over actual sign words, weighted by their parity. -/
def signed (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], t => f t
  | w::l, t => signed f l (t+w) - signed f l (t-w)

def powMoment (l : List ℝ) (m : ℕ) (t : ℝ) : ℝ := signed (fun x => x^m) l t

theorem signed_shift_pow (l : List ℝ) (m : ℕ) (t u : ℝ) :
    powMoment l m (t+u) =
      ∑ k ∈ range (m+1), u^(m-k) * (m.choose k : ℝ) * powMoment l k t := by
  induction l generalizing t with
  | nil =>
    simp only [powMoment, signed]
    rw [add_pow]
    apply sum_congr rfl
    intro k _
    ring
  | cons w l ih =>
    simp only [powMoment, signed] at ih ⊢
    rw [show t+u+w=(t+w)+u by ring, show t+u-w=(t-w)+u by ring, ih, ih,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring

theorem powMoment_step_at_zero (w : ℝ) (l : List ℝ) (m : ℕ) (t : ℝ) :
    powMoment (w::l) m t =
      ∑ k ∈ range (m+1),
        (w^(m-k) - (-w)^(m-k)) * (m.choose k : ℝ) * powMoment l k t := by
  change powMoment l m (t+w) - powMoment l m (t-w) = _
  rw [show t-w=t + -w by ring, signed_shift_pow, signed_shift_pow, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem moment_below_support (l : List ℝ) (m : ℕ) (t : ℝ) (hm : m < l.length) :
    powMoment l m t = 0 := by
  induction l generalizing m t with
  | nil => simp at hm
  | cons w l ih =>
    rw [powMoment_step_at_zero]
    apply sum_eq_zero
    intro k hk
    have hkm : k ≤ m := by simpa using mem_range.mp hk
    rcases hkm.eq_or_lt with he | hlt
    · subst k
      simp
    · have hkl : k < l.length := by simp at hm; omega
      rw [ih _ _ hkl, mul_zero]

def leading (l : List ℝ) : ℝ :=
  (2 : ℝ)^l.length * (l.length.factorial : ℝ) * l.prod

theorem moment_at_support (l : List ℝ) (t : ℝ) :
    powMoment l l.length t = leading l := by
  induction l generalizing t with
  | nil => simp [powMoment,signed,leading]
  | cons w l ih =>
    rw [powMoment_step_at_zero]
    simp only [List.length_cons]
    rw [sum_range_succ, sum_range_succ]
    have hz : (∑ k ∈ range l.length,
        (w^(l.length+1-k) - (-w)^(l.length+1-k)) *
          ((l.length+1).choose k : ℝ) * powMoment l k t) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [moment_below_support l k t (mem_range.mp hk), mul_zero]
    rw [hz, ih]
    simp [leading, Nat.factorial_succ, Nat.choose_succ_self_right, pow_succ, List.prod_cons]
    ring

theorem moment_after_support (l : List ℝ) (t : ℝ) :
    powMoment l (l.length+1) t = (l.length+1:ℕ) * t * leading l := by
  induction l generalizing t with
  | nil => simp [powMoment,signed,leading]
  | cons w l ih =>
    rw [powMoment_step_at_zero]
    simp only [List.length_cons]
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have hz : (∑ k ∈ range l.length,
        (w^(l.length+1+1-k) - (-w)^(l.length+1+1-k)) *
          ((l.length+1+1).choose k : ℝ) * powMoment l k t) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [moment_below_support l k t (mem_range.mp hk), mul_zero]
    rw [hz, moment_at_support, ih]
    have hsub : l.length+1+1-l.length = 2 := by omega
    rw [hsub]
    simp [leading, Nat.factorial_succ, Nat.choose_succ_self_right, pow_succ, List.prod_cons]
    ring

/-- Negating all actual signs complements the parity once per site. -/
theorem signed_reflect_even (f : ℝ → ℝ) (hf : ∀ x, f (-x)=f x)
    (l : List ℝ) (t : ℝ) :
    signed f l (-t) = (-1:ℝ)^l.length * signed f l t := by
  induction l generalizing t with
  | nil => simp [signed,hf]
  | cons w l ih =>
    simp only [signed,List.length_cons,pow_succ]
    rw [show -t+w= -(t-w) by ring, show -t-w= -(t+w) by ring,ih,ih]
    ring

theorem signed_append (f : ℝ → ℝ) (l r : List ℝ) (t : ℝ) :
    signed f (l++r) t = signed (signed f r) l t := by
  induction l generalizing t with
  | nil => rfl
  | cons w l ih => simp [signed,ih]

def signValue (p : Bool) : ℝ := if p then -1 else 1

def selected (f : ℝ → ℝ) (a b t : ℝ) (p : Bool) : ℝ :=
  (f (t+(a+signValue p*b))+f (t-(a+signValue p*b)))/2

def independent (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  (f (t+a+b)+f (t+a-b)+f (t-a+b)+f (t-a-b))/4

def cubeSum (k : ℝ → Bool → ℝ) : List ℝ → ℝ → Bool → ℝ
  | [], t, p => k t p
  | w::l, t, p => cubeSum k l (t+w) p + cubeSum k l (t-w) (!p)

def readoutGap (f : ℝ → ℝ) (l : List ℝ) (a b t : ℝ) (p : Bool) : ℝ :=
  cubeSum (selected f a b) l t p -
    cubeSum (fun x _ => independent f a b x) l t p

/-- The difference of the two literal Walsh tests is the parity transform
with the two independent sign coordinates adjoined. No series convergence,
sampling approximation, or nonzero shift is assumed. -/
theorem literal_gap_signed (f : ℝ → ℝ) (l : List ℝ) (a b t : ℝ) (p : Bool) :
    4 * readoutGap f l a b t p = signValue p * signed f (l++[a,b]) t := by
  induction l generalizing t p with
  | nil =>
    cases p <;> simp [readoutGap,cubeSum,signed,selected,independent,signValue]
    · rw [show t+(a+b)=t+a+b by ring, show t-(a+b)=t-a-b by ring]
      ring
    · rw [show t+(a+ -b)=t+a-b by ring, show t-(a+ -b)=t-a+b by ring]
      ring
  | cons w l ih =>
    have addg : readoutGap f (w::l) a b t p =
        readoutGap f l a b (t+w) p + readoutGap f l a b (t-w) (!p) := by
      simp only [readoutGap,cubeSum]
      ring
    rw [addg,mul_add,ih,ih]
    have hp : signValue (!p) = - signValue p := by cases p <;> simp [signValue]
    simp only [List.cons_append,signed]
    rw [hp]
    ring

theorem leading_pos (l : List ℝ) (h : ∀ x ∈ l, 0 < x) : 0 < leading l := by
  have hp : 0 < l.prod := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.prod_cons]
      apply mul_pos (h x (by simp))
      exact ih (by intro y hy; exact h y (by simp [hy]))
  exact mul_pos (mul_pos (pow_pos (by norm_num) _) (by exact_mod_cast Nat.factorial_pos l.length)) hp

theorem even_pow (m : ℕ) (hm : Even m) (x : ℝ) :
    (-x)^m = x^m := by
  obtain ⟨k,hk⟩ := hm
  rw [hk, ← two_mul, pow_mul, pow_mul, neg_sq]

/-- All even observables agree exactly in the odd centered case.
In every other case a first even power has an explicit nonzero gap. -/
theorem all_even_tests_iff (l : List ℝ) (a b t : ℝ) (p : Bool)
    (hl : ∀ x ∈ l, 0 < x) (ha : 0 < a) (hb : 0 < b) :
    (∀ f : ℝ → ℝ, (∀ x, f (-x)=f x) → readoutGap f l a b t p = 0) ↔
      Odd l.length ∧ t=0 := by
  let L := l++[a,b]
  have hL : ∀ x ∈ L, 0 < x := by
    intro x hx
    simp [L] at hx
    rcases hx with hx | rfl | rfl
    · exact hl x hx
    · exact ha
    · exact hb
  have hp : signValue p ≠ 0 := by cases p <;> norm_num [signValue]
  have hpos := leading_pos L hL
  have hlen : L.length = l.length + 2 := by simp [L]
  constructor
  · intro H
    rcases Nat.even_or_odd l.length with he | ho
    · exfalso
      have he' : Even L.length := by
        rw [hlen]
        exact he.add (by decide)
      have hz := literal_gap_signed (fun x => x^L.length) l a b t p
      rw [H (fun x : ℝ => x^L.length) (even_pow _ he'),mul_zero] at hz
      change (0:ℝ) = signValue p * powMoment L L.length t at hz
      rw [moment_at_support] at hz
      exact (mul_ne_zero hp (ne_of_gt hpos)) hz.symm
    · refine ⟨ho,?_⟩
      have he' : Even (L.length+1) := by
        rw [hlen, Nat.add_assoc]
        exact ho.add_odd (by decide)
      have hz := literal_gap_signed (fun x => x^(L.length+1)) l a b t p
      rw [H (fun x : ℝ => x^(L.length+1)) (even_pow _ he'),mul_zero] at hz
      change (0:ℝ) = signValue p * powMoment L (L.length+1) t at hz
      rw [moment_after_support] at hz
      by_contra ht
      exact (mul_ne_zero hp (mul_ne_zero (mul_ne_zero (by positivity) ht)
        (ne_of_gt hpos))) hz.symm
  · rintro ⟨ho,rfl⟩ f hf
    have hodd : Odd L.length := by
      rw [hlen]
      exact ho.add_even (by decide)
    have hsg : (-1 : ℝ)^L.length = -1 := hodd.neg_one_pow
    have hs := signed_reflect_even f hf L 0
    rw [neg_zero,hsg,neg_one_mul] at hs
    have hs0 : signed f L 0 = 0 := by linarith
    have E := literal_gap_signed f l a b 0 p
    change 4 * readoutGap f l a b 0 p = signValue p * signed f L 0 at E
    rw [hs0,mul_zero] at E
    linarith

theorem lower_readout_moments_agree (l : List ℝ) (a b t : ℝ) (p : Bool)
    (m : ℕ) (hm : m < l.length+2) :
    readoutGap (fun x => x^m) l a b t p = 0 := by
  have H := literal_gap_signed (fun x => x^m) l a b t p
  change 4 * readoutGap (fun x => x^m) l a b t p =
    signValue p * powMoment (l++[a,b]) m t at H
  rw [moment_below_support _ _ _ (by simpa using hm),mul_zero] at H
  linarith


open Set

theorem stop_power_deriv (r q : ℝ) (n : ℕ) :
    HasDerivAt (fun x => (max 0 (r-x))^(n+2))
      (-(n+2:ℕ) * (max 0 (r-q))^(n+1)) q := by
  have hL (hq : q ≤ r) : HasDerivWithinAt (fun x => (max 0 (r-x))^(n+2))
      (-(n+2:ℕ) * (max 0 (r-q))^(n+1)) (Iic r) q := by
    have hp := ((hasDerivAt_id q).const_sub r).pow (n+2)
    have hd : HasDerivAt (fun x => (r-x)^(n+2))
        (-(n+2:ℕ) * (max 0 (r-q))^(n+1)) q := by
      rw [max_eq_right (sub_nonneg.mpr hq)]
      change HasDerivAt (fun x => (r-x)^(n+2))
        ((n+2:ℕ) * (r-q)^(n+2-1) * -1) q at hp
      rw [show n+2-1=n+1 by omega] at hp
      apply hp.congr_deriv
      ring
    exact hd.hasDerivWithinAt.congr_of_mem
      (fun x hx => by rw [max_eq_right (sub_nonneg.mpr (show x≤r from hx))]) hq
  have hR (hq : r ≤ q) : HasDerivWithinAt (fun x => (max 0 (r-x))^(n+2))
      (-(n+2:ℕ) * (max 0 (r-q))^(n+1)) (Ici r) q := by
    have hz : (-(n+2:ℕ) : ℝ) * (max 0 (r-q))^(n+1) = 0 := by
      rw [max_eq_left (sub_nonpos.mpr hq), zero_pow (by omega), mul_zero]
    rw [hz]
    exact (hasDerivWithinAt_const q (Ici r) (0:ℝ)).congr_of_mem
      (fun x hx => by rw [max_eq_left (sub_nonpos.mpr (show r≤x from hx)), zero_pow (by omega)]) hq
  rcases lt_trichotomy q r with h|h|h
  · exact (hL h.le).hasDerivAt (Iic_mem_nhds h)
  · subst q
    exact ((hL le_rfl).union (hR le_rfl)).hasDerivAt
      (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  · exact (hR h.le).hasDerivAt (Ici_mem_nhds h)

theorem signed_deriv (l : List ℝ) (t q : ℝ) (f : ℝ → ℝ → ℝ)
    (df : ℝ → ℝ) (h : ∀ x, HasDerivAt (fun y => f y x) (df x) q) :
    HasDerivAt (fun y => signed (f y) l t) (signed df l t) q := by
  induction l generalizing t with
  | nil => exact h t
  | cons w l ih =>
    exact (ih (t+w)).sub (ih (t-w))

theorem signed_smul (l : List ℝ) (t c : ℝ) (f : ℝ → ℝ) :
    signed (fun x => c*f x) l t = c*signed f l t := by
  induction l generalizing t with
  | nil => rfl
  | cons w l ih =>
    simp only [signed,ih]
    ring

theorem signed_add (l : List ℝ) (t : ℝ) (f g : ℝ → ℝ) :
    signed (fun x => f x+g x) l t = signed f l t+signed g l t := by
  induction l generalizing t with
  | nil => rfl
  | cons w l ih =>
    simp only [signed,ih]
    ring

theorem signed_const (l : List ℝ) (t c : ℝ) (h : l≠[]) :
    signed (fun _ => c) l t = 0 := by
  induction l generalizing t with
  | nil => contradiction
  | cons w l ih =>
    cases l with
    | nil => simp [signed]
    | cons v l =>
      change signed (fun _ => c) (v::l) (t+w) -
        signed (fun _ => c) (v::l) (t-w) = 0
      rw [ih (t+w) (by simp), ih (t-w) (by simp), sub_self]

theorem signed_congr_radius (l : List ℝ) (t C : ℝ) (f g : ℝ → ℝ)
    (ht : |t|+(l.map abs).sum ≤ C) (h : ∀ x, |x| ≤ C → f x=g x) :
    signed f l t = signed g l t := by
  induction l generalizing t with
  | nil => exact h t (by simpa using ht)
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons] at ht
    have h1 : |t+w|+(l.map abs).sum ≤ C := by linarith [abs_add_le t w]
    have hab : |t-w| ≤ |t|+|w| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le t (-w)
    have h2 : |t-w|+(l.map abs).sum ≤ C := by linarith
    simp only [signed, ih _ h1, ih _ h2]

def stop (l : List ℝ) (t : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  signed (fun x => (max 0 (|x|-q))^n) l t

theorem stop_deriv (l : List ℝ) (t q : ℝ) (n : ℕ) :
    HasDerivAt (stop l t (n+2)) (-(n+2:ℕ) * stop l t (n+1) q) q := by
  unfold stop
  rw [← signed_smul]
  exact signed_deriv l t q _ _ (fun x => stop_power_deriv |x| q n)

theorem stop_far_zero (l : List ℝ) (t C : ℝ) (n : ℕ)
    (hn : n ≠ 0) (ht : |t|+(l.map abs).sum ≤ C) :
    stop l t n C = 0 := by
  unfold stop
  have h := signed_congr_radius l t C (fun x => (max 0 (|x|-C))^n) (fun _ => 0) ht
    (fun x hx => by rw [max_eq_left (sub_nonpos.mpr hx),zero_pow hn])
  rw [h]
  by_cases E : l=[]
  · simp [E,signed]
  · exact signed_const _ _ _ E

theorem stop_zero_even (l : List ℝ) (t : ℝ) (n : ℕ) (hn : Even n) :
    stop l t n 0 = powMoment l n t := by
  unfold stop powMoment
  apply signed_congr_radius l t (|t|+(l.map abs).sum) _ _ le_rfl
  intro x _
  rw [sub_zero,max_eq_right (abs_nonneg x)]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · exact (congrArg (fun a : ℝ => a^n) (abs_of_nonpos h)).trans (even_pow n hn x)

/-- If one stop-power vanishes throughout the interval, the next power
also vanishes there, because its derivative is a multiple of the prior one
and its right endpoint is zero. -/
theorem stop_lift_zero (l : List ℝ) (t C : ℝ) (n : ℕ)
    (hc : 0<C) (ht : |t|+(l.map abs).sum ≤ C)
    (h : ∀ q ∈ Icc 0 C, stop l t (n+1) q=0) :
    ∀ q ∈ Icc 0 C, stop l t (n+2) q=0 := by
  let F := stop l t (n+2)
  have hd (q : ℝ) := stop_deriv l t q n
  have hdiff : Differentiable ℝ F := fun q => (hd q).differentiableAt
  have hz (q : ℝ) (hq : q ∈ Icc 0 C) : deriv F q=0 := by
    rw [(hd q).deriv, h q hq, mul_zero]
  have hg : MonotoneOn F (Icc 0 C) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn hdiff.differentiableOn
      (fun q hq => (hz q (interior_subset hq)).ge)
  have hl : AntitoneOn F (Icc 0 C) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hdiff.continuous.continuousOn hdiff.differentiableOn
      (fun q hq => (hz q (interior_subset hq)).le)
  intro q hq
  have hC : C ∈ Icc (0:ℝ) C := ⟨hc.le,le_rfl⟩
  have he : F q=F C := le_antisymm (hg hq hC hq.2) (hl hq hC hq.2)
  exact he.trans (stop_far_zero l t C _ (by omega) ht)

theorem stop_all_of_first_zero (l : List ℝ) (t C : ℝ)
    (hc : 0<C) (ht : |t|+(l.map abs).sum ≤ C)
    (h : ∀ q ∈ Icc 0 C, stop l t 1 q=0) :
    ∀ n q, q ∈ Icc 0 C → stop l t (n+1) q=0 := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact stop_lift_zero l t C n hc ht ih

/-- A fixed sign of the first power forces zero when the second-power
endpoints coincide. No quadrature or off-grid comparison is needed. -/
theorem stop_first_zero_of_oneSided (l : List ℝ) (t C : ℝ)
    (hc : 0<C) (ht : |t|+(l.map abs).sum ≤ C) (hm : powMoment l 2 t=0)
    (hs : (∀ q ∈ Icc 0 C, 0 ≤ stop l t 1 q) ∨ (∀ q ∈ Icc 0 C, stop l t 1 q ≤ 0)) :
    ∀ q ∈ Icc 0 C, stop l t 1 q=0 := by
  let F := stop l t 2
  have hd (q : ℝ) : HasDerivAt F (-2*stop l t 1 q) q := by
    simpa [F] using stop_deriv l t q 0
  have hdiff : Differentiable ℝ F := fun q => (hd q).differentiableAt
  have h0 : F 0=0 := (stop_zero_even l t 2 (by decide)).trans hm
  have hC0 : F C=0 := stop_far_zero l t C 2 (by decide) ht
  have ha : (0:ℝ) ∈ Icc (0:ℝ) C := ⟨le_rfl,hc.le⟩
  have hb : C ∈ Icc (0:ℝ) C := ⟨hc.le,le_rfl⟩
  have hconst : ∀ q ∈ Icc 0 C, F q=0 := by
    intro q hq
    rcases hs with hs|hs
    · have hanti : AntitoneOn F (Icc 0 C) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hdiff.continuous.continuousOn hdiff.differentiableOn
        intro x hx
        rw [(hd x).deriv]
        linarith [hs x (interior_subset hx)]
      have hi := hanti ha hq hq.1
      have hj := hanti hq hb hq.2
      linarith
    · have hmono : MonotoneOn F (Icc 0 C) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn hdiff.differentiableOn
        intro x hx
        rw [(hd x).deriv]
        linarith [hs x (interior_subset hx)]
      have hi := hmono ha hq hq.1
      have hj := hmono hq hb hq.2
      linarith
  intro q hq
  have e0 := (hasDerivWithinAt_const q (Icc (0:ℝ) C) (0:ℝ)).congr_of_mem hconst hq
  have uq := uniqueDiffOn_Icc hc q hq
  have eqq : -2*stop l t 1 q = 0 :=
    ((hd q).hasDerivWithinAt.derivWithin uq).symm.trans (e0.derivWithin uq)
  linarith


theorem exists_even_separator (l : List ℝ) (a b t : ℝ)
    (hl : ∀ x ∈ l, 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hne : ¬(Odd l.length ∧ t=0)) :
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ powMoment (l++[a,b]) m t ≠ 0 := by
  let L := l++[a,b]
  have hL : ∀ x ∈ L, 0 < x := by
    intro x hx
    simp [L] at hx
    rcases hx with hx | rfl | rfl
    · exact hl x hx
    · exact ha
    · exact hb
  have hpos := leading_pos L hL
  have hlen : L.length = l.length + 2 := by simp [L]
  rcases Nat.even_or_odd l.length with he|ho
  · refine ⟨L.length, by omega, ?_, ?_⟩
    · rw [hlen]
      exact he.add (by decide)
    · change powMoment L L.length t ≠ 0
      rw [moment_at_support]
      exact ne_of_gt hpos
  · refine ⟨L.length+1, by omega, ?_, ?_⟩
    · rw [hlen,Nat.add_assoc]
      exact ho.add_odd (by decide)
    · change powMoment L (L.length+1) t ≠ 0
      rw [moment_after_support]
      exact mul_ne_zero (mul_ne_zero (by positivity) (fun h => hne ⟨ho,h⟩)) (ne_of_gt hpos)

theorem signed_hinge_eq_stop (l : List ℝ) (t q : ℝ) (hl : l≠[]) :
    signed (fun x => max q |x|) l t = stop l t 1 q := by
  unfold stop
  calc
    _ = signed (fun x => q + max 0 (|x|-q)) l t := by
      apply signed_congr_radius l t (|t|+(l.map abs).sum) _ _ le_rfl
      intro x _
      rcases le_total q |x| with h|h
      · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h),add_zero]
    _ = _ := by rw [signed_add,signed_const l t q hl,zero_add]; simp only [pow_one]

def hingeGap (l : List ℝ) (a b t : ℝ) (p : Bool) (q : ℝ) : ℝ :=
  readoutGap (fun r => max q |r|) l a b t p

theorem hingeGap_eq_signed_stop (l : List ℝ) (a b t : ℝ) (p : Bool) (q : ℝ) :
    4 * hingeGap l a b t p q = signValue p * stop (l++[a,b]) t 1 q := by
  unfold hingeGap
  rw [literal_gap_signed,signed_hinge_eq_stop _ _ _ (by simp)]

theorem exact_threshold_crossing (l : List ℝ) (a b t C : ℝ) (p : Bool)
    (hl : ∀ x ∈ l, 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hln : l≠[]) (hc : 0<C) (hC : |t|+((l++[a,b]).map abs).sum ≤ C)
    (hne : ¬ (Odd l.length ∧ t=0)) :
    (∃ q ∈ Icc 0 C, hingeGap l a b t p q < 0) ∧
      (∃ q ∈ Icc 0 C, 0 < hingeGap l a b t p q) := by
  let L := l++[a,b]
  have hlp : 0 < l.length := by simpa [List.length_pos_iff] using hln
  have hm : powMoment L 2 t=0 :=
    moment_below_support L 2 t (by simp [L]; omega)
  obtain ⟨m,hm2,hme,hmnz⟩ := exists_even_separator l a b t hl ha hb hne
  have forbidden (Hs : (∀ q ∈ Icc 0 C, 0 ≤ stop L t 1 q) ∨
      (∀ q ∈ Icc 0 C, stop L t 1 q ≤ 0)) : False := by
    have z := stop_first_zero_of_oneSided L t C hc hC hm Hs
    have zs := stop_all_of_first_zero L t C hc hC z (m-1) 0
      (show (0:ℝ) ∈ Icc 0 C from ⟨le_rfl,hc.le⟩)
    rw [show m-1+1=m by omega,stop_zero_even L t m hme] at zs
    exact hmnz zs
  constructor
  · by_contra! H
    apply forbidden
    cases p
    · left
      intro q hq
      have h := hingeGap_eq_signed_stop l a b t false q
      simp only [signValue,Bool.false_eq_true,ite_false,one_mul] at h
      change _ = stop L t 1 q at h
      linarith [H q hq]
    · right
      intro q hq
      have h := hingeGap_eq_signed_stop l a b t true q
      simp only [signValue,ite_true,neg_one_mul] at h
      change _ = -stop L t 1 q at h
      linarith [H q hq]
  · by_contra! H
    apply forbidden
    cases p
    · right
      intro q hq
      have h := hingeGap_eq_signed_stop l a b t false q
      simp only [signValue,Bool.false_eq_true,ite_false,one_mul] at h
      change _ = stop L t 1 q at h
      linarith [H q hq]
    · left
      intro q hq
      have h := hingeGap_eq_signed_stop l a b t true q
      simp only [signValue,ite_true,neg_one_mul] at h
      change _ = -stop L t 1 q at h
      linarith [H q hq]

/-- Exact comparison of the whole prior-bias response family in this
commuting model. Odd centered weights tie at every bias; other positive
weight lists have a strict comparison in each direction. -/
theorem full_literal_prior_classifier (l : List ℝ) (a b t C : ℝ) (p : Bool)
    (hl : ∀ x ∈ l, 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hln : l≠[]) (hc : 0<C) (hC : |t|+((l++[a,b]).map abs).sum ≤ C) :
    ((Odd l.length ∧ t=0) ∧ (∀ q, hingeGap l a b t p q = 0)) ∨
      ((¬ (Odd l.length ∧ t=0)) ∧
        (∃ q ∈ Icc 0 C, hingeGap l a b t p q < 0) ∧
        (∃ q ∈ Icc 0 C, 0 < hingeGap l a b t p q)) := by
  by_cases E : Odd l.length ∧ t=0
  · left
    refine ⟨E,?_⟩
    intro q
    exact (all_even_tests_iff l a b t p hl ha hb).mpr E _ (fun x => by rw [abs_neg])
  · right
    exact ⟨E,exact_threshold_crossing l a b t C p hl ha hb hln hc hC E⟩


def optBinary (p r : ℝ) : ℝ := max (p*(1+r)) ((1-p)*(1-r))

theorem paired_bayes_hinge (p r : ℝ) :
    (optBinary p r+optBinary p (-r))/2 = 1/2+max |2*p-1| |r|/2 := by
  have local_abs (x y : ℝ) : |x+y|+|x-y|=2*max |x| |y| := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (by linarith : 0≤x+y)]
      rcases le_total x y with h|h
      · rw [max_eq_right h,abs_of_nonpos (by linarith : x-y≤0)]; ring
      · rw [max_eq_left h,abs_of_nonneg (by linarith : 0≤x-y)]; ring
    · rw [abs_of_nonneg hx,abs_of_nonpos hy,abs_of_nonneg (by linarith : 0≤x-y)]
      rcases le_total x (-y) with h|h
      · rw [max_eq_right h,abs_of_nonpos (by linarith : x+y≤0)]; ring
      · rw [max_eq_left h,abs_of_nonneg (by linarith : 0≤x+y)]; ring
    · rw [abs_of_nonpos hx,abs_of_nonneg hy,abs_of_nonpos (by linarith : x-y≤0)]
      rcases le_total (-x) y with h|h
      · rw [max_eq_right h,abs_of_nonneg (by linarith : 0≤x+y)]; ring
      · rw [max_eq_left h,abs_of_nonpos (by linarith : x+y≤0)]; ring
    · rw [abs_of_nonpos hx,abs_of_nonpos hy,abs_of_nonpos (by linarith : x+y≤0)]
      rcases le_total (-x) (-y) with h|h
      · rw [max_eq_right h,abs_of_nonneg (by linarith : 0≤x-y)]; ring
      · rw [max_eq_left h,abs_of_nonpos (by linarith : x-y≤0)]; ring
  have mx (u v : ℝ) : max u v=(u+v+|u-v|)/2 := by
    rcases le_total u v with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  unfold optBinary
  rw [mx,mx]
  rw [show p*(1+r)-(1-p)*(1-r)=(2*p-1)+r by ring,
    show p*(1+ -r)-(1-p)*(1- -r)=(2*p-1)-r by ring]
  nlinarith only [local_abs (2*p-1) r]

theorem actual_prior_adapter (C q r : ℝ) (hC : 0<C) (hq : 0 ≤ q) :
    let p := (1+q/C)/2
    (optBinary p (r/C)+optBinary p (-(r/C)))/2 =
      1/2+max q |r|/(2*C) := by
  dsimp
  rw [paired_bayes_hinge]
  have E : 2*((1+q/C)/2)-1=q/C := by ring
  rw [E,abs_of_nonneg (div_nonneg hq hC.le),abs_div,abs_of_pos hC]
  rcases le_total q |r| with H|H
  · rw [max_eq_right ((div_le_div_iff_of_pos_right hC).mpr H),max_eq_right H]
    ring
  · rw [max_eq_left ((div_le_div_iff_of_pos_right hC).mpr H),max_eq_left H]
    ring

def bayesScore {ι : Type*} [Fintype ι] (p : ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i, max (p*u i) ((1-p)*v i)

/-- No binary Bayes test can be improved by a fixed label-independent
stochastic postprocessing. It rules out both directions whenever the
two physical prior curves cross. -/
theorem stochastic_bayes_monotone {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ) (u v : ι→ℝ) (K : ι→κ→ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hRow : ∀ i, (∑ j, K i j)=1) :
    bayesScore p (fun j => ∑ i, K i j*u i) (fun j => ∑ i, K i j*v i) ≤
      bayesScore p u v := by
  unfold bayesScore
  calc
    _ ≤ ∑ j, ∑ i, K i j * max (p*u i) ((1-p)*v i) := by
      apply sum_le_sum
      intro j _
      apply max_le
      · rw [mul_sum]
        apply sum_le_sum
        intro i _
        calc
          p*(K i j*u i) = K i j*(p*u i) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (hK i j)
      · rw [mul_sum]
        apply sum_le_sum
        intro i _
        calc
          (1-p)*(K i j*v i) = K i j*((1-p)*v i) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (hK i j)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_mul,hRow,one_mul]




end
end D5.S3.Quantum.Measurement.Discrimination.WalshMomentClassifier
