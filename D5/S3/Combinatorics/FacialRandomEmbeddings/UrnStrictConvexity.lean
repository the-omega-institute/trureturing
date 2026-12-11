/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity
   mirror-E: none(waiver:finite-exchangeability-for-the-literal-diamond-law)
   anchors: []
   utility: none
   digest: Literal hypergeometric ratios have exact strictly ordered secants at all finite lengths. -/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity

def fall (s : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => fall s n * (s-n)

def rise (s : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => rise s n * (s+n)

theorem fall_left (s : ℚ) (n : ℕ) :
    fall (s+1) (n+1) = (s+1)*fall s n := by
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    simp only [fall, Nat.cast_succ] at ih ⊢
    rw [← mul_assoc]
    have hz : s + 1 - (↑n + 1) = s-↑n := by ring
    rw [hz, ← ih]

theorem rise_left (d : ℚ) (n : ℕ) :
    rise d (n+1) = d*rise (d+1) n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    change rise d (n+1)*(d+↑(n+1)) = d*(rise (d+1) n*(d+1+↑n))
    rw [ih, Nat.cast_succ]
    ring

theorem rise_pos {d : ℚ} (hd : 0<d) (n : ℕ) : 0<rise d n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    change 0<rise d n*(d+n)
    exact mul_pos ih (add_pos_of_pos_of_nonneg hd (Nat.cast_nonneg _))

/-- The exact one-step secant of a normalized falling/rising hypergeometric
term in the variable s/d, with ambient s+d fixed. No asymptotics. -/
theorem adjacent_secant (s d : ℚ) (hd : 1<d) (n : ℕ) :
    fall (s+1) (n+1)/rise (d-1) (n+1) - fall s (n+1)/rise d (n+1) =
      ((s+1)/(d-1)-s/d)*((n:ℚ)+1)*fall s n/rise (d+1) n := by
  have hm : 0<d-1 := by linarith
  have hp : 0<d := by linarith
  have hq : 0<d+1 := by linarith
  have hpos := rise_pos hq n
  have dz : (d-1)+1=d := by ring
  have hk : rise (d-1) (n+1) = (d-1)*rise d n := by rw [rise_left,dz]
  have hD := rise_pos hp n
  have hdn : 0<d+n := add_pos_of_pos_of_nonneg hp (Nat.cast_nonneg _)
  rw [fall_left,hk,rise_left d]
  change ((s+1)*fall s n)/((d-1)*rise d n) -
    (fall s n*(s-n))/(d*rise (d+1) n) = _
  have he : d*rise (d+1) n = rise d n*(d+n) := (rise_left d n).symm
  have div_eq : ((s+1)*fall s n)/((d-1)*rise d n) =
      ((s+1)*fall s n*(d+n))/((d-1)*d*rise (d+1) n) := by
    rw [mul_assoc (d-1) d,he]
    field_simp [hm.ne',hD.ne',hdn.ne']
  rw [div_eq]
  field_simp [hm.ne',hp.ne',hpos.ne']
  ring


/-- Literal falling factorials at natural arguments vanish past the last mark. -/
theorem fall_zero {s n : ℕ} (h : s<n) : fall (s:ℚ) n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change fall (s:ℚ) n*((s:ℚ)-n)=0
    by_cases he : s=n
    · subst n; simp
    · rw [ih (by omega),zero_mul]

theorem fall_cast_nonneg (s n : ℕ) : 0≤fall (s:ℚ) n := by
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    by_cases h : s<n+1
    · rw [fall_zero h]
    have hh : (n:ℚ)≤s := by exact_mod_cast (show n≤s by omega)
    change 0≤fall (s:ℚ) n*((s:ℚ)-n)
    exact mul_nonneg ih (sub_nonneg.mpr hh)

theorem fall_clip (s n : ℕ) :
    fall (s:ℚ) (n+1) = fall (s:ℚ) n * max ((s:ℚ)-n) 0 := by
  change fall (s:ℚ) n*((s:ℚ)-n)=_
  by_cases hh : n≤s
  · have hq : (n:ℚ)≤s := by exact_mod_cast hh
    rw [max_eq_left (sub_nonneg.mpr hq)]
  · rw [fall_zero (by omega : s<n),zero_mul,zero_mul]

/-- Every nonnegative falling/rising term increases with another marked ambient site. -/
theorem ratio_step (s n : ℕ) (d : ℚ) (hd : 1<d) :
    fall (s:ℚ) n/rise (d+1) n ≤ fall ((s+1:ℕ):ℚ) n/rise d n := by
  have hp : (0:ℚ)<d := by linarith
  have hq : (0:ℚ)<d+1 := by linarith
  induction n with
  | zero => simp [rise,fall]
  | succ n ih =>
    rw [fall_clip, fall_clip]
    change
      (fall (s:ℚ) n * max ((s:ℚ)-n) 0)/(rise (d+1) n*(d+1+n)) ≤
      (fall ((s+1:ℕ):ℚ) n * max (((s+1:ℕ):ℚ)-n) 0)/(rise d n*(d+n))
    rw [mul_div_mul_comm, mul_div_mul_comm]
    have hm : max ((s:ℚ)-n) 0 ≤ max (((s+1:ℕ):ℚ)-n) 0 := by
      apply max_le_max_right
      push_cast
      linarith
    have hden : (0:ℚ)<d+n := add_pos_of_pos_of_nonneg hp (Nat.cast_nonneg _)
    have hden' : (0:ℚ)<d+1+n := add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg _)
    have hx : max ((s:ℚ)-n) 0/(d+1+n) ≤ max (((s+1:ℕ):ℚ)-n) 0/(d+n) := by
      apply (div_le_div_of_nonneg_right hm hden'.le).trans
      exact div_le_div_of_nonneg_left (le_max_right _ _) hden (by linarith)
    exact mul_le_mul ih hx (div_nonneg (le_max_right _ _) hden'.le)
      (div_nonneg (fall_cast_nonneg _ _) (rise_pos hp _).le)

/-- The l=2 normalized slope coefficient grows strictly. -/
theorem ratio_one_strict (s : ℕ) (d : ℚ) (hd : 1<d) :
    fall (s:ℚ) 1/rise (d+1) 1 < fall ((s+1:ℕ):ℚ) 1/rise d 1 := by
  simp only [fall,rise,Nat.cast_zero,sub_zero,add_zero,one_mul,Nat.cast_succ]
  have ha : (0:ℚ) < d := by linarith
  have hb : (0:ℚ) < d+1 := by linarith
  apply (div_lt_div_iff₀ hb ha).2
  nlinarith only [show (0:ℚ)≤s by exact_mod_cast (Nat.zero_le s),hd]

open scoped BigOperators
/-- The slope sum is strictly increasing as soon as the quadratic count has positive weight. -/
theorem secant_sum_strict (s : ℕ) (d : ℚ) (hd : 1<d)
    (indices : Finset ℕ) (hindex : 1 ∈ indices)
    (c : ℕ → ℚ) (hc : ∀ i ∈ indices, 0≤c i) (h1 : 0<c 1) :
    (∑ i ∈ indices, c i * (fall (s:ℚ) i / rise (d+1) i)) <
      (∑ i ∈ indices, c i * (fall ((s+1:ℕ):ℚ) i / rise d i)) := by
  apply Finset.sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_left (ratio_step s i d hd) (hc i hi)
  · exact ⟨1,hindex,mul_lt_mul_of_pos_left (ratio_one_strict s d hd) h1⟩


private theorem interval_mono (f : ℕ → ℚ) (a b : ℕ) (hab : a≤b)
    (hs : ∀ i, a≤i → i<b → f i≤f (i+1)) : f a≤f b := by
  induction b with
  | zero =>
    have ha : a=0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases he : a=b+1
    · rw [he]
    exact (ih (by omega) (fun i h1 h2 => hs i h1 (by omega))).trans
      (hs b (by omega) (by omega))

/-- A pinned adjacent secant supports all points of an ordered finite chain;
only its endpoints belong to the exposed face when the slopes are strict. -/
theorem supporting_face (x y : ℕ → ℚ) (k last : ℕ) (hk : k<last) (S : ℚ)
    (eq : x (k+1)-x k=S*(y (k+1)-y k))
    (hl : ∀ i<k, x (i+1)-x i<S*(y (i+1)-y i))
    (hr : ∀ i, k<i → i<last → S*(y (i+1)-y i)<x (i+1)-x i) :
    ∀ j≤last, x k-S*y k≤x j-S*y j ∧
      ((x k-S*y k=x j-S*y j) ↔ (j=k ∨ j=k+1)) := by
  let f := fun i => x i-S*y i
  have e : f k=f (k+1) := by dsimp [f]; nlinarith only [eq]
  have hleft : ∀ i<k, -f i < -f (i+1) := by
    intro i hi
    dsimp [f]
    nlinarith only [hl i hi]
  have hright : ∀ i, k<i → i<last → f i<f (i+1) := by
    intro i hi hj
    dsimp [f]
    nlinarith only [hr i hi hj]
  intro j hj
  change f k≤f j ∧ (f k=f j ↔ j=k ∨ j=k+1)
  rcases lt_trichotomy j k with h | h | h
  · have u := interval_mono (fun i => -f i) (j+1) k (by omega)
      (fun i _ hi => (hleft i hi).le)
    have v := (hleft j h).trans_le u
    have w : f k<f j := by linarith
    exact ⟨w.le,fun he => False.elim (w.ne he),fun he => by omega⟩
  · subst j; simp
  by_cases hh : j=k+1
  · subst j; rw [e]; simp
  have u := interval_mono f (k+2) j (by omega)
      (fun i hi hj' => (hright i (by omega) (by omega)).le)
  have v := (hright (k+1) (by omega) (by omega)).trans_le u
  rw [← e] at v
  exact ⟨v.le,fun he => False.elim (v.ne he),fun he => by omega⟩


def potential (I : Finset ℕ) (c : ℕ → ℚ) (s d : ℚ) :=
    ∑ j ∈ I, c j*(fall s (j+1)/rise d (j+1))

def slope (I : Finset ℕ) (c : ℕ → ℚ) (s d : ℚ) :=
    ∑ j ∈ I, (c j*((j:ℚ)+1))*(fall s j/rise (d+1) j)

theorem potential_secant (I : Finset ℕ) (c : ℕ → ℚ) (s d : ℚ) (hd : 1<d) :
    potential I c (s+1) (d-1)-potential I c s d =
      ((s+1)/(d-1)-s/d)*slope I c s d := by
  unfold potential slope
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_sub,adjacent_secant s d hd]
  ring

def physicalCoefficient (m i : ℕ) : ℚ :=
    fall (m-1:ℕ) (i+1) / ((i+2).factorial : ℚ)

theorem physical_coeff_pos (m : ℕ) (hm : 3≤m) : 0<physicalCoefficient m 1 := by
  have hm' : (2:ℚ) ≤ (m-1:ℕ) := by exact_mod_cast (show 2≤m-1 by omega)
  unfold physicalCoefficient
  have h1 : (0:ℚ)<(m-1:ℕ) := by linarith
  have h2 : (0:ℚ)<((m-1:ℕ):ℚ)-1 := by linarith
  change 0 < fall ((m-1:ℕ):ℚ) 2 / (6:ℚ)
  simpa only [fall, Nat.cast_zero, Nat.cast_one, sub_zero, one_mul] using
    div_pos (mul_pos h1 h2) (show (0:ℚ)<6 by norm_num)

/-- The actual deficit-ten normalized count generating function has a strictly
increasing sequence of adjacent slopes, with the exact finite coefficients. -/
theorem physical_adjacent_slopes_strict (m s : ℕ) (hm : 3≤m) (d : ℚ) (hd : 1<d) :
    slope (Finset.range (m-1)) (physicalCoefficient m) s d <
      slope (Finset.range (m-1)) (physicalCoefficient m) ((s+1:ℕ):ℚ) (d-1) := by
  unfold slope
  rw [show d-1+1=d by ring]
  apply secant_sum_strict s d hd
  · exact Finset.mem_range.mpr (by omega)
  · intro i hi
    unfold physicalCoefficient
    exact mul_nonneg (div_nonneg (fall_cast_nonneg _ _) (Nat.cast_nonneg _))
      (by positivity)
  · exact mul_pos (physical_coeff_pos m hm) (by norm_num)


def row (m r k j : ℕ) : ℚ :=
    (k.choose j : ℚ) * ((m+r-k).choose (m-j) : ℚ)

theorem literal_row_step (m r k j : ℕ) (hj : 1≤j) (hjm : j<m)
    (hjk : j≤k) (hk : k≤r+1) :
    row m r k (j+1)*((j:ℚ)+1)*((r:ℚ)+j+1-k) =
      row m r k j*((k:ℚ)-j)*((m:ℚ)-j) := by
  let n := m+r-k
  have h : m-(j+1)+1=m-j := by omega
  have v : n-(m-(j+1))=r+j+1-k := by dsimp [n]; omega
  have x := Nat.choose_succ_right_eq k j
  have z := Nat.choose_succ_right_eq n (m-(j+1))
  rw [h,v] at z
  have xq := congrArg (fun a : ℕ => (a:ℚ)) x
  have zq := congrArg (fun a : ℕ => (a:ℚ)) z
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hjk] at xq
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (show k≤r+j+1 by omega), Nat.cast_sub (show j≤m by omega)] at zq
  change ((k.choose (j+1):ℚ)*(n.choose (m-(j+1)):ℚ))*((j:ℚ)+1)*((r:ℚ)+j+1-k) =
    ((k.choose j:ℚ)*(n.choose (m-j):ℚ))*((k:ℚ)-j)*((m:ℚ)-j)
  calc
    _ = ((k.choose (j+1):ℚ)*((j:ℚ)+1))*
        ((n.choose (m-(j+1)):ℚ)*((r:ℚ)+j+1-k)) := by ring
    _ = _ := by rw [xq,←zq]; ring

/-- Exact hypergeometric count ratios on the contiguous positive one-count window.
The binomial coefficients are literal; the normalization cancels before any approximation. -/
theorem literal_row_expansion (m r k l : ℕ) (hm : 1≤m) (h0 : 1≤k) (hk : k≤r+1)
    (hl : l+1≤m) :
    row m r k (l+1) = row m r k 1 *
      (fall ((m-1:ℕ):ℚ) l * fall ((k-1:ℕ):ℚ) l /
        (((l+1).factorial:ℚ)*rise ((r:ℚ)+2-k) l)) := by
  let d : ℚ := (r:ℚ)+2-k
  have hd : 0<d := by
    have w : (k:ℚ)≤(r:ℚ)+1 := by exact_mod_cast hk
    dsimp [d]; linarith
  induction l with
  | zero => simp [fall,rise]
  | succ l ih =>
    by_cases ho : l+1≤k
    · have e := literal_row_step m r k (l+1) (by omega) (by omega) ho hk
      push_cast at e
      have em : ((m-1:ℕ):ℚ)-l = (m:ℚ)-(l+1) := by rw [Nat.cast_sub hm]; push_cast; ring
      have ek : ((k-1:ℕ):ℚ)-l = (k:ℚ)-(l+1) := by rw [Nat.cast_sub h0]; push_cast; ring
      have ed : d+l=(r:ℚ)+(l+1)+1-k := by dsimp [d]; ring
      have fa : 0<((l+1).factorial:ℚ) := by exact_mod_cast Nat.factorial_pos (l+1)
      have hp : 0<((l:ℚ)+1)+1 := by positivity
      have hq : 0<d+l := add_pos_of_pos_of_nonneg hd (Nat.cast_nonneg _)
      have ri := rise_pos hd l
      have ih' := ih (by omega)
      change row m r k (l+1) =
        row m r k 1*(fall ((m-1:ℕ):ℚ) l*fall ((k-1:ℕ):ℚ) l/
         (((l+1).factorial:ℚ)*rise d l)) at ih'
      rw [ih'] at e
      change row m r k (l+1+1) = row m r k 1 *
        (fall ((m-1:ℕ):ℚ) (l+1) * fall ((k-1:ℕ):ℚ) (l+1) /
          (((l+1+1).factorial:ℚ)*rise d (l+1)))
      rw [fall,fall,rise,Nat.factorial_succ,Nat.cast_mul]
      push_cast
      have er : row m r k (l+1+1)*(((l:ℚ)+1)+1)*(d+l) =
        (row m r k 1*(fall ((m-1:ℕ):ℚ) l*fall ((k-1:ℕ):ℚ) l/
         (((l+1).factorial:ℚ)*rise d l))) * (((k:ℚ)-(l+1))*((m:ℚ)-(l+1))) := by
        rw [ed,e]
        ring
      rw [em,ek]
      field_simp [fa.ne',ri.ne',hp.ne',hq.ne'] at er ⊢
      linarith only [er]
    · have hz : fall ((k-1:ℕ):ℚ) (l+1)=0 := fall_zero (by omega)
      have he : k.choose (l+1+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [row, he, hz]


def active (m r k : ℕ) := ∑ i ∈ Finset.range m, row m r k (i+1)

/-- Link of the literal positive-count urn mass to the entire secant potential. -/
theorem active_expansion (m r k : ℕ) (hm : 1≤m) (h0 : 1≤k) (hk : k≤r+1) :
    active m r k = row m r k 1 *
      (1+potential (Finset.range (m-1)) (physicalCoefficient m) ((k-1:ℕ):ℚ) ((r:ℚ)+2-k)) := by
  unfold active potential
  conv_lhs => rw [← Nat.sub_add_cancel hm,Finset.sum_range_succ']
  rw [mul_add,mul_one,Finset.mul_sum,add_comm (row m r k 1)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have e : i+1+1≤m := by have := Finset.mem_range.mp hi; omega
  rw [Nat.sub_add_cancel hm, literal_row_expansion m r k (i+1) hm h0 hk e]
  unfold physicalCoefficient
  ring
  all_goals simp [Nat.sub_add_cancel hm]

theorem two_expansion (m r k : ℕ) (hm : 2≤m) (h0 : 1≤k) (hk : k≤r+1) :
    row m r k 2 = row m r k 1 *
      (((m-1:ℕ):ℚ)/2*((k-1:ℕ):ℚ)/((r:ℚ)+2-k)) := by
  rw [literal_row_expansion m r k 1 (by omega) h0 hk hm]
  norm_num [fall,rise]
  have hq : (k:ℚ)≤(r:ℚ)+1 := by exact_mod_cast hk
  have hd : (0:ℚ)<r+2-k := by linarith
  field_simp [hd.ne']
  simp


theorem positive_one (m r k : ℕ) (_ : 1≤m) (h0 : 1≤k) (hk : k≤r+1) :
    0<row m r k 1 := by
  unfold row
  exact mul_pos (by exact_mod_cast Nat.choose_pos h0)
    (by exact_mod_cast Nat.choose_pos (by omega : m-1≤m+r-k))

def X (m r k : ℕ) := active m r k / row m r k 1
def Y (m r k : ℕ) := row m r k 2 / row m r k 1
def S (m r k : ℕ) :=
    slope (Finset.range (m-1)) (physicalCoefficient m) ((k-1:ℕ):ℚ) ((r:ℚ)+2-k) /
      (((m-1:ℕ):ℚ)/2)

theorem true_secant (m r k : ℕ) (hm : 3≤m) (h0 : 1≤k) (hk : k≤r) :
    X m r (k+1)-X m r k = S m r k * (Y m r (k+1)-Y m r k) := by
  let I := Finset.range (m-1)
  let c := physicalCoefficient m
  let s : ℚ := ((k-1:ℕ):ℚ)
  let d : ℚ := (r:ℚ)+2-k
  let C : ℚ := ((m-1:ℕ):ℚ)/2
  have hm1 : 1≤m := by omega
  have hk' : k+1≤r+1 := by omega
  have hk0 : k≤r+1 := by omega
  have hrow := positive_one m r k hm1 h0 hk0
  have hrow' := positive_one m r (k+1) hm1 (by omega) hk'
  have hd : 1<d := by
    have u : (k:ℚ)≤r := by exact_mod_cast hk
    dsimp [d]; linarith
  have hC : 0<C := by
    have u : (0:ℚ)<(m-1:ℕ) := by exact_mod_cast (show 0<m-1 by omega)
    dsimp [C]; linarith
  have es : ((k+1-1:ℕ):ℚ)=s+1 := by
    simp [s,Nat.cast_sub h0]
  have ed : (r:ℚ)+2-↑(k+1)=d-1 := by dsimp [d]; push_cast; ring
  have eX : X m r k = 1+potential I c s d := by
    unfold X
    rw [active_expansion m r k hm1 h0 hk0, mul_comm, mul_div_cancel_right₀ _ hrow.ne']
  have eX' : X m r (k+1)=1+potential I c (s+1) (d-1) := by
    unfold X
    rw [active_expansion m r (k+1) hm1 (by omega) hk',es,ed,mul_comm,mul_div_cancel_right₀ _ hrow'.ne']
  have eY : Y m r k = C*s/d := by
    unfold Y
    rw [two_expansion m r k (by omega) h0 hk0,mul_comm,mul_div_cancel_right₀ _ hrow.ne']
  have eY' : Y m r (k+1)=C*(s+1)/(d-1) := by
    unfold Y
    rw [two_expansion m r (k+1) (by omega) (by omega) hk',es,ed,mul_comm,mul_div_cancel_right₀ _ hrow'.ne']
  rw [eX,eX',eY,eY']
  change 1+potential I c (s+1) (d-1)-(1+potential I c s d) =
    (slope I c s d/C)*(C*(s+1)/(d-1)-C*s/d)
  rw [show 1+potential I c (s+1) (d-1)-(1+potential I c s d)=
    potential I c (s+1) (d-1)-potential I c s d by ring,potential_secant I c s d hd]
  field_simp [hC.ne']

theorem true_secant_strict (m r k : ℕ) (hm : 3≤m) (h0 : 1≤k) (hk : k<r) :
    S m r k < S m r (k+1) := by
  let d : ℚ := (r:ℚ)+2-k
  have hd : 1<d := by
    have u : (k:ℚ)≤r := by exact_mod_cast hk.le
    dsimp [d]; linarith
  unfold S
  have e : k+1-1 = k-1+1 := by omega
  have ed : (r:ℚ)+2-↑(k+1)=d-1 := by dsimp [d]; push_cast; ring
  rw [e,ed]
  have hC : (0:ℚ)<((m-1:ℕ):ℚ)/2 := by
    have u : (0:ℚ)<(m-1:ℕ) := by exact_mod_cast (show 0<m-1 by omega)
    linarith
  exact div_lt_div_of_pos_right (physical_adjacent_slopes_strict m (k-1) hm d hd) hC


theorem true_Y_increase (m r k : ℕ) (hm : 3≤m) (h0 : 1≤k) (hk : k≤r) :
    Y m r k < Y m r (k+1) := by
  let s : ℚ := ((k-1:ℕ):ℚ)
  let d : ℚ := (r:ℚ)+2-k
  let C : ℚ := ((m-1:ℕ):ℚ)/2
  have hp := positive_one m r k (by omega) h0 (by omega)
  have hp' := positive_one m r (k+1) (by omega) (by omega) (by omega)
  have eY : Y m r k = C*s/d := by
    unfold Y; rw [two_expansion m r k (by omega) h0 (by omega),mul_comm,mul_div_cancel_right₀ _ hp.ne']
  have es : ((k+1-1:ℕ):ℚ)=s+1 := by
    simp [s,Nat.cast_sub h0]
  have ed : (r:ℚ)+2-↑(k+1)=d-1 := by dsimp [d]; push_cast; ring
  have eY' : Y m r (k+1)=C*(s+1)/(d-1) := by
    unfold Y; rw [two_expansion m r (k+1) (by omega) (by omega) (by omega),es,ed,
      mul_comm,mul_div_cancel_right₀ _ hp'.ne']
  have hd : 1<d := by
    have u : (k:ℚ)≤r := by exact_mod_cast hk
    dsimp [d]; linarith
  have hC : 0<C := by
    have u : (0:ℚ)<(m-1:ℕ) := by exact_mod_cast (show 0<m-1 by omega)
    dsimp [C]; linarith
  rw [eY,eY',mul_div_assoc,mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ hC
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  nlinarith only [show (0:ℚ)≤s by dsimp [s]; positivity,hd]

/-- The actual positive-one support window sits strictly above every adjacent
secant, except for the two rows defining that secant. -/
theorem literal_urn_exposed_face (m r k j : ℕ) (hm : 3≤m) (hk0 : 1≤k) (hk : k≤r)
    (hj0 : 1≤j) (hj : j≤r+1) :
    X m r k - S m r k*Y m r k ≤ X m r j - S m r k*Y m r j ∧
    ((X m r k - S m r k*Y m r k = X m r j - S m r k*Y m r j) ↔ j=k ∨ j=k+1) := by
  have hmono : ∀ i j, 1≤i → i<j → j≤r → S m r i<S m r j := by
    intro i j hi hij hj
    have h := interval_mono (S m r) (i+1) j (by omega)
      (fun t ht1 ht2 => (true_secant_strict m r t hm (by omega) (by omega)).le)
    exact (true_secant_strict m r i hm hi (by omega)).trans_le h
  let x := fun i => X m r (i+1)
  let y := fun i => Y m r (i+1)
  have e : k-1+1=k := Nat.sub_add_cancel hk0
  have e' : j-1+1=j := Nat.sub_add_cancel hj0
  have h := supporting_face x y (k-1) r (by omega) (S m r k) (by
    dsimp [x,y]; rw [e]; exact true_secant m r k hm hk0 hk)
  have h1 : ∀ i<k-1, x (i+1)-x i<S m r k*(y (i+1)-y i) := by
    intro i hi
    dsimp [x,y]
    rw [true_secant m r (i+1) hm (by omega) (by omega)]
    exact mul_lt_mul_of_pos_right (hmono (i+1) k (by omega) (by omega) hk)
      (sub_pos.mpr (true_Y_increase m r (i+1) hm (by omega) (by omega)))
  have h2 : ∀ i, k-1<i → i<r → S m r k*(y (i+1)-y i)<x (i+1)-x i := by
    intro i hi hir
    dsimp [x,y]
    rw [true_secant m r (i+1) hm (by omega) (by omega)]
    exact mul_lt_mul_of_pos_right (hmono k (i+1) hk0 (by omega) (by omega))
      (sub_pos.mpr (true_Y_increase m r (i+1) hm (by omega) (by omega)))
  dsimp [x,y] at h
  obtain ⟨u,v⟩ := h h1 h2 (j-1) (by omega)
  rw [e,e'] at u v
  exact ⟨u,fun q => by have z := v.mp q; omega,fun z => by apply v.mpr; omega⟩

#print axioms literal_urn_exposed_face

#print axioms true_secant
#print axioms true_secant_strict

#print axioms active_expansion
#print axioms two_expansion

#print axioms literal_row_step
#print axioms literal_row_expansion

#print axioms potential_secant
#print axioms physical_adjacent_slopes_strict

#print axioms supporting_face

#print axioms secant_sum_strict

#print axioms adjacent_secant


/-- Seed (d,s)=(7,4): at ambient length 13, count five is exactly
at the critical ratio. The affine map is multiplication in Q(√91)
by (1574+165√91)^2 in transformed coordinates. -/
def pellKnot : ℕ → ℕ × ℕ
  | 0 => (7,4)
  | n+1 =>
    let (d,s) := pellKnot n
    (8590891*d+2423960*s+5346110, 4674780*d+1319011*s+2909115)

def plex (d s : ℚ) := 14*s^2+(42*d+28)*s-27*d*(d+1)

theorem pell_norm_coordinates (d s : ℚ) :
    ((7*(39*d+23))^2-91*(14*s+21*d+14)^2) - 8085 = -1274*plex d s := by
  unfold plex
  ring

theorem pell_map_preserves (d s : ℚ) :
    plex (8590891*d+2423960*s+5346110) (4674780*d+1319011*s+2909115) = plex d s := by
  unfold plex
  ring

theorem pell_positive (n : ℕ) : 2≤(pellKnot n).1 ∧ 1≤(pellKnot n).2 := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [pellKnot]
    omega

theorem pell_zero (n : ℕ) :
    plex (pellKnot n).1 (pellKnot n).2 = 0 := by
  induction n with
  | zero => norm_num [pellKnot,plex]
  | succ n ih =>
    simp only [pellKnot]
    push_cast
    rw [pell_map_preserves]
    exact ih

theorem three_urn_ratio (d s : ℕ) (hd : 1≤d) :
    X 3 (d+s-1) (s+1) =
      1+(s:ℚ)/d+(s:ℚ)*((s:ℚ)-1)/(3*d*((d:ℚ)+1)) := by
  let r := d+s-1
  let k := s+1
  have hk : 1≤k := by omega
  have hkr : k≤r+1 := by omega
  have hrow := positive_one 3 r k (by decide) hk hkr
  change X 3 r k = _
  unfold X
  rw [active_expansion 3 r k (by decide) hk hkr, mul_comm, mul_div_cancel_right₀ _ hrow.ne']
  have hr : (r:ℚ)+2-k=d := by
    dsimp [r,k]
    rw [Nat.cast_sub (by omega : 1≤d+s)]
    push_cast
    ring
  have hkn : k-1=s := by omega
  rw [hr,hkn]
  norm_num [potential, physicalCoefficient, Finset.sum_range_succ, fall, rise, Nat.factorial_succ]
  have hd0 : (0:ℚ)<d := by exact_mod_cast (show 0<d by omega)
  have hd1 : (0:ℚ)<(d:ℚ)+1 := by linarith
  field_simp [hd0.ne',hd1.ne']
  ring

theorem knot_ratio_iff_pell (d s : ℕ) (hd : 1≤d) :
    X 3 (d+s-1) (s+1) = (23:ℚ)/14 ↔
      (7*(39*(d:ℚ)+23))^2-91*(14*(s:ℚ)+21*(d:ℚ)+14)^2 = 8085 := by
  have hd0 : (0:ℚ)<d := by exact_mod_cast (show 0<d by omega)
  have hd1 : (0:ℚ)<(d:ℚ)+1 := by linarith
  rw [three_urn_ratio d s hd]
  constructor
  · intro h
    field_simp [hd0.ne',hd1.ne'] at h
    have hp : plex d s = 0 := by unfold plex; nlinarith only [h]
    have he := pell_norm_coordinates (d:ℚ) (s:ℚ)
    linarith only [he,hp]
  · intro h
    have he := pell_norm_coordinates (d:ℚ) (s:ℚ)
    have hp : plex d s = 0 := by linarith only [he,h]
    unfold plex at hp
    field_simp [hd0.ne',hd1.ne']
    nlinarith only [hp]

theorem knot_ratio_of_pell (d s : ℕ) (hd : 2≤d) (_hs : 1≤s)
    (hp : plex d s = 0) : X 3 (d+s-1) (s+1) = (23:ℚ)/14 := by
  apply (knot_ratio_iff_pell d s (by omega)).mpr
  have he := pell_norm_coordinates (d:ℚ) (s:ℚ)
  linarith only [he,hp]

def knotAmbient (n : ℕ) := (pellKnot n).1+(pellKnot n).2+2

theorem knotAmbient_grows (n : ℕ) : knotAmbient n<knotAmbient (n+1) := by
  unfold knotAmbient
  simp only [pellKnot]
  omega

theorem knotAmbient_ge (n : ℕ) : n≤knotAmbient n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hg := knotAmbient_grows n
    omega

/-- There are arbitrarily large ambient sample sizes with an actual
hypergeometric positive-one row lying exactly on the target ray. -/
theorem unbounded_literal_three_sample_knots (bound : ℕ) :
    ∃ r k : ℕ, bound≤3+r ∧ 2≤r ∧ 2≤k ∧ k≤r ∧ X 3 r k = (23:ℚ)/14 := by
  let d := (pellKnot bound).1
  let s := (pellKnot bound).2
  obtain ⟨hd,hs⟩ : 2≤d ∧ 1≤s := pell_positive bound
  have hbound : bound≤d+s+2 := knotAmbient_ge bound
  exact ⟨d+s-1,s+1,by omega,by omega,by omega,by omega,
    knot_ratio_of_pell d s hd hs (pell_zero bound)⟩

#print axioms knot_ratio_iff_pell
#print axioms unbounded_literal_three_sample_knots
end D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity.ThreeSampleTV

def c₂ (n : ℚ) := n*(n-1)/2
def c₃ (n : ℚ) := n*(n-1)*(n-2)/6

structure Count3 where
  p₀ : ℚ
  p₁ : ℚ
  p₂ : ℚ
  p₃ : ℚ
  deriving DecidableEq

@[ext] theorem Count3.ext' {x y : Count3}
    (h₀ : x.p₀=y.p₀) (h₁ : x.p₁=y.p₁) (h₂ : x.p₂=y.p₂) (h₃ : x.p₃=y.p₃) : x=y := by
  cases x; cases y; congr

def raw (n k : ℚ) : Count3 :=
  ⟨c₃ (n-k), k*c₂ (n-k), c₂ k*(n-k), c₃ k⟩

def scaled (n k : ℚ) : Count3 :=
  let z := raw n k
  ⟨z.p₀/c₃ n,z.p₁/c₃ n,z.p₂/c₃ n,z.p₃/c₃ n⟩

theorem cast_choose_three (n : ℕ) : (n.choose 3 : ℚ)=c₃ n := by
  by_cases h : 3≤n
  · have e := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [show n.descFactorial 3 = (n-2)*n.descFactorial 2 by
      exact Nat.descFactorial_succ n 2] at e
    have e' : (((n-2)*n.descFactorial 2 : ℕ):ℚ) =
        ((3:ℕ).factorial*n.choose 3 : ℕ) := by exact_mod_cast e
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 2≤n),Nat.cast_descFactorial_two] at e'
    norm_num [c₃,Nat.factorial_succ] at e' ⊢
    nlinarith only [e']
  · interval_cases n <;> norm_num [c₃,Nat.choose]

/-- All four count entries are the actual without-replacement
binomial rows, rather than an abstract polynomial relaxation. -/
theorem literal_scaled (n k : ℕ) (hk : k≤n) :
    scaled n k =
      ⟨(((n-k).choose 3 : ℕ):ℚ)/(n.choose 3 : ℚ),
       (k:ℚ)*((n-k).choose 2 : ℚ)/(n.choose 3 : ℚ),
       (k.choose 2 : ℚ)*((n-k:ℕ):ℚ)/(n.choose 3 : ℚ),
       (k.choose 3 : ℚ)/(n.choose 3 : ℚ)⟩ := by
  have e : ((n-k:ℕ):ℚ)=(n:ℚ)-k := Nat.cast_sub hk
  simp [scaled,raw,Nat.cast_choose_two,cast_choose_three,c₂,e]

def blend (w : ℚ) (x y : Count3) : Count3 :=
  ⟨w*x.p₀+(1-w)*y.p₀,w*x.p₁+(1-w)*y.p₁,w*x.p₂+(1-w)*y.p₂,w*x.p₃+(1-w)*y.p₃⟩

def mass (x : Count3) := x.p₀+x.p₁+x.p₂+x.p₃

def target : Count3 := ⟨1-63/160-81/320,63/160,81/320,0⟩

def tv (x y : Count3) :=
  (|x.p₀-y.p₀|+|x.p₁-y.p₁|+|x.p₂-y.p₂|+|x.p₃-y.p₃|)/2

def slope (n k : ℚ) := 1+2*(k-2)/(3*(n-k+1))
def offset (n k : ℚ) := 1-(k-2)*(k-1)/(3*(n-k)*(n-k+1))

def eval (S B : ℚ) (x : Count3) := (B-1)/S*x.p₁+(S-1)/S*x.p₂-(1/S)*x.p₃

theorem raw_mass (n k : ℚ) : mass (raw n k)=c₃ n := by
  unfold mass raw c₂ c₃; dsimp; ring

theorem scaled_mass (n k : ℚ) (hn : c₃ n≠0) : mass (scaled n k)=1 := by
  have h := raw_mass n k
  unfold mass scaled at *
  dsimp only at *
  field_simp
  linarith only [h]

theorem blend_mass (w : ℚ) (x y : Count3) (hx : mass x=1) (hy : mass y=1) :
    mass (blend w x y)=1 := by
  unfold mass blend at *; dsimp only at *
  calc
    _ = w*(x.p₀+x.p₁+x.p₂+x.p₃)+(1-w)*(y.p₀+y.p₁+y.p₂+y.p₃) := by ring
    _ = 1 := by rw [hx,hy]; ring

theorem eval_blend (S B w : ℚ) (x y : Count3) :
    eval S B (blend w x y) = w*eval S B x+(1-w)*eval S B y := by
  unfold eval blend; dsimp; ring

theorem supporting_factor (n k j : ℚ) (h : n-k≠0) (h' : n-k+1≠0) :
    (1-offset n k)*(raw n j).p₁+(1-slope n k)*(raw n j).p₂+(raw n j).p₃ =
      j*(j-k)*(j-k+1)*(n-1)*(n-2)/(6*(n-k)*(n-k+1)) := by
  unfold offset slope raw c₂ c₃; dsimp; field_simp; ring

theorem slope_pos_bounds (n k : ℚ) (hk : 2<k) (hk' : 0<n-k) (hk'' : k-2≤n-k) :
    1<slope n k ∧ 0<offset n k ∧ offset n k<1 := by
  have hd1 : 0<n-k+1 := by linarith
  have h1 : 0<k-2 := by linarith
  have h2 : 0<k-1 := by linarith
  have hnum : 0<(k-2)*(k-1) := mul_pos h1 h2
  have hden : 0<3*(n-k)*(n-k+1) := by positivity
  have hfd : (k-2)*(k-1)≤(n-k)*(n-k+1) :=
    mul_le_mul hk'' (by linarith) h2.le hk'.le
  have hlt : (k-2)*(k-1)<3*(n-k)*(n-k+1) := by nlinarith only [hfd,mul_pos hk' hd1]
  have hr0 := div_pos hnum hden
  have hr1 := (div_lt_one hden).mpr hlt
  have hs := div_pos (show 0<2*(k-2) by positivity) (show 0<3*(n-k+1) by positivity)
  unfold slope offset
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For integer total-count rows there is no integer between the facing roots. -/
theorem integral_adjacent_nonneg (j k : ℕ) : 0 ≤ ((j:ℚ)-k)*((j:ℚ)-k+1) := by
  by_cases h : k≤j
  · have hh : (k:ℚ)≤j := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  · have hh : ((j:ℚ)+1)≤k := by exact_mod_cast (show j+1≤k by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

theorem urn_supporting (n k j : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) :
    eval (slope n k) (offset n k) (scaled n j) ≤ 0 ∧
    (j=0 ∨ j+1=k ∨ j=k → eval (slope n k) (offset n k) (scaled n j) = 0) := by
  have hnq : (3:ℚ)≤n := by exact_mod_cast hn
  have hkq : (2:ℚ)<k := by exact_mod_cast hk
  have hp : 0<(n:ℚ)-k := sub_pos.mpr (by exact_mod_cast hs)
  have hp' : 0<(n:ℚ)-k+1 := by linarith
  have hs0 : 0<slope n k := by have h := (slope_pos_bounds n k hkq hp hsl).1; linarith
  have hn0 : 0<(n:ℚ) := by linarith
  have hn1 : 0<(n:ℚ)-1 := by linarith
  have hn2 : 0<(n:ℚ)-2 := by linarith
  have hnc : 0<c₃ n := by unfold c₃; positivity
  have he := supporting_factor (n:ℚ) (k:ℚ) (j:ℚ) hp.ne' hp'.ne'
  have hf : eval (slope n k) (offset n k) (scaled n j) =
      -(j*((j:ℚ)-k)*((j:ℚ)-k+1)*((n:ℚ)-1)*((n:ℚ)-2)/
        (6*((n:ℚ)-k)*((n:ℚ)-k+1)))/(slope n k*c₃ n) := by
    have hh : eval (slope n k) (offset n k) (scaled n j) =
        -((1-offset n k)*(raw n j).p₁+(1-slope n k)*(raw n j).p₂+(raw n j).p₃)/
        (slope n k*c₃ n) := by
      unfold eval scaled
      dsimp only
      field_simp
      ring
    rw [hh,he]
  rw [hf]
  constructor
  · have h0 := integral_adjacent_nonneg j k
    have hj : 0≤(j:ℚ) := by positivity
    have hprod : 0≤(j:ℚ)*((j:ℚ)-k)*((j:ℚ)-k+1) := by
      rw [mul_assoc]; exact mul_nonneg hj h0
    exact div_nonpos_of_nonpos_of_nonneg (by
       exact neg_nonpos.mpr (div_nonneg (by positivity) (by positivity))) (by positivity)
  · intro h
    rcases h with (rfl|h|rfl)
    · simp
    · have hh : ((j:ℚ)-k+1)=0 := by exact
        (show (j:ℚ)+1=k by exact_mod_cast h) ▸ (by ring : (j:ℚ)-((j:ℚ)+1)+1=0)
      simp [hh]
    · simp

theorem weight_bound (w z : ℚ) (hw : 0≤w) (hw' : w≤1) :
    w*z≤(|z|+z)/2 := by
  by_cases hz : 0≤z
  · rw [abs_of_nonneg hz]
    nlinarith only [mul_le_mul_of_nonneg_right hw' hz]
  · rw [abs_of_nonpos (le_of_not_ge hz)]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hw (le_of_not_ge hz)]

theorem tv_dual (S B : ℚ) (x y : Count3)
    (hs : 1<S) (hb : 0<B) (hb' : B<1) (hx : mass x=1) (hy : mass y=1) :
    eval S B x-eval S B y≤tv x y := by
  have hs0 : 0<S := by linarith
  have w0 : 0≤1/S := by positivity
  have w0' : 1/S≤1 := (div_le_one hs0).mpr hs.le
  have w1 : 0≤B/S := by positivity
  have w1' : B/S≤1 := (div_le_one hs0).mpr (by linarith)
  have h0 := weight_bound (1/S) (x.p₀-y.p₀) w0 w0'
  have h1 := weight_bound (B/S) (x.p₁-y.p₁) w1 w1'
  have h2 := weight_bound 1 (x.p₂-y.p₂) (by norm_num) (by norm_num)
  have h3 := weight_bound 0 (x.p₃-y.p₃) (by norm_num) (by norm_num)
  have hm : (x.p₀-y.p₀)+(x.p₁-y.p₁)+(x.p₂-y.p₂)+(x.p₃-y.p₃)=0 := by unfold mass at *; linarith
  have ea : eval S B x-eval S B y =
      (1/S)*(x.p₀-y.p₀)+(B/S)*(x.p₁-y.p₁)+1*(x.p₂-y.p₂)+0*(x.p₃-y.p₃) := by
    have hh := congrArg (fun z : ℚ => z/S) hm
    unfold eval
    field_simp [hs0.ne'] at *
    nlinarith only [hh]
  rw [ea]
  unfold tv
  linarith only [h0,h1,h2,h3,hm]

/-- Convex hull of genuine integer-occupied urn rows at ambient size n. -/
inductive UrnHull (n : ℕ) : Count3 → Prop
  | row (j : ℕ) : j≤n → UrnHull n (scaled n j)
  | mix (w : ℚ) (x y : Count3) : 0≤w → w≤1 → UrnHull n x → UrnHull n y →
      UrnHull n (blend w x y)

theorem hull_mass (n : ℕ) (hn : 3≤n) (x : Count3) (hx : UrnHull n x) : mass x=1 := by
  induction hx with
  | row j hj =>
    apply scaled_mass
    have hq : (3:ℚ)≤n := by exact_mod_cast hn
    have h0 : 0<(n:ℚ) := by linarith
    have h1 : 0<(n:ℚ)-1 := by linarith
    have h2 : 0<(n:ℚ)-2 := by linarith
    exact ne_of_gt (by unfold c₃; positivity)
  | mix w x y hw hw' hx hy ihx ihy => exact blend_mass w x y ihx ihy

theorem hull_supporting (n k : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) (x : Count3) (hx : UrnHull n x) :
    eval (slope n k) (offset n k) x≤0 := by
  induction hx with
  | row j hj => exact (urn_supporting n k j hn hk hs hsl).1
  | mix w x y hw hw' hx hy ihx ihy =>
    rw [eval_blend]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw ihx)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) ihy)

theorem delete_uniform (n k : ℚ) (hn : 3<n) :
    scaled n k = blend (k/n) (scaled (n-1) (k-1)) (scaled (n-1) k) := by
  have h0 : n≠0 := by linarith
  have h1 : n-1≠0 := by linarith
  have h2 : n-2≠0 := by linarith
  have h3 : n-3≠0 := by linarith
  have h4 : n-1-1≠0 := by linarith
  have h5 : n-1-2≠0 := by linarith
  apply Count3.ext' <;> unfold scaled blend raw c₂ c₃ <;> dsimp <;>
    field_simp [h0,h1,h2,h3,h4,h5] <;> ring

theorem tv_match_first (S B : ℚ) (x : Count3)
    (hx : mass x=1) (ha : x.p₀=target.p₀) (hb : x.p₁=target.p₁)
    (ht : 0≤x.p₃) (hs : 1<S) :
    tv target x = eval S B target-eval S B x := by
  have E : target.p₂-x.p₂=x.p₃ := by
    unfold mass at hx
    norm_num [target] at ha hb ⊢
    linarith only [hx,ha,hb]
  have H : target.p₃=0 := rfl
  have hs0 : S≠0 := by linarith
  unfold tv eval
  rw [ha,hb,E,H,sub_self,sub_self,abs_zero,zero_sub,abs_neg,abs_of_nonneg ht]
  field_simp [hs0]
  nlinarith only [congrArg (fun y : ℚ => y*(S-1)) E]

/-- A synthetic chord supported at its exact two adjacent counts attains
the total-variation optimum, without a numerical root or approximation. -/
theorem exact_hull_tv (n k : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) (x : Count3) (hx : UrnHull n x)
    (ha : x.p₀=target.p₀) (hb : x.p₁=target.p₁) (hc : 0≤x.p₃)
    (he : eval (slope n k) (offset n k) x=0)
    (y : Count3) (hy : UrnHull n y) : tv target x≤tv target y := by
  have h := slope_pos_bounds (n:ℚ) (k:ℚ)
    (by exact_mod_cast hk) (sub_pos.mpr (by exact_mod_cast hs)) hsl
  rw [tv_match_first _ _ _ (hull_mass n hn x hx) ha hb hc h.1,he,sub_zero]
  have hm : mass target=1 := by norm_num [mass,target]
  have hd := tv_dual _ _ target y h.1 h.2.1 h.2.2 hm (hull_mass n hn y hy)
  have he' := hull_supporting n k hn hk hs hsl y hy
  linarith


def knotPoly (d s : ℚ) := 14*s^2+(42*d+28)*s-27*d*(d+1)

theorem knot_mass_identity (d s : ℚ) (h : knotPoly d s=0) :
    let x := raw (d+s+2) (s+1)
    14*(x.p₁+x.p₂+x.p₃)=23*x.p₁ := by
  dsimp
  have E : let x := raw (d+s+2) (s+1)
      14*(x.p₁+x.p₂+x.p₃)-23*x.p₁=(s+1)/6*knotPoly d s := by
    unfold raw c₂ c₃ knotPoly; dsimp; ring
  dsimp only at E
  rw [h,mul_zero] at E
  exact sub_eq_zero.mp E

theorem zero_urn (n : ℚ) (hn : c₃ n≠0) : scaled n 0 = ⟨1,0,0,0⟩ := by
  apply Count3.ext' <;> simp [scaled,raw,c₂,c₃, show n*(n-1)*(n-2)/6≠0 from hn]

theorem raw_ratio0 (n k : ℚ) (hk : 0<k) (ha : 1<n-k) :
    (raw n k).p₀ / (raw n k).p₁=(n-k-2)/(3*k) := by
  have h1 : n-k≠0 := by linarith
  have h2 : n-k-1≠0 := by linarith
  unfold raw c₂ c₃; dsimp
  field_simp [hk.ne',h1,h2]
  ring

theorem plateau_at_knot (d s : ℕ) (hd : 3≤d) (hs : 2≤s)
    (hle : s≤d) (hle' : d≤2*s) (h : knotPoly d s=0) :
    let n := d+s+2
    ∃ x, UrnHull n x ∧ UrnHull (n-1) x ∧
      (∀ y, UrnHull n y → tv target x≤tv target y) ∧
      (∀ y, UrnHull (n-1) y → tv target x≤tv target y) := by
  let n : ℕ := d+s+2
  let k : ℕ := s+1
  let c := scaled n k
  let z := scaled n 0
  let w := (63/160:ℚ)/c.p₁
  let x := blend w c z
  have hn : 3≤n := by omega
  have hnk : k<n := by omega
  have hnk' : k<n-1 := by omega
  have hk : 2<k := by omega
  have hnq : (3:ℚ)<n := by exact_mod_cast (show 3<n by omega)
  have hkq : (2:ℚ)<k := by exact_mod_cast hk
  have e : (n:ℚ)=(d:ℚ)+s+2 := by simp [n]
  have ek : (k:ℚ)=(s:ℚ)+1 := by simp [k]
  have H : 1<(n:ℚ)-k := by
    have dd : (3:ℚ)≤d := by exact_mod_cast hd
    linarith
  have hp0 : 0<(n:ℚ)-k := by linarith
  have hp1 : 0<(n:ℚ)-k-1 := by linarith
  have hn0 : 0<(n:ℚ) := by linarith
  have hn1 : 0<(n:ℚ)-1 := by linarith
  have hn2 : 0<(n:ℚ)-2 := by linarith
  have hn3 : 0<(n:ℚ)-3 := by linarith
  have hk0 : 0<(k:ℚ) := by linarith
  have hk1 : 0<(k:ℚ)-1 := by linarith
  have hk2 : 0<(k:ℚ)-2 := by linarith
  have hcN : 0<c₃ n := by unfold c₃; positivity
  have hcn : 0<c₃ (n-1:ℕ) := by
    rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one]
    unfold c₃
    have hh1 : 0<(n:ℚ)-1-1 := by linarith
    have hh2 : 0<(n:ℚ)-1-2 := by linarith
    positivity
  have hcp : 0<c.p₁ := by unfold c scaled raw c₂; dsimp; positivity
  have hcp3 : 0≤c.p₃ := by unfold c scaled raw c₃; dsimp; positivity
  have hw : 0≤w := by dsimp [w]; positivity
  have rawI := knot_mass_identity (d:ℚ) (s:ℚ) h
  dsimp only at rawI
  rw [←e,←ek] at rawI
  have eqC : 14*(c.p₁+c.p₂+c.p₃)=23*c.p₁ := by
    unfold c scaled
    dsimp only
    field_simp [hcN.ne']
    linarith only [rawI]
  have mc : mass c=1 := scaled_mass n k hcN.ne'
  have b0 : c.p₀/c.p₁<(2:ℚ)/3 := by
    have hraw : 0 < (raw n k).p₁ := by unfold raw c₂; dsimp; positivity
    have RR := raw_ratio0 (n:ℚ) (k:ℚ) hk0 H
    have hh : (c.p₀/c.p₁) = (raw n k).p₀/(raw n k).p₁ := by
      unfold c scaled; dsimp only; field_simp [hraw.ne',hcN.ne']
    rw [hh,RR]
    have dk : (d:ℚ)≤2*(s:ℚ) := by exact_mod_cast hle'
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [dk,e,ek]
  have hwc : w*c.p₁=63/160 := by dsimp [w]; field_simp
  have rawBd : (1:ℚ)/c.p₁<(97:ℚ)/42 := by
    rw [div_lt_iff₀ hcp]
    have hb0 := (div_lt_iff₀ hcp).mp b0
    unfold mass at mc
    linarith
  have hw' : w≤1 := by
    have hpos := mul_lt_mul_of_pos_left rawBd (by norm_num : (0:ℚ)<63/160)
    have he : w=(63/160:ℚ)*(1/c.p₁) := by dsimp [w]; ring
    rw [he]
    linarith only [hpos]
  have ez : z=⟨1,0,0,0⟩ := zero_urn n hcN.ne'
  have ezy : scaled (n-1:ℕ) 0=z := by
    rw [zero_urn _ hcn.ne',ez]
  have hx1 : x.p₁=target.p₁ := by simp [x,blend,ez,target,hwc]
  have hx3 : 0≤x.p₃ := by simpa [x,blend,ez] using mul_nonneg hw hcp3
  have hx0 : x.p₀=target.p₀ := by
    have ha : w*(c.p₁+c.p₂+c.p₃)= (207:ℚ)/320 := by
      have q := congrArg (fun a : ℚ => w*a) eqC
      nlinarith only [q,hwc]
    unfold mass at mc
    have q := congrArg (fun a : ℚ => w*a) mc
    dsimp [x,blend,target]
    rw [show z.p₀=1 by rw [ez]]
    nlinarith only [q,ha]
  have hCn : UrnHull n c := UrnHull.row k (by omega)
  have hZn : UrnHull n z := UrnHull.row 0 (by omega)
  have hxn : UrnHull n x := UrnHull.mix w c z hw hw' hCn hZn
  have hkN : (k:ℚ)-2≤(n:ℚ)-k := by
    have hh : (s:ℚ)≤d := by exact_mod_cast hle
    linarith
  have hkn : (k:ℚ)-2≤((n-1:ℕ):ℚ)-k := by
    rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one]
    have hh : (s:ℚ)≤d := by exact_mod_cast hle
    linarith
  have eN : eval (slope n k) (offset n k) x=0 := by
    dsimp only [x]
    rw [eval_blend,
      (urn_supporting n k k hn hk hnk hkN).2 (Or.inr (Or.inr rfl)),ez]
    simp [eval]
  let u : ℚ := (k:ℚ)/n
  have hu : 0≤u := by dsimp [u]; positivity
  have hu' : u≤1 := (div_le_one hn0).mpr (by exact_mod_cast hnk.le)
  have del : c = blend u (scaled (n-1:ℕ) (k-1:ℕ)) (scaled (n-1:ℕ) k) := by
    dsimp [c,u]
    rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    exact delete_uniform n k hnq
  have hcn' : UrnHull (n-1) c := by
    rw [del]
    exact UrnHull.mix u _ _ hu hu' (UrnHull.row (k-1) (by omega)) (UrnHull.row k (by omega))
  have hzn' : UrnHull (n-1) z := by
    rw [←ezy]; exact UrnHull.row 0 (by omega)
  have hxn' : UrnHull (n-1) x := UrnHull.mix w c z hw hw' hcn' hzn'
  have en : eval (slope (n-1:ℕ) k) (offset (n-1:ℕ) k) x=0 := by
    have hnn : 3≤n-1 := by omega
    dsimp only [x]
    rw [eval_blend, ez,del,eval_blend,
      (urn_supporting (n-1) k (k-1) hnn hk hnk' hkn).2 (Or.inr (Or.inl (by omega))),
      (urn_supporting (n-1) k k hnn hk hnk' hkn).2 (Or.inr (Or.inr rfl))]
    simp [eval]
  exact ⟨x,hxn,hxn',fun y hy => exact_hull_tv n k hn hk hnk hkN x hxn hx0 hx1 hx3 eN y hy,
    fun y hy => exact_hull_tv (n-1) k (by omega) hk hnk' hkn x hxn' hx0 hx1 hx3 en y hy⟩

end D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity.ThreeSampleTV

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity.ThreeSampleTV

open D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity

theorem orbit_bounds (i : ℕ) :
    3≤(pellKnot i).1 ∧ 2≤(pellKnot i).2 ∧
    (pellKnot i).2≤(pellKnot i).1 ∧ (pellKnot i).1≤2*(pellKnot i).2 := by
  cases i with
  | zero => decide
  | succ i => simp only [pellKnot]; omega

/-- There is a single optimal three-count law for two consecutive
arbitrarily large ambient sizes, obtained by exact sampling and deletion. -/
theorem unbounded_exact_tv_plateaus (bound : ℕ) :
    ∃ n x, bound≤n ∧ UrnHull n x ∧ UrnHull (n-1) x ∧
      (∀ y, UrnHull n y → tv target x≤tv target y) ∧
      (∀ y, UrnHull (n-1) y → tv target x≤tv target y) := by
  let ds := pellKnot bound
  obtain ⟨hd,hs,hp,hq⟩ := orbit_bounds bound
  have e : knotPoly ds.1 ds.2=0 := pell_zero bound
  obtain ⟨x,hx⟩ := plateau_at_knot ds.1 ds.2 hd hs hp hq e
  exact ⟨ds.1+ds.2+2,x,knotAmbient_ge bound,hx⟩

#print axioms literal_scaled
#print axioms delete_uniform
#print axioms plateau_at_knot
#print axioms unbounded_exact_tv_plateaus

end D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity.ThreeSampleTV
