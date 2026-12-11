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
