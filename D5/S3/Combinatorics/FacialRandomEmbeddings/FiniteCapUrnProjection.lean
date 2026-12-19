/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCapUrnProjection
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/FiniteCapUrnProjection
   mirror-E: none(waiver:literal-capped-diamond-sector)
   anchors: []
   utility: none
   digest: Actual finite urn rows supply a sharp cap count projection witness. -/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCapUrnProjection

def one (m r k : ℕ) : ℚ := k * ((m+r-k).choose (m-1) : ℚ)
def two (m r k : ℕ) : ℚ := (k.choose 2 : ℚ) * ((m+r-k).choose (m-2) : ℚ)
def three (m r k : ℕ) : ℚ := (k.choose 3 : ℚ) * ((m+r-k).choose (m-3) : ℚ)

/-- Successive hypergeometric counts transfer by moving a single element between colors. -/
private theorem lowCountTransitions (m r k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hr : k ≤ r+2) :
    2*two m r k*(r+2-(k:ℚ)) = one m r k*((k:ℚ)-1)*((m:ℚ)-1) ∧
    3*three m r k*(r+3-(k:ℚ)) = two m r k*((k:ℚ)-2)*((m:ℚ)-2) := by
  let n := m+r-k
  have hn : k ≤ m+r := by omega
  have eqn1 : n-(m-2)=r+2-k := by dsimp [n]; omega
  have eqn2 : n-(m-3)=r+3-k := by dsimp [n]; omega
  have he1 : m-2+1=m-1 := by omega
  have he2 : m-3+1=m-2 := by omega
  have x1 := Nat.choose_succ_right_eq k 1
  have x2 := Nat.choose_succ_right_eq k 2
  have y1 := Nat.choose_succ_right_eq n (m-2)
  have y2 := Nat.choose_succ_right_eq n (m-3)
  rw [he1,eqn1] at y1
  rw [he2,eqn2] at y2
  have x1q : (k.choose 2 : ℚ)*2=(k:ℚ)*((k:ℚ)-1) := by
    have v := congrArg (fun t : ℕ => (t:ℚ)) x1
    simpa [Nat.cast_mul, Nat.cast_sub (show 1≤k by omega)] using v
  have x2q : (k.choose 3 : ℚ)*3=(k.choose 2 : ℚ)*((k:ℚ)-2) := by
    have z := congrArg (fun t : ℕ => (t:ℚ)) x2
    simpa [Nat.cast_sub hk, Nat.cast_mul] using z
  have y1q : (n.choose (m-2):ℚ)*(r+2-(k:ℚ)) =
      (n.choose (m-1):ℚ)*((m:ℚ)-1) := by
    have z := congrArg (fun t : ℕ => (t:ℚ)) y1
    simpa [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_sub (show 1≤m by omega)] using z.symm
  have y2q : (n.choose (m-3):ℚ)*(r+3-(k:ℚ)) =
      (n.choose (m-2):ℚ)*((m:ℚ)-2) := by
    have z := congrArg (fun t : ℕ => (t:ℚ)) y2
    simpa [Nat.cast_mul, Nat.cast_sub (show k≤r+3 by omega),
      Nat.cast_sub (show 2≤m by omega)] using z.symm
  constructor
  · change 2*((k.choose 2:ℚ)*(n.choose (m-2):ℚ))*(r+2-(k:ℚ)) =
        ((k:ℚ)*(n.choose (m-1):ℚ))*((k:ℚ)-1)*((m:ℚ)-1)
    calc
      _ = ((k.choose 2:ℚ)*2)*((n.choose (m-2):ℚ)*(r+2-(k:ℚ))) := by ring
      _ = _ := by rw [x1q,y1q]; ring
  · change 3*((k.choose 3:ℚ)*(n.choose (m-3):ℚ))*(r+3-(k:ℚ)) =
        ((k.choose 2:ℚ)*(n.choose (m-2):ℚ))*((k:ℚ)-2)*((m:ℚ)-2)
    calc
      _ = ((k.choose 3:ℚ)*3)*((n.choose (m-3):ℚ)*(r+3-(k:ℚ))) := by ring
      _ = _ := by rw [x2q,y2q]; ring

def R (m r : ℚ) := (m-1)/(2*r)
def D (m r : ℚ) := 2*(m-2)/(3*(r+1))

/-- The literal hypergeometric row supplies the dual direction; no numerical optimization. -/
private theorem urn_dual_interior (m r k : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r)
    (hk : 3 ≤ k) (hl : k ≤ r+1) :
    D m r * (two m r k - R m r * one m r k) ≤ three m r k := by
  let x : ℚ := m
  let y : ℚ := r
  let z : ℚ := k
  let o := one m r k
  let t := two m r k
  let h := three m r k
  obtain ⟨e1,e2⟩ := lowCountTransitions m r k hm (by omega) (by omega)
  change 2*t*(y+2-z) = o*(z-1)*(x-1) at e1
  change 3*h*(y+3-z) = t*(z-2)*(x-2) at e2
  change D x y * (t-R x y*o) ≤ h
  have yy : (1:ℚ)≤y := by dsimp [y]; exact_mod_cast hr
  have zz : (3:ℚ)≤z := by dsimp [z]; exact_mod_cast hk
  have xx : (3:ℚ)≤x := by dsimp [x]; exact_mod_cast hm
  have ll : z≤y+1 := by dsimp [z,y]; exact_mod_cast hl
  have hp : 0<3*(y+1) := by linarith
  have hq : 0<2*y := by linarith
  have ho : 0≤o := by unfold o one; positivity
  have ht : 0≤t := by unfold t two; positivity
  unfold D R
  have d : (t-(x-1)/(2*y)*o) = t*((y+1)*(z-2))/(y*(z-1)) := by
    have hden : 0 < y*(z-1) := mul_pos (by linarith) (by linarith)
    field_simp [ne_of_gt hden,ne_of_gt (show 0<y by linarith),ne_of_gt (show 0<z-1 by linarith)]
    nlinarith only [e1]
  rw [d]
  have ht' : 0≤t*(z-2)*(x-2) := by
    exact mul_nonneg (mul_nonneg ht (by linarith)) (by linarith)
  have hcoef : 2*(y+3-z) ≤ y*(z-1) := by
    have u := mul_nonneg (show 0≤y+2 by linarith) (show 0≤z-3 by linarith)
    nlinarith only [u]
  have hp' : 0 < 3*(y+3-z) := by linarith
  have hq' : 0 < 3*y*(z-1) := mul_pos (by linarith) (by linarith)
  have hrep : 2*(x-2)/(3*(y+1))*(t*((y+1)*(z-2))/(y*(z-1))) =
      (t*(z-2)*(x-2)*2)/(3*y*(z-1)) := by
    field_simp [ne_of_gt hp,ne_of_gt hq',ne_of_gt (show 0<y by linarith),
      ne_of_gt (show 0<y+1 by linarith),ne_of_gt (show 0<z-1 by linarith)]
  rw [hrep, ← e2]
  rw [div_le_iff₀ hq']
  have hh : 0 ≤ h := by unfold h three; positivity
  have hh' := mul_le_mul_of_nonneg_left hcoef hh
  nlinarith only [hh']


/-- Counts outside the interior are controlled by the same supporting plane. -/
private theorem urn_dual_all (m r k : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r) :
    D m r * (two m r k - R m r * one m r k) ≤ three m r k := by
  have hd : 0 ≤ D m r := by
    unfold D
    have h : (3:ℚ)≤m := by exact_mod_cast hm
    exact div_nonneg (by linarith) (by positivity)
  have hR : 0 ≤ R m r := by
    unfold R
    have h : (3:ℚ)≤m := by exact_mod_cast hm
    exact div_nonneg (by linarith) (by positivity)
  by_cases h0 : k < 2
  · have hzero : two m r k = 0 := by simp [two, Nat.choose_eq_zero_of_lt h0]
    rw [hzero]
    have h1 : 0 ≤ one m r k := by unfold one; positivity
    have h3 : 0 ≤ three m r k := by unfold three; positivity
    exact (mul_nonpos_of_nonneg_of_nonpos hd (by
      linarith only [mul_nonneg hR h1])).trans h3
  by_cases h2 : k = 2
  · subst k
    obtain ⟨e,_⟩ := lowCountTransitions m r 2 hm (by omega) (by omega)
    norm_num at e
    have hden : 0 < (2:ℚ)*r := by positivity
    have he : two m r 2 = R m r * one m r 2 := by
      unfold R
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hden)]
      linarith only [e, show (↑m - 1)*one m r 2 = one m r 2*(↑m - 1) by ring]
    rw [he, sub_self, mul_zero]
    unfold three; positivity
  by_cases hh : k ≤ r+1
  · exact urn_dual_interior m r k hm hr (by omega) hh
  by_cases he : k = r+2
  · subst k
    obtain ⟨_,e⟩ := lowCountTransitions m r (r+2) hm (by omega) (by omega)
    have ho : one m r (r+2)=0 := by
      have h : m+r-(r+2) < m-1 := by omega
      simp [one, Nat.choose_eq_zero_of_lt h]
    rw [ho, mul_zero, sub_zero]
    push_cast at e
    have e' : 3*three m r (r+2) = two m r (r+2)*(r:ℚ)*((m:ℚ)-2) := by
      convert e using 1 <;> ring
    have hrq : (1:ℚ)≤r := by exact_mod_cast hr
    have hmq : (3:ℚ)≤m := by exact_mod_cast hm
    have ht : 0≤two m r (r+2) := by unfold two; positivity
    have hs : 2≤(r:ℚ)*(r+1) := by
      nlinarith only [mul_nonneg (show (0:ℚ)≤r-1 by linarith)
        (show (0:ℚ)≤r+2 by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hs
      (show 0≤((m:ℚ)-2)*two m r (r+2) by exact mul_nonneg (by linarith) ht)
    unfold D
    rw [div_mul_eq_mul_div, div_le_iff₀ (show (0:ℚ)<3*(r+1) by positivity)]
    nlinarith only [hmul, congrArg (fun q : ℚ => q*(r+1)) e']
  · have ho : one m r k = 0 := by
      have h : m+r-k < m-1 := by omega
      simp [one, Nat.choose_eq_zero_of_lt h]
    have ht : two m r k = 0 := by
      have h : m+r-k < m-2 := by omega
      simp [two, Nat.choose_eq_zero_of_lt h]
    rw [ho, ht, mul_zero, sub_zero, mul_zero]
    unfold three; positivity

/-- TV on counts 0, 1, 2, and ≥3 is exactly the sum of positive target deficits.
Only 0, 1, and 2 carry target mass. -/
def deviation (a b o t h : ℚ) :=
    max (a-o) 0 + max (b-t) 0 + max (o+t+h-a-b) 0

private theorem projection_lower (a b o t h d ρ : ℚ)
    (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (hprod : d*ρ ≤ 1)
    (hdual : d*(t-ρ*o) ≤ h) :
    (d/(1+d))*(b-ρ*a) ≤ deviation a b o t h := by
  have hyp : 0<1+d := by linarith
  have vx := mul_le_mul_of_nonneg_left (le_max_left (a-o) (0:ℚ)) (show 0≤1-d*ρ by linarith)
  have vy := mul_le_mul_of_nonneg_left (le_max_left (b-t) (0:ℚ)) hyp.le
  have vz := le_max_left (o+t+h-a-b) (0:ℚ)
  have gx := mul_le_mul_of_nonneg_right (show 1-d*ρ≤1+d by
    linarith only [hd, mul_nonneg hd hρ]) (le_max_right (a-o) 0)
  have gz := mul_le_mul_of_nonneg_right (show (1:ℚ)≤1+d by linarith) (le_max_right (o+t+h-a-b) 0)
  unfold deviation
  rw [div_mul_eq_mul_div, div_le_iff₀ hyp]
  nlinarith only [hdual, vx, vy, vz, gx, gz]

/-- An exact primal match attains the same dual distance. -/
private theorem projection_attained (a b o t h d ρ : ℚ)
    (hd : 0≤d) (hpos : 0≤h) (h_one : o=a) (h_active : o+t+h=a+b)
    (hface : h=d*(t-ρ*o)) :
    deviation a b o t h = (d/(1+d))*(b-ρ*a) := by
  have hyp : 0 < 1+d := by linarith
  have hzero : o+t+h-a-b=0 := by linarith
  have ht : b-t=h := by linarith
  unfold deviation
  rw [hzero, ht, h_one, sub_self, max_self, max_eq_left hpos, add_zero, zero_add]
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hyp)]
  rw [h_one] at hface
  nlinarith only [hface, congrArg (fun x : ℚ => d*x) ht]


def oneMass (m : ℕ) : ℚ := 63 / (32*((m:ℚ)+2))
def twoMass (m : ℕ) : ℚ := 81 / (64*((m:ℚ)+2))
def urnScale (m r : ℕ) : ℚ := ((m+r).choose m : ℚ)

private theorem d_times_R_lt_one (m r : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r)
    (hcut : 7*(m-1)<9*r) : D m r * R m r < 1 := by
  have hmq : (3:ℚ)≤m := by exact_mod_cast hm
  have hrq : (1:ℚ)≤r := by exact_mod_cast hr
  have e : (7:ℚ)*((m:ℚ)-1)<9*r := by
    have v := (show ((7*(m-1):ℕ):ℚ)<((9*r:ℕ):ℚ) by exact_mod_cast hcut)
    simpa [Nat.cast_mul, Nat.cast_sub (show 1≤m by omega)] using v
  have h1 := mul_pos (sub_pos.mpr e) (show (0:ℚ)<9*r+7*(m-1) by linarith)
  have h2 := mul_nonneg (show (0:ℚ)≤r by linarith) (show (0:ℚ)≤r by linarith)
  have h3 := mul_nonneg (show (0:ℚ)≤r by linarith) (show (0:ℚ)≤r+1 by linarith)
  have h4 : ((m:ℚ)-2)*((m:ℚ)-1) ≤ ((m:ℚ)-1)^2 := by
    nlinarith only [show (0:ℚ)≤m-1 by linarith]
  unfold D R
  rw [div_mul_div_comm, div_lt_iff₀ (show (0:ℚ)<3*(r+1)*(2*r) by positivity)]
  nlinarith only [h1,h2,h3,h4, show (0:ℚ)≤r by linarith]

/-- Actual urn count numerators; a tail may collect every count ≥3 or be further subdivided. -/
theorem finite_urn_projection_bound (m r : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r)
    (hcut : 7*(m-1)<9*r) (w tail : ℕ → ℚ)
    (hw : ∀ k ∈ Finset.range (m+r+1), 0≤w k)
    (ht : ∀ k ∈ Finset.range (m+r+1), three m r k/urnScale m r ≤ tail k) :
    let o := ∑ k ∈ Finset.range (m+r+1), w k*(one m r k/urnScale m r)
    let t := ∑ k ∈ Finset.range (m+r+1), w k*(two m r k/urnScale m r)
    let h := ∑ k ∈ Finset.range (m+r+1), w k*tail k
    (D m r/(1+D m r))*(twoMass m-R m r*oneMass m) ≤
      deviation (oneMass m) (twoMass m) o t h := by
  dsimp
  have hscale : 0<urnScale m r := by
    unfold urnScale
    exact_mod_cast Nat.choose_pos (by omega : m≤m+r)
  have hd : 0≤D m r := by
    unfold D
    have h : (3:ℚ)≤m := by exact_mod_cast hm
    exact div_nonneg (by linarith) (by positivity)
  have hρ : 0≤R m r := by
    unfold R
    have h : (3:ℚ)≤m := by exact_mod_cast hm
    exact div_nonneg (by linarith) (by positivity)
  apply projection_lower _ _ _ _ _ _ _ hd hρ (d_times_R_lt_one m r hm hr hcut).le
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hc := div_le_div_of_nonneg_right (urn_dual_all m r k hm hr) hscale.le
  have hrow := hc.trans (ht k hk)
  have q := mul_le_mul_of_nonneg_left hrow (hw k hk)
  convert q using 1; ring

private theorem removed_mark (m r : ℕ) (hm : 1 ≤ m) :
    ((m + r - 1).choose (m - 1) : ℚ) * (m + r) = urnScale m r * m := by
  have h := Nat.add_one_mul_choose_eq (m + r - 1) (m - 1)
  rw [show m + r - 1 + 1 = m + r by omega, show m - 1 + 1 = m by omega] at h
  unfold urnScale
  exact_mod_cast (by simpa [Nat.mul_comm] using h :
    (m + r - 1).choose (m - 1) * (m + r) = (m + r).choose m * m)

private theorem removed_other (m r : ℕ) (hr : 1 ≤ r) :
    ((m + r - 1).choose m : ℚ) * (m + r) = urnScale m r * r := by
  have h := Nat.choose_mul_succ_eq (m + r - 1) m
  rw [show m + r - 1 + 1 = m + r by omega, show m + r - m = r by omega] at h
  unfold urnScale
  exact_mod_cast h

private theorem one_at_two (m r : ℕ) (hm : 3 ≤ m) (hr : 2 ≤ r) :
    one m r 2 / urnScale m r = 2 * m * r / ((m + r) * (m + r - 1)) := by
  have h1 := removed_mark m r (by omega)
  have h2 := removed_other (m - 1) r (by omega)
  rw [show m - 1 + r - 1 = m + r - 2 by omega] at h2
  have hm' : (1 : ℕ) ≤ m := by omega
  simp only [urnScale, Nat.cast_sub hm'] at h1 h2
  rw [show m - 1 + r = m + r - 1 by omega] at h2
  have e : (↑((m + r - 2).choose (m - 1)) : ℚ) * (m + r) * (m + r - 1) =
      urnScale m r * m * r := by
    unfold urnScale
    linear_combination (m + r : ℚ) * h2 + (r : ℚ) * h1
  have hz : 0 < urnScale m r := by
    unfold urnScale
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m + r)
  have hx : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hy : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hd : 0 < (m + r : ℚ) * (m + r - 1) := by
    exact mul_pos (by linarith) (by linarith)
  rw [div_eq_div_iff hz.ne' hd.ne']
  norm_num [one]
  linear_combination 2 * e

private theorem three_at_three (m r : ℕ) (hm : 3 ≤ m) (hr : 2 ≤ r) :
    three m r 3 / urnScale m r =
      m * (m - 1) * (m - 2) / ((m + r) * (m + r - 1) * (m + r - 2)) := by
  have h1 := removed_mark m r (by omega)
  have h2 := removed_mark (m - 1) r (by omega)
  have h3 := removed_mark (m - 2) r (by omega)
  rw [show m - 1 + r - 1 = m + r - 2 by omega, show m - 1 - 1 = m - 2 by omega] at h2
  rw [show m - 2 + r - 1 = m + r - 3 by omega, show m - 2 - 1 = m - 3 by omega] at h3
  have hm1 : (1 : ℕ) ≤ m := by omega
  have hm2 : (2 : ℕ) ≤ m := by omega
  simp only [urnScale, Nat.cast_sub hm1, Nat.cast_sub hm2,
    Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
  rw [show m - 1 + r = m + r - 1 by omega] at h2
  rw [show m - 2 + r = m + r - 2 by omega] at h3
  have e : (↑((m + r - 3).choose (m - 3)) : ℚ) *
      ((m + r) * (m + r - 1) * (m + r - 2)) = urnScale m r * m * (m - 1) * (m - 2) := by
    unfold urnScale
    linear_combination (m + r : ℚ) * (m + r - 1) * h3 +
      (m + r : ℚ) * (m - 2) * h2 + (m - 1 : ℚ) * (m - 2) * h1
  have hz : 0 < urnScale m r := by
    unfold urnScale
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m + r)
  have hx : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hy : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hd : 0 < (m + r : ℚ) * (m + r - 1) * (m + r - 2) := by
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [div_eq_div_iff hz.ne' hd.ne']
  norm_num [three]
  linear_combination e

private theorem one_at_three_le_one (m r : ℕ) (hm : 3 ≤ m) (hr : 2 ≤ r) :
    one m r 3 / urnScale m r ≤ 1 := by
  have hs := Nat.add_choose_eq 3 (m + r - 3) m
  rw [show 3 + (m + r - 3) = m + r by omega] at hs
  have hpair : (1, m - 1) ∈ Finset.antidiagonal m := by
    exact Finset.mem_antidiagonal.mpr (by omega)
  have hrow := Finset.single_le_sum (f := fun p : ℕ × ℕ =>
    (3 : ℕ).choose p.1 * (m + r - 3).choose p.2)
    (fun p _ => Nat.zero_le _) hpair
  rw [← hs] at hrow
  have hz : 0 < urnScale m r := by
    unfold urnScale
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m + r)
  rw [div_le_iff₀ hz, one_mul]
  unfold one urnScale
  norm_num at hrow ⊢
  exact_mod_cast hrow

private theorem two_row_positive (m r : ℕ) (hm : 3 ≤ m) (hr : 2 ≤ r)
    (hrm : r ≤ m) (hmr : m ≤ 2*r) :
    (4/9 : ℚ) ≤ one m r 2 / urnScale m r := by
  have hx : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hy : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hmm : (r : ℚ) ≤ m := by exact_mod_cast hrm
  have hxx : (m : ℚ) ≤ 2*r := by exact_mod_cast hmr
  have hden : 0 < (m+r : ℚ)*(m+r-1) := mul_pos (by linarith) (by linarith)
  rw [one_at_two m r hm hr, le_div_iff₀ hden]
  have hd := mul_nonneg (show (0:ℚ) ≤ 2*r-m by linarith)
    (show (0:ℚ) ≤ 2*m-r by linarith)
  nlinarith only [hd, show (0:ℚ) ≤ m+r by linarith]

private theorem three_row_gain_lower (m r : ℕ) (hm : 3 ≤ m) (hr : 2 ≤ r)
    (hrm : r ≤ m-1) :
    (1/4 : ℚ) ≤ (three m r 3 / urnScale m r) * (1 + 1 / D m r) := by
  let N : ℚ := (m : ℚ)+r
  let M : ℚ := (m : ℚ)-2+3*((r : ℚ)+1)/2
  have hx : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hy : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hrr : (r : ℚ) ≤ (m : ℚ)-1 := by
    have h : (↑r : ℚ) ≤ ↑(m-1) := by exact_mod_cast hrm
    simpa only [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] using h
  have hN : 0 < N := by dsimp [N]; linarith
  have hN1 : 0 < N-1 := by dsimp [N]; linarith
  have hN2 : 0 < N-2 := by dsimp [N]; linarith
  have hH : 0 < N*(N-1)*(N-2) := mul_pos (mul_pos hN hN1) hN2
  have heq : (three m r 3 / urnScale m r) * (1+1/D m r) =
      (m : ℚ)*((m : ℚ)-1)*M/(N*(N-1)*(N-2)) := by
    rw [three_at_three m r hm hr]
    unfold N M D
    field_simp [show (m : ℚ)-2 ≠ 0 by linarith,
      show (r : ℚ)+1 ≠ 0 by linarith, show (m+r : ℚ) ≠ 0 by linarith,
      show (m+r-1 : ℚ) ≠ 0 by linarith, show (m+r-2 : ℚ) ≠ 0 by linarith]
  rw [heq, le_div_iff₀ hH]
  have hNle : N ≤ 2*(m : ℚ) := by dsimp [N]; linarith
  have hN1le : N-1 ≤ 2*((m : ℚ)-1) := by dsimp [N]; linarith
  have hN2le : N-2 ≤ M := by dsimp [N, M]; linarith
  have hy1 := mul_le_mul_of_nonneg_left hN1le hN.le
  have hy2 := mul_le_mul_of_nonneg_right hNle (show 0 ≤ 2*((m : ℚ)-1) by linarith)
  have hy3 := mul_le_mul_of_nonneg_right (hy1.trans hy2) hN2.le
  have hy4 := mul_le_mul_of_nonneg_left hN2le
    (show 0 ≤ 4*(m : ℚ)*((m : ℚ)-1) from mul_nonneg (by positivity) (by linarith))
  nlinarith only [hy3, hy4]

private theorem ratios_at_support (m r : ℕ) (hm : 3 ≤ m) (hr : 2 ≤ r) :
    two m r 2 / urnScale m r = R m r * (one m r 2 / urnScale m r) ∧
    three m r 3 / urnScale m r =
      D m r * (two m r 3 / urnScale m r - R m r * (one m r 3 / urnScale m r)) := by
  have h2 := (lowCountTransitions m r 2 hm (by omega) (by omega)).1
  obtain ⟨h3, h3'⟩ := lowCountTransitions m r 3 hm (by omega) (by omega)
  have hz : 0 < urnScale m r := by
    unfold urnScale
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m + r)
  have hy : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hn : (r : ℚ) ≠ 0 := by linarith
  have hp : (r : ℚ) + 1 ≠ 0 := by linarith
  constructor
  · unfold R
    field_simp
    norm_num at h2
    linear_combination h2
  · unfold D R
    field_simp
    norm_num at h3 h3'
    linear_combination -((m - 2 : ℚ)/2) * h3 + (r + 1 : ℚ) * h3'

private theorem positive_target_excess (m r : ℕ) (hm : 3 ≤ m) (hr : 2 ≤ r)
    (hcut : 7*(m-1) < 9*r) (hrm : r ≤ m-1) :
    let e := twoMass m - R m r * oneMass m
    0 < e ∧ e ≤ 9 / (32 * ((m : ℚ) + 2)) := by
  intro e
  have hm' : (1 : ℕ) ≤ m := by omega
  have hx : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hy : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hcut' : (7 : ℚ)*((m : ℚ)-1) < 9*r := by
    have h : (↑(7*(m-1)) : ℚ) < ↑(9*r) := by exact_mod_cast hcut
    simpa only [Nat.cast_mul, Nat.cast_sub hm', Nat.cast_one, Nat.cast_ofNat] using h
  have hrm' : (r : ℚ) ≤ (m : ℚ)-1 := by
    have h : (↑r : ℚ) ≤ ↑(m-1) := by exact_mod_cast hrm
    simpa only [Nat.cast_sub hm', Nat.cast_one] using h
  have hE : e = (81*r - 63*((m : ℚ)-1)) / (64*((m : ℚ)+2)*r) := by
    unfold e oneMass twoMass R
    field_simp [show (m : ℚ)+2 ≠ 0 by linarith, show (r : ℚ) ≠ 0 by linarith]
    ring
  have hden : 0 < 64*((m : ℚ)+2)*r :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  rw [hE]
  refine ⟨div_pos (by linarith only [hcut']) hden, ?_⟩
  rw [div_le_div_iff₀ hden (show 0 < 32*((m : ℚ)+2) by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hrm') (show 0 ≤ (m : ℚ)+2 by positivity)]

/-- A probability mixture of the zero-, two-, and three-cap urn rows reaches
the dual bound throughout the finite window just beyond the extension cutoff. -/
theorem finite_urn_projection_attains (m r : ℕ) (hm : 3 ≤ m)
    (hcut : 7*(m-1) < 9*r) (hrm : r ≤ m-1) :
    ∃ alpha beta : ℚ, 0 ≤ alpha ∧ 0 ≤ beta ∧ alpha + beta ≤ 1 ∧
      deviation (oneMass m) (twoMass m)
        (alpha*(one m r 2/urnScale m r)+beta*(one m r 3/urnScale m r))
        (alpha*(two m r 2/urnScale m r)+beta*(two m r 3/urnScale m r))
        (beta*(three m r 3/urnScale m r)) =
      (D m r/(1+D m r))*(twoMass m-R m r*oneMass m) := by
  have hr : 2 ≤ r := by omega
  have hmR : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hrR : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hm2ne : (m : ℚ)+2 ≠ 0 := by positivity
  have hd : 0 < D m r := by
    unfold D
    exact div_pos (by linarith) (by linarith)
  have hz : 0 < urnScale m r := by
    unfold urnScale
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m + r)
  let p1 := one m r 2 / urnScale m r
  let q1 := one m r 3 / urnScale m r
  let q3 := three m r 3 / urnScale m r
  let e := twoMass m - R m r * oneMass m
  let g := q3 * (1 + 1 / D m r)
  let beta := e / g
  let alpha := (oneMass m - beta*q1) / p1
  have hp1 : 4/9 ≤ p1 := two_row_positive m r hm hr (by omega) (by omega)
  have hp0 : 0 < p1 := lt_of_lt_of_le (by norm_num) hp1
  have hq1 : 0 ≤ q1 := by unfold q1 one; positivity
  have hq1' : q1 ≤ 1 := one_at_three_le_one m r hm hr
  have hq3 : 0 ≤ q3 := by unfold q3 three; positivity
  have hg : 1/4 ≤ g := three_row_gain_lower m r hm hr hrm
  have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) hg
  obtain ⟨he0, he⟩ := positive_target_excess m r hm hr hcut hrm
  have hb0 : 0 ≤ beta := div_nonneg he0.le hg0.le
  have hbEq : beta*g = e := div_mul_cancel₀ _ hg0.ne'
  have hb4 : beta/4 ≤ e := by
    have h := mul_le_mul_of_nonneg_right hg hb0
    rw [mul_comm g, hbEq] at h
    linarith only [h]
  have hbUpper : beta ≤ (9/8)/((m : ℚ)+2) := by
    have hScale : (9/8 : ℚ)/((m : ℚ)+2) = 4*(9/(32*((m : ℚ)+2))) := by field_simp; norm_num
    rw [hScale]
    linarith only [hb4, he]
  have hbOne : beta ≤ oneMass m := by
    apply hbUpper.trans
    unfold oneMass
    have hScale : (63 : ℚ)/(32*((m : ℚ)+2)) = (63/32)/((m : ℚ)+2) := by field_simp
    rw [hScale]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hbq : beta*q1 ≤ oneMass m := by
    have h : beta*q1 ≤ beta := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1' hb0
    exact h.trans hbOne
  have ha0 : 0 ≤ alpha := div_nonneg (sub_nonneg.mpr hbq) hp0.le
  have haEq : alpha*p1 = oneMass m - beta*q1 := div_mul_cancel₀ _ hp0.ne'
  have haUpper : alpha ≤ (567/128)/((m : ℚ)+2) := by
    have h := mul_le_mul_of_nonneg_left hp1 ha0
    rw [haEq] at h
    have hScale : (567/128 : ℚ)/((m : ℚ)+2) = (9/4)*oneMass m := by
      unfold oneMass
      field_simp
      norm_num
    rw [hScale]
    linarith only [h, mul_nonneg hb0 hq1]
  have hweight : alpha+beta ≤ 1 := by
    by_cases h4 : 4 ≤ m
    · have h4q : (4 : ℚ) ≤ m := by exact_mod_cast h4
      apply (add_le_add haUpper hbUpper).trans
      rw [← add_div, div_le_iff₀ (show (0 : ℚ) < (m : ℚ)+2 by positivity)]
      linarith only [h4q]
    · have hm3 : m = 3 := by omega
      have hr2 : r = 2 := by omega
      subst m
      subst r
      norm_num [alpha, beta, p1, q1, q3, e, g, D, R, oneMass, twoMass, one, two, three,
        urnScale, Nat.choose]
  refine ⟨alpha, beta, ha0, hb0, hweight, ?_⟩
  let O := alpha*p1 + beta*q1
  let T := alpha*(two m r 2/urnScale m r) + beta*(two m r 3/urnScale m r)
  let H := beta*q3
  change deviation (oneMass m) (twoMass m) O T H = _
  have hO : O = oneMass m := by unfold O; linarith only [haEq]
  obtain ⟨h2, h3⟩ := ratios_at_support m r hm hr
  have h3' : two m r 3/urnScale m r = R m r*q1 + q3 / D m r := by
    have h : q3 = D m r*(two m r 3/urnScale m r - R m r*q1) := h3
    have q : q3 / D m r = two m r 3/urnScale m r - R m r*q1 := by
      rw [div_eq_iff hd.ne', h, mul_comm]
    linarith only [q]
  have hT : T = R m r*oneMass m + beta*(q3 / D m r) := by
    unfold T
    rw [h2, h3']
    linear_combination R m r * haEq
  have hbGain : beta*q3 + beta*(q3/D m r) = e := by
    unfold g at hbEq
    field_simp at hbEq ⊢
    linear_combination hbEq
  have hActive : O + T + H = oneMass m + twoMass m := by
    rw [hO, hT]
    unfold H e at *
    linarith only [hbGain]
  have hFace : H = D m r * (T - R m r * O) := by
    rw [hO, hT]
    unfold H
    field_simp
    ring
  exact projection_attained _ _ _ _ _ _ _ hd.le (mul_nonneg hb0 hq3) hO hActive hFace

#print axioms finite_urn_projection_bound
#print axioms finite_urn_projection_attains

end D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCapUrnProjection
