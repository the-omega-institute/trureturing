/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCapUrnProjection
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/FiniteCapUrnProjection
   mirror-E: none(waiver:literal-capped-diamond-sector)
   anchors: []
   utility: none
   digest: Actual finite urn rows supply a sharp cap count projection witness. -/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCapUrnProjection

def one (m r k : ℕ) : ℚ := k * ((m+r-k).choose (m-1) : ℚ)
def two (m r k : ℕ) : ℚ := (k.choose 2 : ℚ) * ((m+r-k).choose (m-2) : ℚ)
def three (m r k : ℕ) : ℚ := (k.choose 3 : ℚ) * ((m+r-k).choose (m-3) : ℚ)

/-- Successive hypergeometric counts transfer by moving a single element between colors. -/
theorem lowCountTransitions (m r k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hr : k ≤ r+2) :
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
theorem urn_dual_interior (m r k : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r)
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
theorem urn_dual_all (m r k : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r) :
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

theorem projection_lower (a b o t h d ρ : ℚ)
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
theorem projection_attained (a b o t h d ρ : ℚ)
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

theorem d_times_R_lt_one (m r : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r)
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

#print axioms finite_urn_projection_bound

#print axioms urn_dual_all
#print axioms projection_lower
#print axioms projection_attained

#print axioms lowCountTransitions
#print axioms urn_dual_interior
end D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCapUrnProjection
