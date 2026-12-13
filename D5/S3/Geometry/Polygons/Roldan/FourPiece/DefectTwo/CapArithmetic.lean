/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CapArithmetic
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Area discrepancies for a cap and the pieces on its other side. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.ChordRegions
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD

/-! Area discrepancies for a cap and the pieces on its other side. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

set_option maxHeartbeats 4000000

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry)

private theorem cap_discrepancy_ne_zero {n x : ℤ} (hn : 0 < n) :
    2*x^2-5*n^2 ≠ 0 := by
  obtain ⟨N,hN⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
  subst n
  induction N using Nat.strong_induction_on generalizing x with
  | h N ih =>
    intro he
    have hx0 : (x : ZMod 5) = 0 := by
      have h := congrArg (fun t : ℤ => (t : ZMod 5)) he
      push_cast at h
      generalize (x : ZMod 5) = X at h ⊢
      generalize (N : ZMod 5) = V at h
      revert X V
      decide
    have hx : (5 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hx0
    obtain ⟨r,rfl⟩ := hx
    have he' : (N : ℤ)^2 = 10*r^2 := by nlinarith only [he]
    have hn0 : (N : ZMod 5) = 0 := by
      have h := congrArg (fun t : ℤ => (t : ZMod 5)) he'
      push_cast at h
      generalize (N : ZMod 5) = V at h ⊢
      generalize (r : ZMod 5) = R at h
      revert V R
      decide
    obtain ⟨M,hM⟩ := (ZMod.natCast_eq_zero_iff N 5).mp hn0
    have hlt : M < N := by omega
    have hm : (0 : ℤ) < (M : ℤ) := by omega
    apply ih M hlt (x := r) hm
    have hcast : (N : ℤ) = 5*(M : ℤ) := by exact_mod_cast hM
    rw [hcast] at he'
    nlinarith only [he']

private theorem dev_parity (n A : ℤ) :
    (2*A-3*n^2) % 2 = n % 2 := by
  have h : n^2 % 2 = (n % 2)^2 % 2 := by simp [pow_two, Int.mul_emod]
  have hb : 0 ≤ n % 2 := by omega
  have ht : n % 2 < 2 := by omega
  interval_cases hh : (n % 2) <;> norm_num at h <;> omega

/-- A normalized cap has discrepancy in {−3,−2,2,3}. In the +2 case
the desired Pell condition already holds. -/
theorem Partitions.cap_discrepancy_cases {n k : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hd : defect p = 2)
    (hk : 0 < k) (hkn : k < n)
    (hcap : piece p i = (top n (n-k)).region) :
    let d := 3*n^2-8*n*k+2*k^2
    (d = -3 ∨ d = -2 ∨ d = 3) ∨
      (∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1) := by
  dsimp
  have ha := (area_of_region hcap).trans (top_cap_area hk.le hkn.le)
  have hspread := abs_le.mp (hp.area_mean_bound i)
  rw [hd, ha] at hspread
  have hpoly : 2*((2*n-k)^2-n^2)-3*n^2 = 3*n^2-8*n*k+2*k^2 := by ring
  have hbound : -3 ≤ 3*n^2-8*n*k+2*k^2 ∧ 3*n^2-8*n*k+2*k^2 ≤ 3 := by
    constructor <;> nlinarith only [hspread.1,hspread.2]
  let d := 3*n^2-8*n*k+2*k^2
  have hp2 := dev_parity n ((2*n-k)^2-n^2)
  rw [hpoly] at hp2
  have hzero : d ≠ 0 := by
    have hn' := cap_discrepancy_ne_zero (x := 2*n-k) (show 0 < n by omega)
    convert hn' using 1
    dsimp [d]
    ring
  have hunit : d ≠ 1 ∧ d ≠ -1 := by
    have hsq : n^2 % 8 = (n % 8)^2 % 8 := by simp [pow_two, Int.mul_emod]
    have hsq' : (2*n-k)^2 % 8 = ((2*n-k) % 8)^2 % 8 := by simp [pow_two, Int.mul_emod]
    have he : d = 2*(2*n-k)^2-5*n^2 := by dsimp [d]; ring
    have hb : 0 ≤ n % 8 := by omega
    have ht : n % 8 < 8 := by omega
    have hb' : 0 ≤ (2*n-k) % 8 := by omega
    have ht' : (2*n-k) % 8 < 8 := by omega
    constructor <;> intro hd'
    all_goals
      have hodd : n % 2 = 1 := by
        change d % 2 = n % 2 at hp2
        omega
      have hn8 : n^2 % 8 = 1 := by
        interval_cases hh : (n % 8) <;> norm_num at hsq <;> omega
      interval_cases hh : ((2*n-k) % 8) <;> norm_num at hsq' <;> omega
  change (d = -3 ∨ d = -2 ∨ d = 3) ∨ _
  by_cases hplus : d = 2
  · right
    change d % 2 = n % 2 at hp2
    have hm : n = 2*(n/2) := by omega
    refine ⟨n/2,2*n-k,by omega,by omega,hm,?_⟩
    dsimp [d] at hplus
    have hh : n^2 = 4*(n/2)^2 := by nth_rw 1 [hm]; ring
    nlinarith only [hh,hplus]
  · left
    change -3 ≤ d ∧ d ≤ 3 at hbound
    omega

/-- Right transverse isolation is impossible when the two area identities hold
and the cap deviation lies among the three nonpositive-Pell candidates. -/
theorem no_right_isolating_areas {n k t d e : ℤ}
    (hN : 54 < n+k) (hd : d = -3 ∨ d = -2 ∨ d = 3)
    (he : -3 ≤ e ∧ e ≤ 3)
    (hcap : d = 3*n^2-8*n*k+2*k^2)
    (harea : e = 2*(2*n^2+2*n*k-k^2-2*(n+k)*t)-3*n^2) : False := by
  have hdiv : n+k ∣ 13*e+5*d := by
    refine ⟨28*n-16*k-52*t, ?_⟩
    linear_combination 13*harea + 5*hcap
  have hne : 13*e+5*d ≠ 0 := by rcases hd with h | h | h <;> omega
  have hpos : 0 < |13*e+5*d| := abs_pos.mpr hne
  have hle := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hdiv)
  have hbound : |13*e+5*d| ≤ 54 := abs_le.mpr (by rcases hd with h | h | h <;> omega)
  omega

/-- The equal lower areas in the odd negative-discrepancy Y case force
a large divisor of the difference of the parallelogram side lengths. -/
theorem odd_y_side_difference_dvd {n k a b : ℤ}
    (hd : 3*n^2-8*n*k+2*k^2 = -3)
    (hB : 2*(n^2+2*(n-a)*(n+k)+2*n*k-(b-(n+k))^2) = 3*n^2+1)
    (hC : 4*a*b = 3*n^2+1) :
    n+k ∣ 4*(a-b) := by
  have hb : n+k ∣ 2*(13*b^2-1) := by
    refine ⟨28*n-16*k-52*a+52*b, ?_⟩
    linear_combination -13*hB - 5*hd
  have hab : n+k ∣ 4*(13*a*b-1) := by
    refine ⟨30*n-6*k, ?_⟩
    linear_combination 13*hC + 3*hd
  have hdiff : n+k ∣ 52*b*(a-b) := by
    convert dvd_sub hab (dvd_mul_of_dvd_right hb (2 : ℤ)) using 1
    ring
  obtain ⟨u,hu⟩ := hb
  obtain ⟨v,hv⟩ := hdiff
  refine ⟨b*v-2*(a-b)*u, ?_⟩
  linear_combination b*hv - 2*(a-b)*hu

theorem no_odd_negative_y_areas {n k a b : ℤ}
    (hd : 3*n^2-8*n*k+2*k^2 = -3)
    (hB : 2*(n^2+2*(n-a)*(n+k)+2*n*k-(b-(n+k))^2) = 3*n^2+1)
    (hC : 4*a*b = 3*n^2+1) (hlo : 0 < 4*(a-b)) (hhi : 4*(a-b) < n+k) :
    False :=
  (not_le_of_gt hhi) (Int.le_of_dvd hlo (odd_y_side_difference_dvd hd hB hC))

/-- The −2 case cannot have the mean as the second Y area. -/
theorem no_even_negative_y_mean {n k a b : ℤ}
    (hd : 3*n^2-8*n*k+2*k^2 = -2)
    (hB : 2*(n^2+2*(n-a)*(n+k)+2*n*k-(b-(n+k))^2) = 3*n^2) : False := by
  have hdc := congrArg (fun z : ℤ => (z : ZMod 3)) hd
  have hb := congrArg (fun z : ℤ => (z : ZMod 3)) hB
  push_cast at hdc hb
  generalize (n : ZMod 3) = N at hdc hb
  generalize (k : ZMod 3) = K at hdc hb
  generalize (a : ZMod 3) = A at hb
  generalize (b : ZMod 3) = B at hb
  revert N K A B
  decide

private theorem profile_of_four_deviations {d l r o : ℤ}
    (hd : d = -3 ∨ d = -2 ∨ d = 3)
    (hbl : -3 ≤ l ∧ l ≤ 3) (hbr : -3 ≤ r ∧ r ≤ 3) (hbo : -3 ≤ o ∧ o ≤ 3)
    (hpar : l % 2 = d % 2 ∧ r % 2 = d % 2 ∧ o % 2 = d % 2)
    (hsum : d+l+r+o = 0) (hne : l ≤ d + 4 ∧ d ≤ l + 4 ∧
      r ≤ d+4 ∧ d ≤ r+4 ∧ o ≤ d+4 ∧ d ≤ o+4) :
    (d = -3 ∧ l = 1 ∧ r = 1 ∧ o = 1) ∨
    (d = 3 ∧ l = -1 ∧ r = -1 ∧ o = -1) ∨
    (d = -2 ∧
      ((l = -2 ∧ r = 2 ∧ o = 2) ∨ (l = 2 ∧ r = -2 ∧ o = 2) ∨
       (l = 2 ∧ r = 2 ∧ o = -2) ∨ (l = 0 ∧ r = 0 ∧ o = 2) ∨
       (l = 0 ∧ r = 2 ∧ o = 0) ∨ (l = 2 ∧ r = 0 ∧ o = 0))) := by
  rcases hd with rfl | rfl | rfl
  · left
    have hl : 1 ≤ l := by omega
    have hr : 1 ≤ r := by omega
    have ho : 1 ≤ o := by omega
    exact ⟨rfl,by omega,by omega,by omega⟩
  · right
    right
    refine ⟨rfl, ?_⟩
    have hl : l = -2 ∨ l = 0 ∨ l = 2 := by omega
    have hr : r = -2 ∨ r = 0 ∨ r = 2 := by omega
    rcases hl with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      simp <;> omega
  · right
    left
    have hl : l ≤ -1 := by omega
    have hr : r ≤ -1 := by omega
    have ho : o ≤ -1 := by omega
    exact ⟨rfl,by omega,by omega,by omega⟩

private theorem no_negative_cap_mod_eight {n k : ℤ}
    (hd : 3*n^2-8*n*k+2*k^2 = -2) : n % 4 = 2 ∧ k % 2 = 1 := by
  have h := congrArg (fun z : ℤ => (z : ZMod 8)) hd
  push_cast at h
  have fin : ∀ N K : ZMod 8, 3*N^2-8*N*K+2*K^2 = -2 →
      N.val % 4 = 2 ∧ K.val % 2 = 1 := by decide
  have g := fin (n : ZMod 8) (k : ZMod 8) h
  have hN := ZMod.val_intCast (n := 8) n
  have hK := ZMod.val_intCast (n := 8) k
  omega

/-- Area identities for the near-balanced Y, in its chamber with the
parallelogram at the bottom right, are incompatible with a non-Pell cap. -/
theorem no_near_balanced_y_areas {n k a b d l r o : ℤ}
    (hd : d = -3 ∨ d = -2 ∨ d = 3)
    (hbl : -3 ≤ l ∧ l ≤ 3) (hbr : -3 ≤ r ∧ r ≤ 3) (hbo : -3 ≤ o ∧ o ≤ 3)
    (hpar : l % 2 = d % 2 ∧ r % 2 = d % 2 ∧ o % 2 = d % 2)
    (hsum : d+l+r+o = 0) (hne : l ≤ d + 4 ∧ d ≤ l + 4 ∧
      r ≤ d+4 ∧ d ≤ r+4 ∧ o ≤ d+4 ∧ d ≤ o+4)
    (hcap : d = 3*n^2-8*n*k+2*k^2)
    (hB : l = 2*(n^2+2*(n-a)*(n+k)+2*n*k-(b-(n+k))^2)-3*n^2)
    (hC : r = 4*a*b-3*n^2) (hlo : 0 < 4*(a-b)) (hhi : 4*(a-b) < n+k) : False := by
  rw [show 4*a*b = 4*(a*b) by ring] at hC
  rcases profile_of_four_deviations hd hbl hbr hbo hpar hsum hne with h | h | h
  · exact no_odd_negative_y_areas (by omega) (by omega) (by rw [show 4*a*b = 4*(a*b) by ring]; omega) hlo hhi
  · have hn := (dev_parity n (2*a*b))
    have hf : n % 2 = 1 := by omega
    have hsq : n^2 % 4 = 1 := by
      have hg : n^2 % 4 = (n % 4)^2 % 4 := by simp [pow_two, Int.mul_emod]
      have hmin : 0 ≤ n % 4 := by omega
      have hmax : n % 4 < 4 := by omega
      interval_cases (n % 4) <;> norm_num at hg <;> omega
    omega
  · have hk := no_negative_cap_mod_eight (by omega : 3*n^2-8*n*k+2*k^2 = -2)
    let m := n/2
    have hm : n = 2*m ∧ m % 2 = 1 := by dsimp [m]; omega
    have hn2 : n^2 = 4*m^2 := by rw [hm.1]; ring
    have hr : r = 0 := by omega
    have hab : a*b = 3*m^2 := by nlinarith only [hC, hr, hn2]
    have hab2 : a % 2 = 1 ∧ b % 2 = 1 := by
      have hm2 : m^2 % 2 = 1 := by simp [pow_two, Int.mul_emod, hm.2]
      have hh : (a*b)%2 = 1 := by omega
      rw [Int.mul_emod] at hh
      have ha : a % 2 ≠ 0 := fun h => by simp [h] at hh
      have hb : b % 2 ≠ 0 := fun h => by simp [h] at hh
      omega
    let B := n^2+2*(n-a)*(n+k)+2*n*k-(b-(n+k))^2
    have hb4 : B % 4 = 2 := by
      obtain ⟨N,hN⟩ : ∃ N : ℤ, n = 2*N := ⟨n/2, by omega⟩
      obtain ⟨A,hA⟩ : ∃ A : ℤ, a = 2*A+1 := ⟨a/2, by omega⟩
      obtain ⟨C,hC'⟩ : ∃ C : ℤ, b = 2*C+1 := ⟨b/2, by omega⟩
      obtain ⟨K,hK⟩ : ∃ K : ℤ, k = 2*K+1 := ⟨k/2, by omega⟩
      have hb : B = 4*(N^2+(N-A)*(n+k)-(N+K)+N*k-(C-N-K)^2)-2 := by
        dsimp [B]
        rw [hN,hA,hC',hK]
        ring
      omega
    have hmean : m^2 % 4 = 1 := by
      have hsq : m^2 % 4 = (m % 4)^2 % 4 := by simp [pow_two, Int.mul_emod]
      have hx : 0 ≤ m % 4 := by omega
      have hy : m % 4 < 4 := by omega
      interval_cases (m % 4) <;> norm_num at hsq <;> omega
    -- The mean is 6*m^2, so both B and the mean are 2 modulo four.
    have hB' : l = 2*B - 3*n^2 := hB
    have hl : l = 0 := by omega
    exact no_even_negative_y_mean (by omega) (by omega : 2*B = 3*n^2)

private theorem gcd_of_cap_two {n k : ℤ} (hn : 0 < n)
    (hd : 3*n^2-8*n*k+2*k^2 = -2) :
    n.gcd k = 1 := by
  let g : ℤ := n.gcd k
  have hgn : g ∣ n := Int.gcd_dvd_left _ _
  have hgk : g ∣ k := Int.gcd_dvd_right _ _
  have hgpos : 0 < g := by
    by_contra! h
    have hz : g = 0 := le_antisymm h (Int.natCast_nonneg _)
    rw [hz, zero_dvd_iff] at hgn
    omega
  obtain ⟨u,hu⟩ := hgn
  obtain ⟨v,hv⟩ := hgk
  have hv2 : g^2 ∣ (-2 : ℤ) := by
    refine ⟨3*u^2-8*u*v+2*v^2, ?_⟩
    rw [← hd, hu, hv]
    ring
  have hg2 := Int.le_of_dvd (show (0 : ℤ) < 2 by decide)
    ((Int.dvd_neg.mp hv2))
  have hg1 : 1 ≤ g := by omega
  have : g = 1 := by
    by_contra! hh
    have : 0 ≤ (g-2)*(g+2) := mul_nonneg (by omega) (by omega)
    nlinarith only [hg2,this]
  change ((n.gcd k : ℕ) : ℤ) = 1 at this
  exact_mod_cast this

/-- Arithmetic obstruction from the two lower pieces of the left-isolating
case. The geometric assumptions are the stated area formula, congruence,
and two strict bounds on the remainder width. -/
theorem no_left_isolating_areas {n k t d l r o : ℤ}
    (hn : 0 < n) (hd : d = -3 ∨ d = -2 ∨ d = 3)
    (hbl : -3 ≤ l ∧ l ≤ 3) (hbr : -3 ≤ r ∧ r ≤ 3) (hbo : -3 ≤ o ∧ o ≤ 3)
    (hpar : l % 2 = d % 2 ∧ r % 2 = d % 2 ∧ o % 2 = d % 2)
    (hsum : d+l+r+o = 0) (hne : l ≤ d + 4 ∧ d ≤ l + 4 ∧
      r ≤ d+4 ∧ d ≤ r+4 ∧ o ≤ d+4 ∧ d ≤ o+4)
    (hcap : d = 3*n^2-8*n*k+2*k^2)
    (hL : l = 2*((n+t)^2+2*k*(n+t))-3*n^2)
    (hR : n-t ∣ r+5*n^2) (hlarge : 1424 < n-t)
    (hlo : 10*n < 9*(n-t)) (hhi : 7*(n-t) < 8*n) : False := by
  let a := n-t
  have ht : t = n-a := by dsimp [a]; ring
  have hL' : l = 5*n^2+8*n*k + a*(2*a-8*n-4*k) := by rw [ht] at hL; linarith only [hL, show
      2*((n+(n-a))^2+2*k*(n+(n-a)))-3*n^2 = 5*n^2+8*n*k+a*(2*a-8*n-4*k) by ring]
  obtain ⟨s,hs⟩ := hR
  change r+5*n^2 = a*s at hs
  have hD : a ∣ 25*(l+r)^2 + 32*r*(5*d+5*l+8*r) := by
    let P := 2*a-8*n-4*k
    have hS : l+r = 8*n*k + a*(P+s) := by dsimp [P]; linarith only [hL',hs,show
      a*(2*a-8*n-4*k+s)=a*(2*a-8*n-4*k)+a*s by ring]
    have hK : 5*d+5*l+8*r = 10*k^2 + a*(5*P+8*s) := by
      dsimp [P]
      linear_combination 5*hcap + 5*hL' + 8*hs
    refine ⟨25*(P+s)*(16*n*k+a*(P+s))+32*(r*(5*P+8*s)+10*k^2*s), ?_⟩
    rw [hS, hK]
    linear_combination (320*k^2)*hs
  have hvalues : (l = 0 ∧ r = 0 ∧ d = -2) ∨
      (0 < |25*(l+r)^2+32*r*(5*d+5*l+8*r)| ∧
       |25*(l+r)^2+32*r*(5*d+5*l+8*r)| ≤ 1424) := by
    rcases profile_of_four_deviations hd hbl hbr hbo hpar hsum hne with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,h⟩
    · right; norm_num
    · right; norm_num
    · rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      all_goals norm_num
  rcases hvalues with ⟨hl,hr,hd'⟩ | ⟨hpos,hbound⟩
  · have hg := gcd_of_cap_two hn (by omega : 3*n^2-8*n*k+2*k^2 = -2)
    have hb := Int.gcd_eq_gcd_ab n k
    rw [hg] at hb
    push_cast at hb
    have hdiv : a ∣ 40*n := by
      refine ⟨8*s*(n.gcdA k)+5*(-s-(2*a-8*n-4*k))*(n.gcdB k), ?_⟩
      rw [hl] at hL'
      rw [hr,zero_add] at hs
      linear_combination
        (40*n)*hb + (8*n.gcdA k-5*n.gcdB k)*hs - (5*n.gcdB k)*hL'
    obtain ⟨v,hv⟩ := hdiv
    rcases le_or_gt v 35 with h | h
    · have hmul : a*v ≤ a*35 := mul_le_mul_of_nonneg_left h (by
        change 0 ≤ n-t
        omega)
      change 7*a < 8*n at hhi
      omega
    · have hmul : a*36 ≤ a*v := mul_le_mul_of_nonneg_left (by omega) (by
        change 0 ≤ n-t
        omega)
      change 10*n < 9*a at hlo
      omega
  · have hle := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hD)
    change 1424 < a at hlarge
    omega

end D5.S3.Geometry.Polygons.Roldan.FourPiece
