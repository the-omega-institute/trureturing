/- GID: D5/S3/Quantum/Gauge/ThreeContrastGridRadius
   generality: G
   mirror-B: D5/B/S3/Quantum/Gauge/ThreeContrastGridRadius
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The exact coordinatewise covering radius of the three-contrast zero-sum grid is 2q/3. -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Gauge.ThreeContrastGridRadius

/-- Every zero-sum contrast triple admits a zero-sum grid correction within radius r. -/
def Covers (q r : ℝ) : Prop :=
  ∀ x y z : ℝ, x + y + z = 0 → ∃ i j k : ℤ, i + j + k = 0 ∧
    |x - q*i| ≤ r ∧ |y - q*j| ≤ r ∧ |z - q*k| ≤ r

private theorem select_indices {a b c A B C : ℤ}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hl : a+b+c ≤ 0) (hu : 0 ≤ A+B+C) :
    ∃ i j k : ℤ, i+j+k = 0 ∧ a ≤ i ∧ i ≤ A ∧ b ≤ j ∧ j ≤ B ∧ c ≤ k ∧ k ≤ C := by
  let i := max a (-B-C)
  have hi : a ≤ i := le_max_left _ _
  have hbc : -B-C ≤ i := le_max_right _ _
  have hiA : i ≤ A := max_le ha (by omega)
  have hibc : i ≤ -b-c := max_le (by omega) (by omega)
  let j := max b (-i-C)
  have hj : b ≤ j := le_max_left _ _
  have hC : -i-C ≤ j := le_max_right _ _
  have hjB : j ≤ B := max_le hb (by omega)
  have hijc : j ≤ -i-c := max_le (by omega) (by omega)
  exact ⟨i, j, -i-j, by omega, hi, hiA, hj, hjB, by omega, by omega⟩

private theorem unit_cover (x y z : ℝ) (hs : x+y+z=0) :
    ∃ i j k : ℤ, i+j+k=0 ∧ |x-i| ≤ 2/3 ∧ |y-j| ≤ 2/3 ∧ |z-k| ≤ 2/3 := by
  let lo (v : ℝ) := ⌈v - 2/3⌉
  let hi (v : ℝ) := ⌊v + 2/3⌋
  have hlo (v : ℝ) : (lo v : ℝ) < v + 1/3 := by
    dsimp [lo]
    linarith [Int.ceil_lt_add_one (v-2/3)]
  have hhi (v : ℝ) : v - 1/3 < (hi v : ℝ) := by
    dsimp [hi]
    linarith [Int.sub_one_lt_floor (v+2/3)]
  have hinterval (v : ℝ) : lo v ≤ hi v := by
    apply Int.le_floor.mpr
    linarith [hlo v]
  have h1 : (lo x : ℝ) + lo y + lo z < 1 := by linarith [hlo x, hlo y, hlo z]
  have h2 : (-1 : ℝ) < (hi x : ℝ) + hi y + hi z := by linarith [hhi x, hhi y, hhi z]
  have h1' : lo x + lo y + lo z < 1 := by exact_mod_cast h1
  have h2' : -1 < hi x + hi y + hi z := by exact_mod_cast h2
  obtain ⟨i,j,k,hsum,ix,ax,jy,ay,kz,az⟩ :=
    select_indices (hinterval x) (hinterval y) (hinterval z) (by omega) (by omega)
  have herror (v : ℝ) (u : ℤ) (hl : lo v ≤ u) (hu : u ≤ hi v) : |v-u| ≤ 2/3 := by
    have hL := Int.ceil_le.mp hl
    have hU := Int.le_floor.mp hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨i,j,k,hsum,herror x i ix ax,herror y j jy ay,herror z k kz az⟩

private theorem third_obstruction {i j k : ℤ} (hs : i+j+k=0)
    (hi : |(1/3 : ℝ)-i| < 2/3) (hj : |(1/3 : ℝ)-j| < 2/3)
    (hk : |(-2/3 : ℝ)-k| < 2/3) : False := by
  have zero (u : ℤ) (h : |(1/3 : ℝ)-u| < 2/3) : u = 0 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    have hL : (-1 : ℝ) < u := by linarith
    have hU : (u : ℝ) < 1 := by linarith
    have hL' : -1 < u := by exact_mod_cast hL
    have hU' : u < 1 := by exact_mod_cast hU
    omega
  have hk'' := (abs_lt.mp hk).1
  have : k = 0 := by
    have := zero i hi
    have := zero j hj
    omega
  subst k
  norm_num at hk''

/-- The sharp uniform radius, for arbitrary positive real grid spacing and all real triples. -/
theorem covers_iff (q r : ℝ) (hq : 0 < q) : Covers q r ↔ 2*q/3 ≤ r := by
  have scale (x : ℝ) (i : ℤ) : |x - q*i| = q * |x/q-i| := by
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq, mul_sub, mul_div_cancel₀ _ hq.ne']
  constructor
  · intro h
    by_contra! hsmall
    obtain ⟨i,j,k,hs,hi,hj,hk⟩ := h (q/3) (q/3) (-2*q/3) (by ring)
    have restore (x a : ℝ) (u : ℤ) (hx : x/q=a) (hu : |x-q*u| ≤ r) : |a-u| < 2/3 := by
      rw [scale, hx] at hu
      apply (mul_lt_mul_iff_right₀ hq).mp
      linarith
    apply third_obstruction hs
    · exact restore _ _ _ (by field_simp) hi
    · exact restore _ _ _ (by field_simp) hj
    · exact restore _ _ _ (by field_simp) hk
  · intro hr x y z hsum
    obtain ⟨i,j,k,hs,hi,hj,hk⟩ := unit_cover (x/q) (y/q) (z/q) (by
      rw [← add_div, ← add_div, hsum, zero_div])
    have lift (v : ℝ) (u : ℤ) (h : |v/q-u| ≤ 2/3) : |v-q*u| ≤ r := by
      rw [scale]
      calc q * |v/q-u| ≤ q * (2/3) := mul_le_mul_of_nonneg_left h hq.le
           _ ≤ r := by linarith
    exact ⟨i,j,k,hs,lift _ _ hi,lift _ _ hj,lift _ _ hk⟩

end D5.S3.Quantum.Gauge.ThreeContrastGridRadius
