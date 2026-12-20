/- GID: D5/S3/Geometry/Polygons/MehrdadIntegralZonotope
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/MehrdadIntegralZonotope
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset]
   utility: none
   digest: Integral generator representations fail in dimension at least seven at radius two and at every radius at least four. -/

/- proof_shape: counterexample: content
   admission_basis: escape-witness
   escape_witness: The absolute-value budget forces divisibility of the sum
     when each pair sum is divisible by a positive integer exceeding two thirds of the budget.
   Direct frozen dependencies: none (pinned Mathlib only). -/

module

import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Exposed faces of the undoubled primitive-direction zonotope. -/

@[expose] public section

open scoped BigOperators
open Finset

namespace D5.S3.Geometry.Polygons.MehrdadIntegralZonotope


section

private theorem dvd_total_of_pair_sums {q r x y z : ℤ} (hq : 0 < q)
    (hbudget : 2 * r < 3 * q) (hbox : |x| + |y| + |z| ≤ r)
    (hxy : q ∣ x + y) (hxz : q ∣ x + z) (hyz : q ∣ y + z) :
    q ∣ x + y + z := by
  have large {v : ℤ} (hd : q ∣ v) (hv : v ≠ 0) : q ≤ |v| := by
    obtain ⟨u, rfl⟩ := hd
    have hu : u ≠ 0 := by
      intro hz
      exact hv (by simp [hz])
    rw [abs_mul, abs_of_pos hq]
    exact le_mul_of_one_le_right hq.le (by have := abs_pos.mpr hu; omega)
  have kill {a b c : ℤ} (hb : |a| + |b| + |c| ≤ r)
      (hd : q ∣ a + b) (hac : q ∣ a + c) (hbc : q ∣ b + c)
      (hnez : a + b ≠ 0) : c = 0 := by
    by_contra hc
    have h1 := (large hd hnez).trans (abs_add_le a b)
    have hdiv : q ∣ 2 * c := by
      have h := dvd_sub (dvd_add hac hbc) hd
      convert h using 1
      ring
    have h2 := large hdiv (mul_ne_zero (by decide) hc)
    rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (2 : ℤ))] at h2
    linarith
  by_cases he : x + y = 0
  · by_cases hf : x + z = 0
    · by_cases hg : y + z = 0
      · have htotal : x + y + z = 0 := by omega
        rw [htotal]
        exact dvd_zero _
      · have hx := kill (a := y) (b := z) (c := x) (by linarith) hyz
          (by simpa [add_comm] using hxy) (by simpa [add_comm] using hxz) hg
        simpa [hx] using hyz
    · have hy := kill (a := x) (b := z) (c := y) (by linarith) hxz
        hxy (by simpa [add_comm] using hyz) hf
      simpa [hy] using hxz
  · have hz := kill hbox hxy hxz hyz he
    simpa [hz] using hxy

end

section

private theorem base_sum_zero {B : ℤ} (hB : 0 < B) :
    ∀ {d : ℕ} (a : Fin d → ℤ), (∀ i, |a i| < B) →
      (∑ i : Fin d, B ^ i.val * a i) = 0 → ∀ i, a i = 0 := by
  intro d
  induction d with
  | zero => intro a _ _ i; exact Fin.elim0 i
  | succ d ih =>
    intro a ha hsum
    rw [Fin.sum_univ_succ] at hsum
    have htail :
        (∑ i : Fin d, B ^ (i.succ : Fin (d + 1)).val * a i.succ) =
          B * ∑ i : Fin d, B ^ i.val * a i.succ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ, pow_succ]
      ring
    rw [show (0 : Fin (d + 1)).val = 0 by rfl, pow_zero, one_mul, htail] at hsum
    have hdiv : B ∣ a 0 := by
      refine ⟨-(∑ i : Fin d, B ^ i.val * a i.succ), ?_⟩
      linarith
    have hzero : a 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      have hab : |a 0| < |B| := by rw [abs_of_pos hB]; exact ha 0
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hab
      exact_mod_cast hab
    have hs : (∑ i : Fin d, B ^ i.val * a i.succ) = 0 := by
      rw [hzero, zero_add] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hB.ne'
    intro i
    refine Fin.cases hzero (fun j => ?_) i
    exact ih (fun j => a j.succ) (fun j => ha j.succ) hs j


variable (d : ℕ)

private abbrev Dim := Fin (7 + d)

private def front (i : Fin 7) : Dim d := Fin.castAdd d i

private def extend {R : Type*} [Zero R] (a : Fin 7 → R) (i : Dim d) : R :=
  if hi : i.val < 7 then a ⟨i.val, hi⟩ else 0

@[simp] private theorem extend_front {R : Type*} [Zero R] (a : Fin 7 → R) (i : Fin 7) :
    extend d a (front d i) = a i := by simp [extend, front, i.isLt]

private def row0 {S : Type*} [Ring S] (x : Dim d → S) : S :=
  x (front d 0) + x (front d 3) - x (front d 1) - x (front d 2)
private def row1 {S : Type*} [Ring S] (n : S) (x : Dim d → S) : S :=
  x (front d 0) + x (front d 1) - (2 * n) * x (front d 4)
private def row2 {S : Type*} [Ring S] (n : S) (x : Dim d → S) : S :=
  x (front d 0) + x (front d 2) - (2 * n) * x (front d 5)
private def row3 {S : Type*} [Ring S] (n : S) (x : Dim d → S) : S :=
  2 * x (front d 0) - n * (x (front d 4) + x (front d 5) + x (front d 6))

private def digit {S : Type*} [Ring S] (n : S) (x : Dim d → S) (i : Dim d) : S :=
  if i.val = 0 then row0 d x else
  if i.val = 1 then row1 d n x else
  if i.val = 2 then row2 d n x else
  if i.val = 3 then row3 d n x else
  if 7 ≤ i.val then x i else 0

private def radix {S : Type*} [Ring S] (n : S) : S := 8 * (n + 1)^2

private def height {S : Type*} [CommRing S] (n : S) (x : Dim d → S) : S :=
  ∑ i : Dim d, (radix n) ^ i.val * digit d n x i

private theorem face_dvd_of_rows {n r : ℤ} (hn : 0 < n) (hsmall : 2 * r < 3 * n)
    (w : Dim d → ℤ) (hb : ∀ i, |w i| ≤ r) (he₀ : row0 d w = 0) (he₁ : row1 d n w = 0)
    (he₂ : row2 d n w = 0) (he₃ : row3 d n w = 0) :
    n ∣ w (front d 0) := by
  let x := n * (w (front d 4) + w (front d 5)) - w (front d 0)
  let y := w (front d 0) - n * w (front d 5)
  let z := w (front d 0) - n * w (front d 4)
  rw [show w (front d 0) = x + y + z by dsimp [x, y, z]; ring]
  apply dvd_total_of_pair_sums hn hsmall
  · have h0 := hb (front d 0)
    have h1 := hb (front d 1)
    have h2 := hb (front d 2)
    have h3 := hb (front d 3)
    have c0 : w (front d 0) = x + y + z := by dsimp [x, y, z]; ring
    have c1 : w (front d 1) = x + y - z := by dsimp [x, y, z]; unfold row1 at he₁; linarith
    have c2 : w (front d 2) = x - y + z := by dsimp [x, y, z]; unfold row2 at he₂; linarith
    have c3 : w (front d 3) = x - y - z := by unfold row0 at he₀; linarith
    rw [c0] at h0
    rw [c1] at h1
    rw [c2] at h2
    rw [c3] at h3
    simp only [abs_eq_max_neg] at *
    omega
  · exact ⟨w (front d 4), by dsimp [x, y]; ring⟩
  · exact ⟨w (front d 5), by dsimp [x, z]; ring⟩
  · exact ⟨w (front d 6), by dsimp [y, z]; unfold row3 at he₃; linarith⟩


private theorem height_zero_digits {n r : ℤ} (hn : 0 < n) (hsmall : 2 * r < 3 * n)
    (w : Dim d → ℤ) (hb : ∀ i, |w i| ≤ r) (hh : height d n w = 0) :
    ∀ i, digit d n w i = 0 := by
  have hr : 0 < radix n := by unfold radix; positivity
  apply base_sum_zero hr _ _ hh
  intro i
  have hbound (j : Fin 7) : -r ≤ w (front d j) ∧ w (front d j) ≤ r :=
    abs_le.mp (hb (front d j))
  have h0 := hbound 0
  have h1 := hbound 1
  have h2 := hbound 2
  have h3 := hbound 3
  have h4 := hbound 4
  have h5 := hbound 5
  have h6 := hbound 6
  have hlim : r ≤ 2 * n := by linarith
  have hmul : n * r ≤ 2 * n ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlim hn.le]
  have hprod (j : Fin 7) : -(n * r) ≤ n * w (front d j) ∧ n * w (front d j) ≤ n * r :=
    ⟨by simpa only [mul_neg] using mul_le_mul_of_nonneg_left (hbound j).1 hn.le,
      mul_le_mul_of_nonneg_left (hbound j).2 hn.le⟩
  have p4 := hprod 4
  have p5 := hprod 5
  have p6 := hprod 6
  unfold digit
  split_ifs <;> rw [abs_lt] <;>
    simp only [row0, row1, row2, row3, radix] <;>
    have hs := sq_nonneg n <;>
    obtain ⟨_, _⟩ := abs_le.mp (hb i) <;>
    constructor
  all_goals nlinarith

private theorem height_zero_face_dvd {n r : ℤ} (hn : 0 < n) (hsmall : 2 * r < 3 * n)
    (w : Dim d → ℤ) (hb : ∀ i, |w i| ≤ r) (hh : height d n w = 0) :
    n ∣ w (front d 0) := by
  have h := height_zero_digits d hn hsmall w hb hh
  apply face_dvd_of_rows d hn hsmall w hb
  · simpa [digit, front] using h (front d 0)
  · simpa [digit, front] using h (front d 1)
  · simpa [digit, front] using h (front d 2)
  · simpa [digit, front] using h (front d 3)



private def heightLinear (S : Type*) [CommRing S] (n : S) : (Dim d → S) →ₗ[S] S where
  toFun := height d n
  map_add' x y := by
    have hd (i : Dim d) : digit d n (x + y) i = digit d n x i + digit d n y i := by
      simp only [digit]
      split_ifs <;> try simp only [row0, row1, row2, row3, Pi.add_apply]
      all_goals ring
    simp only [height, hd, mul_add, Finset.sum_add_distrib]
  map_smul' k x := by
    have hd (i : Dim d) : digit d n (k • x) i = k * digit d n x i := by
      simp only [digit]
      split_ifs <;> try simp only [row0, row1, row2, row3, Pi.smul_apply, smul_eq_mul]
      all_goals ring
    show height d n (k • x) = k * height d n x
    simp only [height, hd, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring

private theorem height_of_rows_zero {S : Type*} [CommRing S] (n : S) (w : Dim d → S)
    (hr₀ : row0 d w = 0) (hr₁ : row1 d n w = 0) (hr₂ : row2 d n w = 0) (hr₃ : row3 d n w = 0)
    (ht : ∀ i : Dim d, 7 ≤ i.val → w i = 0) : height d n w = 0 := by
  unfold height
  apply sum_eq_zero
  intro i _
  suffices digit d n w i = 0 by simp [this]
  unfold digit
  split_ifs with h₀ h₁ h₂ h₃ h₄
  · exact hr₀
  · exact hr₁
  · exact hr₂
  · exact hr₃
  · exact ht i h₄
  · rfl

private theorem extend_tail {S : Type*} [Zero S] (x : Fin 7 → S) (i : Dim d) (hi : 7 ≤ i.val) :
    extend d x i = 0 := by simp [extend, not_lt_of_ge hi]

end

section

variable (d n : ℕ)

private abbrev Grid := Dim d → Fin (2 * n + 1)

private def coord (a : Grid d n) (i : Dim d) : ℤ := (a i).val - (n : ℤ)

private def width (a : Grid d n) : ℕ := univ.sup fun i : Dim d => (coord d n a i).natAbs

private noncomputable def directions : Finset (Grid d n) := by
  classical
  exact univ.filter fun a =>
    (∃ i : Dim d, 0 < coord d n a i ∧ ∀ j : Dim d, j < i → coord d n a j = 0) ∧
    (∀ q : ℕ, 2 ≤ q → ∃ i : Dim d, ¬ ((q : ℤ) ∣ coord d n a i))

private def capacity (a : Grid d n) : ℕ := n / width d n a

private theorem coord_bound (a : Grid d n) (i : Dim d) : |coord d n a i| ≤ (n : ℤ) := by
  have hi := (a i).isLt
  rw [abs_le]
  unfold coord
  omega

private def encode (x : Dim d → ℤ) (hx : ∀ i, |x i| ≤ (n : ℤ)) : Grid d n :=
  fun i => ⟨(x i + (n : ℤ)).toNat, by
    have hi := abs_le.mp (hx i)
    omega⟩

private theorem coord_encode (x : Dim d → ℤ) (hx : ∀ i, |x i| ≤ (n : ℤ)) :
    coord d n (encode d n x hx) = x := by
  funext i
  have hi := abs_le.mp (hx i)
  simp only [coord, encode]
  omega

private theorem direction_of_first_and_unit (a : Grid d n) (h0 : 0 < coord d n a 0)
    (i : Dim d) (hi : coord d n a i = 1) : a ∈ directions d n := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _, ⟨0, h0, fun j hj => (not_lt_zero hj).elim⟩, ?_⟩
  intro q hq
  refine ⟨i, ?_⟩
  rw [hi]
  intro hd
  have hh := Int.natAbs_le_of_dvd_ne_zero hd (by decide : (1 : ℤ) ≠ 0)
  simp only [Int.natAbs_natCast, Int.natAbs_one] at hh
  omega

private theorem capacity_pos (a : Grid d n) (h0 : coord d n a 0 ≠ 0) : 0 < capacity d n a := by
  have hle : width d n a ≤ n := by
    apply Finset.sup_le
    intro i _
    have h := coord_bound d n a i
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hge : (coord d n a 0).natAbs ≤ width d n a :=
    Finset.le_sup (f := fun i => (coord d n a i).natAbs) (mem_univ (0 : Dim d))
  have hpos := (Int.natAbs_pos.mpr h0).trans_le hge
  exact Nat.div_pos hle hpos

end

section

variable (d k : ℕ)
local notation "N" => ((2 * k : ℕ) : ℤ)

private def gen₁ : Fin 7 → ℤ := ![N, N, N, N, 1, 1, 0]
private def gen₂ : Fin 7 → ℤ := ![N, N, -N, -N, 1, 0, 1]
private def gen₃ : Fin 7 → ℤ := ![N, -N, N, -N, 0, 1, 1]
private def increment : Dim d → ℤ := extend d ![3 * (k : ℤ), k, k, -(k : ℤ), 1, 1, 1]

private theorem extend_bound (x : Fin 7 → ℤ) (hx : ∀ j, |x j| ≤ N) (i : Dim d) :
    |extend d x i| ≤ N := by
  unfold extend
  split
  · exact hx _
  · simp

private theorem gen₁_bound (hk : 0 < k) : ∀ i, |extend d (gen₁ k) i| ≤ N := by
  apply extend_bound
  intro j
  fin_cases j <;> simp [gen₁, Matrix.cons_val_zero] <;> omega
private theorem gen₂_bound (hk : 0 < k) : ∀ i, |extend d (gen₂ k) i| ≤ N := by
  apply extend_bound
  intro j
  fin_cases j <;> simp [gen₂, Matrix.cons_val_zero] <;> omega
private theorem gen₃_bound (hk : 0 < k) : ∀ i, |extend d (gen₃ k) i| ≤ N := by
  apply extend_bound
  intro j
  fin_cases j <;> simp [gen₃, Matrix.cons_val_zero] <;> omega

variable (n : ℕ)

private def w₁ (hk : 0 < k) (hkn : 2 * k ≤ n) : Grid d n :=
  encode d n (extend d (gen₁ k)) fun i => (gen₁_bound d k hk i).trans (by exact_mod_cast hkn)
private def w₂ (hk : 0 < k) (hkn : 2 * k ≤ n) : Grid d n :=
  encode d n (extend d (gen₂ k)) fun i => (gen₂_bound d k hk i).trans (by exact_mod_cast hkn)
private def w₃ (hk : 0 < k) (hkn : 2 * k ≤ n) : Grid d n :=
  encode d n (extend d (gen₃ k)) fun i => (gen₃_bound d k hk i).trans (by exact_mod_cast hkn)

private theorem coord_w₁ (hk : 0 < k) (hkn : 2 * k ≤ n) :
    coord d n (w₁ d k n hk hkn) = extend d (gen₁ k) :=
  coord_encode d n _ _
private theorem coord_w₂ (hk : 0 < k) (hkn : 2 * k ≤ n) :
    coord d n (w₂ d k n hk hkn) = extend d (gen₂ k) :=
  coord_encode d n _ _
private theorem coord_w₃ (hk : 0 < k) (hkn : 2 * k ≤ n) :
    coord d n (w₃ d k n hk hkn) = extend d (gen₃ k) :=
  coord_encode d n _ _

private theorem gen₁_height : height d N (extend d (gen₁ k)) = 0 := by
  apply height_of_rows_zero
  · simp [row0, gen₁, Matrix.cons_val_zero]
  · simp [row1, gen₁, Matrix.cons_val_zero]
    ring
  · simp [row2, gen₁, Matrix.cons_val_zero]
    ring
  · simp [row3, gen₁, Matrix.cons_val_zero]
    ring
  · exact extend_tail d _
private theorem gen₂_height : height d N (extend d (gen₂ k)) = 0 := by
  apply height_of_rows_zero
  · simp [row0, gen₂, Matrix.cons_val_zero]
  · simp [row1, gen₂, Matrix.cons_val_zero]
    ring
  · simp [row2, gen₂, Matrix.cons_val_zero]
  · simp [row3, gen₂, Matrix.cons_val_zero]
    ring
  · exact extend_tail d _
private theorem gen₃_height : height d N (extend d (gen₃ k)) = 0 := by
  apply height_of_rows_zero
  · simp [row0, gen₃, Matrix.cons_val_zero]
  · simp [row1, gen₃, Matrix.cons_val_zero]
  · simp [row2, gen₃, Matrix.cons_val_zero]
    ring
  · simp [row3, gen₃, Matrix.cons_val_zero]
    ring
  · exact extend_tail d _

private theorem twice_increment : (2 : ℤ) • increment d k =
    extend d (gen₁ k) + extend d (gen₂ k) + extend d (gen₃ k) := by
  funext i
  simp only [increment, extend, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split
  · rename_i hi
    have h (j : Fin 7) :
        2 * (![(3 : ℤ) * k, k, k, -(k : ℤ), 1, 1, 1] j) =
          gen₁ k j + gen₂ k j + gen₃ k j := by
      fin_cases j <;> simp [gen₁, gen₂, gen₃, Matrix.cons_val_zero]
      all_goals ring
    exact h ⟨i.val, hi⟩
  · simp

end

section

variable (d k n : ℕ) (hk : 0 < k) (hkn : 2 * k ≤ n)
local notation "N" => ((2 * k : ℕ) : ℤ)
local notation "G" => (Grid d n)
local notation "v₁" => (w₁ d k n hk hkn)
local notation "v₂" => (w₂ d k n hk hkn)
local notation "v₃" => (w₃ d k n hk hkn)
local notation "c₀" => (coord d n)
local notation "D" => (directions d n)
local notation "K" => (capacity d n)
local notation "L" => (heightLinear d ℤ N)

private theorem at_front0 : front d 0 = 0 := rfl

private theorem first₁ : c₀ v₁ 0 = N := by
  rw [← at_front0 d, coord_w₁, extend_front]
  rfl
private theorem first₂ : c₀ v₂ 0 = N := by
  rw [← at_front0 d, coord_w₂, extend_front]
  rfl
private theorem first₃ : c₀ v₃ 0 = N := by
  rw [← at_front0 d, coord_w₃, extend_front]
  rfl

private theorem mem₁ : v₁ ∈ D := by
  refine direction_of_first_and_unit d n _ ?_ (front d 4) ?_
  · rw [first₁]
    omega
  · rw [coord_w₁, extend_front]
    rfl
private theorem mem₂ : v₂ ∈ D := by
  refine direction_of_first_and_unit d n _ ?_ (front d 4) ?_
  · rw [first₂]
    omega
  · rw [coord_w₂, extend_front]
    rfl
private theorem mem₃ : v₃ ∈ D := by
  refine direction_of_first_and_unit d n _ ?_ (front d 5) ?_
  · rw [first₃]
    omega
  · rw [coord_w₃, extend_front]
    rfl

private theorem ne₁₂ : v₁ ≠ v₂ := by
  intro h
  have he := congrArg (fun a => c₀ a (front d 5)) h
  rw [coord_w₁, coord_w₂, extend_front, extend_front] at he
  change (1 : ℤ) = 0 at he
  omega
private theorem ne₁₃ : v₁ ≠ v₃ := by
  intro h
  have he := congrArg (fun a => c₀ a (front d 4)) h
  rw [coord_w₁, coord_w₃, extend_front, extend_front] at he
  change (1 : ℤ) = 0 at he
  omega
private theorem ne₂₃ : v₂ ≠ v₃ := by
  intro h
  have he := congrArg (fun a => c₀ a (front d 4)) h
  rw [coord_w₂, coord_w₃, extend_front, extend_front] at he
  change (1 : ℤ) = 0 at he
  omega

private noncomputable def triple : Finset G := by
  classical
  exact {v₁, v₂, v₃}

private theorem triple_subset : triple d k n hk hkn ⊆ D := by
  classical
  intro a ha
  simp only [triple, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact mem₁ d k n hk hkn
  · exact mem₂ d k n hk hkn
  · exact mem₃ d k n hk hkn

private theorem triple_height {a : G} (ha : a ∈ triple d k n hk hkn) : L (c₀ a) = 0 := by
  classical
  simp only [triple, mem_insert, mem_singleton] at ha
  change height d N (c₀ a) = 0
  rcases ha with rfl | rfl | rfl
  · rw [coord_w₁]; exact gen₁_height d k
  · rw [coord_w₂]; exact gen₂_height d k
  · rw [coord_w₃]; exact gen₃_height d k

private theorem triple_capacity {a : G} (ha : a ∈ triple d k n hk hkn) : 0 < K a := by
  classical
  apply capacity_pos d n a
  simp only [triple, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rw [first₁]; omega
  · rw [first₂]; omega
  · rw [first₃]; omega

private def cornerCoeff (a : G) : ℤ := if 0 < L (c₀ a) then (K a : ℤ) else 0

private noncomputable def corner : Dim d → ℤ :=
  ∑ a ∈ D, cornerCoeff d k n a • c₀ a

private noncomputable def point : Dim d → ℤ := corner d k n + increment d k

private noncomputable def faceWeight (a : G) : ℝ := by
  classical
  exact if a ∈ triple d k n hk hkn then 1/2 else 0

private noncomputable def weights (a : G) : ℝ :=
  (cornerCoeff d k n a : ℝ) + faceWeight d k n hk hkn a

private theorem weights_bounds (a : G) : 0 ≤ weights d k n hk hkn a ∧ weights d k n hk hkn a ≤ (K a : ℝ) := by
  classical
  by_cases ha : a ∈ triple d k n hk hkn
  · simp only [weights, faceWeight, ite_eq_left ha, cornerCoeff, triple_height d k n hk hkn ha,
      lt_irrefl, ite_false, Int.cast_zero, zero_add]
    have hc : (1 : ℝ) ≤ (K a : ℝ) := by
      exact_mod_cast (triple_capacity d k n hk hkn ha)
    constructor <;> linarith
  · simp only [weights, faceWeight, ite_eq_right ha, add_zero, cornerCoeff]
    split <;> simp

private theorem faceWeight_sum (i : Dim d) :
    (∑ a ∈ D, faceWeight d k n hk hkn a * (c₀ a i : ℝ)) = (increment d k i : ℝ) := by
  classical
  simp only [faceWeight, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have h : (directions d n).filter (· ∈ triple d k n hk hkn) = triple d k n hk hkn := by
    ext a
    simp only [mem_filter]
    exact ⟨And.right, fun ha => ⟨triple_subset d k n hk hkn ha, ha⟩⟩
  rw [h, triple, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    coord_w₁, coord_w₂, coord_w₃]
  · have he := congrFun (twice_increment d k) i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at he
    have hr : 2 * (increment d k i : ℝ) =
        ((extend d (gen₁ k) i : ℤ) : ℝ) + ((extend d (gen₂ k) i : ℤ) : ℝ) +
        ((extend d (gen₃ k) i : ℤ) : ℝ) := by exact_mod_cast he
    linarith
  · simpa using ne₂₃ d k n hk hkn
  · simp [ne₁₂ d k n hk hkn, ne₁₃ d k n hk hkn]

private theorem real_representation (i : Dim d) :
    (point d k n i : ℝ) = ∑ a ∈ D, weights d k n hk hkn a * (c₀ a i : ℝ) := by
  classical
  simp only [weights, add_mul, Finset.sum_add_distrib, faceWeight_sum, point, Pi.add_apply,
    Int.cast_add, corner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]

end

section

variable (d k n : ℕ)
local notation "N" => ((2 * k : ℕ) : ℤ)
local notation "G" => (Grid d n)
local notation "coordinates" => (coord d n)
local notation "dirs" => (directions d n)
local notation "K" => (capacity d n)
local notation "L" => (heightLinear d ℤ N)

private theorem increment_has_zero_height : L (increment d k) = 0 := by
  have h := congrArg L (twice_increment d k)
  rw [map_smul, map_add, map_add, smul_eq_mul] at h
  change 2 * L (increment d k) =
    height d N (extend d (gen₁ k)) + height d N (extend d (gen₂ k)) +
    height d N (extend d (gen₃ k)) at h
  rw [gen₁_height, gen₂_height, gen₃_height, add_zero, add_zero] at h
  omega

private theorem maximizing_saturation (c : G → ℤ)
    (hc : ∀ a ∈ dirs, 0 ≤ c a ∧ c a ≤ (K a : ℤ))
    (hp : ∀ i : Dim d, point d k n i = ∑ a ∈ dirs, c a * coordinates a i) :
    ∀ a ∈ dirs, L (coordinates a) ≠ 0 → c a = cornerCoeff d k n a := by
  classical
  have hn (a : G) (ha : a ∈ dirs) : 0 ≤ (cornerCoeff d k n a - c a) * L (coordinates a) := by
    by_cases hh : 0 < L (coordinates a)
    · apply mul_nonneg _ hh.le
      unfold cornerCoeff
      rw [ite_eq_left hh]
      exact sub_nonneg.mpr (hc a ha).2
    · rw [cornerCoeff, ite_eq_right hh, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hc a ha).1) (le_of_not_gt hh)
  have he : point d k n = ∑ a ∈ dirs, c a • coordinates a := by
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hp i
  have hsum := congrArg L he
  simp only [point, map_add, increment_has_zero_height, add_zero, corner,
    map_sum, map_smul, smul_eq_mul] at hsum
  have hzero : (∑ a ∈ dirs, (cornerCoeff d k n a - c a) * L (coordinates a)) = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  intro a ha hne
  have hd := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hzero a ha
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hne)).symm

private theorem n_not_dvd_increment (hk : 0 < k) : ¬ (N ∣ increment d k 0) := by
  change ¬ (N ∣ 3 * (k : ℤ))
  intro hd
  obtain ⟨u, hu⟩ := hd
  push_cast at hu
  have hcancel : (k : ℤ) * (3 - 2 * u) = 0 := by linear_combination hu
  have hu' : 3 - 2 * u = 0 :=
    (mul_eq_zero.mp hcancel).resolve_left (by exact_mod_cast hk.ne')
  omega

private theorem no_integer_representation (hk : 0 < k)
    (hsmall : 2 * n < 3 * (2 * k)) (c : G → ℤ)
    (hc : ∀ a ∈ dirs, 0 ≤ c a ∧ c a ≤ (K a : ℤ))
    (hp : ∀ i : Dim d, point d k n i = ∑ a ∈ dirs, c a * coordinates a i) : False := by
  classical
  have hsat := maximizing_saturation d k n c hc hp
  have h := hp 0
  simp only [point, Pi.add_apply, corner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  have hdiff : (∑ a ∈ dirs, (c a - cornerCoeff d k n a) * coordinates a 0) = increment d k 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← h]
    ring
  have ht (a : G) (ha : a ∈ dirs) : (N ∣ (c a - cornerCoeff d k n a) * coordinates a 0) := by
    by_cases hz : L (coordinates a) = 0
    · have hpos : 0 < N := by omega
      have hsmall' : 2 * (n : ℤ) < 3 * N := by exact_mod_cast hsmall
      have he := height_zero_face_dvd d hpos hsmall' (coordinates a) (coord_bound d n a) hz
      change N ∣ coordinates a 0 at he
      exact dvd_mul_of_dvd_right he _
    · simp [hsat a ha hz]
  have hparity := Finset.dvd_sum ht
  rw [hdiff] at hparity
  exact n_not_dvd_increment d k hk hparity

end

section

theorem counterexample (m n : ℕ) (hm : 7 ≤ m) (hn : n = 2 ∨ 4 ≤ n) :
    let Grid := Fin m → Fin (2 * n + 1)
    let coordinate (a : Grid) (i : Fin m) : ℤ := ((a i).val : ℤ) - (n : ℤ)
    let norm (a : Grid) : ℕ := Finset.univ.sup (fun i : Fin m => (coordinate a i).natAbs)
    let directions : Finset Grid := by
      classical
      exact Finset.univ.filter fun a =>
        (∃ i : Fin m, 0 < coordinate a i ∧
          ∀ j : Fin m, j < i → coordinate a j = 0) ∧
        (∀ q : ℕ, 2 ≤ q → ∃ i : Fin m, ¬ ((q : ℤ) ∣ coordinate a i))
    let multiplicity (a : Grid) : ℕ := n / norm a
    ∃ p : Fin m → ℤ,
      (∃ t : Grid → ℝ,
        (∀ a ∈ directions, 0 ≤ t a ∧ t a ≤ (multiplicity a : ℝ)) ∧
        (∀ i : Fin m, (p i : ℝ) = ∑ a ∈ directions, t a * (coordinate a i : ℝ))) ∧
      ¬ ∃ c : Grid → ℤ,
        (∀ a ∈ directions, 0 ≤ c a ∧ c a ≤ (multiplicity a : ℤ)) ∧
        (∀ i : Fin m, p i = ∑ a ∈ directions, c a * coordinate a i) := by
  classical
  let k := n / 2
  have hk : 0 < k := by omega
  have hkn : 2 * k ≤ n := by omega
  have hsmall : 2 * n < 3 * (2 * k) := by omega
  have hm' : m = 7 + (m - 7) := by omega
  generalize h : m - 7 = d at hm'
  subst m
  refine ⟨point d k n, ⟨weights d k n hk hkn, fun a _ => weights_bounds d k n hk hkn a,
    real_representation d k n hk hkn⟩, ?_⟩
  rintro ⟨c, hc, hp⟩
  exact no_integer_representation d k n hk hsmall c hc hp

end

end D5.S3.Geometry.Polygons.MehrdadIntegralZonotope
