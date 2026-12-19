/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/ExactFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/WeightedReflexivity/ExactFormula
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The finite weighted-walk expression is the attained worst-case reflexivity. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.FeasibleRadius
import D5.S3.Geometry.Polygons.WeightedReflexivity.MarginInequalities
import D5.S3.Geometry.Polygons.WeightedReflexivity.SignedArea
import D5.S3.Geometry.Polygons.WeightedReflexivity.Model

/-! The finite weighted-walk expression is the attained worst-case reflexivity. -/

section

namespace ReflexivityWalk

open MvPolynomial

private theorem feasibility_radius (n : ℕ) (hn : 3 ≤ n) :
    let B := 324 * n^3 * 20^(2*n) + 1
    let N := 5^(2*n)
    N.factorial * (B^(4*(2*n)+1) + 1)^N + 1 ≤ 2^(2^(80*n)) := by
  let B := 324 * n^3 * 20^(2*n) + 1
  let N := 5^(2*n)
  let E := 4*(2*n)+1
  let D := 18*n
  let U := 2^D
  change N.factorial * (B^E + 1)^N + 1 ≤ _
  have hpow (a b : ℕ) (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
    Nat.pow_le_pow_right (by decide) h
  have hU₈ : 8 ≤ U := hpow 3 D (by dsimp [D]; omega)
  have hn₂ : n ≤ 2^n := (Nat.lt_two_pow_self (n := n)).le
  have hN : N ≤ U := by
    calc
      _ ≤ 8^(2*n) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(6*n) := by rw [show (8 : ℕ) = 2^3 from rfl, ← pow_mul]; congr 1; omega
      _ ≤ U := hpow _ _ (by dsimp [D]; omega)
  have hB : B ≤ U := by
    have hn₃ : n^3 ≤ 2^(3*n) := by
      have hh := Nat.pow_le_pow_left hn₂ 3
      rwa [← pow_mul, mul_comm n 3] at hh
    have h₂₀ : 20^(2*n) ≤ 2^(10*n) := by
      calc
        _ ≤ 32^(2*n) := Nat.pow_le_pow_left (by decide) _
        _ = _ := by rw [show (32 : ℕ) = 2^5 from rfl, ← pow_mul]; congr 1; omega
    have hh : 324*n^3*20^(2*n) ≤ 2^(9+13*n) := by
      calc
        _ ≤ 2^9 * 2^(3*n) * 2^(10*n) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by decide) hn₃) h₂₀
        _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      B ≤ 2^(9+13*n) + 1 := Nat.add_le_add_right hh 1
      _ ≤ 2^(9+13*n+1) := by rw [pow_succ]; have := Nat.two_pow_pos (9+13*n); omega
      _ ≤ U := hpow _ _ (by dsimp [D]; omega)
  have hE : E ≤ U := by
    have hsmall : E ≤ 16*n := by dsimp [E]; omega
    calc
      _ ≤ 16*n := hsmall
      _ ≤ 2^(n+4) := by rw [pow_add, mul_comm (2^n)]; exact Nat.mul_le_mul_left 16 hn₂
      _ ≤ U := hpow _ _ (by dsimp [D]; omega)
  have hD : D ≤ U := (Nat.lt_two_pow_self (n := D)).le
  have hUs : U^4 ≤ (2:ℕ)^(80*n) := by
    dsimp [U,D]
    rw [← pow_mul]
    exact hpow _ _ (by omega)
  have hfactorial : N.factorial ≤ 2^(D*N) := by
    rw [pow_mul]
    exact N.factorial_le_pow.trans (Nat.pow_le_pow_left hN N)
  have hcoef : B^E+1 ≤ 2^(D*E+1) := by
    have h : B^E ≤ (2^D)^E := Nat.pow_le_pow_left hB E
    have hpos : 0 < (2^D : ℕ)^E := by positivity
    have hstep : (2^D : ℕ)^E + 1 ≤ (2^D)^E * 2 := by omega
    calc
      _ ≤ _ := (Nat.add_le_add_right h 1).trans hstep
      (2^D : ℕ)^E * 2 = 2^(D*E+1) := by rw [← pow_mul, ← pow_succ]
  let K := D*N + (D*E+1)*N
  have hL : N.factorial * (B^E+1)^N ≤ 2^K := by
    calc
      _ ≤ 2^(D*N) * (2^(D*E+1))^N :=
        Nat.mul_le_mul hfactorial (Nat.pow_le_pow_left hcoef N)
      _ = _ := by rw [← pow_mul, ← pow_add]
  have hK : K + 1 ≤ U^4 := by
    have h₁ := Nat.mul_le_mul hD hN
    have h₂ := Nat.mul_le_mul hD hE
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right h₂ 1) hN
    dsimp [K]
    nlinarith only [h₁,h₃, Nat.mul_le_mul_left U hU₈,
      Nat.mul_le_mul_left (U^2) hU₈, Nat.mul_le_mul_left (U^3) hU₈, hU₈]
  calc
    _ ≤ 2^K+1 := Nat.add_le_add_right hL 1
    _ ≤ 2^(K+1) := by rw [pow_succ]; have := Nat.two_pow_pos K; omega
    _ ≤ _ := hpow _ _ (hK.trans hUs)

theorem weak_effective_proved (m : ℕ) (hm : 2 ≤ m) :
    weakEffectiveBound m (2^(2^(80*(m+1)))) := by
  classical
  intro family hd hc p hp
  have hcoeff (a : MarginIndex (m+1)) (u : PointVariables (m+1) →₀ ℕ) :
      ((family a).coeff u).natAbs ≤ 9 := by
    have h := hc a u
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  obtain ⟨z,hz,hbound⟩ := exists_bounded_feasible family hd hcoeff (coordinates p) hp
  let q : Fin (m+1) → Pt66 := fun i => (z (i,false), z (i,true))
  have hcoords : coordinates q = z := by
    funext ij
    rcases ij with ⟨i,b⟩
    cases b <;> rfl
  have hsize := feasibility_radius (m+1) (by omega)
  have hcard : Fintype.card (PointVariables (m+1)) = 2*(m+1) := by
    simp [PointVariables, mul_comm]
  have hindex : Fintype.card (MarginIndex (m+1)) = (m+1)^3 := by
    simp [MarginIndex, pow_succ, mul_assoc]
  have hcoord (i : PointVariables (m+1)) :
      |z i| ≤ ((2^(2^(80*(m+1))) : ℕ) : ℝ) := by
    have hb := hbound i
    rw [hcard, hindex] at hb
    have hcast := (Nat.cast_le (α := ℝ)).2 hsize
    push_cast only [Nat.cast_add, Nat.cast_one] at hcast
    exact hb.le.trans hcast
  refine ⟨q, fun i => ⟨hcoord (i,false), hcoord (i,true)⟩, ?_⟩
  intro a
  change 0 ≤ intPolynomialValue (coordinates q) (family a)
  rw [hcoords]
  exact hz a

end ReflexivityWalk

end

namespace ReflexivityWalk

theorem exact_worst_case :
    ∀ n : ℕ, 3 ≤ n → upper66 n (value66 n) ∧ lower66 n (value66 n) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 2 ≤ m := by omega
  exact ReflexivityWalk.grid_case_of_geometry m _ hm (Nat.succ_le_of_lt (by positivity))
    (ReflexivityWalk.orientationLaw_proved m hm)
    (ReflexivityWalk.bounded_from_weak_effective m _ (ReflexivityWalk.weak_effective_proved m hm))

end ReflexivityWalk
