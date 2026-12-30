/- GID: D5/S3/Arith/LocalDold/TribonacciValuationCertificates
   generality: I
   mirror-B: D5/B/S3/Arith/LocalDold/TribonacciValuationCertificates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact finite Tribonacci interpolation inputs at primes 163 and 2621. -/

import D5.S0.Tower.Tribonacci.Names
import Mathlib.Data.List.Iterate
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace D5.S3.Arith.LocalDold.TribonacciValuationCertificates

open D5.S0.Tower.Tribonacci.Names

abbrev State := ℕ × ℕ × ℕ

def step (m : ℕ) (v : State) : State :=
  (v.2.1, v.2.2, (v.1+v.2.1+v.2.2)%m)

def stateFrom (m : ℕ) (v : State) (n : ℕ) : State :=
  (step m)^[n] v

def state (m n : ℕ) : State := stateFrom m (0, 1%m, 1%m) n

private theorem sum_mod_three (a b c m : ℕ) :
    (a%m+b%m+c%m)%m = (a+b+c)%m := by
  rw [Nat.add_mod_mod, Nat.add_assoc, Nat.mod_add_mod]
  rw [Nat.add_comm a (b%m+c), Nat.add_assoc, Nat.mod_add_mod]
  congr 1
  ac_rfl

theorem state_eq_protected (m n : ℕ) :
    state m n = (tribonacci n%m, tribonacci (n+1)%m, tribonacci (n+2)%m) := by
  induction n with
  | zero => simp [state, stateFrom, tribonacci]
  | succ n ih =>
    simp only [state, stateFrom] at *
    rw [Function.iterate_succ_apply', ih]
    simp only [step]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change ((tribonacci n % m + tribonacci (n+1) % m +
          tribonacci (n+2) % m) % m) = tribonacci (n+3) % m
        rw [tribonacci_add_three, sum_mod_three]
        congr 1
        ac_rfl

def companion (m : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod m) :=
  !![0,1,0;0,0,1;1,1,1]

def castState (m : ℕ) (v : State) : Fin 3 → ZMod m :=
  ![(v.1 : ZMod m), (v.2.1 : ZMod m), (v.2.2 : ZMod m)]

theorem cast_step (m : ℕ) (v : State) :
    castState m (step m v) = (companion m).mulVec (castState m v) := by
  ext i
  fin_cases i <;> simp [step, castState, companion, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    ZMod.natCast_mod] <;> ring

theorem cast_from (m : ℕ) (v : State) (n : ℕ) :
    castState m (stateFrom m v n) = ((companion m)^n).mulVec (castState m v) := by
  induction n with
  | zero => simp [stateFrom]
  | succ n ih =>
    rw [stateFrom, Function.iterate_succ_apply']
    change castState m (step m (stateFrom m v n)) = _
    rw [cast_step, ih, Matrix.mulVec_mulVec, pow_succ']

def indexStep (m : ℕ) (x : ℕ × State) : ℕ × State :=
  (x.1+1, step m x.2)

def indexedRows (m n : ℕ) : List (ℕ × State) :=
  List.iterate (indexStep m) (0,(0, 1%m,1%m)) n

theorem indexed_iterate (m i : ℕ) :
    (indexStep m)^[i] (0,(0,1%m,1%m)) = (i, state m i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [indexStep]
    congr 1
    unfold state stateFrom
    rw [Function.iterate_succ_apply']

def zeroCharts (m n : ℕ) : List ℕ :=
  ((indexedRows m n).filter fun x => x.2.1 == 0).map Prod.fst

theorem mem_zeroCharts (m n i : ℕ) :
    i ∈ zeroCharts m n ↔ i < n ∧ tribonacci i % m = 0 := by
  simp only [zeroCharts, indexedRows, List.mem_map, List.mem_filter, List.mem_iterate,
    beq_iff_eq]
  constructor
  · rintro ⟨x, ⟨⟨j, hj, hx⟩, hz⟩, hi⟩
    rw [indexed_iterate] at hx
    subst x
    subst i
    rw [state_eq_protected] at hz
    exact ⟨hj, hz⟩
  · rintro ⟨hi, hz⟩
    refine ⟨(i,state m i), ⟨⟨i, hi, ?_⟩, ?_⟩, rfl⟩
    · rw [indexed_iterate]
    · rw [state_eq_protected]
      exact hz

theorem prime163 : Nat.Prime 163 := by norm_num
theorem prime2621 : Nat.Prime 2621 := by norm_num

theorem charts163 :
    zeroCharts 163 162 = [0,37,50,53,54,91,104,107,108,145,158,161] := by decide

theorem charts2621 :
    zeroCharts 2621 2620 = [0,1745,1747,2603,2616,2619] := by decide

theorem tribonacci163_zero_iff (i : ℕ) (hi : i < 162) :
    tribonacci i % 163 = 0 ↔ i ∈ ([0,37,50,53,54,91,104,107,108,145,158,161] : List ℕ) := by
  rw [← charts163, mem_zeroCharts, and_iff_right hi]

theorem tribonacci2621_zero_iff (i : ℕ) (hi : i < 2620) :
    tribonacci i % 2621 = 0 ↔ i ∈ ([0,1745,1747,2603,2616,2619] : List ℕ) := by
  rw [← charts2621, mem_zeroCharts, and_iff_right hi]

theorem scalar54_order3 :
    (58 : ZMod 163)^3 = 1 ∧ (58 : ZMod 163) ≠ 1 := by decide

theorem scalar54_state_columns :
    stateFrom 163 (1,0,0) 54 = (58,0,0) ∧
    stateFrom 163 (0,1,0) 54 = (0,58,0) ∧
    stateFrom 163 (0,0,1) 54 = (0,0,58) := by decide

theorem matrix_state_columns2621 :
    stateFrom 2621 (1,0,0) 2620 = (1,0,0) ∧
    stateFrom 2621 (0,1,0) 2620 = (0,1,0) ∧
    stateFrom 2621 (0,0,1) 2620 = (0,0,1) := by decide

theorem matrix_eq_from_columns (m n : ℕ) (a b c : State)
    (ha : stateFrom m (1,0,0) n = a)
    (hb : stateFrom m (0,1,0) n = b)
    (hc : stateFrom m (0,0,1) n = c) :
    (companion m)^n =
      !![(a.1 : ZMod m),(b.1 : ZMod m),(c.1 : ZMod m);
         (a.2.1 : ZMod m),(b.2.1 : ZMod m),(c.2.1 : ZMod m);
         (a.2.2 : ZMod m),(b.2.2 : ZMod m),(c.2.2 : ZMod m)] := by
  have h0 := (cast_from m (1,0,0) n).symm.trans (congrArg (castState m) ha)
  have h1 := (cast_from m (0,1,0) n).symm.trans (congrArg (castState m) hb)
  have h2 := (cast_from m (0,0,1) n).symm.trans (congrArg (castState m) hc)
  have hc0 (i : Fin 3) : (companion m ^ n) i 0 = castState m a i := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, castState] using congrFun h0 i
  have hc1 (i : Fin 3) : (companion m ^ n) i 1 = castState m b i := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, castState] using congrFun h1 i
  have hc2 (i : Fin 3) : (companion m ^ n) i 2 = castState m c i := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, castState] using congrFun h2 i
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact hc0 _ | exact hc1 _ | exact hc2 _

theorem companion163_scalar :
    (companion 163)^54 = !![58,0,0;0,58,0;0,0,58] := by
  exact matrix_eq_from_columns 163 54 (58,0,0) (0,58,0) (0,0,58)
    scalar54_state_columns.1 scalar54_state_columns.2.1 scalar54_state_columns.2.2

theorem companion163_period :
    (companion 163)^162 = 1 := by
  rw [show (162 : ℕ) = 54*3 by decide, pow_mul, companion163_scalar]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem companion2621_period :
    (companion 2621)^2620 = 1 := by
  rw [matrix_eq_from_columns 2621 2620 (1,0,0) (0,1,0) (0,0,1)
    matrix_state_columns2621.1 matrix_state_columns2621.2.1 matrix_state_columns2621.2.2]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem period2621_minimal_checks :
    state 2621 1310 ≠ (0,1,1) ∧ state 2621 524 ≠ (0,1,1) ∧
    state 2621 20 ≠ (0,1,1) := by decide

theorem period163_minimal_checks :
    state 163 81 ≠ (0,1,1) ∧ state 163 54 ≠ (0,1,1) := by decide

def slopeResidue (p N l : ℕ) : ℕ :=
  ((state (p*p) (l+N)).1 + p*p - (state (p*p) l).1)%(p*p)/p

theorem slopeResidue_eq_protected (p N l : ℕ) :
    slopeResidue p N l =
      (tribonacci (l+N)%(p*p) + p*p - tribonacci l%(p*p))%(p*p)/p := by
  simp only [slopeResidue, state_eq_protected]

theorem slopes163 :
    (zeroCharts 163 162).map (slopeResidue 163 162) =
      [110,151,151,87,23,119,119,156,30,56,56,83] := by decide

theorem slopes2621 :
    (zeroCharts 2621 2620).map (slopeResidue 2621 2620) =
      [0,1576,1045,1823,728,364] := by decide

theorem quadratic2621_samples :
    (state (2621^3) 2620).1 = 2960815271 ∧
    (state (2621^3) 5240).1 = 15855131428 := by decide

theorem quadratic2621_protected_samples :
    tribonacci 2620 % (2621^3) = 2960815271 ∧
    tribonacci 5240 % (2621^3) = 15855131428 := by
  simpa only [state_eq_protected] using quadratic2621_samples

theorem quadratic2621_coefficients :
    (2960815271 : ℕ) = 2621^2*431 ∧
    (15855131428 : ℕ)-2*2960815271 = 2621^2*1446 := by decide

theorem quadratic2621_simple_root :
    ((431*2016 + 723*2016*(2016-1)) : ℕ)%2621 = 0 ∧
    ((431 + 723*(2*2016-1)) : ℕ)%2621 = 292 ∧
    (2620*2016 : ℕ)%2621 = 605 := by decide

theorem quadratic2621_excludes_rational_index :
    (605 : ZMod 2621) ≠ 0 ∧
    (605 : ZMod 2621) ≠ -1 ∧
    (605 : ZMod 2621) ≠ -4 ∧
    (605 : ZMod 2621) ≠ -17 ∧
    (3*(605 : ZMod 2621)) ≠ 1 ∧
    (3*(605 : ZMod 2621)) ≠ -5 := by decide


end D5.S3.Arith.LocalDold.TribonacciValuationCertificates
