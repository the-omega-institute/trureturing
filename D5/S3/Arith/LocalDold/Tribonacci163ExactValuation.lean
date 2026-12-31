/- GID: D5/S3/Arith/LocalDold/Tribonacci163ExactValuation
   generality: I
   mirror-B: D5/B/S3/Arith/LocalDold/Tribonacci163ExactValuation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact valuation for every positive natural index of the protected Tribonacci sequence at prime 163. -/

import D5.S3.Arith.LocalDold.TribonacciValuationCertificates
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace D5.S3.Arith.LocalDold.Tribonacci163ExactValuation

local instance : Fact (Nat.Prime 163) := ⟨by norm_num⟩

open BigOperators

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
abbrev Vec := Fin 3 → ℤ

private theorem power163_gt (j : ℕ) (hj : 2 ≤ j) : j < 163^(j-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 2 + k.succ - 1 = (2+k-1)+1 := by omega
    rw [h, pow_succ]
    omega

private theorem val163_index_le (j : ℕ) (hj : 2 ≤ j) :
    padicValNat 163 j ≤ j - 2 := by
  by_contra! h
  have hd : 163^(j-1) ∣ j := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).2 (by omega)
  exact (not_le_of_gt (power163_gt j hj)) (Nat.le_of_dvd (by omega) hd)

private theorem choose_tail_dvd (t j : ℕ) (ht : 0 < t) (hj : 2 ≤ j) (hjt : j ≤ t) :
    163^(padicValNat 163 t + 2) ∣ 163^j * t.choose j := by
  have hc : t.choose j ≠ 0 := Nat.choose_ne_zero hjt
  have hc' : (t-1).choose (j-1) ≠ 0 := Nat.choose_ne_zero (by omega)
  have eq : t * (t-1).choose (j-1) = t.choose j * j := by
    have hh := Nat.add_one_mul_choose_eq (t-1) (j-1)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_add_cancel (by omega : 1 ≤ j)] using hh
  have hv := congrArg (padicValNat 163) eq
  rw [padicValNat.mul (by omega : t ≠ 0) hc', padicValNat.mul hc (by omega : j ≠ 0)] at hv
  apply (padicValNat_dvd_iff_le (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hc)).2
  rw [padicValNat.mul (pow_ne_zero _ (by decide)) hc, padicValNat.prime_pow]
  have hjv := val163_index_le j hj
  omega

private theorem exact_of_tail (x y : ℤ) (k : ℕ) (hx0 : x ≠ 0)
    (hx : padicValInt 163 x = k) (hy : (163 : ℤ)^(k+1) ∣ y) :
    x+y ≠ 0 ∧ padicValInt 163 (x+y) = k := by
  have hxd : (163 : ℤ)^k ∣ x := (padicValInt_dvd_iff (p:=163) k x).2 (Or.inr hx.ge)
  have hxnd : ¬ (163 : ℤ)^(k+1) ∣ x := by
    intro hd
    rcases (padicValInt_dvd_iff (p:=163) (k+1) x).1 hd with h0|h
    · exact hx0 h0
    · rw [hx] at h
      omega
  have hnd : ¬ (163 : ℤ)^(k+1) ∣ x+y := by
    intro h
    apply hxnd
    have h' := Int.dvd_sub h hy
    simpa using h'
  have h0 : x+y ≠ 0 := by
    intro h
    exact hnd (by simp [h])
  have hd : (163 : ℤ)^k ∣ x+y :=
    dvd_add hxd (dvd_trans (pow_dvd_pow _ (by omega : k ≤ k+1)) hy)
  refine ⟨h0, ?_⟩
  rcases (padicValInt_dvd_iff (p:=163) k (x+y)).1 hd with hz | hh
  · exact False.elim (h0 hz)
  · have hh' : ¬ k+1 ≤ padicValInt 163 (x+y) := by
      intro h
      exact hnd ((padicValInt_dvd_iff (p:=163) (k+1) (x+y)).2 (Or.inr h))
    exact le_antisymm (Nat.le_of_not_gt (fun h => hh' (Nat.succ_le_of_lt h))) hh

def binTerm (E : Mat) (v : Vec) (t j : ℕ) : ℤ :=
  (t.choose j : ℤ) * 58^(t-j) * 163^j * ((E^j).mulVec v) 0

private theorem scalar_binomial (E : Mat) (v : Vec) (t : ℕ) :
    (((163 : ℤ) • E + (58 : ℤ) • (1 : Mat))^t).mulVec v 0 =
      ∑ j ∈ Finset.range (t+1), binTerm E v t j := by
  have hcomm : Commute ((163:ℤ) • E) ((58:ℤ) • (1:Mat)) :=
    (Commute.one_right E).smul_left 163 |>.smul_right 58
  rw [hcomm.add_pow, Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_pow, smul_pow]
  simp only [one_pow, Matrix.smul_mul, Matrix.mul_smul, mul_one,
    Matrix.smul_mulVec]
  -- scalar cast in the matrix ring
  rw [← Nat.cast_comm (t.choose j) (E^j), ← nsmul_eq_mul]
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Int.zsmul_eq_mul, Int.nsmul_eq_mul, binTerm]
  push_cast
  ring

private theorem binomial_tail (E : Mat) (v : Vec) (t : ℕ) (ht : 0 < t)
    (hv : v 0 = 0) (he : ¬ (163 : ℤ) ∣ E.mulVec v 0) :
    padicValInt 163 ((((163 : ℤ) • E + (58 : ℤ) • (1 : Mat))^t).mulVec v 0)
      = padicValNat 163 t + 1 := by
  -- split zero, linear, and tail
  rw [scalar_binomial]
  have hs : (∑ j ∈ Finset.range (t+1), binTerm E v t j) =
      binTerm E v t 0 + binTerm E v t 1 +
      ∑ j ∈ Finset.range (t-1), binTerm E v t (j+2) := by
    rw [Finset.sum_range_succ', show t = (t-1)+1 by omega, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel]
    ring
  rw [hs]
  have hz : binTerm E v t 0 = 0 := by simp [binTerm, hv]
  rw [hz, zero_add]
  let k := padicValNat 163 t + 1
  have h1 : binTerm E v t 1 = ((163*t*58^(t-1) : ℕ) : ℤ) * E.mulVec v 0 := by
    simp only [binTerm, Nat.choose_one_right, pow_one]
    push_cast
    ring
  have he0 : E.mulVec v 0 ≠ 0 := by
    intro h
    apply he
    simp [h]
  have hnat0 : 163*t*58^(t-1) ≠ 0 := by positivity
  have hb0 : binTerm E v t 1 ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (by exact_mod_cast hnat0) he0
  have hbval : padicValInt 163 (binTerm E v t 1) = k := by
    rw [h1, padicValInt.mul (by exact_mod_cast hnat0) he0, padicValInt.of_nat,
      padicValInt.eq_zero_of_not_dvd he, add_zero,
      padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by decide) (by omega : t ≠ 0),
      padicValNat_self, padicValNat.pow, padicValNat.eq_zero_of_not_dvd (by decide : ¬163 ∣ 58)]
    omega
  have htail : (163 : ℤ)^(k+1) ∣ ∑ j ∈ Finset.range (t-1), binTerm E v t (j+2) := by
    apply Finset.dvd_sum
    intro j hj
    have hjt : j+2 ≤ t := by have := Finset.mem_range.mp hj; omega
    have h := choose_tail_dvd t (j+2) ht (by omega) hjt
    have hi : (163 : ℤ)^(k+1) ∣ ((163^(j+2)*t.choose (j+2) : ℕ):ℤ) := by
      exact_mod_cast h
    have hjterm : binTerm E v t (j+2) =
      ((163^(j+2)*t.choose (j+2) : ℕ):ℤ) * (58^(t-(j+2)) * ((E^(j+2)).mulVec v) 0) := by
        push_cast
        unfold binTerm
        ring
    rw [hjterm]
    exact dvd_mul_of_dvd_left hi _
  exact (exact_of_tail _ _ k hb0 hbval htail).2


open D5.S0.Tower.Tribonacci.Names
open D5.S3.Arith.LocalDold.TribonacciValuationCertificates

abbrev IState := ℤ × ℤ × ℤ

def istep (v : IState) : IState := (v.2.1,v.2.2,v.1+v.2.1+v.2.2)

def istate (v : IState) (n : ℕ) : IState := istep^[n] v

def ivec (v : IState) : Vec := ![v.1,v.2.1,v.2.2]

def A : Mat := !![0,1,0;0,0,1;1,1,1]

theorem istep_action (v : IState) : ivec (istep v) = A.mulVec (ivec v) := by
  ext i
  fin_cases i <;> simp [istep, ivec, A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem istate_action (v : IState) (n : ℕ) :
    ivec (istate v n) = (A^n).mulVec (ivec v) := by
  induction n with
  | zero => simp [istate]
  | succ n ih =>
    rw [istate, Function.iterate_succ_apply']
    change ivec (istep (istate v n)) = _
    rw [istep_action, ih, Matrix.mulVec_mulVec, pow_succ']

theorem istate_protected (n : ℕ) :
    istate (0,1,1) n = ((tribonacci n : ℤ),(tribonacci (n+1) : ℤ),(tribonacci (n+2) : ℤ)) := by
  induction n with
  | zero => simp [istate,tribonacci]
  | succ n ih =>
    unfold istate at *
    rw [Function.iterate_succ_apply', ih]
    simp only [istep]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change (tribonacci n : ℤ) + (tribonacci (n+1) : ℤ) +
          (tribonacci (n+2) : ℤ) = (tribonacci (n+3) : ℤ)
        rw [tribonacci_add_three]
        push_cast
        ring

theorem protected_companion (n : ℕ) :
    ((A^n).mulVec (ivec (0,1,1))) 0 = (tribonacci n : ℤ) := by
  rw [← istate_action, istate_protected]
  rfl

private theorem iMatrix_eq_from_columns (n : ℕ) (a b c : IState)
    (ha : istate (1,0,0) n = a)
    (hb : istate (0,1,0) n = b)
    (hc : istate (0,0,1) n = c) :
    A^n = !![a.1,b.1,c.1;a.2.1,b.2.1,c.2.1;a.2.2,b.2.2,c.2.2] := by
  have h0 := (istate_action (1,0,0) n).symm.trans (congrArg ivec ha)
  have h1 := (istate_action (0,1,0) n).symm.trans (congrArg ivec hb)
  have h2 := (istate_action (0,0,1) n).symm.trans (congrArg ivec hc)
  have hc0 (i : Fin 3) : (A ^ n) i 0 = ivec a i := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ivec] using congrFun h0 i
  have hc1 (i : Fin 3) : (A ^ n) i 1 = ivec b i := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ivec] using congrFun h1 i
  have hc2 (i : Fin 3) : (A ^ n) i 2 = ivec c i := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ivec] using congrFun h2 i
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact hc0 _ | exact hc1 _ | exact hc2 _

def E163 : Mat :=
  !![119183870534,183982831434,219213314509;
     219213314509,338397185043,403196145943;
     403196145943,622409460452,741593330986]

theorem companion54_integer :
    A^54 = (163:ℤ) • E163 + (58:ℤ) • (1:Mat) := by
  rw [iMatrix_eq_from_columns 54
    (19426970897100,35731770264967,65720971788709)
    (29989201523742,55158741162067,101452742053676)
    (35731770264967,65720971788709,120879712950776)
    (by decide) (by decide) (by decide)]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- A finite negative-anchor seed is used only to prove a positive-index statement. -/
def anchorSeed (d : ℕ) : IState :=
  if d = 0 then (0,1,1)
  else if d = 1 then (0,0,1)
  else if d = 4 then (0,-1,1)
  else if d = 17 then (0,56,-47)
  else (0,0,0)

def anchorOffsets : List ℕ := [0,1,4,17]

theorem anchorSeed_checks (d : ℕ) (hd : d ∈ anchorOffsets) :
    (anchorSeed d).1 = 0 ∧
    istate (anchorSeed d) d = (0,1,1) ∧
    ¬ (163 : ℤ) ∣ E163.mulVec (ivec (anchorSeed d)) 0 := by
  simp [anchorOffsets] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

theorem anchorSeed_action (d : ℕ) (hd : d ∈ anchorOffsets) :
    (A^d).mulVec (ivec (anchorSeed d)) = ivec (0,1,1) := by
  rw [← istate_action, (anchorSeed_checks d hd).2.1]

theorem anchored_exact_valuation (n d : ℕ) (hn : 0 < n) (hd : d ∈ anchorOffsets)
    (hdiv : 54 ∣ n+d) :
    padicValNat 163 (tribonacci n) = 1 + padicValNat 163 (n+d) := by
  obtain ⟨t, ht⟩ := hdiv
  have htpos : 0 < t := by omega
  have hstate : (A^n).mulVec (ivec (0,1,1)) = ((A^54)^t).mulVec (ivec (anchorSeed d)) := by
    rw [← anchorSeed_action d hd, Matrix.mulVec_mulVec, ← pow_add, ht, pow_mul]
  have hv : (ivec (anchorSeed d)) 0 = 0 := (anchorSeed_checks d hd).1
  have hu := (anchorSeed_checks d hd).2.2
  calc
    padicValNat 163 (tribonacci n) = padicValInt 163 (((A^n).mulVec (ivec (0,1,1))) 0) := by
      rw [protected_companion, padicValInt.of_nat]
    _ = padicValInt 163 ((((163:ℤ) • E163 + (58:ℤ) • (1:Mat))^t).mulVec
        (ivec (anchorSeed d)) 0) := by rw [hstate, companion54_integer]
    _ = padicValNat 163 t + 1 := binomial_tail E163 (ivec (anchorSeed d)) t htpos hv hu
    _ = 1 + padicValNat 163 (n+d) := by
      rw [ht, padicValNat.mul (by decide) (by omega : t ≠ 0),
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 163 ∣ 54)]
      omega

theorem periodic163 : Function.Periodic (state 163) 162 := by
  intro n
  have h : state 163 162 = (0,1%163,1%163) := by decide
  change (step 163)^[n+162] (0,1%163,1%163) = (step 163)^[n] (0,1%163,1%163)
  rw [Function.iterate_add_apply]
  change (step 163)^[n] (state 163 162) = _
  rw [h]

theorem tribonacci163_zero_iff_offset (n : ℕ) :
    tribonacci n % 163 = 0 ↔ ∃ d ∈ anchorOffsets, 54 ∣ n+d := by
  have hper := congrArg Prod.fst (periodic163.map_mod_nat n)
  simp only [state_eq_protected] at hper
  rw [← hper, tribonacci163_zero_iff _ (Nat.mod_lt _ (by decide))]
  have hmod : n % 162 % 54 = n % 54 := Nat.mod_mod_of_dvd n (by decide)
  have hbound : n % 162 < 162 := Nat.mod_lt _ (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h
    all_goals first
      | exact ⟨0, by decide, Nat.dvd_of_mod_eq_zero (by omega)⟩
      | exact ⟨1, by decide, Nat.dvd_of_mod_eq_zero (by omega)⟩
      | exact ⟨4, by decide, Nat.dvd_of_mod_eq_zero (by omega)⟩
      | exact ⟨17, by decide, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · rintro ⟨d, hd, hdiv⟩
    have hz := Nat.mod_eq_zero_of_dvd hdiv
    simp only [anchorOffsets, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    all_goals omega

theorem tribonacci163_other_charts (n : ℕ)
    (h : ∀ d ∈ anchorOffsets, ¬ 54 ∣ n+d) :
    padicValNat 163 (tribonacci n) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  obtain ⟨d, hmember, hdiv⟩ := (tribonacci163_zero_iff_offset n).1 (Nat.mod_eq_zero_of_dvd hd)
  exact h d hmember hdiv

/-- Full all-positive-natural-index formula. At zero the natural valuation convention is different
    from the extended valuation in the published question, so the actual zero is kept separately. -/
theorem tribonacci163_exact_valuation (n : ℕ) (hn : 0 < n) :
    padicValNat 163 (tribonacci n) =
      if 54 ∣ n then 1 + padicValNat 163 n
      else if 54 ∣ n+1 then 1 + padicValNat 163 (n+1)
      else if 54 ∣ n+4 then 1 + padicValNat 163 (n+4)
      else if 54 ∣ n+17 then 1 + padicValNat 163 (n+17)
      else 0 := by
  split_ifs with h0 h1 h4 h17
  · simpa using anchored_exact_valuation n 0 hn (by decide) (by simpa using h0)
  · exact anchored_exact_valuation n 1 hn (by decide) h1
  · exact anchored_exact_valuation n 4 hn (by decide) h4
  · exact anchored_exact_valuation n 17 hn (by decide) h17
  · apply tribonacci163_other_charts
    intro d hd
    simp [anchorOffsets] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · simpa using h0
    · exact h1
    · exact h4
    · exact h17

theorem tribonacci163_zero_at_zero : tribonacci 0 = 0 := rfl

end D5.S3.Arith.LocalDold.Tribonacci163ExactValuation
