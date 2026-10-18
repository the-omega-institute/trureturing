/- GID: D5/S3/Zeros/LeeYang/PhysicalPathWeights
   generality: I
   mirror-B: D5/B/S3/Zeros/LeeYang/PhysicalPathWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The all-vertex factorial weights identify physical boundary path polynomials. -/

import D5.S3.Zeros.LeeYang.PhysicalPathSequence
import D5.S3.Zeros.LeeYang.QuiverTreeIsingRefutation
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
open Polynomial Finset

namespace D5.S3.Zeros.LeeYang.PhysicalPathWeights

noncomputable def endpointFactor (t : ℕ) : ℝ :=
  ((2 * t).factorial : ℝ) / (((t - 1).factorial : ℝ) * (t.factorial : ℝ))

noncomputable def vertexFactor (parts : List ℕ) : ℝ :=
  ((parts.sum - 1).factorial : ℝ) /
      ((parts.sum - parts.length + 2).factorial : ℝ) *
    (parts.map endpointFactor).prod

/-- The two edge factors and all three vertex factors on 0 -> 1 <- 2. -/
noncomputable def physicalWeight (a b : ℕ) (k : Fin 2 → ℕ) : ℝ :=
  ((2 * a).choose (2 * k 0) : ℝ) * ((2 * b).choose (2 * k 1) : ℝ) *
    vertexFactor [k 0] * vertexFactor [a - k 0, b - k 1] * vertexFactor [k 1]

noncomputable def boundaryWeight (b l : ℕ) : ℝ :=
  12 * ((2 * b).choose b : ℝ) * (b.choose l : ℝ) * (b.choose (l + 1) : ℝ) /
    (b + 1 - l : ℕ)

private lemma factorial_cast_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma factorial_step (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
  exact_mod_cast (Nat.mul_factorial_pred (n := n) (by omega)).symm

private lemma edge_cancellation (n l : ℕ) (hl : 1 ≤ l) (hln : l + 1 ≤ n) :
    ((2 * n).choose (2 * l) : ℝ) * endpointFactor l * endpointFactor (n - l) /
        ((l : ℝ) * (l + 1)) =
      ((2 * n).choose n : ℝ) * (n.choose l : ℝ) * (n.choose (l + 1) : ℝ) := by
  unfold endpointFactor
  rw [Nat.cast_choose ℝ (by omega : 2 * l ≤ 2 * n),
    Nat.cast_choose ℝ (by omega : n ≤ 2 * n),
    Nat.cast_choose ℝ (by omega : l ≤ n), Nat.cast_choose ℝ hln]
  rw [show 2 * n - 2 * l = 2 * (n - l) by omega,
    show 2 * n - n = n by omega,
    show n - (l + 1) = n - l - 1 by omega]
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
  have hfl := factorial_step l hl
  have hfl1 : ((l + 1).factorial : ℝ) = ((l : ℝ) + 1) * (l.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  field_simp [factorial_cast_ne, hl0, hl1]
  rw [hfl1, hfl]
  ring

private lemma leaf_factor (l : ℕ) (hl : 1 ≤ l) :
    vertexFactor [l] = endpointFactor l / ((l : ℝ) * (l + 1)) := by
  simp only [vertexFactor, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
    List.length_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [show l - 1 + 2 = l + 1 by omega]
  have hf := factorial_step l hl
  rw [Nat.factorial_succ]
  push_cast
  rw [hf]
  field_simp [factorial_cast_ne]

private lemma centre_factor (b l : ℕ) (hl : l + 1 ≤ b) :
    vertexFactor [1, b - l] = 2 * endpointFactor (b - l) / (b + 1 - l : ℕ) := by
  have hm : 1 ≤ 1 + (b - l) := by omega
  have hden : 1 + (b - l) - 2 + 2 = 1 + (b - l) := by omega
  have heq : 1 + (b - l) = b + 1 - l := by omega
  simp only [vertexFactor, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
    List.length_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [hden, factorial_step _ hm]
  norm_num [endpointFactor]
  have hcast : ((b + 1 - l : ℕ) : ℝ) = 1 + ((b - l : ℕ) : ℝ) := by
    rw [← heq]
    push_cast
    rfl
  rw [hcast]
  field_simp [factorial_cast_ne]

/-- Exact cancellation retains both leaves and the degree-two centre. -/
theorem boundary_weight_cancellation (b l : ℕ) (hl : 1 ≤ l) (hln : l + 1 ≤ b) :
    physicalWeight 2 b ![1, l] = boundaryWeight b l := by
  have hleaf : vertexFactor [1] = 1 := by norm_num [vertexFactor, endpointFactor]
  have hfour : ((4 : ℕ).choose 2 : ℝ) = 6 := by norm_num [Nat.choose]
  simp only [physicalWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
    hleaf, mul_one]
  norm_num only [Nat.reduceMul, Nat.reduceSub, hfour]
  rw [centre_factor b l hln, leaf_factor l hl]
  have he := edge_cancellation b l hl hln
  unfold boundaryWeight
  linear_combination 12 / (b + 1 - l : ℕ) * he

private lemma boundary_weight_pos (b l : ℕ) (hln : l + 1 ≤ b) :
    0 < boundaryWeight b l := by
  unfold boundaryWeight
  have h₁ : 0 < (2 * b).choose b := Nat.choose_pos (by omega)
  have h₂ : 0 < b.choose l := Nat.choose_pos (by omega)
  have h₃ : 0 < b.choose (l + 1) := Nat.choose_pos hln
  have h₄ : 0 < b + 1 - l := by omega
  positivity

private lemma path_state_sum (n k : Fin 2 → ℕ) :
    (∑ st : Fin 3 → Bool,
      C ((-1 : ℝ) ^ (univ.filter (fun i : Fin 2 =>
        st ((![0, 2] : Fin 2 → Fin 3) i) ≠ st 1)).card) *
        X ^ (∑ v ∈ univ.filter (fun v : Fin 3 => st v = true),
          QuiverTreeIsingRefutation.mass (![0, 2] : Fin 2 → Fin 3)
            (fun _ => 1) n k v)) =
      (1 - X ^ (k 0)) * (1 + X ^ ((n 0 - k 0) + (n 1 - k 1))) *
        (1 - X ^ (k 1)) := by
  have henum (f : (Fin 3 → Bool) → ℝ[X]) :
      (∑ st, f st) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
    let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun st => (st 0, st 1, st 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := by
          intro st
          funext i
          fin_cases i <;> rfl
        right_inv := by rintro ⟨a, b, c⟩; rfl }
    calc
      _ = ∑ t : Bool × Bool × Bool, f ![t.1, t.2.1, t.2.2] :=
        Fintype.sum_equiv e f _ (by
          intro st
          apply congrArg f
          funext i
          fin_cases i <;> rfl)
      _ = _ := by simp only [Fintype.sum_prod_type]
  have huBool : (univ : Finset Bool) = {false, true} := by decide
  have hu2 : (univ : Finset (Fin 2)) = {0, 1} := by decide
  have hu3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hE01 : (0 : Fin 2) ≠ 1 := by decide
  have hV01 : (0 : Fin 3) ≠ 1 := by decide
  have hV02 : (0 : Fin 3) ≠ 2 := by decide
  have hV12 : (1 : Fin 3) ≠ 2 := by decide
  rw [henum]
  norm_num [huBool, hu2, hu3, QuiverTreeIsingRefutation.mass,
    Finset.sum_filter, Finset.filter_insert, Finset.filter_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    hE01, hV01, hV02, hV12, Ne.symm hE01, Ne.symm hV01,
    Ne.symm hV02, Ne.symm hV12, pow_add]
  ring

private lemma boundary_splits (b : ℕ) (flip : Bool) :
    QuiverTreeIsingRefutation.splits (if flip then ![b, 2] else ![2, b]) =
      (Icc 1 (b - 1)).image (fun l => if flip then ![l, 1] else ![1, l]) := by
  ext k
  simp only [QuiverTreeIsingRefutation.splits, Fintype.mem_piFinset, mem_image]
  cases flip <;> simp only [Bool.false_eq_true, if_false, if_true]
  · constructor
    · intro hk
      have h₀ := hk 0
      have h₁ := hk 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.reduceSub, mem_Icc] at h₀ h₁
      refine ⟨k 1, mem_Icc.mpr h₁, ?_⟩
      funext i
      fin_cases i <;> simp_all <;> omega
    · rintro ⟨l, hl, rfl⟩ i
      fin_cases i <;> simp_all
  · constructor
    · intro hk
      have h₀ := hk 0
      have h₁ := hk 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.reduceSub, mem_Icc] at h₀ h₁
      refine ⟨k 0, mem_Icc.mpr h₀, ?_⟩
      funext i
      fin_cases i <;> simp_all <;> omega
    · rintro ⟨l, hl, rfl⟩ i
      fin_cases i <;> simp_all

private lemma native_boundary_identity (b : ℕ) (flip : Bool) :
    QuiverTreeIsingRefutation.treePoly (![0, 2] : Fin 2 → Fin 3) (fun _ => 1)
      (if flip then ![b, 2] else ![2, b])
      (if flip then physicalWeight b 2 else physicalWeight 2 b) (-1) =
      PhysicalPathSequence.pathPolynomial b (boundaryWeight b) := by
  unfold QuiverTreeIsingRefutation.treePoly
  rw [boundary_splits b flip]
  rw [sum_image]
  · simp_rw [path_state_sum]
    unfold PhysicalPathSequence.pathPolynomial
    rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    have hl₁ : 1 ≤ l := (mem_Icc.mp hl).1
    have hlb : l + 1 ≤ b := by have := (mem_Icc.mp hl).2; omega
    have hmass : (2 - 1) + (b - l) = b + 1 - l := by omega
    have hweight := boundary_weight_cancellation b l hl₁ hlb
    cases flip
    · simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero,
        Matrix.cons_val_one, hmass, hweight, pow_one,
        mul_assoc, mul_left_comm, mul_comm]
    · have hswap : physicalWeight b 2 ![l, 1] = physicalWeight 2 b ![1, l] := by
        simp only [physicalWeight, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hc : vertexFactor [b - l, 2 - 1] = vertexFactor [2 - 1, b - l] := by
          simp [vertexFactor, add_comm, mul_comm]
        rw [hc]
        ring
      simp only [if_true, Matrix.cons_val_zero,
        Matrix.cons_val_one, hswap, hweight, pow_one]
      rw [show (b - l) + (2 - 1) = b + 1 - l by omega]
      ring
  · intro l hl m hm h
    cases flip
    · simpa using congrFun h 1
    · simpa using congrFun h 0

/-- The actual all-vertex physical polynomial, for every two-edge total pair of minimum two. -/
theorem physical_boundary_roots (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hmin : min a b = 2) (z : ℂ)
    (hz : ((QuiverTreeIsingRefutation.treePoly (![0, 2] : Fin 2 → Fin 3)
      (fun _ => 1) ![a, b] (physicalWeight a b) (-1)).map (algebraMap ℝ ℂ)).IsRoot z) :
    ‖z‖ = 1 := by
  have hcases : a = 2 ∨ b = 2 := by omega
  rcases hcases with rfl | rfl
  · have hid := native_boundary_identity b false
    simp only [Bool.false_eq_true, if_false] at hid
    rw [hid] at hz
    exact PhysicalPathSequence.positive_path_roots b hb (boundaryWeight b)
      (fun l hl => boundary_weight_pos b l
        (by have := (mem_Icc.mp hl).2; omega)) z hz
  · have hid := native_boundary_identity a true
    simp only [if_true] at hid
    rw [hid] at hz
    exact PhysicalPathSequence.positive_path_roots a ha (boundaryWeight a)
      (fun l hl => boundary_weight_pos a l
        (by have := (mem_Icc.mp hl).2; omega)) z hz

end D5.S3.Zeros.LeeYang.PhysicalPathWeights
