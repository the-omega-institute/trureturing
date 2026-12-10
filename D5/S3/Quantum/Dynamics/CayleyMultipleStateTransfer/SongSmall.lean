/- GID: D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSmall
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSmall
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Four cyclic Cayley walks realize the one- to four-point Song grids. -/

import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongQuestion4
import D5.S3.Quantum.Dynamics.EnergyEigenstateStationarity
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
The cyclic witnesses for the connected oriented Cayley branch of Song Question 4.
The cyclic characters diagonalize the actual signed adjacency.
https://arxiv.org/html/2610.08333v1#Thmquestion4
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix NormedSpace
open scoped BigOperators Matrix
open D5.S3.Quantum.Dynamics.EnergyEigenstateStationarity (exp_mulVec_of_eigenvector)

noncomputable section
namespace D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSmall

variable {n : ℕ} [NeZero n]

private def shift (s : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun x y => if x + s = y then 1 else 0

private def adj (S : Finset (ZMod n)) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun x y => (if y - x ∈ S then 1 else 0) - (if x - y ∈ S then 1 else 0)

private def walk (S : Finset (ZMod n)) (t : ℝ) : Matrix (ZMod n) (ZMod n) ℂ :=
  NormedSpace.exp ((t : ℂ) • adj S)

private def mode (j : ZMod n) (x : ZMod n) : ℂ := ZMod.stdAddChar (j * x)

private def eig (S : Finset (ZMod n)) (j : ZMod n) : ℂ :=
  ∑ s ∈ S, (mode j s - mode j (-s))

private def transfer (S : Finset (ZMod n)) (t : ℝ) (x y : ZMod n) (c : ℂ) : Prop :=
  walk S t *ᵥ Pi.single x 1 = c • Pi.single y 1

private def grid (a t : ℝ) : Prop := ∃ k : ℤ, t = (k : ℝ) * a

omit [NeZero n] in
private theorem adj_sum (S : Finset (ZMod n)) : adj S = ∑ s ∈ S, (shift s - shift (-s)) := by
  ext x y
  have hp (s : ZMod n) : x + s = y ↔ y - x = s := by
    constructor <;> intro h <;> linear_combination -h
  have hn (s : ZMod n) : x + -s = y ↔ x - y = s := by
    constructor <;> intro h
    · linear_combination h
    · linear_combination h
  simp only [adj, shift, Matrix.of_apply, Matrix.sum_apply, Matrix.sub_apply,
    Finset.sum_sub_distrib, hn, hp, Finset.sum_ite_eq]

private theorem shift_action (s : ZMod n) (v : ZMod n → ℂ) : shift s *ᵥ v = fun x => v (x+s) := by
  funext x
  simp [shift, Matrix.mulVec, dotProduct, Finset.sum_ite_eq]

private theorem shift_mode (s j : ZMod n) : shift s *ᵥ mode j = mode j s • mode j := by
  rw [shift_action]
  funext x
  simp [mode, mul_add, AddChar.map_add_eq_mul, mul_comm]

private theorem adj_mode (S : Finset (ZMod n)) (j : ZMod n) : adj S *ᵥ mode j =
    eig S j • mode j := by
  rw [adj_sum, Matrix.sum_mulVec]
  simp_rw [Matrix.sub_mulVec, shift_mode, ← sub_smul, ← Finset.sum_smul, eig]

private theorem walk_mode (S : Finset (ZMod n)) (t : ℝ) (j : ZMod n) :
    walk S t *ᵥ mode j = Complex.exp ((t : ℂ) * eig S j) • mode j := by
  apply exp_mulVec_of_eigenvector
  rw [Matrix.smul_mulVec, adj_mode, smul_smul]

private theorem mode_zero_vertex (j : ZMod n) : mode j 0 = 1 := by simp [mode]

private theorem ext_mode {A B : Matrix (ZMod n) (ZMod n) ℂ}
    (h : ∀ j, A *ᵥ mode j = B *ᵥ mode j) : A = B := by
  ext x
  have e : ZMod.dft (A x) = ZMod.dft (B x) := by
    funext j
    have hh := congrFun (h (-j)) x
    simpa only [ZMod.dft_apply, Matrix.mulVec, dotProduct, mode, neg_mul, mul_comm j,
      smul_eq_mul, mul_comm (ZMod.stdAddChar _)] using hh
  exact congrFun (ZMod.dft.injective e) _

private theorem walk_shift_iff (S : Finset (ZMod n)) (t : ℝ) (s : ZMod n) :
    walk S t = shift s ↔ ∀ j, Complex.exp ((t : ℂ) * eig S j) = mode j s := by
  constructor
  · intro h j
    have e := (walk_mode S t j).symm.trans (h ▸ shift_mode s j)
    simpa [mode_zero_vertex] using congrFun e 0
  · intro h
    apply ext_mode
    intro j
    rw [walk_mode, shift_mode, h j]

private theorem walk_commutes_shift (S : Finset (ZMod n)) (t : ℝ) (s : ZMod n) :
    walk S t * shift s = shift s * walk S t := by
  apply ext_mode
  intro j
  simp only [← Matrix.mulVec_mulVec, shift_mode, walk_mode, Matrix.mulVec_smul, smul_smul, mul_comm]

private theorem transfer_iff (S : Finset (ZMod n)) (t : ℝ) (x y : ZMod n) (c : ℂ) :
    transfer S t x y c ↔ c = 1 ∧ walk S t = shift (x-y) := by
  have hcol (s u : ZMod n) : shift s *ᵥ Pi.single u 1 = Pi.single (u-s) 1 := by
    rw [shift_action]
    funext z
    have e : z+s = u ↔ z = u-s := eq_sub_iff_add_eq.symm
    simp [Pi.single_apply, e]
  constructor
  · intro h
    have all (u : ZMod n) : walk S t *ᵥ Pi.single u 1 = c • Pi.single (u-(x-y)) 1 := by
      have hh : x - (x-u) = u := by ring
      rw [← hh, ← hcol, Matrix.mulVec_mulVec, walk_commutes_shift, ← Matrix.mulVec_mulVec]
      rw [show walk S t *ᵥ Pi.single x 1 = c • Pi.single y 1 from h]
      rw [Matrix.mulVec_smul, hcol]
      congr 2
      ring
    have hm : walk S t = c • shift (x-y) := by
      ext a b
      have e := all b
      rw [← hcol, ← Matrix.smul_mulVec] at e
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun e a
    have hc : c = 1 := by
      have e := walk_mode S t (0 : ZMod n)
      have hz : eig S 0 = 0 := by simp [eig, mode]
      rw [hm, Matrix.smul_mulVec, shift_mode, hz, mul_zero, Complex.exp_zero] at e
      simpa [mode] using congrFun e 0
    exact ⟨hc, by simpa [hc] using hm⟩
  · rintro ⟨rfl, h⟩
    unfold transfer
    rw [h, hcol, one_smul]
    congr 1
    ring

private def oriented (S : Finset (ZMod n)) : Prop := ∀ s ∈ S, -s ∉ S

private def underlying (S : Finset (ZMod n)) (hS : oriented S) : SimpleGraph (ZMod n) where
  Adj x y := y-x ∈ S ∨ x-y ∈ S
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    have h0 : 0 ∈ S := by simpa using h
    exact hS 0 h0 (by simpa using h0)⟩

private theorem graph_connected (S : Finset (ZMod n)) (hS : oriented S) (h : 1 ∈ S) :
    (underlying S hS).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, fun x => ?_⟩
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = m
  induction m with
  | zero => simp
  | succ m ih =>
    apply ih.trans
    apply SimpleGraph.Adj.reachable
    exact Or.inl (by simpa [Nat.cast_succ] using h)

omit [NeZero n] in
private theorem adj_repo (S : Finset (ZMod n)) (x y : ZMod n) :
    adj S x y =
      (D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Product.skewAdj
        (G := Multiplicative (ZMod n)) {v | v.toAdd ∈ S}
        (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) : ℂ) := by
  classical
  unfold adj D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Product.skewAdj
  simp only [Matrix.of_apply]
  have hp : (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y =
      Multiplicative.ofAdd (y-x) := by
    change -x+y = y-x
    ring
  have hn : (Multiplicative.ofAdd y)⁻¹ * Multiplicative.ofAdd x =
      Multiplicative.ofAdd (x-y) := by
    change -y+x = x-y
    ring
  rw [hp, hn]
  have e (v : ZMod n) : (Multiplicative.ofAdd v).toAdd = v := rfl
  simp only [Set.mem_ofPred_eq, e, Complex.ofReal_sub]
  split_ifs <;> norm_num

private def hermitianAdj (S : Finset (ZMod n)) : Matrix (ZMod n) (ZMod n) ℂ := Complex.I • adj S

private theorem song_walk (S : Finset (ZMod n)) (t : ℝ) :
    NormedSpace.exp ((-((t : ℂ) * Complex.I)) • hermitianAdj S) = walk S t := by
  unfold hermitianAdj walk
  rw [smul_smul]
  congr 2
  rw [neg_mul, mul_assoc, Complex.I_mul_I]
  ring

/-- Connections of the directed triangle. -/
def triangleSteps : Finset (ZMod 3) := {1}
/-- Connections of the directed four-cycle. -/
def fourCycleSteps : Finset (ZMod 4) := {1}
/-- Connections of the directed six-cycle. -/
def sixCycleSteps : Finset (ZMod 6) := {1}

/-- Connections of the oriented eight-vertex Cayley graph. -/
def eightVertexSteps : Finset (ZMod 8) := {1,2,5}

private theorem oriented3 : oriented triangleSteps := by unfold oriented; decide
private theorem oriented4 : oriented fourCycleSteps := by unfold oriented; decide
private theorem oriented6 : oriented sixCycleSteps := by unfold oriented; decide

private theorem oriented8 : oriented eightVertexSteps := by unfold oriented; decide

private def root (n : ℕ) [NeZero n] : ℂ := ZMod.stdAddChar (1 : ZMod n)

private theorem mode_nat (j s : ZMod n) : mode j s = root n ^ (j*s).val := by
  unfold mode root
  rw [← AddChar.map_nsmul_eq_pow, nsmul_one, ZMod.natCast_zmod_val]

private theorem root4 : root 4 = Complex.I := by
  have h := ZMod.stdAddChar_coe (N := 4) 1
  rw [Int.cast_one, Int.cast_one, mul_one] at h
  unfold root
  rw [h, Nat.cast_ofNat, show 2 * (Real.pi : ℂ) * Complex.I / 4 = Real.pi / 2 * Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

private theorem root8_sq : root 8 ^ 2 = Complex.I := by
  rw [root, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have h := ZMod.stdAddChar_coe (N := 8) 2
  rw [show (2 : ℕ) = 2 by rfl]
  simpa only [Nat.cast_ofNat, Int.cast_ofNat,
    show 2 * (Real.pi : ℂ) * Complex.I * 2 / 8 = Real.pi / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I] using h

private theorem root6_formula : root 6 = (1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
  have h := ZMod.stdAddChar_coe (N := 6) 1
  rw [Int.cast_one, Int.cast_one, mul_one] at h
  unfold root
  rw [h, Nat.cast_ofNat, show 2 * (Real.pi : ℂ) * Complex.I / 6 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private theorem root3_sqroot : root 3 = root 6 ^ 2 := by
  have h3 := ZMod.stdAddChar_coe (N := 3) 1
  have h6 := ZMod.stdAddChar_coe (N := 6) 1
  simp only [Int.cast_one, mul_one] at h3 h6
  unfold root
  rw [h3, h6, ← Complex.exp_nat_mul]
  congr 1
  norm_num
  ring

private def freq3 (j : ZMod 3) : ℤ := ![0,1,-1] (ZMod.finEquiv 3 j)
private def freq4 (j : ZMod 4) : ℤ := ![0,1,0,-1] (ZMod.finEquiv 4 j)
private def freq6 (j : ZMod 6) : ℤ := ![0,1,1,0,-1,-1] (ZMod.finEquiv 6 j)
private def freq8 (j : ZMod 8) : ℤ := ![0,1,2,-1,0,1,-2,-1] (ZMod.finEquiv 8 j)

private theorem root6_sq : root 6 ^ 2 = root 6 - 1 := by
  have hs : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [root6_formula]
  have hi : Complex.I ^ 2 = -1 := by simp [pow_two, Complex.I_mul_I]
  linear_combination (Complex.I ^ 2 / 4) * hs + (3 / 4 : ℂ) * hi

private theorem root6_four : root 6 ^ 4 = -root 6 := by
  calc
    root 6 ^ 4 = (root 6 ^ 2)^2 := by ring
    _ = -root 6 := by rw [root6_sq]; linear_combination root6_sq

private theorem root6_five : root 6 ^ 5 = 1 - root 6 := by
  rw [pow_succ, root6_four]
  linear_combination -root6_sq

private theorem root6_diff : root 6 - (1 - root 6) = (Real.sqrt 3 : ℂ) * Complex.I := by
  rw [root6_formula]
  ring

private theorem root8_four : root 8 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, root8_sq, pow_two, Complex.I_mul_I]

private theorem root8_five : root 8 ^ 5 = -root 8 := by rw [pow_succ, root8_four, neg_one_mul]

private theorem root8_six : root 8 ^ 6 = -Complex.I := by
  rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, root8_four, root8_sq, neg_one_mul]

private theorem root8_seven : root 8 ^ 7 = -(root 8 ^ 3) := by
  change root 8 ^ (4 + 3) = _
  rw [pow_add, root8_four, neg_one_mul]

private theorem eig3 (j : ZMod 3) :
    eig triangleSteps j = ((freq3 j : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by
  simp only [eig, triangleSteps, Finset.sum_singleton, mode_nat]
  fin_cases j
  · change (root 3 ^ 0 - root 3 ^ 0) = ((0 : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)
    norm_num [root6_sq, root6_four]
  · change (root 3 ^ 1 - root 3 ^ 2) = ((1 : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)
    rw [← root6_diff]
    simp only [root3_sqroot, ← pow_mul]
    norm_num [root6_sq, root6_four]
    all_goals ring
  · change (root 3 ^ 2 - root 3 ^ 1) = ((-1 : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)
    rw [← root6_diff]
    simp only [root3_sqroot, ← pow_mul]
    norm_num [root6_sq, root6_four]
    all_goals ring

private theorem eig4 (j : ZMod 4) :
    eig fourCycleSteps j = ((freq4 j : ℤ) : ℂ) * (2 * Complex.I) := by
  simp only [eig, fourCycleSteps, Finset.sum_singleton, mode_nat]
  fin_cases j
  · change (root 4 ^ 0 - root 4 ^ 0) = ((0 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root4, pow_succ, Complex.I_mul_I]
  · change (root 4 ^ 1 - root 4 ^ 3) = ((1 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root4, pow_succ, Complex.I_mul_I]
    all_goals ring
  · change (root 4 ^ 2 - root 4 ^ 2) = ((0 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root4, pow_succ, Complex.I_mul_I]
  · change (root 4 ^ 3 - root 4 ^ 1) = ((-1 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root4, pow_succ, Complex.I_mul_I]
    all_goals ring

private theorem eig6 (j : ZMod 6) :
    eig sixCycleSteps j = ((freq6 j : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by
  simp only [eig, sixCycleSteps, Finset.sum_singleton, mode_nat]
  fin_cases j
  · change (root 6 ^ 0 - root 6 ^ 0) = ((0 : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)
    norm_num [root6_sq, root6_four, root6_five]
  · change (root 6 ^ 1 - root 6 ^ 5) = ((1 : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)
    rw [← root6_diff]
    norm_num [root6_sq, root6_four, root6_five]
  · change (root 6 ^ 2 - root 6 ^ 4) = ((1 : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)
    rw [← root6_diff]
    norm_num [root6_sq, root6_four, root6_five]
    all_goals ring
  · change (root 6 ^ 3 - root 6 ^ 3) = ((0 : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)
    norm_num [root6_sq, root6_four, root6_five]
  · change (root 6 ^ 4 - root 6 ^ 2) = ((-1 : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)
    rw [← root6_diff]
    norm_num [root6_sq, root6_four, root6_five]
    all_goals ring
  · change (root 6 ^ 5 - root 6 ^ 1) = ((-1 : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)
    rw [← root6_diff]
    norm_num [root6_sq, root6_four, root6_five]

private theorem eig8 (j : ZMod 8) :
    eig eightVertexSteps j = ((freq8 j : ℤ) : ℂ) * (2 * Complex.I) := by
  have h25 : (2 : ZMod 8) ∉ ({5} : Finset (ZMod 8)) := by decide
  have h125 : (1 : ZMod 8) ∉ ({2,5} : Finset (ZMod 8)) := by decide
  simp only [eig, eightVertexSteps, Finset.sum_insert h125, Finset.sum_insert h25, Finset.sum_singleton, mode_nat]
  fin_cases j
  · change (root 8 ^ 0 - root 8 ^ 0) + ((root 8 ^ 0 - root 8 ^ 0) + ((root 8 ^ 0 - root 8 ^ 0))) = ((0 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root8_sq, root8_four, root8_five, root8_six, root8_seven]
  · change (root 8 ^ 1 - root 8 ^ 7) + ((root 8 ^ 2 - root 8 ^ 6) + ((root 8 ^ 5 - root 8 ^ 3))) = ((1 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root8_sq, root8_four, root8_five, root8_six, root8_seven]
    all_goals ring
  · change (root 8 ^ 2 - root 8 ^ 6) + ((root 8 ^ 4 - root 8 ^ 4) + ((root 8 ^ 2 - root 8 ^ 6))) = ((2 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root8_sq, root8_four, root8_five, root8_six, root8_seven]
    all_goals ring
  · change (root 8 ^ 3 - root 8 ^ 5) + ((root 8 ^ 6 - root 8 ^ 2) + ((root 8 ^ 7 - root 8 ^ 1))) = ((-1 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root8_sq, root8_four, root8_five, root8_six, root8_seven]
    all_goals ring
  · change (root 8 ^ 4 - root 8 ^ 4) + ((root 8 ^ 0 - root 8 ^ 0) + ((root 8 ^ 4 - root 8 ^ 4))) = ((0 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root8_sq, root8_four, root8_five, root8_six, root8_seven]
  · change (root 8 ^ 5 - root 8 ^ 3) + ((root 8 ^ 2 - root 8 ^ 6) + ((root 8 ^ 1 - root 8 ^ 7))) = ((1 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root8_sq, root8_four, root8_five, root8_six, root8_seven]
    all_goals ring
  · change (root 8 ^ 6 - root 8 ^ 2) + ((root 8 ^ 4 - root 8 ^ 4) + ((root 8 ^ 6 - root 8 ^ 2))) = ((-2 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root8_sq, root8_four, root8_five, root8_six, root8_seven]
    all_goals ring
  · change (root 8 ^ 7 - root 8 ^ 1) + ((root 8 ^ 6 - root 8 ^ 2) + ((root 8 ^ 3 - root 8 ^ 5))) = ((-1 : ℤ) : ℂ) * (2 * Complex.I)
    norm_num [root8_sq, root8_four, root8_five, root8_six, root8_seven]
    all_goals ring

private theorem real_phase_one (u : ℝ) :
    Complex.exp ((u : ℂ) * Complex.I) = 1 ↔ grid (2 * Real.pi) u := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,e⟩
    use k
    simpa [Complex.mul_im, mul_assoc] using congrArg Complex.im e
  · rintro ⟨k,rfl⟩
    use k
    push_cast
    ring

private theorem phase_grid (b t : ℝ) (h : ℕ) (hb : b ≠ 0) (hh : h ≠ 0)
    (e : Complex.exp ((t : ℂ) * ((b : ℂ) * Complex.I)) ^ h = 1) :
    grid (2 * Real.pi / ((h : ℝ) * b)) t := by
  rw [← Complex.exp_nat_mul, show (h : ℂ) * ((t : ℂ) * ((b : ℂ) * Complex.I)) =
    (((h : ℝ) * b * t : ℝ) : ℂ) * Complex.I by push_cast; ring, real_phase_one] at e
  obtain ⟨k,hk⟩ := e
  use k
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  field_simp
  linear_combination hk

private theorem calibrated_shift (S : Finset (ZMod n)) (f : ZMod n → ℤ) (b : ℝ) (hb : b ≠ 0)
    (he : ∀ j, eig S j = (f j : ℂ) * ((b : ℂ) * Complex.I)) (g : ZMod n) (q : ℤ)
    (hc : ∀ j, ((q * f j : ℤ) : ZMod n) = j * g) :
    walk S ((2 * Real.pi * (q : ℝ)) / ((n : ℝ) * b)) = shift g := by
  apply (walk_shift_iff _ _ _).mpr
  intro j
  rw [he, mode, ← hc, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  field_simp

private theorem mode_multiple (j g : ZMod n) (k : ℤ) :
    mode j ((k : ZMod n) * g) = mode j g ^ k := by
  unfold mode
  rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_left_comm]

private theorem walk_integer_time {S : Finset (ZMod n)} {a : ℝ} {g : ZMod n}
    (h : walk S a = shift g) (k : ℤ) :
    walk S ((k : ℝ) * a) = shift ((k : ZMod n) * g) := by
  apply (walk_shift_iff _ _ _).mpr
  intro j
  rw [mode_multiple, ← (walk_shift_iff _ _ _).mp h j, ← Complex.exp_int_mul]
  push_cast
  rw [mul_assoc]

omit [NeZero n] in
private theorem shift_injective : Function.Injective (shift : ZMod n → Matrix (ZMod n) (ZMod n) ℂ) := by
  intro x y h
  have e := congrArg (fun A : Matrix (ZMod n) (ZMod n) ℂ => A 0 x) h
  by_contra hne
  simp [shift, Ne.symm hne] at e

private theorem exact_transfer {S : Finset (ZMod n)} {a : ℝ} {g : ZMod n}
    (h : walk S a = shift g) (detect : ∀ t s, walk S t = shift s → grid a t)
    (t : ℝ) (x y : ZMod n) (c : ℂ) :
    transfer S t x y c ↔ c = 1 ∧ ∃ k : ℤ, t = (k : ℝ) * a ∧ y = x - (k : ZMod n) * g := by
  rw [transfer_iff]
  constructor
  · rintro ⟨hc,hs⟩
    obtain ⟨k,rfl⟩ := detect t (x-y) hs
    have e := shift_injective (hs.symm.trans (walk_integer_time h k))
    exact ⟨hc,k,rfl,by linear_combination -e⟩
  · rintro ⟨rfl,k,rfl,rfl⟩
    refine ⟨rfl, (walk_integer_time h k).trans (congrArg shift ?_)⟩
    ring

private theorem exact_return {S : Finset (ZMod n)} {a : ℝ} {g : ZMod n} {h : ℕ}
    (base : walk S a = shift g) (detect : ∀ t s, walk S t = shift s → grid a t)
    (ord : ∀ k : ℤ, (k : ZMod n) * g = 0 ↔ (h : ℤ) ∣ k)
    (t : ℝ) (x : ZMod n) :
    transfer S t x x 1 ↔ grid ((h : ℝ) * a) t := by
  rw [exact_transfer base detect]
  have hret (k : ℤ) : x = x - (k : ZMod n) * g ↔ (h : ℤ) ∣ k := by
    rw [eq_sub_iff_add_eq, add_eq_left, ord]
  simp only [true_and, hret]
  constructor
  · rintro ⟨k,rfl,ℓ,rfl⟩
    exact ⟨ℓ, by push_cast; ring⟩
  · rintro ⟨ℓ,rfl⟩
    exact ⟨(h : ℤ) * ℓ, by push_cast; ring, dvd_mul_right _ _⟩

private theorem grid_minimum {T : ℝ} (h : 0 < T) : IsLeast {t : ℝ | 0 < t ∧ grid T t} T := by
  refine ⟨⟨h,1,by simp⟩, ?_⟩
  rintro t ⟨ht,k,rfl⟩
  have hkR : 0 < (k : ℝ) := pos_of_mul_pos_left ht h.le
  have hk : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hkR
    omega
  simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ k by exact_mod_cast hk) h.le

private theorem mode_one_iff (j s : ZMod n) : mode j s = 1 ↔ j*s = 0 := by
  unfold mode
  rw [← (ZMod.stdAddChar (N := n)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff]

private theorem mode_pow_of_kills (s : ZMod n) {h : ℕ} (hs : (h : ZMod n) * s = 0) :
    mode 1 s ^ h = 1 := by
  simp only [mode, one_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hs, AddChar.map_zero_eq_one]

/-- Spacing of the transfer times for the directed triangle. -/
def step3 : ℝ := 2 * Real.pi / (3 * Real.sqrt 3)
/-- Spacing of the transfer times for the directed four-cycle. -/
def step4 : ℝ := Real.pi / 2
/-- Spacing of the transfer times for the directed six-cycle. -/
def step6 : ℝ := 2 * Real.pi / Real.sqrt 3

/-- Spacing of the transfer times for the oriented eight-vertex Cayley graph. -/
def step8 : ℝ := Real.pi / 4

private theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

private theorem base3 : walk triangleSteps step3 = shift 1 := by
  have h := calibrated_shift triangleSteps freq3 (Real.sqrt 3) sqrt3_pos.ne' eig3 1 1
    (by intro j; fin_cases j <;> decide)
  simpa [step3] using h

private theorem base4 : walk fourCycleSteps step4 = shift 2 := by
  have h := calibrated_shift fourCycleSteps freq4 2 (by norm_num) (by simpa using eig4) 2 2
    (by intro j; fin_cases j <;> decide)
  have e : 2 * Real.pi * (2 : ℝ) / (4 * 2) = step4 := by unfold step4; ring
  simpa [e] using h

private theorem base6 : walk sixCycleSteps step6 = shift 0 := by
  have h := calibrated_shift sixCycleSteps freq6 (Real.sqrt 3) sqrt3_pos.ne' eig6 0 6
    (by intro j; fin_cases j <;> decide)
  have e : 2 * Real.pi * (6 : ℝ) / (6 * Real.sqrt 3) = step6 := by
    unfold step6
    field_simp
  simpa [e] using h

private theorem base8 : walk eightVertexSteps step8 = shift 2 := by
  have h := calibrated_shift eightVertexSteps freq8 2 (by norm_num) (by simpa using eig8) 2 2
    (by intro j; fin_cases j <;> decide)
  have e : 2 * Real.pi * (2 : ℝ) / (8 * 2) = step8 := by unfold step8; ring
  simpa [e] using h

private theorem detect3 (t : ℝ) (s : ZMod 3) (h : walk triangleSteps t =
    shift s) : grid step3 t := by
  have e := (walk_shift_iff _ _ _).mp h
  have hh := e 1
  rw [eig3, show freq3 1 = 1 by decide, Int.cast_one, one_mul] at hh
  have hp := mode_pow_of_kills s (h := 3) (by rw [ZMod.natCast_self, zero_mul])
  rw [← hh] at hp
  simpa [step3] using phase_grid (Real.sqrt 3) t 3 sqrt3_pos.ne' (by decide) hp

private theorem detect4 (t : ℝ) (s : ZMod 4) (h : walk fourCycleSteps t =
    shift s) : grid step4 t := by
  have e := (walk_shift_iff _ _ _).mp h
  have hs := e 2
  rw [eig4, show freq4 2 = 0 by decide, Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero] at hs
  have hp := mode_pow_of_kills s (h := 2) ((mode_one_iff _ _).mp hs.symm)
  rw [← e 1, eig4, show freq4 1 = 1 by decide, Int.cast_one, one_mul] at hp
  have htime : 2 * Real.pi / ((2 : ℕ) * (2 : ℝ)) = step4 := by
    unfold step4
    push_cast
    ring
  rw [← htime]
  exact phase_grid 2 t 2 (by norm_num) (by decide) hp

private theorem detect6 (t : ℝ) (s : ZMod 6) (h : walk sixCycleSteps t =
    shift s) : grid step6 t := by
  have e := (walk_shift_iff _ _ _).mp h
  have h1 := e 1
  have h2 := e 2
  rw [eig6, show freq6 1 = 1 by decide, Int.cast_one, one_mul] at h1
  rw [eig6, show freq6 2 = 1 by decide, Int.cast_one, one_mul] at h2
  have hs := ZMod.injective_stdAddChar (h1.symm.trans h2)
  have hs0 : s = 0 := by
    change 1*s = 2*s at hs
    linear_combination -hs
  rw [hs0, mode_zero_vertex] at h1
  simpa [step6] using phase_grid (Real.sqrt 3) t 1 sqrt3_pos.ne' (by decide) (by simpa using h1)

private theorem detect8 (t : ℝ) (s : ZMod 8) (h : walk eightVertexSteps t =
    shift s) : grid step8 t := by
  have e := (walk_shift_iff _ _ _).mp h
  have hs := e 4
  rw [eig8, show freq8 4 = 0 by decide, Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero] at hs
  have hp := mode_pow_of_kills s (h := 4) ((mode_one_iff _ _).mp hs.symm)
  rw [← e 1, eig8, show freq8 1 = 1 by decide, Int.cast_one, one_mul] at hp
  have htime : 2 * Real.pi / ((4 : ℕ) * (2 : ℝ)) = step8 := by
    unfold step8
    push_cast
    ring
  rw [← htime]
  exact phase_grid 2 t 4 (by norm_num) (by decide) hp

omit [NeZero n] in
private theorem shift_zero : shift (0 : ZMod n) = 1 := by
  ext x y
  simp [shift, Matrix.one_apply]

private theorem period_iff_return (S : Finset (ZMod n)) (t : ℝ) (x : ZMod n) :
    walk S t = 1 ↔ transfer S t x x 1 := by
  rw [transfer_iff, sub_self, shift_zero]
  simp

/-- A specification of all transfer columns, together with global and vertex periods. -/
private structure Witness (S : Finset (ZMod n)) (h : ℕ) (a T : ℝ) (g : ZMod n) : Prop where
  orientation : oriented S
  connected : (underlying S orientation).Connected
  period_mul_step : T = (h : ℝ) * a
  transfers : ∀ t x y c, transfer S t x y c ↔
    c = 1 ∧ ∃ k : ℤ, t = (k : ℝ) * a ∧ y = x - (k : ZMod n) * g
  minimum : IsLeast {t : ℝ | 0 < t ∧ walk S t = 1} T
  minimum_at_vertex : ∀ x, IsLeast {t : ℝ | 0 < t ∧ transfer S t x x 1} T

private theorem assemble {S : Finset (ZMod n)} {h : ℕ} {a T : ℝ} {g : ZMod n}
    (hs : oriented S) (h1 : 1 ∈ S) (hT : T = (h : ℝ) * a) (hp : 0 < T)
    (base : walk S a = shift g) (detect : ∀ t s, walk S t = shift s → grid a t)
    (ord : ∀ k : ℤ, (k : ZMod n) * g = 0 ↔ (h : ℤ) ∣ k) :
    Witness S h a T g := by
  have hret (t : ℝ) (x : ZMod n) : transfer S t x x 1 ↔ grid T t := by
    rw [hT]
    exact exact_return base detect ord t x
  have hg (t : ℝ) : walk S t = 1 ↔ grid T t :=
    (period_iff_return S t 0).trans (hret t 0)
  exact ⟨hs, graph_connected S hs h1, hT, exact_transfer base detect,
    by simpa only [hg] using grid_minimum hp,
    fun x => by simpa only [hret] using grid_minimum hp⟩

private theorem witness3 : Witness triangleSteps 3 step3 (2 * Real.pi / Real.sqrt 3) 1 := by
  refine assemble oriented3 (by decide) ?_ (by positivity) base3 detect3 ?_
  · unfold step3
    ring
  · intro k
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd k 3

private theorem witness4 : Witness fourCycleSteps 2 step4 Real.pi 2 := by
  refine assemble oriented4 (by decide) ?_ Real.pi_pos base4 detect4 ?_
  · unfold step4
    ring
  · intro k
    rw [show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by decide, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega

private theorem witness6 : Witness sixCycleSteps 1 step6 (2 * Real.pi / Real.sqrt 3) 0 := by
  refine assemble oriented6 (by decide) ?_ (by positivity) base6 detect6 ?_
  · simp [step6]
  · simp

private theorem witness8 : Witness eightVertexSteps 4 step8 Real.pi 2 := by
  refine assemble oriented8 (by decide) ?_ Real.pi_pos base8 detect8 ?_
  · unfold step8
    ring
  · intro k
    rw [show (2 : ZMod 8) = ((2 : ℤ) : ZMod 8) by decide, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega

/-- The complete set of normalized times before reduction modulo one. -/
private theorem normalized {S : Finset (ZMod n)} {h : ℕ} {a T : ℝ} {g : ZMod n}
    (w : Witness S h a T g) (hh : h ≠ 0) (hT : 0 < T) (t : ℝ) (x : ZMod n) :
    (∃ y c, transfer S t x y c) ↔ ∃ k : ℤ, t / T = (k : ℝ) / h := by
  have hn : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  rw [w.period_mul_step] at hT
  have ha : a ≠ 0 := fun hk => by simp [hk] at hT
  constructor
  · rintro ⟨y,c,e⟩
    obtain ⟨-,k,rfl,-⟩ := (w.transfers _ _ _ _).mp e
    use k
    rw [w.period_mul_step]
    field_simp
  · rintro ⟨k,e⟩
    use x - (k : ZMod n) * g, 1
    refine (w.transfers _ _ _ _).mpr ⟨rfl,k,?_,rfl⟩
    rw [w.period_mul_step] at e
    field_simp at e
    simpa [mul_comm] using e

open D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Product
open SongQuestion4 (Realizes TimeCircle)

/-- The unweighted connection set on the multiplicative presentation of a cyclic group. -/
def connections (S : Finset (ZMod n)) : Set (Multiplicative (ZMod n)) :=
  {v | v.toAdd ∈ S}

omit [NeZero n] in
private theorem oriented_connections {S : Finset (ZMod n)} (hs : oriented S) :
    Oriented (connections S) := by
  intro s hs'
  exact hs s.toAdd hs'

omit [NeZero n] in
private theorem connected_connections {S : Finset (ZMod n)} (hs : oriented S)
    (hc : (underlying S hs).Connected) :
    (underlyingGraph (connections S) (oriented_connections hs)).Connected := by
  have he : underlyingGraph (connections S) (oriented_connections hs) =
      underlying S hs := by
    ext x y
    change (-x.toAdd + y.toAdd ∈ S ∨ -y.toAdd + x.toAdd ∈ S) ↔
      (y.toAdd - x.toAdd ∈ S ∨ x.toAdd - y.toAdd ∈ S)
    simp [sub_eq_add_neg, add_comm]
  rw [he]
  exact hc

omit [NeZero n] in
private theorem hermitian_bridge (S : Finset (ZMod n)) (x y : ZMod n) :
    SongQuestion4.hermitianAdj (connections S) (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd y) = hermitianAdj S x y := by
  simp only [SongQuestion4.hermitianAdj, hermitianAdj, Matrix.smul_apply, Matrix.map_apply]
  rw [adj_repo]
  rfl

open scoped Norms.Operator in
private theorem walk_bridge (S : Finset (ZMod n)) (t : ℝ) (x y : ZMod n) :
    SongQuestion4.songWalk (connections S) t (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd y) = walk S t x y := by
  let e : Multiplicative (ZMod n) ≃ ZMod n := Multiplicative.toAdd
  let F := Matrix.reindexAlgEquiv ℂ ℂ e
  have hcont : Continuous F :=
    continuous_matrix fun i j => continuous_apply_apply (e.symm i) (e.symm j)
  have hH : F (SongQuestion4.hermitianAdj (connections S)) = hermitianAdj S := by
    ext i j
    exact hermitian_bridge S i j
  have hw : F (SongQuestion4.songWalk (connections S) t) = walk S t := by
    unfold SongQuestion4.songWalk
    have hexp := NormedSpace.map_exp F.toRingHom hcont
      ((-Complex.I * (t : ℂ)) • SongQuestion4.hermitianAdj (connections S))
    change F (exp ((-Complex.I * (t : ℂ)) • SongQuestion4.hermitianAdj (connections S))) =
      exp (F ((-Complex.I * (t : ℂ)) • SongQuestion4.hermitianAdj (connections S))) at hexp
    rw [hexp, map_smul, hH]
    rw [show -Complex.I * (t : ℂ) = -((t : ℂ) * Complex.I) by ring]
    exact song_walk S t
  exact congrFun (congrFun hw x) y

private theorem column_bridge (S : Finset (ZMod n)) (t : ℝ) (x y : ZMod n) (c : ℂ) :
    SongQuestion4.songWalk (connections S) t *ᵥ Pi.single (Multiplicative.ofAdd x) 1 =
        Pi.single (Multiplicative.ofAdd y) c ↔
      transfer S t x y c := by
  unfold transfer
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  have he (z : ZMod n) :
      (Pi.single (Multiplicative.ofAdd y) c : Multiplicative (ZMod n) → ℂ)
        (Multiplicative.ofAdd z) = (c • Pi.single y 1) z := by
    by_cases hz : z = y
    · subst z
      rw [Pi.single_eq_same]
      simp
    · have hn : Multiplicative.ofAdd z ≠ Multiplicative.ofAdd y :=
        fun e => hz (Multiplicative.ofAdd.injective e)
      rw [Pi.single_eq_of_ne hn]
      simp [Pi.single_eq_of_ne hz]
  constructor
  · intro h
    funext z
    have hz := congrFun h (Multiplicative.ofAdd z)
    exact (walk_bridge S t z x).symm.trans (hz.trans (he z))
  · intro h
    funext z
    have hz := congrFun h z.toAdd
    exact (walk_bridge S t z.toAdd x).trans (hz.trans (he z.toAdd).symm)

private theorem exact_song_column {S : Finset (ZMod n)} {h : ℕ} {a T : ℝ} {g : ZMod n}
    (w : Witness S h a T g) (t : ℝ) (x y : ZMod n) (c : ℂ) :
    SongQuestion4.songWalk (connections S) t *ᵥ Pi.single (Multiplicative.ofAdd x) 1 =
        Pi.single (Multiplicative.ofAdd y) c ↔
      c = 1 ∧ ∃ k : ℤ, t = (k : ℝ) * a ∧ y = x - (k : ZMod n) * g :=
  (column_bridge S t x y c).trans (w.transfers t x y c)

private theorem song_transfers_iff {S : Finset (ZMod n)} {h : ℕ} {a T : ℝ} {g : ZMod n}
    (w : Witness S h a T g) (t : ℝ) (x y : ZMod n) :
    SongQuestion4.SongTransfers (connections S) t (Multiplicative.ofAdd x)
        (Multiplicative.ofAdd y) ↔ transfer S t x y 1 := by
  constructor
  · rintro ⟨c, _, hc⟩
    obtain ⟨rfl, _⟩ := (exact_song_column w t x y c).mp hc
    exact (column_bridge S t x y 1).mp hc
  · intro hc
    exact ⟨1, norm_one, (column_bridge S t x y 1).mpr hc⟩

private theorem song_minimum {S : Finset (ZMod n)} {h : ℕ} {a T : ℝ} {g : ZMod n}
    (w : Witness S h a T g) (x : ZMod n) :
    IsLeast {t : ℝ | 0 < t ∧ SongQuestion4.SongTransfers (connections S) t
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd x)} T := by
  simpa only [song_transfers_iff w] using w.minimum_at_vertex x

private theorem normalized_grid {S : Finset (ZMod n)} {h : ℕ} {a T : ℝ} {g : ZMod n}
    (w : Witness S h a T g) (hh : h ≠ 0) (x : ZMod n) :
    (SongQuestion4.grid h : Set TimeCircle) =
      {r | ∃ t : ℝ, (∃ v : Multiplicative (ZMod n), SongQuestion4.SongTransfers
        (connections S) t (Multiplicative.ofAdd x) v) ∧ ((t / T : ℝ) : TimeCircle) = r} := by
  have hp : 0 < T := w.minimum.1.1
  have hex (t : ℝ) :
      (∃ v : Multiplicative (ZMod n), SongQuestion4.SongTransfers (connections S) t
        (Multiplicative.ofAdd x) v) ↔ ∃ k : ℤ, t / T = (k : ℝ) / h := by
    rw [← normalized w hh hp t x]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v.toAdd, 1, (song_transfers_iff w t x v.toAdd).mp hv⟩
    · rintro ⟨v, c, hc⟩
      obtain ⟨rfl, _⟩ := (w.transfers t x v c).mp hc
      exact ⟨Multiplicative.ofAdd v, (song_transfers_iff w t x v).mpr hc⟩
  ext r
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hex]
  change r ∈ AddSubgroup.zmultiples (((1 : ℝ) / h : ℝ) : TimeCircle) ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨((k : ℝ) / h) * T, ⟨k, by field_simp⟩, ?_⟩
    rw [mul_div_cancel_right₀ _ hp.ne', ← hk, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]
  · rintro ⟨t, ⟨k, hk⟩, hr⟩
    refine ⟨k, ?_⟩
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div, ← hk, hr]

/-- The cyclic Fourier mode supplies an actual supported eigenvalue of H at the identity. -/
private theorem mode_support (S : Finset (ZMod n)) (j : ZMod n) (θ : ℝ)
    (he : Complex.I * eig S j = (θ : ℂ)) :
    θ ∈ SongQuestion4.eigenvalueSupport (connections S) (Multiplicative.ofAdd 0) := by
  let v : Multiplicative (ZMod n) → ℂ := fun x => mode j x.toAdd
  refine ⟨v, ?_, ?_⟩
  · have hm : hermitianAdj S *ᵥ mode j = (θ : ℂ) • mode j := by
      rw [hermitianAdj, Matrix.smul_mulVec, adj_mode, smul_smul, he]
    funext x
    have hv := congrFun hm x.toAdd
    change (∑ y : Multiplicative (ZMod n), _ * v y) = _
    rw [← (Multiplicative.ofAdd : ZMod n ≃ Multiplicative (ZMod n)).sum_comp]
    change (∑ y : ZMod n, SongQuestion4.hermitianAdj (connections S)
      (Multiplicative.ofAdd x.toAdd) (Multiplicative.ofAdd y) * mode j y) =
        (θ : ℂ) * mode j x.toAdd
    simp only [hermitian_bridge]
    exact hv
  · change mode j 0 ≠ 0
    rw [mode_zero_vertex]
    exact one_ne_zero

private theorem nonstationary_support (S : Finset (ZMod n)) (b : ℝ) (hb : b ≠ 0)
    (he : eig S 1 = (b : ℂ) * Complex.I) :
    SongQuestion4.Nonstationary (connections S) (Multiplicative.ofAdd 0) := by
  refine ⟨0, mode_support S 0 0 (by simp [eig, mode]),
    -b, mode_support S 1 (-b) ?_, ?_⟩
  · rw [he, ← mul_assoc, mul_comm Complex.I (b : ℂ), mul_assoc, Complex.I_mul_I]
    simp
  · simpa using hb

/-- All existential normalized transfer times, at the actual least period. -/
private theorem realizes_witness {S : Finset (ZMod n)} {h : ℕ} {a T : ℝ} {g : ZMod n}
    (w : Witness S h a T g) (hh : h ≠ 0)
    (hs : SongQuestion4.Nonstationary (connections S) (Multiplicative.ofAdd 0)) :
    Realizes (connections S) (Multiplicative.ofAdd 0) T (SongQuestion4.grid h : Set TimeCircle) :=
  ⟨⟨oriented_connections w.orientation, connected_connections w.orientation w.connected⟩,
    hs, song_minimum w 0, normalized_grid w hh 0⟩

open scoped Norms.Operator in
/-- The exact normalized grid and transfer columns for one cyclic witness. -/
structure CyclicRealization (S : Finset (ZMod n)) (h : ℕ) (a T : ℝ)
    (g : ZMod n) : Prop where
  realizes : Realizes (connections S) (Multiplicative.ofAdd 0) T
    (SongQuestion4.grid h : Set TimeCircle)
  forward_transfer : ∀ (t : ℝ) (x y : ZMod n) (c : ℂ),
    SongQuestion4.songWalk (connections S) t *ᵥ Pi.single (Multiplicative.ofAdd x) 1 =
      Pi.single (Multiplicative.ofAdd y) c ↔
        c = 1 ∧ ∃ k : ℤ, t = (k : ℝ) * a ∧ y = x - (k : ZMod n) * g
  inverse_transfer : ∀ (t : ℝ) (x y : ZMod n) (c : ℂ),
    exp ((Complex.I * (t : ℂ)) • SongQuestion4.hermitianAdj (connections S)) *ᵥ
      Pi.single (Multiplicative.ofAdd x) 1 = Pi.single (Multiplicative.ofAdd y) c ↔
        c = 1 ∧ ∃ k : ℤ, t = (k : ℝ) * a ∧ y = x + (k : ZMod n) * g

open scoped Norms.Operator in
private theorem exact_inverse_column {S : Finset (ZMod n)} {h : ℕ}
    {a T : ℝ} {g : ZMod n} (w : Witness S h a T g) (t : ℝ) (x y : ZMod n) (c : ℂ) :
    exp ((Complex.I * (t : ℂ)) • SongQuestion4.hermitianAdj (connections S)) *ᵥ
      Pi.single (Multiplicative.ofAdd x) 1 = Pi.single (Multiplicative.ofAdd y) c ↔
        c = 1 ∧ ∃ k : ℤ, t = (k : ℝ) * a ∧ y = x + (k : ZMod n) * g := by
  rw [SongQuestion4.positiveSignWalk_eq_songWalk_neg, exact_song_column w]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k, ht, hy⟩
    refine ⟨-k, ?_, ?_⟩
    · push_cast
      linear_combination -ht
    · push_cast
      linear_combination hy
  · rintro ⟨k, ht, hy⟩
    refine ⟨-k, ?_, ?_⟩
    · push_cast
      linear_combination -ht
    · push_cast
      linear_combination hy

private theorem cyclic_realization {S : Finset (ZMod n)} {h : ℕ} {a T : ℝ} {g : ZMod n}
    (w : Witness S h a T g) (hh : h ≠ 0)
    (hs : SongQuestion4.Nonstationary (connections S) (Multiplicative.ofAdd 0)) :
    CyclicRealization S h a T g :=
  ⟨realizes_witness w hh hs, exact_song_column w, exact_inverse_column w⟩

/-- The directed six-cycle realizes the singleton grid. -/
theorem realizes_one : CyclicRealization sixCycleSteps 1 step6 (2 * Real.pi / Real.sqrt 3) 0 :=
  cyclic_realization witness6 (by decide) (nonstationary_support sixCycleSteps (Real.sqrt 3)
    sqrt3_pos.ne' (by rw [eig6, show freq6 1 = 1 by decide]; simp))

/-- The directed four-cycle realizes the two-point grid. -/
theorem realizes_two : CyclicRealization fourCycleSteps 2 step4 Real.pi 2 :=
  cyclic_realization witness4 (by decide) (nonstationary_support fourCycleSteps 2
    (by norm_num) (by rw [eig4, show freq4 1 = 1 by decide]; norm_num))

/-- The directed triangle realizes the three-point grid. -/
theorem realizes_three : CyclicRealization triangleSteps 3 step3 (2 * Real.pi / Real.sqrt 3) 1 :=
  cyclic_realization witness3 (by decide) (nonstationary_support triangleSteps (Real.sqrt 3)
    sqrt3_pos.ne' (by rw [eig3, show freq3 1 = 1 by decide]; simp))

/-- The eight-vertex Cayley graph with steps 1, 2 and 5 realizes the four-point grid. -/
theorem realizes_four : CyclicRealization eightVertexSteps 4 step8 Real.pi 2 :=
  cyclic_realization witness8 (by decide) (nonstationary_support eightVertexSteps 2
    (by norm_num) (by rw [eig8, show freq8 1 = 1 by decide]; norm_num))

end D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSmall
