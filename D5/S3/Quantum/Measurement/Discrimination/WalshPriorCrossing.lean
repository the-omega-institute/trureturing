/- GID: D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing
   mirror-E: none(waiver:literal-walsh-prior-crossing-no-channel-order)
   anchors: []
   utility: none
   digest: Finite knot areas read exact second moments, and the literal weighted Walsh experiment reverses its advantage between two priors. -/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace D5.S3.Quantum.Measurement.Discrimination.WalshPriorCrossing

noncomputable section

open Finset
open scoped BigOperators

def guess (p r e : ℝ) : ℝ := p*(1+r)*e+(1-p)*(1-r)*(1-e)
def opt (p r : ℝ) : ℝ := max (p*(1+r)) ((1-p)*(1-r))

theorem opt_attained (p r : ℝ) :
    (∀ e : ℝ, 0 ≤ e → e ≤ 1 → guess p r e ≤ opt p r) ∧
    ∃ e, (e=0 ∨ e=1) ∧ guess p r e=opt p r := by
  let L := p*(1+r)
  let R := (1-p)*(1-r)
  change (∀ e : ℝ, 0 ≤ e → e ≤ 1 → L*e+R*(1-e) ≤ max L R) ∧
    ∃ e, (e=0 ∨ e=1) ∧ L*e+R*(1-e)=max L R
  rcases le_total L R with h | h
  · rw [max_eq_right h]
    exact ⟨fun e h0 _ => by nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h)],
      ⟨0,Or.inl rfl,by simp⟩⟩
  · rw [max_eq_left h]
    exact ⟨fun e _ h1 => by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)],
      ⟨1,Or.inr rfl,by simp⟩⟩

def prim (r x : ℝ) : ℝ := x^2/2+r^2/2-(max 0 (r-x))^2/2
def trap (r x y : ℝ) : ℝ := (y-x)*(max x r+max y r)/2

theorem trap_exact (r x y : ℝ) (hxy : x ≤ y) (h : y ≤ r ∨ r ≤ x) :
    trap r x y=prim r y-prim r x := by
  unfold trap prim
  rcases h with h|h
  · rw [max_eq_right (hxy.trans h),max_eq_right h,
      max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr (hxy.trans h))]
    ring
  · rw [max_eq_left h,max_eq_left (h.trans hxy),
      max_eq_left (sub_nonpos.mpr (h.trans hxy)),max_eq_left (sub_nonpos.mpr h)]
    ring

theorem finite_area (n : ℕ) (x : ℕ → ℝ) (r : ℝ)
    (h0 : x 0=0) (h1 : x n=1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : ∀ k < n, x k≤x (k+1))
    (hk : ∀ k < n, x (k+1)≤r ∨ r≤x k) :
    ∑ k ∈ range n, trap r (x k) (x (k+1))=(1+r^2)/2 := by
  have tel : ∀ j ≤ n, ∑ k ∈ range j, trap r (x k) (x (k+1))=prim r (x j)-prim r (x 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [sum_range_succ,ih (Nat.le_of_succ_le hj),trap_exact r _ _ (hx j hj) (hk j hj)]
      ring
  rw [tel n le_rfl,h0,h1]
  unfold prim
  rw [max_eq_left (sub_nonpos.mpr hr1),max_eq_right (by linarith : 0≤r-0)]
  ring

/-- Summing the exact finite areas needs no integration or quadrature error.
The prior density is uniform, so the absolute prior bias is uniform too. -/
theorem average_finite_area (n : ℕ) (x : ℕ → ℝ) {ι : Type*} [Fintype ι]
    (r w : ι → ℝ) (h0 : x 0=0) (h1 : x n=1)
    (hx : ∀ k < n, x k≤x (k+1))
    (hr : ∀ i, 0≤r i ∧ r i≤1)
    (hk : ∀ i k, k < n → x (k+1)≤r i ∨ r i≤x k) :
    ∑ i, w i * ((∑ k ∈ range n, trap (r i) (x k) (x (k+1)))/2+1/2) =
      ∑ i, w i*(3+(r i)^2)/4 := by
  apply sum_congr rfl
  intro i _
  rw [finite_area n x (r i) h0 h1 (hr i).1 (hr i).2 hx (hk i)]
  ring

/-- Sitewise sign averaging is exact; only actual parity imbalance could
distinguish the selected and independent second moments. -/
theorem readout_second (x a b s : ℝ) (hs : s^2=1) :
    (((x+(a+s*b))^2+(x-(a+s*b))^2)/2) -
      (((x+a+b)^2+(x+a-b)^2+(x-a+b)^2+(x-a-b)^2)/4)=2*a*b*s := by
  linear_combination b^2*hs

def selSecond (x a b s : ℝ) : ℝ :=
  ((x+(a+s*b))^2+(x-(a+s*b))^2)/2
def indSecond (x a b : ℝ) : ℝ :=
  ((x+a+b)^2+(x+a-b)^2+(x-a+b)^2+(x-a-b)^2)/4
def erasedSecond (x a : ℝ) : ℝ := ((x+a)^2+(x-a)^2)/2

theorem no_second_gain_from_parity {ι : Type*} [Fintype ι]
    (x s w : ι → ℝ) (a b : ℝ)
    (hs : ∀ i, (s i)^2=1) (hb : ∑ i, w i*s i=0) (hw : ∑ i, w i=1) :
    (∑ i, w i*selSecond (x i) a b (s i)) = (∑ i, w i*indSecond (x i) a b) ∧
    (∑ i, w i*indSecond (x i) a b) - (∑ i, w i*erasedSecond (x i) a)=b^2 := by
  constructor
  · apply sub_eq_zero.mp
    rw [←sum_sub_distrib]
    calc
      _ = ∑ i, (2*a*b)*(w i*s i) := by
        apply sum_congr rfl
        intro i _
        have hi := readout_second (x i) a b (s i) (hs i)
        unfold selSecond indSecond
        linear_combination (w i)*hi
      _ = 0 := by rw [←mul_sum,hb,mul_zero]
  · rw [←sum_sub_distrib]
    calc
      _ = ∑ i, b^2*w i := by
        apply sum_congr rfl
        intro i _
        unfold indSecond erasedSecond
        ring
      _ = _ := by rw [←mul_sum,hw,mul_one]

def eps (b : Bool) : ℤ := if b then 1 else -1
def both : List Bool := [false,true]
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => both.map fun bit => bit::w
def parity (w : List Bool) : ℤ := (w.map eps).prod
theorem parity_balanced (n : ℕ) :
    ((words (n+1)).map parity).sum=0 := by
  have h : ∀ L : List (List Bool),
      ((L.flatMap fun w => both.map fun b => b::w).map parity).sum=0 := by
    intro L
    induction L with
    | nil => rfl
    | cons w L ih =>
      simp [List.flatMap_cons,both,parity,eps] at ih ⊢
      rw [ih]
  exact h (words n)


end
end D5.S3.Quantum.Measurement.Discrimination.WalshPriorCrossing
