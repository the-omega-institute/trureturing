import NativeSlotCrossFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace NativeSlotArcTransport
open NativeSlotLocalGap NativeSlotCrossFrame Real Filter
open scoped Topology
noncomputable section

def arc (t : ℝ) : H := ⟨cos t,sin t,0,0⟩
theorem unit (t : ℝ) : dot (arc t) (arc t) = 1 := by
  simp [dot,arc,← pow_two,cos_sq_add_sin_sq]

def walk (h : ℝ) (z : H) : ℕ → Fin 8 → Fin 8 → ℝ
  | 0 => NativeSlotFrame.read (arc 0) z
  | n+1 => applyP (arc ((n+1:ℕ)*h)) (walk h z n)

theorem transport (h : ℝ) (z : H) (n : ℕ) (i j : Fin 8) :
    walk h z n i j = cos h ^ n * NativeSlotFrame.read (arc (n*h)) z i j := by
  induction n generalizing i j with
  | zero => simp [walk]
  | succ n ih =>
    let x := arc ((n+1:ℕ)*h)
    have p : 0 < dot x x := by unfold x; rw [unit]; norm_num
    have e : dot x (arc (n*h)) = cos h := by
      unfold x
      simp only [dot,arc,mul_zero,add_zero,← cos_sub]
      congr 1
      push_cast
      ring
    have v := transfer x (arc (n*h)) z p i j
    rw [e,show dot x x = 1 from unit _,div_one] at v
    rw [walk,pow_succ,mul_assoc,← v]
    unfold applyP
    simp only [Finset.mul_sum,ih]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold x
    ring


theorem loss (h : ℝ) (n : ℕ) : |cos h ^ n - 1| ≤ n*(h^2/2) := by
  have a : |cos h - 1| ≤ h^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one h))]
    linarith [one_sub_sq_div_two_le_cos (x := h)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,show cos h ^ n * cos h - 1 = (cos h ^ n - 1)*cos h + (cos h - 1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,Nat.cast_succ]
    linarith [mul_le_of_le_one_right (abs_nonneg (cos h ^ n - 1)) (abs_cos_le_one h)]

theorem error (θ : ℝ) (n : ℕ) (p : 0 < n) :
    |cos (θ/n)^n - 1| ≤ (θ^2/2)/n := by
  apply (loss (θ/n) n).trans
  apply le_of_eq
  field_simp

theorem arcLimit (θ : ℝ) (z : H) (i j : Fin 8) :
    Tendsto (fun n : ℕ => walk (θ/n) z n i j) atTop (𝓝 (NativeSlotFrame.read (arc θ) z i j)) := by
  have a : Tendsto (fun n : ℕ => cos (θ/n)^n - 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := θ^2/2)).div_atTop
      tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact error θ n hn
  have v := (a.add_const 1).mul_const (NativeSlotFrame.read (arc θ) z i j)
  rw [zero_add,one_mul] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [transport,sub_add_cancel,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

#print axioms transport
#print axioms error
#print axioms arcLimit
end
end NativeSlotArcTransport
