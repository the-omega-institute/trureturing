import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
namespace NativeTransferRoot
open Metric Set
open scoped NNReal
noncomputable section

abbrev E := Fin 11 → ℝ

theorem root (F : E → E) (P : E ≃L[ℝ] E) (c : E) (r : ℝ) (hr : 0 < r)
    (residual : ‖P (F c)‖ ≤ r/4)
    (D : E → E →L[ℝ] E)
    (deriv : ∀ x ∈ closedBall c r, HasFDerivAt (fun y => y - P (F y)) (D x) x)
    (bound : ∀ x ∈ closedBall c r, ‖D x‖ ≤ 1/4) :
    ∃! x, x ∈ closedBall c r ∧ F x = 0 := by
  let T := fun y => y - P (F y)
  have lip (x y : E) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
      dist (T x) (T y) ≤ 1/4 * dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (deriv z hz).hasFDerivWithinAt) bound hy hx
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have step : dist (T c) c ≤ r/4 := by
    simpa [T,dist_eq_norm] using residual
  have maps : MapsTo T (closedBall c r) (closedBall c r) := by
    intro x hx
    rw [mem_closedBall]
    linarith [dist_triangle (T x) (T c) c,lip x c hx hc,mem_closedBall.mp hx]
  have con : ContractingWith (1/4 : ℝ≥0) (maps.restrict T _ _) := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    push_cast
    exact lip x y x.2 y.2
  obtain ⟨x,hx,fix,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps con hc (edist_ne_top _ _)
  have tx : T x = x := fix
  have fx : F x = 0 := by
    apply P.injective
    rw [map_zero]
    exact sub_eq_self.mp tx
  refine ⟨x,⟨hx,fx⟩,?_⟩
  rintro y ⟨hy,fy⟩
  have ty : T y = y := by simp [T,fy]
  have h := lip y x hy hx
  rw [ty,tx] at h
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := y) (y := x)])

theorem row_bound (D : E →L[ℝ] E) (A : Fin 11 → Fin 11 → ℝ)
    (rep : ∀ x i, D x i = ∑ j, A i j * x j)
    (rows : ∀ i, ∑ j, |A i j| ≤ 1/4) : ‖D‖ ≤ 1/4 := by
  apply D.opNorm_le_bound (by norm_num : (0:ℝ) ≤ 1/4)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1/4:ℝ)*‖x‖)).mpr
  intro i
  rw [rep,Real.norm_eq_abs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (rows i) (norm_nonneg x))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,← Real.norm_eq_abs (x j)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)

#print axioms row_bound
#print axioms root
end
end NativeTransferRoot
