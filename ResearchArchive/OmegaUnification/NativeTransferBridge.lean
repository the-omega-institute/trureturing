import NativeTransferClear
import NativeTransferBounds
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace NativeTransferBridge
open NativeTransferRoot NativeTransferBounds NativeTransferClear NativeTransferBox Metric Finset
noncomputable section

def op (A : I → I → ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.pi fun i => ∑ j, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j

theorem eval (A : I → I → ℝ) (x : E) (i : I) :
    op A x i = ∑ j, A i j * x j := by
  simp [op]

def error (A : I → I → ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (op B).comp (op A)

theorem norm_error (A : I → I → ℝ) (h : ∀ k j, |A k j - J k j| ≤ 1/5000) :
    ‖error A‖ ≤ 1/4 := by
  apply row_bound _ _ _ (contraction A h)
  intro x i
  change x i - op B (op A x) i = _
  simp only [eval,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true,mul_sum,sum_mul,mul_assoc]
  congr 1
  exact sum_comm

theorem bij : Function.Bijective (op B) := by
  have h := norm_error J (by intro k j; simp)
  have inj : Function.Injective ((op B).comp (op J)) := by
    intro x y e
    have he : error J (x-y) = x-y := by
      unfold error
      change x-y - ((op B).comp (op J)) (x-y) = x-y
      rw [map_sub ((op B).comp (op J)), e, sub_self, sub_zero]
    have t := (error J).le_of_opNorm_le h (x-y)
    rw [he] at t
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
  have sur : Function.Surjective (op B) := by
    intro y
    obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective
      (f := ((op B).comp (op J)).toLinearMap)).mp inj y
    exact ⟨op J x,hx⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := (op B).toLinearMap)).mpr sur,sur⟩

def P : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (op B).toLinearMap bij).toContinuousLinearEquiv

theorem certify (A : E → I → I → ℝ)
    (small : ∀ i, |cleared center i| ≤ radius/8)
    (deriv : ∀ x ∈ closedBall center radius, HasFDerivAt cleared (op (A x)) x)
    (near : ∀ x ∈ closedBall center radius, ∀ k j, |A x k j - J k j| ≤ 1/5000) :
    ∃! z, z ∈ closedBall center radius ∧ NativeTransferSystem.residual z = 0 ∧ optimal z := by
  apply solve P (fun x => error (A x))
  · apply (pi_norm_le_iff_of_nonneg (by norm_num [radius] : 0 ≤ radius/4)).mpr
    intro i
    change ‖op B (cleared center) i‖ ≤ radius/4
    rw [Real.norm_eq_abs,eval]
    exact (weighted i _ _ (by norm_num [radius] : 0 ≤ radius/8) small).trans (by linarith)
  · intro x hx
    exact (hasFDerivAt_id x).sub ((op B).hasFDerivAt.comp x (deriv x hx))
  · exact fun x hx => norm_error (A x) (near x hx)

#print axioms certify
#print axioms bij
end
end NativeTransferBridge
