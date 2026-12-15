import NativeSlotRepresentatives
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
namespace NativeSlotTransport
open NativeSlotOffset NativeSlotAllAngles NativeSlotRepresentatives Submodule
open scoped RealInnerProductSpace
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 18)
def lift (v : V) : E := WithLp.toLp 2 v

theorem inner (u v : V) : ⟪lift u, lift v⟫ = dot u v := by
  simp [lift,PiLp.inner_apply,dot,mul_comm]

theorem align (a b c d : E) (l : ‖a‖ = ‖b‖) (k : ‖c‖ = ‖d‖)
    (u₀ : ⟪c,a⟫ = 0) (v₀ : ⟪d,b⟫ = 0) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R a = b ∧ R c = d := by
  let F := (ℝ ∙ (a-b))ᗮ.reflection
  have j : F a = b := reflection_sub l
  have h : ‖F c‖ = ‖d‖ := (F.norm_map c).trans k
  let G := (ℝ ∙ (F c-d))ᗮ.reflection
  have m : G b = b := by
    apply (reflection_eq_self_iff _).mpr
    rw [mem_orthogonal_singleton_iff_inner_left]
    have u : ⟪F c,b⟫ = 0 := by
      rw [← j,F.inner_map_map]
      exact u₀
    have v : ⟪d,b⟫ = 0 := v₀
    rw [real_inner_comm,inner_sub_left,u,v,sub_zero]
  exact ⟨F.trans G,by change G (F a) = b; rw [j,m],by change G (F c) = d; exact reflection_sub h⟩

theorem frame (x y : ℝ) : ∃ R : E ≃ₗᵢ[ℝ] E,
    R (lift (low x)) = lift (low y) ∧ R (lift (high x)) = lift (high y) := by
  let a := lift (low x)
  let b := lift (low y)
  let c := lift (high x)
  let d := lift (high y)
  have e (v : V) : ‖lift v‖^2 = cost v := by
    rw [← real_inner_self_eq_norm_sq,inner]
    simp only [dot,cost,sq]
  have l : ‖a‖ = ‖b‖ := by
    have j : ‖a‖^2 = ‖b‖^2 := by rw [e,e,(axesAt x).1,(axesAt y).1]
    nlinarith [norm_nonneg a,norm_nonneg b]
  have h : ‖c‖ = ‖d‖ := by
    have k : ‖c‖^2 = ‖d‖^2 := by rw [e,e,(axesAt x).2.1,(axesAt y).2.1]
    nlinarith [norm_nonneg c,norm_nonneg d]
  exact align a b c d l h ((inner _ _).trans (axesAt x).2.2)
    ((inner _ _).trans (axesAt y).2.2)

theorem transport (x y : ℝ) : ∃ R : E ≃ₗᵢ[ℝ] E,
    R (lift (T x)) = lift (T y) ∧
    ∀ u : V, R (lift (P x u)) = lift (P y (R (lift u))) ∧
      R (lift (Q x u)) = lift (Q y (R (lift u))) := by
  obtain ⟨R,l,h⟩ := frame x y
  have t : R (lift (T x)) = lift (T y) := by
    change R (lift (low x) + lift (high x)) = lift (low y) + lift (high y)
    rw [map_add,l,h]
  refine ⟨R,t,?_⟩
  intro u
  have a : A y (R (lift u)) = A x u := by
    unfold A
    rw [← inner,← inner]
    change ⟪R (lift u),lift (low y)⟫ / 36 = _
    rw [← l,R.inner_map_map]
  have b : B y (R (lift u)) = B x u := by
    unfold B
    rw [← inner,← inner]
    change ⟪R (lift u),lift (T y)⟫ / 189 = _
    rw [← t,R.inner_map_map]
  have m (s : ℝ) : R (lift (shift x u s)) = lift (shift y (R (lift u)) s) := by
    change R (lift u - s • lift (T x)) = R (lift u) - s • lift (T y)
    rw [map_sub,map_smul,t]
  unfold P Q
  rw [a,b]
  exact ⟨m _,m _⟩

#print axioms transport
#print axioms frame
end
end NativeSlotTransport
