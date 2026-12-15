import NativeSlotAxisPhase
namespace NativeSlotPhaseAction
open Real Finset NativeSlotFirst NativeSlotOffset NativeSlotAllAngles NativeSlotSpeed
open NativeSlotRepresentatives NativeSlotAxisPhase
noncomputable section

def C (j : Fin 6) (x : ℝ) : V := fun i => cos (↑(j.val+1 : ℕ)*(θ i.val+x))

theorem gram (j m : Fin 6) (x y : ℝ) :
    dot (C j x) (C m y) = if j=m then 9*cos (↑(j.val+1 : ℕ)*(x-y)) else 0 := by
  have h := pairAt x y (j.val+1) (m.val+1) (by omega) (by omega) (by omega) (by omega)
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [dot,C,Nat.add_right_cancel_iff, Fin.val_inj] using h

def D (t : ℝ) (v : V) (i : Fin 18) :=
  ∑ j : Fin 6, dot v (C j (-θ i.val-t))/9

def R (t : ℝ) (v : V) : V := fun i => v i + D t v i - D 0 v i

theorem mode (t : ℝ) (j : Fin 6) (x : ℝ) : R t (C j x) = C j (x+t) := by
  have e (s : ℝ) (i : Fin 18) : D s (C j x) i = C j (x+s) i := by
    unfold D
    rw [sum_eq_single j]
    · rw [gram,ite_eq_left rfl,show x-(-θ i.val-s) = θ i.val+(x+s) by ring]
      unfold C
      ring
    · intro k _ hk
      rw [gram,ite_eq_right (Ne.symm hk),zero_div]
    · simp
  funext i
  rw [R,e,e,add_zero]
  ring

theorem adjD (t : ℝ) (v w : V) :
    dot (D t v) w = dot v (D (-t) w) := by
  unfold D dot
  simp only [sum_mul,mul_sum,sum_div]
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset (Fin 6))) (f := fun i j =>
    ∑ k, v i * (w k * C j (-θ i.val - -t) k / 9))]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  unfold C
  rw [show ↑(j.val+1 : ℕ)*(θ k.val+(-θ i.val-t)) =
    -(↑(j.val+1 : ℕ)*(θ i.val+(-θ k.val- -t))) by ring, cos_neg]
  ring

theorem adj (t : ℝ) (v w : V) : dot (R t v) w = dot v (R (-t) w) := by
  have h := adjD t v w
  have g := adjD 0 v w
  rw [neg_zero] at g
  unfold dot at *
  simp only [R,sub_mul,add_mul,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,h,g]

theorem identity (v : V) : R 0 v = v := by funext i; simp [R]

theorem compose (s t : ℝ) (v : V) : R s (R t v) = R (s+t) v := by
  have h (u : ℝ) (i : Fin 18) : D u (R t v) i = D (u+t) v i := by
    unfold D
    apply sum_congr rfl
    intro j _
    rw [adj,mode,show -θ i.val-u+ -t = -θ i.val-(u+t) by ring]
  funext i
  rw [R,h,h,zero_add,R,R]
  ring

theorem invariant (t : ℝ) (v w : V) : dot (R t v) (R t w) = dot v w := by
  rw [adj,compose,neg_add_cancel,identity]

theorem joint : Continuous (fun p : ℝ × V => R p.1 p.2) := by
  unfold R D dot C
  fun_prop

theorem fixed (t : ℝ) (v : V) (h : ∀ j x, dot v (C j x) = 0) : R t v = v := by
  funext i
  simp [R,D,h]

theorem periodic (t : ℝ) (v : V) : R (t+2*π) v = R t v := by
  funext i
  unfold R D
  have h (j : Fin 6) : C j (-θ i.val-(t+2*π)) = C j (-θ i.val-t) := by
    funext k
    unfold C
    rw [show ↑(j.val+1 : ℕ)*(θ k.val+(-θ i.val-(t+2*π))) =
      ↑(j.val+1 : ℕ)*(θ k.val+(-θ i.val-t))-↑(j.val+1 : ℕ)*(2*π) by ring,
      Real.cos_sub_nat_mul_two_pi]
  simp_rw [h]

def L (t : ℝ) : V →ₗ[ℝ] V where
  toFun := R t
  map_add' v w := by
    funext i
    simp only [R,D,dot,Pi.add_apply,add_mul,sum_add_distrib,add_div]
    ring
  map_smul' a v := by
    funext i
    simp only [R,D,dot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← mul_sum,
      mul_div_assoc]
    ring

theorem lowMove (t x : ℝ) : L t (low x) = low (x+t) := by
  have h (y : ℝ) : low y = (-2 : ℝ) • C 0 y := by funext i; simp [low,C]
  rw [h,h,map_smul]
  exact congrArg (fun v : V => (-2 : ℝ) • v) (mode t 0 x)

theorem tangent (t x : ℝ) : L t (T x) = T (x+t) := by
  have h (y : ℝ) : T y = (2 : ℝ) • (-C 0 y + C 1 y - C 2 y + C 3 y - C 4 y) + C 5 y := by
    funext i
    norm_num [T,high,speed,C]
  have g (j : Fin 6) : L t (C j x) = C j (x+t) := mode t j x
  rw [h,h]
  simp only [map_add,map_sub,map_smul,map_neg,g]

theorem project (t x : ℝ) (v : V) :
    R t (P x v) = P (x+t) (R t v) ∧ R t (Q x v) = Q (x+t) (R t v) := by
  have a : A (x+t) (R t v) = A x v := by
    unfold A
    rw [← lowMove t x]
    exact congrArg (· / 36) (invariant t v (low x))
  have b : B (x+t) (R t v) = B x v := by
    unfold B
    rw [← tangent t x]
    exact congrArg (· / 189) (invariant t v (T x))
  have e (s : ℝ) : R t (shift x v s) = shift (x+t) (R t v) s := by
    change L t (v - s • T x) = L t v - s • T (x+t)
    rw [map_sub,map_smul,tangent]
  unfold P Q
  rw [a,b,e,e]
  exact ⟨rfl,rfl⟩

#print axioms L
#print axioms mode
#print axioms compose
#print axioms identity
#print axioms invariant
#print axioms joint
#print axioms fixed
#print axioms periodic
#print axioms project
end
end NativeSlotPhaseAction
