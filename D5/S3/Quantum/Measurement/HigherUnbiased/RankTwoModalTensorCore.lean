/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal quaternionic cycle components, real contrast tensor products, component kernels, integral cell divisibility and six-outcome parity. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Matrix.Block

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalTensorCore

/-- Real orthonormal contrast columns with explicit completeness. -/
structure ContrastBasis (n m : ℕ) where
  val : Fin n → Fin m → ℝ
  centered : ∀ i, ∑ a, val a i = 0
  columnGram : ∀ i j, ∑ a, val a i * val a j = if i = j then 1 else 0
  rowGram : ∀ a b, ∑ i, val a i * val b i = (if a = b then 1 else 0) - 1 / (n : ℝ)

variable {n m : ℕ}

/-- Literal coefficient of the pointwise product of two contrast columns. -/
def tensor (T : ContrastBasis n m) (i j k : Fin m) : ℝ :=
  ∑ a, T.val a i * T.val a j * T.val a k

theorem tensor_swap12 (T : ContrastBasis n m) (i j k : Fin m) :
    tensor T i j k = tensor T j i k := by
  unfold tensor
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem tensor_swap23 (T : ContrastBasis n m) (i j k : Fin m) :
    tensor T i j k = tensor T i k j := by
  unfold tensor
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem tensor_swap13 (T : ContrastBasis n m) (i j k : Fin m) :
    tensor T i j k = tensor T k j i := by
  rw [tensor_swap12 T i j k, tensor_swap23 T j i k, tensor_swap12 T j k i]

/-- Completeness reconstructs the literal pointwise product. -/
theorem tensor_reconstruct (T : ContrastBasis n m) (i j : Fin m) (a : Fin n) :
    T.val a i * T.val a j = (if i = j then 1 else 0) / (n : ℝ) +
      ∑ k, tensor T i j k * T.val a k := by
  classical
  have heq : (∑ k, tensor T i j k * T.val a k) =
      ∑ b, (T.val b i * T.val b j) * (∑ k, T.val b k * T.val a k) := by
    simp only [tensor, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [heq]
  simp_rw [T.rowGram]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, T.columnGram]
  rw [show (∑ b, T.val b i * T.val b j * (if b = a then 1 else 0)) =
      T.val a i * T.val a j by simp [mul_ite]]
  ring

/-- Sum of traced centered product operators vanishes. -/
theorem tensor_trace_zero (T : ContrastBasis n m) (p : Fin m) :
    ∑ i, tensor T p i i = 0 := by
  unfold tensor
  rw [Finset.sum_comm]
  have h : (∑ a, ∑ i, T.val a p * T.val a i * T.val a i) =
      ∑ a, T.val a p * (∑ i, T.val a i * T.val a i) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h]
  simp only [T.rowGram, ite_true, ← Finset.sum_mul, T.centered, zero_mul]

/-- Real dot product of literal three-coordinate axes. -/
def dot (a b : Fin 3 → ℝ) : ℝ := ∑ d, a d * b d

/-- Actual modal entry vector with two real contrast bases. -/
def modal (U V : ContrastBasis n m) (a : Fin m → Fin 3 → ℝ)
    (j k : Fin n) : Fin 3 → ℝ := fun d =>
  ∑ i, U.val j i * V.val k i * a i d

/-- Orthogonal projection of an actual modal row recovers one signed mode. -/
theorem modal_contract (U V : ContrastBasis n m) (a : Fin m → Fin 3 → ℝ)
    (j : Fin n) (q : Fin m) (d : Fin 3) :
    ∑ k, V.val k q * modal U V a j k d = U.val j q * a q d := by
  classical
  unfold modal
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : (∑ i, ∑ k, V.val k q * (U.val j i * V.val k i * a i d)) =
      ∑ i, (U.val j i * a i d) * (∑ k, V.val k q * V.val k i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h]
  simp [V.columnGram, mul_ite]

/-- Bilinear contraction of actual three-coordinate vectors. -/
theorem dot_double_contract {α β : Type*} [Fintype α] [Fintype β]
    (s : α → ℝ) (t : β → ℝ) (f : α → Fin 3 → ℝ) (g : β → Fin 3 → ℝ) :
    ∑ i, ∑ j, s i * t j * dot (f i) (g j) =
      dot (fun d => ∑ i, s i * f i d) (fun d => ∑ j, t j * g j d) := by
  unfold dot
  conv_lhs => simp only [Finset.mul_sum]
  have h : (∑ i, ∑ j, ∑ d, s i * t j * (f i d * g j d)) =
      ∑ i, ∑ j, ∑ d, (s i * f i d) * (t j * g j d) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [h]
  calc
    (∑ i, ∑ j, ∑ d, (s i * f i d) * (t j * g j d)) =
        ∑ i, ∑ d, ∑ j, (s i * f i d) * (t j * g j d) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ d, ∑ i, ∑ j, (s i * f i d) * (t j * g j d) := by
      rw [Finset.sum_comm]
    _ = ∑ d, (∑ i, s i * f i d) * (∑ j, t j * g j d) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- Actual projected dot of two incident modal entries, with shared outcome row. -/
theorem modal_pair_project (U V W : ContrastBasis n m)
    (a b : Fin m → Fin 3 → ℝ) (p q r : Fin m) :
    ∑ j, ∑ k, ∑ l, U.val j p * V.val k q * W.val l r *
      dot (modal U V a j k) (modal U W b j l) =
    dot (a q) (b r) * tensor U p q r := by
  calc
    _ = ∑ j, U.val j p * (∑ k, ∑ l, V.val k q * W.val l r *
          dot (modal U V a j k) (modal U W b j l)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ j, U.val j p * dot (fun d => U.val j q * a q d)
          (fun d => U.val j r * b r d) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [dot_double_contract]
      simp only [modal_contract]
    _ = dot (a q) (b r) * tensor U p q r := by
      unfold dot tensor
      calc
        _ = ∑ j, ∑ d, U.val j p * ((U.val j q * a q d) * (U.val j r * b r d)) := by
          simp only [Finset.mul_sum]
        _ = ∑ d, ∑ j, U.val j p * ((U.val j q * a q d) * (U.val j r * b r d)) := by
          rw [Finset.sum_comm]
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring

/-- Transposing the real modal entry swaps its physical coordinate bases. -/
theorem modal_transpose (U V : ContrastBasis n m) (a : Fin m → Fin 3 → ℝ)
    (j k : Fin n) : modal U V a j k = modal V U a k j := by
  funext d
  unfold modal
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem dot_comm (a b : Fin 3 → ℝ) : dot a b = dot b a := by
  unfold dot
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- The actual three-outcome fourth dot identity yields its three-mode tensor equation. -/
theorem fourth_dot_tensor (U V W : ContrastBasis n m)
    (a b c : Fin m → Fin 3 → ℝ)
    (hfour : ∀ j k l,
      dot (modal U V a j k) (modal U W b j l) +
      dot (modal V W c k l) (modal U W b j l) -
      dot (modal U V a j k) (modal V W c k l) = 0)
    (p q r : Fin m) :
    dot (a q) (b r) * tensor U p q r +
      dot (b p) (c q) * tensor W p q r -
      dot (a p) (c r) * tensor V p q r = 0 := by
  have h₂ : (∑ j, ∑ k, ∑ l, U.val j p * V.val k q * W.val l r *
      dot (modal V W c k l) (modal U W b j l)) =
      dot (b p) (c q) * tensor W p q r := by
    calc
      _ = ∑ l, ∑ j, ∑ k, W.val l r * U.val j p * V.val k q *
            dot (modal W U b l j) (modal W V c l k) := by
        calc
          _ = ∑ j, ∑ l, ∑ k, U.val j p * V.val k q * W.val l r *
                dot (modal V W c k l) (modal U W b j l) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.sum_comm]
          _ = ∑ l, ∑ j, ∑ k, U.val j p * V.val k q * W.val l r *
                dot (modal V W c k l) (modal U W b j l) := by rw [Finset.sum_comm]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro l hl
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro k hk
            rw [modal_transpose V W c k l, modal_transpose U W b j l, dot_comm]
            ring
      _ = dot (b p) (c q) * tensor W r p q := modal_pair_project W U V b c r p q
      _ = _ := by rw [tensor_swap12 W r p q, tensor_swap23 W p r q]
  have h₃ : (∑ j, ∑ k, ∑ l, U.val j p * V.val k q * W.val l r *
      dot (modal U V a j k) (modal V W c k l)) =
      dot (a p) (c r) * tensor V p q r := by
    calc
      _ = ∑ k, ∑ j, ∑ l, U.val j p * V.val k q * W.val l r *
            dot (modal U V a j k) (modal V W c k l) := by rw [Finset.sum_comm]
      _ = ∑ k, ∑ j, ∑ l, V.val k q * U.val j p * W.val l r *
            dot (modal V U a k j) (modal V W c k l) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro l hl
        rw [modal_transpose U V a j k]
        ring
      _ = dot (a p) (c r) * tensor V q p r := modal_pair_project V U W a c q p r
      _ = _ := by rw [tensor_swap12 V q p r]
  have h₀ : (∑ j, ∑ k, ∑ l, U.val j p * V.val k q * W.val l r *
      (dot (modal U V a j k) (modal U W b j l) +
        dot (modal V W c k l) (modal U W b j l) -
        dot (modal U V a j k) (modal V W c k l))) = 0 := by
    simp [hfour]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h₀
  rw [modal_pair_project, h₂, h₃] at h₀
  exact h₀

/-- Scalar determinant of the three repeated-mode equations in quaternion coordinates. -/
theorem repeated_rotation_determinant (w x y z : ℝ) :
    (2*(x*y-w*z)) * (2*(y*z-w*x)) * (2*(x*z-w*y)) +
      (2*(x*z+w*y)) * (2*(x*y+w*z)) * (2*(y*z+w*x)) =
    16*(w^2*x^2*y^2+w^2*x^2*z^2+w^2*y^2*z^2+x^2*y^2*z^2) := by ring

/-- All three repeated coefficients vanish if the relative rotation determinant is nonzero. -/
theorem repeated_linear_zero
    (ab ac ba bc ca cb u v t : ℝ)
    (hd : ab*bc*ca+ac*ba*cb ≠ 0)
    (h₁ : ab*u-ac*v=0) (h₂ : ba*u+bc*t=0) (h₃ : -ca*v+cb*t=0) :
    u=0 ∧ v=0 ∧ t=0 := by
  have hu : (ab*bc*ca+ac*ba*cb)*u=0 := by
    linear_combination bc*ca*h₁+ac*cb*h₂-ac*bc*h₃
  have hv : (ab*bc*ca+ac*ba*cb)*v=0 := by
    linear_combination -ba*cb*h₁+ab*cb*h₂-ab*bc*h₃
  have ht : (ab*bc*ca+ac*ba*cb)*t=0 := by
    linear_combination -ba*ca*h₁+ab*ca*h₂+ac*ba*h₃
  exact ⟨(mul_eq_zero.mp hu).resolve_left hd, (mul_eq_zero.mp hv).resolve_left hd,
    (mul_eq_zero.mp ht).resolve_left hd⟩

/-- A two-color path forces all three distinct modal multiplication coefficients to vanish. -/
theorem two_color_path_zero (B D u v t : ℝ) (hB : B ≠ 0) (hD : D ≠ 0)
    (h₁ : D*v-B*t=0) (h₂ : D*v+B*t=0) (h₃ : -B*D*u=0) :
    u=0 ∧ v=0 ∧ t=0 := by
  have hv : D*v=0 := by linarith
  have ht : B*t=0 := by linarith
  have hu : (-B*D)*u=0 := h₃
  exact ⟨(mul_eq_zero.mp hu).resolve_left (mul_ne_zero (neg_ne_zero.mpr hB) hD),
    (mul_eq_zero.mp hv).resolve_left hD, (mul_eq_zero.mp ht).resolve_left hB⟩

/-- Across a selected component, all literal repeated cross coefficients vanish. -/
def SquareSeparated (T : ContrastBasis n m) (C : Finset (Fin m)) : Prop :=
  ∀ i k, (i ∈ C ∧ k ∉ C) ∨ (i ∉ C ∧ k ∈ C) → tensor T i i k = 0

/-- All centered parts of products of selected columns stay inside the selected set. -/
def ProductClosed (T : ContrastBasis n m) (C : Finset (Fin m)) : Prop :=
  ∀ i j k, i ∈ C → j ∈ C → k ∉ C → tensor T i j k = 0

/-- A square-separated component has constant sum of squared columns. -/
theorem component_flat (T : ContrastBasis n m) (C : Finset (Fin m))
    (h : SquareSeparated T C) (a : Fin n) :
    ∑ i ∈ C, (T.val a i)^2 = (C.card : ℝ)/(n : ℝ) := by
  classical
  have hzero (k : Fin m) : ∑ i ∈ C, tensor T i i k = 0 := by
    by_cases hk : k ∈ C
    · have heq : (∑ i ∈ C, tensor T i i k) = ∑ i, tensor T i i k := by
        apply Finset.sum_subset (Finset.subset_univ C)
        intro i hi hiC
        exact h i k (Or.inr ⟨hiC,hk⟩)
      rw [heq]
      simp_rw [tensor_swap13 T _ _ k]
      exact tensor_trace_zero T k
    · apply Finset.sum_eq_zero
      intro i hi
      exact h i k (Or.inl ⟨hi,hk⟩)
  calc
    _ = ∑ i ∈ C, (1/(n:ℝ) + ∑ k, tensor T i i k * T.val a k) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_two, tensor_reconstruct]
      simp
    _ = (C.card : ℝ)/(n:ℝ) + ∑ k, ∑ i ∈ C, tensor T i i k * T.val a k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_comm]
      simp [nsmul_eq_mul, div_eq_mul_inv]
    _ = _ := by simp only [← Finset.sum_mul, hzero, zero_mul, Finset.sum_const_zero, add_zero]

/-- Literal products reconstruct within a closed selected component. -/
theorem closed_reconstruct (T : ContrastBasis n m) (C : Finset (Fin m))
    (h : ProductClosed T C) {i j : Fin m} (hi : i ∈ C) (hj : j ∈ C) (a : Fin n) :
    T.val a i * T.val a j = (if i = j then 1 else 0)/(n:ℝ) +
      ∑ k ∈ C, tensor T i j k * T.val a k := by
  rw [tensor_reconstruct]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ C)
  intro k hk hkC
  rw [h i j k hi hj hkC, zero_mul]

/-- Reproducing kernel of the constants plus a selected real contrast component. -/
def componentKernel (T : ContrastBasis n m) (C : Finset (Fin m)) (a b : Fin n) : ℝ :=
  1/(n:ℝ) + ∑ i ∈ C, T.val a i * T.val b i

/-- Pointwise multiplication in a closed component gives the kernel eigenrelation. -/
theorem kernel_eigen (T : ContrastBasis n m) (C : Finset (Fin m))
    (h : ProductClosed T C) {p : Fin m} (hp : p ∈ C) (a b : Fin n) :
    T.val b p * componentKernel T C a b = T.val a p * componentKernel T C a b := by
  classical
  have hexp (x y : Fin n) : T.val y p * componentKernel T C x y =
      T.val y p * (1/(n:ℝ)) + T.val x p * (1/(n:ℝ)) +
        ∑ i ∈ C, ∑ j ∈ C, T.val x i * tensor T p i j * T.val y j := by
    unfold componentKernel
    rw [mul_add, Finset.mul_sum]
    have heq : (∑ i ∈ C, T.val y p * (T.val x i * T.val y i)) =
        ∑ i ∈ C, T.val x i * ((if p = i then 1 else 0)/(n:ℝ) +
          ∑ j ∈ C, tensor T p i j * T.val y j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← closed_reconstruct T C h hp hi y]
      ring
    rw [heq]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hδ : (∑ i ∈ C, T.val x i * ((if p = i then 1 else 0)/(n:ℝ))) =
        T.val x p * (1/(n:ℝ)) := by
      simp [ite_div, mul_ite, hp]
    rw [hδ]
    have hsum : (∑ i ∈ C, ∑ j ∈ C, T.val x i * (tensor T p i j * T.val y j)) =
        ∑ i ∈ C, ∑ j ∈ C, T.val x i * tensor T p i j * T.val y j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum]
    ring
  have hsym : componentKernel T C a b = componentKernel T C b a := by
    unfold componentKernel
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hexp a b, hsym, hexp b a]
  have hsum : (∑ i ∈ C, ∑ j ∈ C, T.val a i * tensor T p i j * T.val b j) =
      ∑ i ∈ C, ∑ j ∈ C, T.val b i * tensor T p i j * T.val a j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [tensor_swap23 T p j i]
    ring
  rw [hsum]
  ring

/-- Row mass of the component kernel is one. -/
theorem kernel_row_sum (T : ContrastBasis n m) (C : Finset (Fin m)) (hn : n ≠ 0)
    (a : Fin n) : ∑ b, componentKernel T C a b = 1 := by
  unfold componentKernel
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, T.centered, mul_zero, add_zero]
  field_simp [show (n:ℝ)≠0 by exact_mod_cast hn]

/-- A square-separated closed nonzero component has an integral cell size. -/
theorem component_card_divides (T : ContrastBasis n m) (C : Finset (Fin m))
    (hn : n ≠ 0) (hs : SquareSeparated T C) (hc : ProductClosed T C) (a : Fin n) :
    C.card + 1 ∣ n := by
  classical
  let B := (Finset.univ : Finset (Fin n)).filter (fun b => componentKernel T C a b ≠ 0)
  have hK (b : Fin n) (hb : componentKernel T C a b ≠ 0) :
      componentKernel T C a b = ((C.card:ℝ)+1)/(n:ℝ) := by
    have heq (p : Fin m) (hp : p ∈ C) : T.val b p = T.val a p :=
      mul_right_cancel₀ hb (kernel_eigen T C hc hp a b)
    unfold componentKernel
    rw [show (∑ i ∈ C, T.val a i * T.val b i) = ∑ i ∈ C, (T.val a i)^2 by
      apply Finset.sum_congr rfl
      intro i hi
      rw [heq i hi, pow_two]]
    rw [component_flat T C hs a]
    ring
  have hsum : (∑ b ∈ B, componentKernel T C a b) = ∑ b, componentKernel T C a b := by
    apply Finset.sum_subset (Finset.subset_univ B)
    intro b hb hbB
    simpa [B] using hbB
  have hcount : (∑ b ∈ B, componentKernel T C a b) =
      (B.card:ℝ)*((C.card:ℝ)+1)/(n:ℝ) := by
    rw [show (∑ b ∈ B, componentKernel T C a b) =
        ∑ _b ∈ B, (((C.card:ℝ)+1)/(n:ℝ)) by
      apply Finset.sum_congr rfl
      intro b hb
      exact hK b (by simpa [B] using hb)]
    simp [nsmul_eq_mul, mul_div_assoc]
  rw [kernel_row_sum T C hn a] at hsum
  rw [hcount] at hsum
  have hr : (B.card:ℝ)*((C.card:ℝ)+1) = n := by
    have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    exact (div_eq_iff hnR).mp hsum |>.trans (one_mul _)
  have hnat : B.card*(C.card+1)=n := by exact_mod_cast hr
  exact ⟨B.card, by simpa [Nat.mul_comm] using hnat.symm⟩

/-- No proper nonempty literal square-separated closed component exists at prime five. -/
theorem no_five_component (T : ContrastBasis 5 4) (C : Finset (Fin 4))
    (h₁ : 0 < C.card) (h₂ : C.card < 4)
    (hs : SquareSeparated T C) (hc : ProductClosed T C) : False := by
  have h := component_card_divides T C (by decide : (5:ℕ)≠0) hs hc (0:Fin 5)
  interval_cases hC : C.card <;> norm_num [hC] at h


/-- Literal real component of the product of two quaternions with scalar parts s,t. -/
def quaternionProductReal (s t : ℝ) (x y : Fin 3 → ℝ) : ℝ := s*t-dot x y

/-- Quaternion conjugation negates its three-coordinate imaginary part. -/
def imagNeg (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun d => -x d

theorem dot_neg_right (x y : Fin 3 → ℝ) : dot x (imagNeg y) = -dot x y := by
  unfold dot imagNeg
  simp [Finset.sum_neg_distrib]

theorem dot_neg_left (x y : Fin 3 → ℝ) : dot (imagNeg x) y = -dot x y := by
  rw [dot_comm, dot_neg_right, dot_comm]

/-- The three real reversed-cycle pairs of the literal quaternionic overlap products. -/
theorem quaternion_fourth_real (t : ℝ) (x y z : Fin 3 → ℝ) :
    quaternionProductReal t t x z + quaternionProductReal t t y (imagNeg z) +
      quaternionProductReal t t (imagNeg x) y =
      3*t^2 + dot x y + dot z y - dot x z := by
  unfold quaternionProductReal
  rw [dot_neg_right, dot_neg_left, dot_comm y z]
  ring

/-- The projected tensor equation follows from literal quaternionic cycle real parts. -/
theorem quaternion_fourth_tensor (U V W : ContrastBasis n m)
    (a b c : Fin m → Fin 3 → ℝ) (t : ℝ)
    (h : ∀ j k l,
      quaternionProductReal t t (modal U V a j k) (modal V W c k l) +
      quaternionProductReal t t (modal U W b j l) (imagNeg (modal V W c k l)) +
      quaternionProductReal t t (imagNeg (modal U V a j k)) (modal U W b j l) = 3*t^2)
    (p q r : Fin m) :
    dot (a q) (b r) * tensor U p q r +
      dot (b p) (c q) * tensor W p q r -
      dot (a p) (c r) * tensor V p q r = 0 := by
  apply fourth_dot_tensor U V W a b c
  intro j k l
  specialize h j k l
  rw [quaternion_fourth_real] at h
  linarith

/-- Actual repeated-mode equations obtained from the literal tensor projection. -/
theorem repeated_tensor_system (U V W : ContrastBasis n m)
    (a b c : Fin m → Fin 3 → ℝ)
    (h : ∀ p q r, dot (a q) (b r) * tensor U p q r +
      dot (b p) (c q) * tensor W p q r -
      dot (a p) (c r) * tensor V p q r = 0)
    (hab : ∀ i, dot (a i) (b i)=0) (hac : ∀ i, dot (a i) (c i)=0)
    (hbc : ∀ i, dot (b i) (c i)=0) (p r : Fin m) :
    (dot (a p) (b r)*tensor U p p r-dot (a p) (c r)*tensor V p p r=0) ∧
    (dot (a r) (b p)*tensor U p p r+dot (b p) (c r)*tensor W p p r=0) ∧
    (-dot (a r) (c p)*tensor V p p r+dot (b r) (c p)*tensor W p p r=0) := by
  constructor
  · simpa [hbc] using h p p r
  · constructor
    · have hh := h p r p
      rw [tensor_swap23 U p r p,tensor_swap23 W p r p,hac p] at hh
      simpa using hh
    · have hh := h r p p
      rw [tensor_swap13 V r p p,tensor_swap13 W r p p,hab p] at hh
      linarith

/-- Nonzero relative rotation minor kills all three literal repeated tensor coefficients. -/
theorem repeated_tensor_zero (U V W : ContrastBasis n m)
    (a b c : Fin m → Fin 3 → ℝ)
    (h : ∀ p q r, dot (a q) (b r) * tensor U p q r +
      dot (b p) (c q) * tensor W p q r -
      dot (a p) (c r) * tensor V p q r = 0)
    (hab : ∀ i, dot (a i) (b i)=0) (hac : ∀ i, dot (a i) (c i)=0)
    (hbc : ∀ i, dot (b i) (c i)=0) (p r : Fin m)
    (hdet : dot (a p) (b r)*dot (b p) (c r)*dot (a r) (c p) +
      dot (a p) (c r)*dot (a r) (b p)*dot (b r) (c p) ≠ 0) :
    tensor U p p r=0 ∧ tensor V p p r=0 ∧ tensor W p p r=0 := by
  obtain ⟨h₁,h₂,h₃⟩ := repeated_tensor_system U V W a b c h hab hac hbc p r
  exact repeated_linear_zero _ _ _ _ _ _ _ _ _ hdet h₁ h₂ h₃

/-- Polarization of literal square coefficients inside any rotated equal-axis mode group. -/
theorem mixed_tensor_of_square_zero (T : ContrastBasis n m) (i j k : Fin m)
    (hi : tensor T i i k=0) (hj : tensor T j j k=0)
    (hij : ∑ a, (T.val a i+T.val a j)^2*T.val a k=0) :
    tensor T i j k=0 := by
  have heq : (∑ a, (T.val a i+T.val a j)^2*T.val a k) =
      tensor T i i k+tensor T j j k+2*tensor T i j k := by
    unfold tensor
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [heq, hi, hj] at hij
  linarith


/-- Third imaginary component of the literal product of x with conjugate y. -/
def imaginaryKStarProduct (x y : Fin 3 → ℝ) : ℝ :=
  -(x 0*y 1) + x 1*y 0

/-- First imaginary component of the literal product of x with conjugate y. -/
def imaginaryIStarProduct (x y : Fin 3 → ℝ) : ℝ :=
  -(x 1*y 2) + x 2*y 1

/-- Second imaginary component of the literal product of x with conjugate y. -/
def imaginaryJStarProduct (x y : Fin 3 → ℝ) : ℝ :=
  -(x 2*y 0) + x 0*y 2

/-- Vanishing imaginary components of a literal quaternionic row Gram give commuting real component products. -/
theorem imaginary_left_component_sums (M : Fin m → Fin m → Fin 3 → ℝ)
    (hI : ∀ i j, ∑ k, imaginaryIStarProduct (M i k) (M j k)=0)
    (hJ : ∀ i j, ∑ k, imaginaryJStarProduct (M i k) (M j k)=0)
    (hK : ∀ i j, ∑ k, imaginaryKStarProduct (M i k) (M j k)=0) (i j : Fin m) :
    (∑ k, M i k 0 * M j k 1) = (∑ k, M i k 1 * M j k 0) ∧
    (∑ k, M i k 1 * M j k 2) = (∑ k, M i k 2 * M j k 1) ∧
    (∑ k, M i k 2 * M j k 0) = (∑ k, M i k 0 * M j k 2) := by
  have hhI := hI i j
  have hhJ := hJ i j
  have hhK := hK i j
  simp only [imaginaryIStarProduct, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hhI
  simp only [imaginaryJStarProduct, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hhJ
  simp only [imaginaryKStarProduct, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hhK
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A nonzero component kernel entry equals its constant diagonal. -/
theorem kernel_entry_flat (T : ContrastBasis n m) (C : Finset (Fin m))
    (hs : SquareSeparated T C) (hc : ProductClosed T C) (a b : Fin n)
    (hb : componentKernel T C a b ≠ 0) :
    componentKernel T C a b = ((C.card:ℝ)+1)/(n:ℝ) := by
  have heq (p : Fin m) (hp : p ∈ C) : T.val b p = T.val a p :=
    mul_right_cancel₀ hb (kernel_eigen T C hc hp a b)
  unfold componentKernel
  rw [show (∑ i ∈ C, T.val a i * T.val b i) = ∑ i ∈ C, (T.val a i)^2 by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq i hi, pow_two]]
  rw [component_flat T C hs a]
  ring

/-- The kernel annihilates an outside contrast column. -/
theorem kernel_outside_zero (T : ContrastBasis n m) (C : Finset (Fin m))
    (a : Fin n) (i : Fin m) (hi : i ∉ C) :
    ∑ b, componentKernel T C a b * T.val b i = 0 := by
  classical
  unfold componentKernel
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum, T.centered, mul_zero,
    zero_add]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have heq : (∑ b, T.val a j * T.val b j * T.val b i) =
      T.val a j * (∑ b, T.val b j * T.val b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [heq, T.columnGram]
  have hji : j ≠ i := fun he => hi (he ▸ hj)
  simp [hji]

/-- At six positions a closed two-mode kernel has exactly two nonzero points in each row. -/
theorem kernel_six_card_two (T : ContrastBasis 6 5) (C : Finset (Fin 5))
    (hcard : C.card=2) (hs : SquareSeparated T C) (hc : ProductClosed T C) (a : Fin 6) :
    ((Finset.univ : Finset (Fin 6)).filter
      (fun b => componentKernel T C a b ≠ 0)).card=2 := by
  classical
  let B := (Finset.univ : Finset (Fin 6)).filter (fun b => componentKernel T C a b ≠ 0)
  have hsum : (∑ b ∈ B, componentKernel T C a b)=∑ b, componentKernel T C a b := by
    apply Finset.sum_subset (Finset.subset_univ B)
    intro b hb hn
    simpa [B] using hn
  rw [kernel_row_sum T C (by decide) a] at hsum
  have heq : (∑ b ∈ B, componentKernel T C a b) = ∑ _b ∈ B, (1/2:ℝ) := by
    apply Finset.sum_congr rfl
    intro b hb
    have hh := kernel_entry_flat T C hs hc a b (by simpa [B] using hb)
    rw [hh,hcard]
    norm_num
  rw [heq,Finset.sum_const,nsmul_eq_mul] at hsum
  have hh : (B.card:ℝ)=2 := by linarith
  exact_mod_cast hh

/-- At six positions the square of any outside column projects to its constant part. -/
theorem kernel_outside_square (T : ContrastBasis 6 5) (C : Finset (Fin 5))
    (hs : SquareSeparated T C) (a : Fin 6) (i : Fin 5) (hi : i ∉ C) :
    ∑ b, componentKernel T C a b * (T.val b i)^2 = 1/6 := by
  classical
  unfold componentKernel
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
  have hnorm : ∑ b, (T.val b i)^2 = 1 := by simpa [pow_two] using T.columnGram i i
  rw [hnorm, mul_one, Finset.sum_comm]
  have hz : ∑ j ∈ C, ∑ b, T.val a j * T.val b j * (T.val b i)^2 = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have heq : (∑ b, T.val a j * T.val b j * (T.val b i)^2) =
        T.val a j * tensor T i i j := by
      unfold tensor
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    rw [heq,hs i j (Or.inr ⟨hi,hj⟩),mul_zero]
  rw [hz,add_zero]
  norm_num

/-- A closed two-mode six-outcome component forces every outside contrast square to 1/6. -/
theorem six_outside_flat (T : ContrastBasis 6 5) (C : Finset (Fin 5))
    (hcard : C.card=2) (hs : SquareSeparated T C) (hc : ProductClosed T C)
    (a : Fin 6) (i : Fin 5) (hi : i ∉ C) : (T.val a i)^2=1/6 := by
  classical
  let B := (Finset.univ : Finset (Fin 6)).filter (fun b => componentKernel T C a b ≠ 0)
  have hB : B.card=2 := kernel_six_card_two T C hcard hs hc a
  have ha : a ∈ B := by
    have hh : componentKernel T C a a=1/2 := by
      unfold componentKernel
      rw [show (∑ j ∈ C, T.val a j*T.val a j)=∑ j ∈ C,(T.val a j)^2 by
        simp only [pow_two], component_flat T C hs a,hcard]
      norm_num
    simp [B,hh]
  obtain ⟨b,c,hbc,hBeq⟩ := Finset.card_eq_two.mp hB
  have hcases : a=b ∨ a=c := by simpa [hBeq] using ha
  have hsingle : ∃ z : Fin 6, z≠a ∧ B={a,z} := by
    rcases hcases with hab | hac
    · subst b
      exact ⟨c,Ne.symm hbc,hBeq⟩
    · subst c
      exact ⟨b,hbc,by simpa [Finset.pair_comm] using hBeq⟩
  obtain ⟨z,hza,hBz⟩ := hsingle
  have hz : z∈B := by simp [hBz]
  have haK : componentKernel T C a a=1/2 := by
    have hh := kernel_entry_flat T C hs hc a a (by simpa [B] using ha)
    rw [hh,hcard];norm_num
  have hzK : componentKernel T C a z=1/2 := by
    have hh := kernel_entry_flat T C hs hc a z (by simpa [B] using hz)
    rw [hh,hcard];norm_num
  have horth := kernel_outside_zero T C a i hi
  have hsorth : (∑ b ∈ B, componentKernel T C a b*T.val b i) =
      ∑ b, componentKernel T C a b*T.val b i := by
    apply Finset.sum_subset (Finset.subset_univ B)
    intro b hb hnot
    have hh : componentKernel T C a b=0 := by simpa [B] using hnot
    rw [hh,zero_mul]
  rw [horth,hBz,Finset.sum_pair (Ne.symm hza),haK,hzK] at hsorth
  have hop : T.val z i = -T.val a i := by linarith
  have hsq := kernel_outside_square T C hs a i hi
  have hssq : (∑ b ∈ B, componentKernel T C a b*(T.val b i)^2) =
      ∑ b, componentKernel T C a b*(T.val b i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ B)
    intro b hb hnot
    have hh : componentKernel T C a b=0 := by simpa [B] using hnot
    rw [hh,zero_mul]
  rw [hsq,hBz,Finset.sum_pair (Ne.symm hza),haK,hzK,hop] at hssq
  nlinarith

/-- Integer sign attached to a Boolean position. -/
def sign (b : Bool) : ℤ := if b then 1 else -1
/-- Integer indicator of a Boolean position. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

theorem sign_eq_bit (b : Bool) : sign b=2*bit b-1 := by cases b <;> decide

/-- Two balanced length-six sign columns cannot be orthogonal. -/
theorem balanced_sign_no_orthogonal (f g : Fin 6 → Bool)
    (hf : ∑ a, sign (f a)=0) (hg : ∑ a, sign (g a)=0)
    (hfg : ∑ a, sign (f a)*sign (g a)=0) : False := by
  simp_rw [sign_eq_bit] at hf hg hfg
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hf hg
  have h₁ : ∑ a, bit (f a)=3 := by omega
  have h₂ : ∑ a, bit (g a)=3 := by omega
  have heq : (∑ a, (2*bit (f a)-1)*(2*bit (g a)-1)) =
      ∑ a, (4*(bit (f a)*bit (g a))-2*bit (f a)-2*bit (g a)+1) := by
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [heq] at hfg
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h₁,h₂] at hfg
  omega

/-- Two outside contrasts from a closed two-mode six-outcome chart give the exact parity contradiction. -/
theorem six_two_component_no_go (T : ContrastBasis 6 5) (C : Finset (Fin 5))
    (hcard : C.card=2) (hs : SquareSeparated T C) (hc : ProductClosed T C)
    {i j : Fin 5} (hi : i∉C) (hj : j∉C) (hij : i≠j) : False := by
  classical
  let f : Fin 6 → Bool := fun a => decide (T.val a i=T.val 0 i)
  let g : Fin 6 → Bool := fun a => decide (T.val a j=T.val 0 j)
  have hni : T.val 0 i≠0 := by
    intro hh
    have h := six_outside_flat T C hcard hs hc 0 i hi
    rw [hh] at h
    norm_num at h
  have hnj : T.val 0 j≠0 := by
    intro hh
    have h := six_outside_flat T C hcard hs hc 0 j hj
    rw [hh] at h
    norm_num at h
  have repr (k : Fin 5) (hk : k∉C) (a : Fin 6) :
      T.val a k=T.val 0 k*(sign (decide (T.val a k=T.val 0 k)):ℝ) := by
    have hsq := six_outside_flat T C hcard hs hc a k hk
    have hz := six_outside_flat T C hcard hs hc 0 k hk
    have hprod : (T.val a k-T.val 0 k)*(T.val a k+T.val 0 k)=0 := by nlinarith
    by_cases heq : T.val a k=T.val 0 k
    · simp [heq,sign]
    · have hh := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr heq)
      simp [heq,sign]
      linarith
  have hrf (a : Fin 6) : T.val a i=T.val 0 i*(sign (f a):ℝ) := repr i hi a
  have hrg (a : Fin 6) : T.val a j=T.val 0 j*(sign (g a):ℝ) := repr j hj a
  have hfR : ∑ a, (sign (f a):ℝ)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hni
    rw [Finset.mul_sum]
    simp_rw [← hrf]
    exact T.centered i
  have hgR : ∑ a, (sign (g a):ℝ)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hnj
    rw [Finset.mul_sum]
    simp_rw [← hrg]
    exact T.centered j
  have hfgR : ∑ a, (sign (f a):ℝ)*(sign (g a):ℝ)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hni hnj)
    rw [Finset.mul_sum]
    have heq : (∑ a, (T.val 0 i*T.val 0 j)*((sign (f a):ℝ)*(sign (g a):ℝ))) =
        ∑ a, T.val a i*T.val a j := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hrf a,hrg a]
      ring
    rw [heq,T.columnGram]
    simp [hij]
  exact balanced_sign_no_orthogonal f g (by exact_mod_cast hfR) (by exact_mod_cast hgR)
    (by exact_mod_cast hfgR)

end D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalTensorCore
