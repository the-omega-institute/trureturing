import NativeTransferSystem

namespace NativeTransferClear
open NativeTransferRoot NativeTransferBox NativeTransferSystem NativeTransferBudget
open NativeTransferRayleigh NativeTransferInactive NativeTransferPerron Metric Finset
noncomputable section

def denominator (z : E) (i : Fin 11) : ℝ :=
  let a := 1 + z 0 - Real.sqrt 3 * z 1
  let b := Real.sqrt 3 * z 0 - z 1 - 1
  let c := 1 + z 0 + z 1
  if i.val < 4 then a else if i.val < 8 then c*b else
    if i.val = 8 then c else c^2*b^2*a^2

def cleared (z : E) (i : Fin 11) := denominator z i * residual z i

theorem regular (z : E) (hz : z ∈ closedBall center radius) (i : Fin 11) :
    denominator z i ≠ 0 := by
  have h := enclosed z hz 0
  have k := enclosed z hz 1
  norm_num [NativeTransferEndpoints.box,digits] at h k
  have h0 : 0 ≤ z 0 := by linarith
  have h1 : 0 ≤ z 1 := by linarith
  have t := floor_bound (z 0) (z 1) (by linarith) (by linarith)
  have a : 0 < 1 + z 0 - Real.sqrt 3 * z 1 := by
    linarith [mul_nonneg (Real.sqrt_nonneg 3) h0]
  have b : Real.sqrt 3 * z 0 - z 1 - 1 < 0 := by
    linarith [mul_nonneg (Real.sqrt_nonneg 3) h1]
  have c : 0 < 1 + z 0 + z 1 := by linarith
  simp only [denominator]
  split
  · exact a.ne'
  split
  · exact mul_ne_zero c.ne' b.ne
  split
  · exact c.ne'
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 c.ne') (pow_ne_zero 2 b.ne))
      (pow_ne_zero 2 a.ne')

theorem zero_iff (z : E) (hz : z ∈ closedBall center radius) :
    cleared z = 0 ↔ residual z = 0 := by
  constructor
  · intro h
    funext i
    exact (mul_eq_zero.mp (show denominator z i * residual z i = 0 from congrFun h i)).resolve_left
      (regular z hz i)
  · intro h
    funext i
    simp [cleared,h]

def optimal (z : E) : Prop :=
    let x := budget (Real.sqrt 3) 0 (z 0) (z 1)
    (∀ m ≤ 3, ∀ y : ℕ → ℝ, 0 < ∑ i ∈ range m, y i^2 →
      block m (1-Real.sqrt 3*((z 0)+(z 1))) y < (z 2) * ∑ i ∈ range m, y i^2) ∧
    left x (vec4 z) = (z 2) * ∑ i ∈ range 4, (vec4 z) i^2 ∧
    right x (vec5 z) = (z 2) * ∑ i ∈ range 5, (vec5 z) i^2 ∧
    (∀ y, left x y ≤ (z 2) * ∑ i ∈ range 4, y i^2) ∧
    (∀ y, right x y ≤ (z 2) * ∑ i ∈ range 5, y i^2) ∧
    (∀ (u : Fin 4 → ℝ) (A B : ℝ), (∀ j, 0 ≤ u j) →
      (∀ i, 0 < budget (Real.sqrt 3) u A B i) →
      (∀ y, left (budget (Real.sqrt 3) u A B) y ≤ (z 2) * ∑ i ∈ range 4, y i^2) →
      (∀ y, right (budget (Real.sqrt 3) u A B) y ≤ (z 2) * ∑ i ∈ range 5, y i^2) →
      (∀ j, u j = 0) ∧ A = (z 0) ∧ B = (z 1))

theorem solve (P : E ≃L[ℝ] E) (D : E → E →L[ℝ] E)
    (small : ‖P (cleared center)‖ ≤ radius/4)
    (deriv : ∀ x ∈ closedBall center radius,
      HasFDerivAt (fun y => y - P (cleared y)) (D x) x)
    (bound : ∀ x ∈ closedBall center radius, ‖D x‖ ≤ 1/4) :
    ∃! z, z ∈ closedBall center radius ∧ residual z = 0 ∧ optimal z := by
  obtain ⟨z,⟨hz,h⟩,uniq⟩ := NativeTransferRoot.root cleared P center radius
    (by norm_num [radius]) small D deriv bound
  have r := (zero_iff z hz).mp h
  exact ⟨z,⟨hz,r,NativeTransferSystem.conclude z hz r⟩,
    fun w hw => uniq w ⟨hw.1,(zero_iff w hw.1).mpr hw.2.1⟩⟩

theorem product_error {ι : Type} (s : Finset ι) (x c u : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (he : ∀ i, |x i - c i| ≤ u i - c i) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, c i| ≤ (∏ i ∈ s, u i) - ∏ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi]
    have hu : |x i| ≤ u i := by
      have h := abs_add_le (x i - c i) (c i)
      rw [sub_add_cancel, abs_of_nonneg (hc i)] at h
      linarith [he i]
    have hp : 0 ≤ ∏ j ∈ s, c j := prod_nonneg fun j _ => hc j
    rw [show x i * (∏ j ∈ s, x j) - c i * (∏ j ∈ s, c j) =
      x i * ((∏ j ∈ s, x j) - ∏ j ∈ s, c j) + (x i - c i) * (∏ j ∈ s, c j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    nlinarith only [mul_le_mul hu ih (abs_nonneg _) ((abs_nonneg _).trans hu),
      mul_le_mul_of_nonneg_right (he i) hp]

theorem enclosure {ι κ : Type} [Fintype ι] (s : Finset κ)
    (a : κ → ℝ) (p : κ → ι → ℕ) (x c u : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (he : ∀ i, |x i - c i| ≤ u i - c i) :
    |(∑ k ∈ s, a k * ∏ i, x i ^ p k i) - ∑ k ∈ s, a k * ∏ i, c i ^ p k i| ≤
      ∑ k ∈ s, |a k| * ((∏ i, u i ^ p k i) - ∏ i, c i ^ p k i) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine product_error univ (fun i => x i ^ p k i) (fun i => c i ^ p k i)
    (fun i => u i ^ p k i) (fun i => pow_nonneg (hc i) _) ?_
  intro i
  simpa using product_error (range (p k i)) (fun _ => x i) (fun _ => c i)
    (fun _ => u i) (fun _ => hc i) (fun _ => he i)

#print axioms enclosure
#print axioms product_error
#print axioms regular
#print axioms zero_iff
#print axioms solve
end
end NativeTransferClear
