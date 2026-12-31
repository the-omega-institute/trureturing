/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/ContextualCore
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.LinearIndependent.Defs, mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic]
   utility: none
   digest: Exact centered-outcome tensor independence and local-functional universal-parent dual identity. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
noncomputable section
namespace D5.S3.Quantum.Measurement.HigherUnbiased.ContextualCore

/-- The last of the n=d+1 centered outcome vectors is minus the sum of
the standard d coordinate vectors. -/
def centeredCoordinate {K : Type} [Field K] {d : ℕ} (a : Option (Fin d))
    (j : Fin d) : K :=
  match a with
  | none => -1
  | some i => if i=j then 1 else 0

/-- Literal coordinate function of a repeated selected centered vector. -/
def centeredTensor {K : Type} [Field K] {d m : ℕ}
    (a : Option (Fin d)) (x : Fin m → Fin d) : K :=
  ∏ j, centeredCoordinate a (x j)

theorem centeredCoordinate_sum {K : Type} [Field K] {d : ℕ} (j : Fin d) :
    ∑ a : Option (Fin d), (centeredCoordinate (K := K) a j) = 0 := by
  rw [Fintype.sum_option]
  simp [centeredCoordinate]

/-- With exactly one occurrence, the only coefficient relations are constant
coefficients, i.e. scalar multiples of the centered zero-sum relation. -/
theorem centeredCoordinate_relation {K : Type} [Field K] {d : ℕ}
    (z : Option (Fin d) → K) :
    (∀ j : Fin d, ∑ a : Option (Fin d), z a * centeredCoordinate a j = 0) ↔
    (∀ j : Fin d, z (some j) = z none) := by
  constructor
  · intro h j
    have hj := h j
    rw [Fintype.sum_option] at hj
    simp [centeredCoordinate] at hj
    linear_combination hj
  · intro h j
    rw [Fintype.sum_option]
    simp [centeredCoordinate,h]

theorem centeredTensor_none {K : Type} [Field K] {d m : ℕ}
    (x : Fin m → Fin d) :
    centeredTensor (K := K) none x = (-1 : K)^m := by
  simp [centeredTensor, centeredCoordinate]

theorem centeredTensor_some_zero {K : Type} [Field K] {d m : ℕ}
    (a : Fin d) (x : Fin m → Fin d) (j : Fin m) (hj : a ≠ x j) :
    centeredTensor (K := K) (some a) x = 0 := by
  unfold centeredTensor
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [centeredCoordinate,hj]

/-- At n≥3 outcomes and at least two occurrences, all n repeated centered
selected vectors are independent. The mixed coordinate isolates the omitted
outcome and the constant coordinates isolate every retained outcome. -/
theorem centeredTensor_relation_zero {K : Type} [Field K] (d m : ℕ)
    (z : Option (Fin (d+2)) → K)
    (h : ∀ x : Fin (m+2) → Fin (d+2),
      ∑ a : Option (Fin (d+2)), z a * centeredTensor a x = 0) :
    ∀ a, z a = 0 := by
  let x : Fin (m+2) → Fin (d+2) := fun j => if j=0 then 0 else 1
  have hx (a : Fin (d+2)) : centeredTensor (K := K) (some a) x = 0 := by
    by_cases ha : a=0
    · apply centeredTensor_some_zero a x 1
      rw [ha]
      simp [x]
    · apply centeredTensor_some_zero a x 0
      simpa [x] using ha
  have hn := h x
  rw [Fintype.sum_option] at hn
  simp [hx, centeredTensor_none] at hn
  have hnone : z none = 0 := hn
  intro a
  cases a with
  | none => exact hnone
  | some a =>
    let y : Fin (m+2) → Fin (d+2) := fun _ => a
    have hy := h y
    rw [Fintype.sum_option, hnone, zero_mul, zero_add] at hy
    rw [Finset.sum_eq_single a] at hy
    · simpa [centeredTensor,centeredCoordinate,y] using hy
    · intro b hb hba
      rw [centeredTensor_some_zero b y 0 hba, mul_zero]
    · simp

/-- The actual repeated-outcome coordinate tensors form a linearly
independent family for at least two occurrences and at least three outcomes. -/
theorem centeredTensor_linearIndependent {K : Type} [Field K] (d m : ℕ) :
    LinearIndependent K (fun a : Option (Fin (d+2)) =>
      fun x : Fin (m+2) → Fin (d+2) => centeredTensor (K := K) a x) := by
  rw [Fintype.linearIndependent_iff]
  intro z hz
  apply centeredTensor_relation_zero d m z
  intro x
  have hx := congrFun hz x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hx

/-- A mixed coordinate contains two distinct retained labels. -/
def mixedCoordinate (d m : ℕ) : Fin (m+2) → Fin (d+2) :=
  fun j => if j=0 then 0 else 1

theorem centeredTensor_some_mixed {K : Type} [Field K] (d m : ℕ)
    (a : Fin (d+2)) :
    centeredTensor (K := K) (some a) (mixedCoordinate d m)=0 := by
  by_cases ha : a=0
  · apply centeredTensor_some_zero a (mixedCoordinate d m) 1
    rw [ha]
    simp [mixedCoordinate]
  · apply centeredTensor_some_zero a (mixedCoordinate d m) 0
    simpa [mixedCoordinate] using ha

theorem centeredTensor_some_const {K : Type} [Field K] (d m : ℕ)
    (a b : Fin (d+2)) :
    centeredTensor (K := K) (some a) (fun _ : Fin (m+2) => b) =
      if a=b then 1 else 0 := by
  by_cases hab : a=b
  · simp [centeredTensor, centeredCoordinate,hab]
  · rw [ite_eq_right hab]
    exact centeredTensor_some_zero a (fun _ => b) 0 hab

/-- Explicit dual coordinate probe; the mixed coordinate isolates the last
outcome, while subtracting it from a constant coordinate isolates a retained
outcome. This is an actual linear functional on the finite coordinate space. -/
def centeredTensorProbe {K : Type} [Field K] (d m : ℕ)
    (a : Option (Fin (d+2))) :
    ((Fin (m+2) → Fin (d+2)) → K) →ₗ[K] K :=
  match a with
  | none => ((-1 : K)^(m+2))⁻¹ • LinearMap.proj (R := K) (φ := fun _ : Fin (m+2) → Fin (d+2) => K) (mixedCoordinate d m)
  | some b => LinearMap.proj (R := K) (φ := fun _ : Fin (m+2) → Fin (d+2) => K) (fun _ : Fin (m+2) => b) -
      LinearMap.proj (R := K) (φ := fun _ : Fin (m+2) → Fin (d+2) => K) (mixedCoordinate d m)

theorem centeredTensorProbe_eval {K : Type} [Field K] (d m : ℕ)
    (a b : Option (Fin (d+2))) :
    centeredTensorProbe (K := K) d m a
      (fun x => centeredTensor b x) = if a=b then 1 else 0 := by
  cases a with
  | none =>
    cases b with
    | none => simp [centeredTensorProbe,centeredTensor_none]
    | some b => simp [centeredTensorProbe,centeredTensor_some_mixed]
  | some a =>
    cases b with
    | none => simp [centeredTensorProbe,centeredTensor_none]
    | some b =>
      simp [centeredTensorProbe,centeredTensor_some_mixed,centeredTensor_some_const,eq_comm]

/-- Any prescribed selected values extend linearly on a non-singleton
coordinate component, by a finite sum of the actual dual probes. -/
def centeredTensorExtension {K : Type} [Field K] (d m : ℕ)
    (v : Option (Fin (d+2)) → K) :
    ((Fin (m+2) → Fin (d+2)) → K) →ₗ[K] K :=
  ∑ a, v a • centeredTensorProbe d m a

theorem centeredTensorExtension_eval {K : Type} [Field K] (d m : ℕ)
    (v : Option (Fin (d+2)) → K) (b : Option (Fin (d+2))) :
    centeredTensorExtension d m v (fun x => centeredTensor b x) = v b := by
  cases b <;> simp [centeredTensorExtension,LinearMap.sum_apply,centeredTensorProbe_eval]

/-- For exactly one occurrence the sole relation is the zero-sum relation:
a value prescription extends if and only if its total is zero. -/
theorem centeredCoordinate_value_extension {K : Type} [Field K] (d : ℕ)
    (v : Option (Fin d) → K) :
    (∃ L : (Fin d → K) →ₗ[K] K,
      ∀ b, L (fun x => centeredCoordinate b x) = v b) ↔ ∑ a, v a = 0 := by
  constructor
  · rintro ⟨L,hL⟩
    have hzero : (∑ a : Option (Fin d), fun x => centeredCoordinate (K := K) a x) = 0 := by
      ext x
      simp only [Finset.sum_apply,Pi.zero_apply]
      exact centeredCoordinate_sum x
    have hh : ∑ a : Option (Fin d), L (fun x => centeredCoordinate a x) = 0 := by
      rw [← map_sum, hzero,map_zero]
    simpa [hL] using hh
  · intro hv
    let L : (Fin d → K) →ₗ[K] K := ∑ a : Fin d, v (some a) • LinearMap.proj a
    refine ⟨L,?_⟩
    intro b
    cases b with
    | none =>
      rw [Fintype.sum_option] at hv
      simp [L, LinearMap.sum_apply,centeredCoordinate]
      linear_combination -hv
    | some b => simp [L, LinearMap.sum_apply,centeredCoordinate]

/-- The actual product-coordinate tensor for the three present settings,
each repeated at least twice. This is the regrouped component that occurs
in the selected-word quotient. -/
def selectedTripleTensor {K : Type} [Field K] (d m₁ m₂ m₃ : ℕ)
    (a : Option (Fin (d+2)) × Option (Fin (d+2)) × Option (Fin (d+2)))
    (x : (Fin (m₁+2) → Fin (d+2)) × (Fin (m₂+2) → Fin (d+2)) ×
      (Fin (m₃+2) → Fin (d+2))) : K :=
  centeredTensor a.2.2 x.2.2 * centeredTensor a.2.1 x.2.1 *
    centeredTensor a.1 x.1

/-- Repeated selected labels are independent simultaneously across all three
tensor components, not just one setting at a time. -/
theorem selectedTripleTensor_linearIndependent {K : Type} [Field K]
    (d m₁ m₂ m₃ : ℕ) :
    LinearIndependent K (fun a : Option (Fin (d+2)) × Option (Fin (d+2)) × Option (Fin (d+2)) =>
      selectedTripleTensor (K := K) d m₁ m₂ m₃ a) := by
  rw [Fintype.linearIndependent_iff]
  intro z hz out
  have h (x₁ : Fin (m₁+2) → Fin (d+2)) (x₂ : Fin (m₂+2) → Fin (d+2))
      (x₃ : Fin (m₃+2) → Fin (d+2)) :
      ∑ a : Option (Fin (d+2)), ∑ b : Option (Fin (d+2)),
      ∑ c : Option (Fin (d+2)),
        z (a,b,c) * centeredTensor c x₃ * centeredTensor b x₂ *
          centeredTensor a x₁ = 0 := by
    have he := congrFun hz (x₁,x₂,x₃)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_prod_type, selectedTripleTensor, mul_assoc] using he
  have hA (x₂ : Fin (m₂+2) → Fin (d+2)) (x₃ : Fin (m₃+2) → Fin (d+2))
      (a : Option (Fin (d+2))) :
      ∑ b : Option (Fin (d+2)), ∑ c : Option (Fin (d+2)),
        z (a,b,c) * centeredTensor c x₃ * centeredTensor b x₂=0 := by
    apply centeredTensor_relation_zero d m₁
      (fun a => ∑ b : Option (Fin (d+2)), ∑ c : Option (Fin (d+2)),
        z (a,b,c) * centeredTensor c x₃ * centeredTensor b x₂) _ a
    intro x₁
    simpa only [Finset.sum_mul] using h x₁ x₂ x₃
  have hB (x₃ : Fin (m₃+2) → Fin (d+2)) (a b : Option (Fin (d+2))) :
      ∑ c : Option (Fin (d+2)), z (a,b,c) * centeredTensor c x₃=0 := by
    apply centeredTensor_relation_zero d m₂
      (fun b => ∑ c : Option (Fin (d+2)), z (a,b,c) * centeredTensor c x₃) _ b
    intro x₂
    simpa only [Finset.sum_mul] using hA x₂ x₃ a
  exact centeredTensor_relation_zero d m₃ (fun c => z (out.1,out.2.1,c))
    (fun x₃ => hB x₃ out.1 out.2.1) out.2.2

section ContextualDual

variable {A : Type} [AddCommGroup A] [Module ℝ A]
variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

/-- A concrete marginal of the selected-string parent. -/
def contextMarginal (G : (I → O) → A) (i : I) (a : O) : A :=
  ∑ s : I → O, if s i=a then G s else 0

theorem contextMarginal_functional_sum
    (G : (I → O) → A) (Y : I → O → (A →ₗ[ℝ] ℝ)) :
    ∑ i : I, ∑ a : O, Y i a (contextMarginal G i a) =
      ∑ s : I → O, ∑ i : I, Y i (s i) (G s) := by
  classical
  simp only [contextMarginal, map_sum]
  have hite (i : I) (a : O) (s : I → O) :
      Y i a (if s i=a then G s else 0) =
        if s i=a then Y i a (G s) else 0 := by
    split_ifs <;> simp
  simp_rw [hite]
  calc
    (∑ i : I, ∑ a : O, ∑ s : I → O, if s i=a then Y i a (G s) else 0) =
        ∑ i : I, ∑ s : I → O, ∑ a : O, if s i=a then Y i a (G s) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ s : I → O, ∑ i : I, ∑ a : O, if s i=a then Y i a (G s) else 0 := Finset.sum_comm
    _ = _ := by simp

/-- The actual regrouping identity for a normalized parent. No
global positivity of the functionals is required by this algebraic identity. -/
theorem contextual_dual_identity
    (G : (I → O) → A) (P : I → O → A) (unit : A)
    (C : A →ₗ[ℝ] ℝ) (Y : I → O → (A →ₗ[ℝ] ℝ)) (η : ℝ)
    (hG : ∑ s, G s = unit) (hY : ∑ i, ∑ a, Y i a (P i a) = 1) :
    C unit - η =
      (∑ s : I → O, (C (G s) - ∑ i : I, Y i (s i) (G s))) +
      (∑ i : I, ∑ a : O, Y i a (contextMarginal G i a - η • P i a)) := by
  have hc : (∑ s : I → O, C (G s)) = C unit := by
    rw [← map_sum, hG]
  have hη : (∑ i : I, ∑ a : O, η * Y i a (P i a)) = η := by
    simp_rw [← Finset.mul_sum]
    rw [hY, mul_one]
  simp_rw [map_sub, map_smul, smul_eq_mul]
  simp_rw [Finset.sum_sub_distrib]
  rw [hc, contextMarginal_functional_sum, hη]
  ring

/-- Positivity only on the evaluated selected parents and the evaluated local
marginal residuals suffices for a universal dual upper bound. -/
theorem contextual_dual_upper
    (G : (I → O) → A) (P : I → O → A) (unit : A)
    (C : A →ₗ[ℝ] ℝ) (Y : I → O → (A →ₗ[ℝ] ℝ)) (η : ℝ)
    (hG : ∑ s, G s = unit) (hY : ∑ i, ∑ a, Y i a (P i a) = 1)
    (hparent : ∀ s, 0 ≤ C (G s) - ∑ i, Y i (s i) (G s))
    (hmarg : ∀ i a, 0 ≤ Y i a (contextMarginal G i a - η • P i a)) :
    η ≤ C unit := by
  have h := contextual_dual_identity G P unit C Y η hG hY
  have hp : 0 ≤ ∑ s : I → O, (C (G s) - ∑ i : I, Y i (s i) (G s)) :=
    Finset.sum_nonneg fun s _ => hparent s
  have hm : 0 ≤ ∑ i : I, ∑ a : O, Y i a (contextMarginal G i a - η • P i a) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => hmarg i a
  linarith

end ContextualDual

section LocalSOS

variable {A : Type} [Ring A] [StarRing A] [Module ℝ A]

/-- Literal finite Hermitian sum-of-squares using only admissible local
amplitudes. The amplitude set can be a selected-outcome word subspace or
a larger marginal word subspace. -/
def LocalSOS (V : Set A) (g : A) : Prop :=
  ∃ m : ℕ, ∃ f : Fin m → A, (∀ j, f j ∈ V) ∧
    g = ∑ j, star (f j) * f j

theorem localSOS_functional_nonneg (V : Set A) (g : A)
    (L : A →ₗ[ℝ] ℝ)
    (hL : ∀ f ∈ V, 0 ≤ L (star f * f))
    (hg : LocalSOS V g) : 0 ≤ L g := by
  rcases hg with ⟨m,f,hf,rfl⟩
  rw [map_sum]
  exact Finset.sum_nonneg fun j _ => hL (f j) (hf j)

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

/-- Actual selected-parent and concrete-marginal local SOS dual bound.
The amplitude domains are separate, as in the restricted hierarchy;
no globally positive functional or full-algebra Gram is assumed. -/
theorem contextual_localSOS_upper
    (G : (I → O) → A) (P : I → O → A)
    (C : A →ₗ[ℝ] ℝ) (Y : I → O → (A →ₗ[ℝ] ℝ)) (η : ℝ)
    (VP : (I → O) → Set A) (VM : I → O → Set A)
    (hG : ∑ s, G s = 1) (hY : ∑ i, ∑ a, Y i a (P i a) = 1)
    (hparent : ∀ s, LocalSOS (VP s) (G s))
    (hmarg : ∀ i a, LocalSOS (VM i a) (contextMarginal G i a - η • P i a))
    (hposP : ∀ s f, f ∈ VP s →
      0 ≤ C (star f * f) - ∑ i, Y i (s i) (star f * f))
    (hposM : ∀ i a f, f ∈ VM i a → 0 ≤ Y i a (star f * f)) :
    η ≤ C 1 := by
  apply contextual_dual_upper G P 1 C Y η hG hY
  · intro s
    let L : A →ₗ[ℝ] ℝ := C - ∑ i : I, Y i (s i)
    have hL : ∀ f ∈ VP s, 0 ≤ L (star f * f) := by
      intro f hf
      simpa [L, LinearMap.sum_apply] using hposP s f hf
    have h := localSOS_functional_nonneg (VP s) (G s) L hL (hparent s)
    simpa [L, LinearMap.sum_apply] using h
  · intro i a
    exact localSOS_functional_nonneg (VM i a) _ (Y i a) (hposM i a) (hmarg i a)

end LocalSOS
end D5.S3.Quantum.Measurement.HigherUnbiased.ContextualCore
