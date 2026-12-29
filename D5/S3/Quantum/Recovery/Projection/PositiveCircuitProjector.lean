/- GID: D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/PositiveCircuitProjector
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Finset.Max, mathlib/module/Mathlib.Data.Matrix.Basic, mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Push]
   utility: none
   digest: Exact nonnegative finite idempotent support and rank-one block factorization. -/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

set_option autoImplicit false

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.PositiveCircuitProjector

variable {I : Type*} [Fintype I]

def Fixed (P : I → I → ℝ) (u : I → ℝ) : Prop :=
  ∀ i, (∑ j, P i j * u j) = u i

def Idempotent (P : I → I → ℝ) : Prop :=
  ∀ i j, (∑ k, P i k * P k j) = P i j

theorem support_transitive (P : I → I → ℝ) (hn : ∀ i j, 0 ≤ P i j)
    (hidem : Idempotent P) (i j k : I) (hij : 0 < P i j) (hjk : 0 < P j k) :
    0 < P i k := by
  classical
  rw [← hidem i k]
  exact lt_of_lt_of_le (mul_pos hij hjk)
    (Finset.single_le_sum (fun a _ => mul_nonneg (hn i a) (hn a k)) (Finset.mem_univ j))

theorem support_reflexive (P : I → I → ℝ) (u : I → ℝ)
    (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i j, P i j = P j i)
    (hidem : Idempotent P) (hu : ∀ i, 0 < u i) (hf : Fixed P u) (i : I) :
    0 < P i i := by
  classical
  have he : ∃ j, 0 < P i j := by
    by_contra h
    push Not at h
    have hz (j : I) : P i j = 0 := le_antisymm (h j) (hn i j)
    have H := hf i
    simp only [hz, zero_mul, Finset.sum_const_zero] at H
    linarith [hu i]
  obtain ⟨j,hj⟩ := he
  exact support_transitive P hn hidem i j i hj (hs i j ▸ hj)

theorem positive_fixed_proportional [Nonempty I] (P : I → I → ℝ) (u v : I → ℝ)
    (hp : ∀ i j, 0 < P i j) (hu : ∀ i, 0 < u i)
    (hfu : Fixed P u) (hfv : Fixed P v) :
    ∃ c : ℝ, ∀ i, v i = c * u i := by
  classical
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset I)
    (fun j => v j / u j) Finset.univ_nonempty
  let c := v i / u i
  have hn (j : I) : 0 ≤ v j - c * u j := by
    have h := hmin j (Finset.mem_univ j)
    exact sub_nonneg.mpr ((le_div_iff₀ (hu j)).mp h)
  have hz : v i - c * u i = 0 := by
    dsimp [c]
    rw [div_mul_cancel₀ _ (ne_of_gt (hu i)), sub_self]
  have hf (a : I) : (∑ j, P a j * (v j - c * u j)) = v a - c * u a := by
    simp_rw [mul_sub, show ∀ j, P a j * (c * u j) = c * (P a j * u j) from fun j => by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hfv a, hfu a]
  have H := (hf i).trans hz
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (le_of_lt (hp i j)) (hn j))).mp H
  refine ⟨c, fun j => ?_⟩
  have hj := hzero j (Finset.mem_univ j)
  have := (mul_eq_zero.mp hj).resolve_left (ne_of_gt (hp i j))
  linarith

theorem positive_idempotent_columns [Nonempty I] (P : I → I → ℝ)
    (hp : ∀ i j, 0 < P i j) (hi : Idempotent P) (a b : I) :
    ∃ c : ℝ, ∀ i, P i b = c * P i a :=
  positive_fixed_proportional P (fun i => P i a) (fun i => P i b)
    hp (fun i => hp i a) (fun i => hi i a) (fun i => hi i b)

/-- The complete support block of a symmetric nonnegative idempotent
has proportional columns, even when entries outside that block are zero. -/
theorem nonnegative_idempotent_block_columns (P : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i j, P i j = P j i)
    (hi : Idempotent P) (a b : I) (hab : 0 < P a b) :
    ∀ i, P i b * P a a = P a b * P i a := by
  classical
  have hba : 0 < P b a := hs a b ▸ hab
  have haa := support_transitive P hn hi a b a hab hba
  let S := (Finset.univ : Finset I).filter (fun i => 0 < P i a)
  have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,haa⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S (fun i => P i b / P i a) ⟨a,ha⟩
  let c := P j b / P j a
  have hja : 0 < P j a := (Finset.mem_filter.mp hj).2
  have hnsub (i : I) : 0 ≤ P i b - c * P i a := by
    by_cases e : i ∈ S
    · have hia := (Finset.mem_filter.mp e).2
      exact sub_nonneg.mpr ((le_div_iff₀ hia).mp (hmin i e))
    · have hnot : ¬ 0 < P i a := fun h => e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hz : P i a = 0 := le_antisymm (le_of_not_gt hnot) (hn i a)
      rw [hz, mul_zero, sub_zero]
      exact hn i b
  have hzj : P j b - c * P j a = 0 := by
    dsimp [c]
    rw [div_mul_cancel₀ _ (ne_of_gt hja), sub_self]
  have hf (i : I) : (∑ l, P i l * (P l b - c * P l a)) = P i b - c * P i a := by
    simp_rw [mul_sub, show ∀ l, P i l * (c * P l a) = c * (P i l * P l a) from fun l => by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hi i b, hi i a]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => mul_nonneg (hn j l) (hnsub l))).mp ((hf j).trans hzj)
  have hprop (i : I) : P i b = c * P i a := by
    by_cases e : i ∈ S
    · have hia := (Finset.mem_filter.mp e).2
      have hai : 0 < P a i := hs i a ▸ hia
      have hji := support_transitive P hn hi j a i hja hai
      have h := hzero i (Finset.mem_univ i)
      have := (mul_eq_zero.mp h).resolve_left (ne_of_gt hji)
      linarith
    · have hnot : ¬ 0 < P i a := fun h => e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hzeroA : P i a = 0 := le_antisymm (le_of_not_gt hnot) (hn i a)
      have hnotB : ¬ 0 < P i b := fun h => hnot (support_transitive P hn hi i b a h hba)
      have hzeroB : P i b = 0 := le_antisymm (le_of_not_gt hnotB) (hn i b)
      rw [hzeroA,hzeroB,mul_zero]
  intro i
  rw [hprop i, hprop a]
  ring

theorem support_columns_iff (P : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i j, P i j = P j i)
    (hi : Idempotent P) (a b i : I) (hab : 0 < P a b) :
    0 < P i a ↔ 0 < P i b := by
  constructor
  · intro h
    exact support_transitive P hn hi i a b h hab
  · intro h
    exact support_transitive P hn hi i b a h (hs a b ▸ hab)

theorem block_outer_product (P : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i j, P i j = P j i)
    (hi : Idempotent P) (a b i : I) (hab : 0 < P a b) :
    P i b = P i a * P b a / P a a := by
  have hba : 0 < P b a := hs a b ▸ hab
  have haa := support_transitive P hn hi a b a hab hba
  apply (eq_div_iff (ne_of_gt haa)).mpr
  rw [nonnegative_idempotent_block_columns P hn hs hi a b hab i, hs a b]
  ring

theorem nonnegative_ray_projection {A : Type*} [Fintype A]
    (u : A → I → ℝ) (hu : ∀ a i, 0 ≤ u a i) :
    ∀ i j, 0 ≤ ∑ a, u a i * u a j / (∑ l, (u a l)^2) := by
  intro i j
  apply Finset.sum_nonneg
  intro a _
  apply div_nonneg (mul_nonneg (hu a i) (hu a j))
  exact Finset.sum_nonneg (fun l _ => sq_nonneg _)


/-- Coordinate fixed point is the usual Mathlib matrix-vector fixed point. -/
theorem fixed_iff_mulVec (P : Matrix I I ℝ) (u : I → ℝ) :
    Fixed P u ↔ P.mulVec u = u := by
  constructor
  · intro h
    funext i
    simpa [Matrix.mulVec_apply, dotProduct, Matrix.row] using h i
  · intro h i
    simpa [Matrix.mulVec_apply, dotProduct, Matrix.row] using congrFun h i

/-- Coordinate idempotence is the usual Mathlib matrix equality. -/
theorem idempotent_iff_mul (P : Matrix I I ℝ) :
    Idempotent P ↔ P * P = P := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    simpa [Matrix.mul_apply] using h i j
  · intro h i j
    simpa [Matrix.mul_apply] using congrFun (congrFun h i) j

theorem matrix_positive_projector_block (P : Matrix I I ℝ)
    (hn : ∀ i j, 0 ≤ P i j) (hs : P.transpose = P) (hi : P*P = P)
    (a b i : I) (hab : 0 < P a b) :
    P i b = P i a * P b a / P a a := by
  apply block_outer_product P hn (fun i j => ?_) ((idempotent_iff_mul P).2 hi) a b i hab
  have h := congrFun (congrFun hs j) i
  simpa using h


end D5.S3.Quantum.Recovery.Projection.PositiveCircuitProjector
