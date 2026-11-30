/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Compression
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Compression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Grouping equal rows preserves the Gram form and bounds each type mass. -/

import D5.S3.Quantum.Schatten.NikiforovS6.SpectralReduction

/-! Gram compression, mass constraints, and switching of symmetric sign matrices. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix
open scoped BigOperators

/-- Relative cardinality of the fiber of a row type. -/
noncomputable def frequency {ι τ : Type*} [Fintype ι] [DecidableEq τ] (f : ι → τ) (t : τ) :
    ℝ := ((Finset.univ.filter fun i => f i = t).card : ℝ) / Fintype.card ι

private theorem sum_frequency_mul {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (f : ι → τ) (v : τ → ℝ) :
    (∑ t, frequency f t * v t) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, v (f i) := by
  have h := Finset.sum_fiberwise (s := (Finset.univ : Finset ι)) f (fun i => v (f i))
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hh : (∑ i ∈ Finset.univ.filter (fun i => f i = t), v (f i)) =
      ((Finset.univ.filter (fun i => f i = t)).card : ℝ) * v t := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [hh, frequency]
  ring

/-- The compressed Gram matrix is the frequency-weighted sum of the type
outer products, including zero weights for unused types. -/
theorem gram_eq_weighted_types {ι τ k : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (f : ι → τ) (v : τ → k → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ •
      ((Matrix.of (fun i j => v (f i) j) : Matrix ι k ℝ)ᵀ * (Matrix.of (fun i j => v (f i) j) : Matrix ι k ℝ))) =
      Matrix.of (fun i j => ∑ t, frequency f t * (v t i * v t j)) := by
  ext i j
  exact (sum_frequency_mul f (fun t => v t i * v t j)).symm

/-- A symmetric sign matrix with squared spectral bound (s^2) cannot place
more than (s^2/n^2) of its mass on any single column type. -/
theorem frequency_le_of_projection {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq τ] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hSign : IsSignMatrix A) {s : ℝ} (hs : 0 < s)
    (hP : (1 - (s^2)⁻¹ • (A * A)).PosSemidef)
    (f : ι → τ) (hf : ∀ i j, f i = f j → A.col i = A.col j) (t : τ) :
    frequency f t ≤ s^2 / (Fintype.card ι : ℝ)^2 := by
  classical
  let F := Finset.univ.filter (fun i => f i = t)
  let x : ι → ℝ := fun i => if i ∈ F then 1 else 0
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  by_cases hF : F.Nonempty
  · obtain ⟨j, hj⟩ := hF
    have hfiber : ∀ k ∈ F, A.col k = A.col j := fun k hk =>
      hf k j ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hj).2.symm)
    have hAx : A *ᵥ x = fun i => (F.card : ℝ) * A i j := by
      funext i
      simp only [mulVec, dotProduct, x, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      calc
        ∑ k ∈ Finset.univ.filter (fun k => k ∈ F), A i k =
            ∑ _ ∈ F, A i j := by
          have he : Finset.univ.filter (fun k => k ∈ F) = F := by ext; simp
          rw [he]
          exact Finset.sum_congr rfl (fun k hk => congrFun (hfiber k hk) i)
        _ = _ := by simp [nsmul_eq_mul]
    have hx : x ⬝ᵥ x = F.card := by
      simp only [dotProduct, x, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      simp
    have hAxSq : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = (Fintype.card ι : ℝ) * (F.card : ℝ)^2 := by
      rw [hAx]
      have hh (i : ι) : ((F.card : ℝ) * A i j) * ((F.card : ℝ) * A i j) =
          (F.card : ℝ)^2 := by
        rcases hSign i j with h | h <;> rw [h] <;> ring
      simp [dotProduct, hh, nsmul_eq_mul]
    have hQ : x ⬝ᵥ ((A * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, hA.eq]
    have h := hP.dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hx, hQ, hAxSq] at h
    have hm : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (show F.Nonempty from ⟨j, hj⟩)
    have hs2 : 0 < s^2 := by positivity
    have hh : (Fintype.card ι : ℝ) * (F.card : ℝ)^2 ≤ F.card * s^2 := by
      apply (div_le_iff₀ hs2).mp
      rw [div_eq_inv_mul]
      linarith
    change (F.card : ℝ) / Fintype.card ι ≤ _
    apply (div_le_div_iff₀ hn (by positivity)).2
    have hcancel : (Fintype.card ι : ℝ) * F.card ≤ s^2 := by
      apply le_of_mul_le_mul_left _ hm
      nlinarith only [hh]
    nlinarith only [mul_le_mul_of_nonneg_right hcancel hn.le]
  · have h0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) / Fintype.card ι ≤ _
    rw [h0]
    simp
    positivity

/-- Trace zero of a sign matrix makes each diagonal-sign class carry half the
mass. The type map may also contain unused labels. -/
theorem half_mass_of_trace_zero {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq τ] [Nonempty ι] (f : ι → τ) (sign : τ → Bool)
    (A : Matrix ι ι ℝ) (htrace : A.trace = 0)
    (hdiag : ∀ i, A i i = if sign (f i) then 1 else -1) :
    (∑ t ∈ Finset.univ.filter (fun t => sign t = true), frequency f t) = 1 / 2 ∧
    (∑ t ∈ Finset.univ.filter (fun t => sign t = false), frequency f t) = 1 / 2 := by
  classical
  let p := Finset.univ.filter (fun t => sign t = true)
  let q := Finset.univ.filter (fun t => sign t = false)
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by dsimp [n]; positivity
  have hcard (s : Finset τ) :
      (∑ t ∈ s, frequency f t) = ((Finset.univ.filter fun i => f i ∈ s).card : ℝ) / n := by
    simp only [frequency, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, n]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
  rw [hcard p, hcard q]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i => sign (f i) = true) (f := fun _ => (1 : ℝ))
  have ht : ((Finset.univ.filter fun i => sign (f i) = true).card : ℝ) -
      ((Finset.univ.filter fun i => sign (f i) = false).card : ℝ) = 0 := by
    simpa [Matrix.trace, hdiag, Finset.sum_ite, sub_eq_add_neg] using htrace
  have hsplit' : ((Finset.univ.filter fun i => sign (f i) = true).card : ℝ) +
      ((Finset.univ.filter fun i => sign (f i) = false).card : ℝ) = n := by
    simpa [n] using hsplit
  simp only [p, q, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> apply (div_eq_iff hn.ne').2 <;> linarith

end D5.S3.Quantum.Schatten.NikiforovS6
