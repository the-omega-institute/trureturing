/- GID: D5/S3/Geometry/Lorentz/DirichletExitBudget
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/DirichletExitBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unique finite discrete Dirichlet profile for a constant source. -/

module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Geometry.Lorentz.DirichletExitBudget

/-- A constant-source second difference with zero endpoint values has
the quadratic Dirichlet profile on the entire finite interval. -/
theorem exit_profile_iff (N : ℕ) (source : ℝ) (f : ℕ → ℝ) :
    (f 0 = 0 ∧ f (N + 1) = 0 ∧
      ∀ k < N, 2 * f (k + 1) - f k - f (k + 2) = 2 * source) ↔
    ∀ k ≤ N + 1, f k = source * (k : ℝ) * ((N : ℝ) + 1 - (k : ℝ)) := by
  let profile : ℕ → ℝ := fun k => source * (k : ℝ) * ((N : ℝ) + 1 - (k : ℝ))
  have hprofile₀ : profile 0 = 0 := by simp [profile]
  have hprofileEnd : profile (N + 1) = 0 := by simp [profile, Nat.cast_add]
  have hprofile (k : ℕ) :
      2 * profile (k + 1) - profile k - profile (k + 2) = 2 * source := by
    simp only [profile, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  change _ ↔ ∀ k ≤ N + 1, f k = profile k
  constructor
  · rintro ⟨hf₀, hfEnd, hf⟩
    let residual : ℕ → ℝ := fun k => f k - profile k
    have hzero : residual 0 = 0 := by simp [residual, hf₀, hprofile₀]
    have hend : residual (N + 1) = 0 := by simp [residual, hfEnd, hprofileEnd]
    have hhom (k : ℕ) (hk : k < N) :
        2 * residual (k + 1) - residual k - residual (k + 2) = 0 := by
      dsimp only [residual]
      linarith only [hf k hk, hprofile k]
    have hline (k : ℕ) (hk : k ≤ N) :
        residual k = (k : ℝ) * residual 1 ∧
        residual (k + 1) = ((k : ℝ) + 1) * residual 1 := by
      induction k with
      | zero => simp [hzero]
      | succ k ih =>
        obtain ⟨hleft, hright⟩ := ih (by omega)
        constructor
        · simpa only [Nat.cast_succ] using hright
        · change residual (k + 2) = ((↑(k + 1) : ℝ) + 1) * residual 1
          calc
            residual (k + 2) = 2 * residual (k + 1) - residual k := by
              linarith only [hhom k (by omega)]
            _ = ((↑(k + 1) : ℝ) + 1) * residual 1 := by
              rw [hleft, hright, Nat.cast_add, Nat.cast_one]
              ring
    have hprod : ((N : ℝ) + 1) * residual 1 = 0 :=
      (hline N le_rfl).2.symm.trans hend
    have hfirst : residual 1 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (by positivity)
    intro k hk
    have hresidual : residual k = 0 := by
      by_cases h : k ≤ N
      · simpa [hfirst] using (hline k h).1
      · have : k = N + 1 := by omega
        simpa [this] using hend
    exact sub_eq_zero.mp hresidual
  · intro h
    refine ⟨(h 0 (by omega)).trans hprofile₀,
      (h (N + 1) le_rfl).trans hprofileEnd, ?_⟩
    intro k hk
    rw [h (k + 1) (by omega), h k (by omega), h (k + 2) (by omega)]
    exact hprofile k

end D5.S3.Geometry.Lorentz.DirichletExitBudget
