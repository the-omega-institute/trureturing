/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/WordPatterns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/WordPatterns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classification of singleton-free cubic and quartic words. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.SecondMoment

/-! Classification of singleton-free cubic and quartic words. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped unitInterval BigOperators
set_option autoImplicit false

namespace Jadav42427
noncomputable section

def NoSingleton {E : Type*} {k : ℕ} (w : Fin k → E) : Prop :=
  ∀ i, ∃ j, j ≠ i ∧ w j = w i

theorem singleton_of_not_noSingleton {E : Type*} {k : ℕ} {w : Fin k → E}
    (h : ¬ NoSingleton w) : ∃ e, multiplicity w e = 1 := by
  unfold NoSingleton at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine ⟨w i, Finset.card_eq_one.mpr ⟨i, ?_⟩⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hj ↦ by by_contra hji; exact hi j hji hj, fun hj ↦ congrArg w hj⟩

theorem noSingleton_three {E : Type*} (w : Fin 3 → E) (h : NoSingleton w) :
    w = fun _ ↦ w 0 := by
  have h' (i : Fin 3) : ∃ j, j ≠ i ∧ w j = w i := h i
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero] at h0 h1 h2
  funext i
  fin_cases i <;> grind

def pairedWord {E : Type*} (a b : E) (j : Fin 3) : Fin 4 → E :=
  ![![a,a,b,b], ![a,b,a,b], ![a,b,b,a]] j

theorem noSingleton_four {E : Type*} (w : Fin 4 → E) (h : NoSingleton w) :
    (∃ a, w = fun _ ↦ a) ∨ ∃ a b j, a ≠ b ∧ w = pairedWord a b j := by
  have h' (i : Fin 4) : ∃ j, j ≠ i ∧ w j = w i := h i
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero] at h0 h1 h2 h3
  by_cases h01 : w 0 = w 1
  · by_cases h02 : w 0 = w 2
    · left
      refine ⟨w 0, ?_⟩
      funext i
      fin_cases i <;> grind
    · right
      refine ⟨w 0, w 2, 0, h02, ?_⟩
      funext i
      fin_cases i <;> simp [pairedWord] <;> grind
  · by_cases h02 : w 0 = w 2
    · right
      refine ⟨w 0, w 1, 1, h01, ?_⟩
      funext i
      fin_cases i <;> simp [pairedWord] <;> grind
    · right
      refine ⟨w 0, w 1, 2, h01, ?_⟩
      funext i
      fin_cases i <;> simp [pairedWord] <;> grind

theorem noSingleton_const {E : Type*} {k : ℕ} (hk : 2 ≤ k) (a : E) :
    NoSingleton (fun _ : Fin k ↦ a) := by
  intro i
  let x : Fin k := ⟨0, by omega⟩
  let y : Fin k := ⟨1, by omega⟩
  by_cases h : x = i
  · exact ⟨y, by subst i; intro hy; have hh := congrArg Fin.val hy; change 1 = 0 at hh; omega, rfl⟩
  · exact ⟨x, h, rfl⟩

theorem noSingleton_pairedWord {E : Type*} (a b : E) (j : Fin 3) :
    NoSingleton (pairedWord a b j) := by
  intro i
  fin_cases j <;> fin_cases i <;> first
    | exact ⟨0, by decide, rfl⟩
    | exact ⟨1, by decide, rfl⟩
    | exact ⟨2, by decide, rfl⟩
    | exact ⟨3, by decide, rfl⟩

end
end Jadav42427
