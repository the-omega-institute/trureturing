/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/MomentSums
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/MomentSums
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Grouping cubic and quartic trace expectations by edge multiplicity. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.WordPatterns

/-! Grouping cubic and quartic trace expectations by edge multiplicity. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped unitInterval BigOperators
set_option autoImplicit false

namespace Jadav42427
noncomputable section
open Classical

abbrev DistinctPair (E : Type*) := {x : E × E // x.1 ≠ x.2}

def quarticWord {E : Type*} : E ⊕ (DistinctPair E × Fin 3) → Fin 4 → E
  | .inl a => fun _ ↦ a
  | .inr (ab, j) => pairedWord ab.val.1 ab.val.2 j

theorem quarticWord_injective {E : Type*} : Function.Injective (quarticWord (E := E)) := by
  intro x y h
  have h0 := congrFun h (0 : Fin 4)
  have h1 := congrFun h (1 : Fin 4)
  have h2 := congrFun h (2 : Fin 4)
  have h3 := congrFun h (3 : Fin 4)
  rcases x with a | ⟨ab,i⟩ <;> rcases y with b | ⟨cd,j⟩
  · exact congrArg Sum.inl h0
  · have hn := cd.property
    fin_cases j <;> simp [quarticWord, pairedWord] at h0 h1 h2 h3 <;> grind
  · have hn := ab.property
    fin_cases i <;> simp [quarticWord, pairedWord] at h0 h1 h2 h3 <;> grind
  · have hab := ab.property
    have hcd := cd.property
    fin_cases i <;> fin_cases j <;>
      simp [quarticWord, pairedWord] at h0 h1 h2 h3 <;>
      grind

def quarticWordEquiv (E : Type*) :
    (E ⊕ (DistinctPair E × Fin 3)) ≃ {w : Fin 4 → E // NoSingleton w} :=
  Equiv.ofBijective
    (fun x ↦ ⟨quarticWord x, by
       rcases x with a | ⟨ab,i⟩
       · exact noSingleton_const (by decide : 2 ≤ 4) a
       · exact noSingleton_pairedWord _ _ i⟩)
    ⟨fun _ _ h ↦ quarticWord_injective (congrArg Subtype.val h), fun w ↦ by
     rcases noSingleton_four w.val w.property with ⟨a,ha⟩ | ⟨a,b,j,hab,h⟩
     · exact ⟨.inl a, Subtype.ext ha.symm⟩
     · exact ⟨.inr (⟨(a,b),hab⟩,j), Subtype.ext h.symm⟩⟩

def cubicWordEquiv (E : Type*) : E ≃ {w : Fin 3 → E // NoSingleton w} :=
  Equiv.ofBijective (fun a ↦ ⟨fun _ ↦ a, noSingleton_const (by decide : 2 ≤ 3) a⟩)
    ⟨fun _ _ h ↦ congrFun (congrArg Subtype.val h) 0, fun w ↦
      ⟨w.val 0, Subtype.ext (noSingleton_three w.val w.property).symm⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

def wordWeight (p : I) {k : ℕ} (w : Fin k → Edge V) : ℝ :=
  ∏ e, bernMoment p (multiplicity w e)

theorem wordWeight_eq_integral (p : I) {k : ℕ} (w : Fin k → Edge V) :
    wordWeight p w = ∫ G, wordCoeff (fun e ↦ edgeVar p e G) w ∂graphLaw V p :=
  (integral_wordCoeff p w).symm

theorem wordWeight_const (p : I) (k : ℕ) (a : Edge V) :
    wordWeight p (fun _ : Fin k ↦ a) = bernMoment p k := by
  rw [wordWeight_eq_integral]
  simpa [wordCoeff] using integral_edgeVar_pow p a k

theorem wordWeight_paired (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a b : Edge V) (hab : a ≠ b) (i : Fin 3) :
    wordWeight p (pairedWord a b i) = 1 := by
  rw [wordWeight_eq_integral]
  have hw (G : SimpleGraph V) :
      wordCoeff (fun e ↦ edgeVar p e G) (pairedWord a b i) =
      ((fun H ↦ edgeVar p a H ^ 2) * (fun H ↦ edgeVar p b H ^ 2)) G := by
    fin_cases i <;> simp [wordCoeff, pairedWord, Fin.prod_univ_succ] <;> ring
  simp_rw [hw]
  have h := ((edgeVar_indep p).indepFun hab).comp
    (measurable_id.pow_const 2 : Measurable (fun x : ℝ ↦ x ^ 2))
    (measurable_id.pow_const 2 : Measurable (fun x : ℝ ↦ x ^ 2))
  have ha := ((edgeVar_measurable p a).pow_const 2).aestronglyMeasurable (μ := graphLaw V p)
  have hb := ((edgeVar_measurable p b).pow_const 2).aestronglyMeasurable (μ := graphLaw V p)
  simpa [Function.comp_def, integral_edgeVar_pow, bernMoment_two p hp hq] using
    h.integral_mul_eq_mul_integral ha hb

theorem sum_wordWeight_trace_noSingleton (p : I) (M : Edge V → Matrix V V ℝ) (k : ℕ) :
    (∑ w : Fin k → Edge V, wordWeight p w * trace (wordMatrix M w)) =
      ∑ w : {w : Fin k → Edge V // NoSingleton w},
        wordWeight p w.val * trace (wordMatrix M w.val) := by
  have hz (w : Fin k → Edge V) (hw : ¬ NoSingleton w) : wordWeight p w = 0 := by
    obtain ⟨e, he⟩ := singleton_of_not_noSingleton hw
    rw [wordWeight_eq_integral, integral_wordCoeff_singleton p w e he]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ NoSingleton]
  suffices (∑ w ∈ Finset.univ.filter (¬ NoSingleton ·),
      wordWeight p w * trace (wordMatrix M w)) = 0 by
    rw [this, add_zero]
    exact Finset.sum_subtype _ (by simp) _
  apply Finset.sum_eq_zero
  intro w hw
  rw [hz w (Finset.mem_filter.mp hw).2, zero_mul]

theorem wordMatrix_const (M : Edge V → Matrix V V ℝ) (k : ℕ) (a : Edge V) :
    wordMatrix M (fun _ : Fin k ↦ a) = (M a)^k := by
  induction k with
  | zero => simp [wordMatrix]
  | succ k ih => rw [wordMatrix, ih, pow_succ']

theorem sum_wordWeight_trace_three (p : I) (M : Edge V → Matrix V V ℝ) :
    (∑ w : Fin 3 → Edge V, wordWeight p w * trace (wordMatrix M w)) =
      ∑ a, bernMoment p 3 * trace ((M a)^3) := by
  rw [sum_wordWeight_trace_noSingleton]
  symm
  apply Fintype.sum_equiv (cubicWordEquiv (Edge V))
  intro a
  change _ = wordWeight p (fun _ : Fin 3 ↦ a) * trace (wordMatrix M (fun _ : Fin 3 ↦ a))
  rw [wordWeight_const, wordMatrix_const]

theorem sum_wordWeight_trace_four (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (M : Edge V → Matrix V V ℝ) :
    (∑ w : Fin 4 → Edge V, wordWeight p w * trace (wordMatrix M w)) =
      (∑ a, bernMoment p 4 * trace ((M a)^4)) +
        ∑ ab : DistinctPair (Edge V), ∑ j : Fin 3,
          trace (wordMatrix M (pairedWord ab.val.1 ab.val.2 j)) := by
  rw [sum_wordWeight_trace_noSingleton]
  let f (x : Edge V ⊕ (DistinctPair (Edge V) × Fin 3)) :=
    wordWeight p (quarticWord x) * trace (wordMatrix M (quarticWord x))
  have h := (quarticWordEquiv (Edge V)).sum_comp
    (fun w ↦ wordWeight p w.val * trace (wordMatrix M w.val))
  change (∑ x, f x) = _ at h
  rw [← h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · simp [f, quarticWord, wordWeight_const, wordMatrix_const]
  · simp only [f, quarticWord]
    apply Finset.sum_congr rfl
    intro ab _
    simp_rw [wordWeight_paired p hp hq _ _ ab.property, one_mul]

end
end Jadav42427
