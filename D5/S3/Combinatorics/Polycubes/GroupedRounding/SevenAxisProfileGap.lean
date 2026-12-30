/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisProfileGap
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pair-price bounds compute the floor gap for an odd number of axes. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic

/-! The same gap calculation interprets a catalogue certificate and a physical pair profile. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails.SevenCatalog

open D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic.Certificate

def leastBound (bound : Fin 4 → ℤ) : ℤ :=
  (List.ofFn bound).min?.getD 0

theorem leastBound_spec (bound : Fin 4 → ℤ) :
    IsLeast (Set.range bound) (leastBound bound) := by
  unfold leastBound
  cases h : (List.ofFn bound).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp h
    exact (by simpa using congrArg List.length empty : False).elim
  | some x =>
    have hx := List.min?_eq_some_iff.mp h
    refine ⟨?_, ?_⟩
    · exact List.mem_ofFn.mp hx.1
    · rintro _ ⟨i, rfl⟩
      exact hx.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

def gridMaximum (bound : Fin 2 → Fin 4 → ℤ) : ℤ :=
  max (leastBound (bound 0) / 2) (leastBound (bound 1) / 2)

theorem gridMaximum_spec (bound : Fin 2 → Fin 4 → ℤ) :
    IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ bound e i} (gridMaximum bound) := by
  have attain (e : Fin 2) (i : Fin 4) : 2 * (leastBound (bound e) / 2) ≤ bound e i := by
    have low : leastBound (bound e) ≤ bound e i := (leastBound_spec (bound e)).2 ⟨i, rfl⟩
    omega
  have upper (e : Fin 2) (z : ℤ) (fit : ∀ i : Fin 4, 2 * z ≤ bound e i) :
      z ≤ leastBound (bound e) / 2 := by
    obtain ⟨i, eq⟩ := (leastBound_spec (bound e)).1
    have h := fit i
    rw [eq] at h
    omega
  constructor
  · by_cases ordered : leastBound (bound 0) / 2 ≤ leastBound (bound 1) / 2
    · rw [gridMaximum, max_eq_right ordered]
      exact ⟨1, attain 1⟩
    · rw [gridMaximum, max_eq_left (le_of_not_ge ordered)]
      exact ⟨0, attain 0⟩
  · rintro z ⟨e, fit⟩
    have h := upper e z fit
    fin_cases e
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)

def profileReal (size : ℤ) (real : Fin 3 → ℤ × ℤ) (r : Nat) : Fin 4 → ℤ :=
  realBounds size r (priceAt r (real 0)) (priceAt r (real 1)) (priceAt r (real 2))

def profileGrid (size : ℤ) (grid : Fin 2 → Fin 3 → ℤ × ℤ)
    (r : Nat) (e : Fin 2) : Fin 4 → ℤ :=
  gridBounds size (size * (r / 2 : Nat)) (priceAt r (grid e 0)) (priceAt r (grid e 1)) (priceAt r (grid e 2))

def profileGap (size : ℤ) (real : Fin 3 → ℤ × ℤ)
    (grid : Fin 2 → Fin 3 → ℤ × ℤ) (r : Nat) : ℤ :=
  (leastBound (profileReal size real r) - 4 * gridMaximum (profileGrid size grid r) - 2) / 4

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails.SevenCatalog
