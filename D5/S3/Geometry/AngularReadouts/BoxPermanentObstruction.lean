/- GID: D5/S3/Geometry/AngularReadouts/BoxPermanentObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BoxPermanentObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single shared nonnegative monomial slot table with native interval windows admits no rational monomial projection to the generic six by six permanent, for any coordinate box or digit depth. -/
import D5.S3.Geometry.AngularReadouts.FirstGateCoordinates
import D5.S3.Geometry.AngularReadouts.SecondGateSearch

namespace D5.S3.Geometry.AngularReadouts.BoxPermanentObstruction
open IntervalSlotReader ShiftedPrefixWitness SaturatedWindowObstruction BoundedSlotPermanent
open SaturatedSlotMultiplicity IntervalTape RunCoefficientWitness MvPolynomial
set_option autoImplicit false

/-- Exactly two six-gate records satisfy the relaxed phase conditions. -/
theorem candidates (a : WordIndex 5) :
    candidate (gatesOf a) ↔ gatesOf a=first ∨ gatesOf a=second := by
  constructor
  · intro h
    apply ThirdGateSearch.cover_of_two_positions _ a h
    intro pre tail early len _ cand
    cases pre with
    | nil => exact (FirstGateCoordinates.excluded tail (by simpa using len) cand).elim
    | cons g pre =>
      have empty : pre=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at early; omega)
      subst pre
      exact (SecondGateSearch.excluded g tail (by simp at len; omega) cand).elim
  · rintro (h|h)
    · exact h ▸ examples_viable.1
    · exact h ▸ examples_viable.2

/-- A fixed coordinate cap admits at most one of the two candidate tapes. -/
theorem unique_at_cap (B : ℕ) (a b : WordIndex 5)
    (viable : ∀ u ∈ [a,b], candidate (gatesOf u) ∧ TernaryWindowWitness.cost 0 (gatesOf u)≤B ∧
      ∀ t : Phase, B<upper t (gatesOf u)) : gatesOf a=gatesOf b := by
  obtain ⟨ha,la,ua⟩ := viable a (by simp)
  obtain ⟨hb,lb,ub⟩ := viable b (by simp)
  rcases (candidates a).mp ha with ea|ea <;> rcases (candidates b).mp hb with eb|eb
  · exact ea.trans eb.symm
  · rw [ea] at la ua
    rw [eb] at lb ub
    have left := (examples B).1.mp ⟨la,ua⟩
    have right := (examples B).2.mp ⟨lb,ub⟩
    omega
  · rw [ea] at la ua
    rw [eb] at lb ub
    have right := (examples B).2.mp ⟨la,ua⟩
    have left := (examples B).1.mp ⟨lb,ub⟩
    omega
  · exact ea.trans eb.symm

/-- The target would require at least 120 candidates incident to the
    distinguished slot. The cover by two tapes rules it out at every depth. -/
theorem impossible {v : ℕ} (B depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ) :
    aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial B depth c ws row)≠
      Statement.perm ℚ 6 := by
  intro eq
  obtain ⟨N,rfl⟩ := positive_frames B depth c ws row _ eq
  exact impossible_of_two (fun a => (candidates a).mp) B N c ws row e q eq

/-- Combining the six-cell-per-side case with the slot-count bound covers
    every larger permanent for this same native polynomial. -/
theorem dimension {n v : ℕ} (large : 6≤n) (B depth : ℕ) (c : Fin 3)
    (ws : List Window) (row : Slot → Entry v) (e : Fin v → Cell n →₀ ℕ) (q : Fin v → ℚ) :
    aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial B depth c ws row)≠
      Statement.perm ℚ n := by
  rcases large.eq_or_lt with rfl|gt
  · exact impossible B depth c ws row e q
  · exact SlotPaletteProjection.shared_box B depth c ws row e q gt

end D5.S3.Geometry.AngularReadouts.BoxPermanentObstruction
