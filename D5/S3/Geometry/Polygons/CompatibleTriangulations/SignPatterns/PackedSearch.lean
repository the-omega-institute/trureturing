/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PackedSearch
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Packed search for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.FullOrderType

namespace CompatibleTriangulations

namespace PackedSignSearch

/-- Each condition checks one increasing quadruple in the packed table. -/
abbrev Constraint := Nat × Nat × Nat × Nat

def validAt (mask : Nat) (q : Constraint) : Bool :=
  oneSignChange (mask.testBit q.1) (mask.testBit q.2.1)
    (mask.testBit q.2.2.1) (mask.testBit q.2.2.2)

def extendBit (mask index : Nat) (bit : Bool) : Nat :=
  if bit then mask ||| 2^index else mask

theorem extendBit_other {mask i j : Nat} (h : i ≠ j) (bit : Bool) :
    (extendBit mask i bit).testBit j = mask.testBit j := by
  cases bit <;> simp [extendBit, Nat.testBit_or, Nat.testBit_two_pow_of_ne h]

theorem extendBit_at {mask i : Nat} (h : mask.testBit i = false) (bit : Bool) :
    (extendBit mask i bit).testBit i = bit := by
  cases bit <;> simp [extendBit, Nat.testBit_or,h]

/-- Schedule a condition when its last bit becomes available. -/
def completeAt (j : Nat) (q : Constraint) : Bool :=
  max q.1 (max q.2.1 (max q.2.2.1 q.2.2.2)) == j

def fill (conditions : List (List Constraint)) (index mask : Nat) : List Nat :=
  match conditions with
  | [] => [mask]
  | ready :: rest =>
    let next bit := extendBit mask index bit
    let branch bit := if ready.all (validAt (next bit)) then fill rest (index+1) (next bit) else []
    branch false ++ branch true

private theorem advance {mask index : Nat} {readout : Nat → Bool}
    (hPast : ∀ i < index, mask.testBit i = readout i)
    (hFuture : ∀ i ≥ index, mask.testBit i = false) :
    (∀ i < index+1, (extendBit mask index (readout index)).testBit i = readout i) ∧
    (∀ i ≥ index+1, (extendBit mask index (readout index)).testBit i = false) := by
  refine ⟨?_,?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [extendBit_other hlt.ne.symm]
      exact hPast i hlt
    · rw [heq]
      exact extendBit_at (hFuture index le_rfl) (readout index)
  · intro i hi
    rw [extendBit_other (by omega : index ≠ i)]
    exact hFuture i (by omega)

private theorem max_bounds {a b c d j : Nat}
    (h : max a (max b (max c d)) = j) : a ≤ j ∧ b ≤ j ∧ c ≤ j ∧ d ≤ j := by
  rw [← h]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem fill_complete (checks : List (List Constraint)) (all : List Constraint)
    (readout : Nat → Bool)
    (hRead : ∀ (q : Constraint), q ∈ all → oneSignChange
      (readout q.1) (readout q.2.1) (readout q.2.2.1) (readout q.2.2.2) = true) :
    ∀ (index mask : Nat),
      (∀ j (hj : j < checks.length), ∀ q ∈ checks[j]'hj, q ∈ all ∧ completeAt (index+j) q = true) →
      (∀ i < index, mask.testBit i = readout i) →
      (∀ i ≥ index, mask.testBit i = false) →
      ∃ output ∈ fill checks index mask, ∀ i < index + checks.length,
        output.testBit i = readout i := by
  induction checks with
  | nil =>
      intro index mask _ hPast _
      exact ⟨mask, by simp [fill], by simpa using hPast⟩
  | cons ready remaining ih =>
      intro index mask hSchedule hPast hFuture
      have next := advance hPast hFuture
      let nextMask := extendBit mask index (readout index)
      have hReady : ready.all (validAt nextMask) = true := by
        apply List.all_eq_true.mpr
        intro q hq
        have h := hSchedule 0 (by simp) q hq
        have hmax := max_bounds (beq_iff_eq.mp (by simpa [completeAt] using h.2))
        unfold validAt
        rw [next.1 _ (Nat.lt_succ_of_le hmax.1),next.1 _ (Nat.lt_succ_of_le hmax.2.1),
          next.1 _ (Nat.lt_succ_of_le hmax.2.2.1),next.1 _ (Nat.lt_succ_of_le hmax.2.2.2)]
        exact hRead q h.1
      have tailSchedule (j : Nat) (hj : j < remaining.length) (q : Constraint)
          (hq : q ∈ remaining[j]'hj) : q ∈ all ∧ completeAt (index + 1 + j) q = true := by
        have ht := hSchedule (j+1) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj) q hq
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using ht
      obtain ⟨result, hresult, hbits⟩ := ih (index+1) nextMask tailSchedule next.1 next.2
      refine ⟨result, ?_, ?_⟩
      · rw [fill, List.mem_append]
        cases he : readout index
        · have hr : ready.all (validAt (extendBit mask index false)) = true := by
            simpa only [nextMask,he] using hReady
          exact Or.inl (by simpa only [nextMask,he,hr,ite_true] using hresult)
        · have hr : ready.all (validAt (extendBit mask index true)) = true := by
            simpa only [nextMask,he] using hReady
          exact Or.inr (by simpa only [nextMask,he,hr,ite_true] using hresult)
      · intro i hi
        exact hbits i (by simp only [List.length_cons] at hi; omega)

end PackedSignSearch

end CompatibleTriangulations
