/- GID: D5/S3/Combinatorics/GilLopezWeiner/UnmarkedTuples
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite equivalence for tuples of unmarked slots of fixed total span. -/

import D5.S3.Combinatorics.GilLopezWeiner.PrimitiveLengths

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix

/-- Restore an empty insertion word at each attachment site of an unmarked primitive. -/
private def bareSlot (a : ℕ) (p : NormalizedPrimitive) : NormalizedSlot a where
  primitive := p.val
  words := List.replicate p.val.suffix.length []
  validPrimitive := p.property.1
  normalized := p.property.2
  lengths := List.length_replicate
  validWords := by simp

private def forgetSlot {a : ℕ} (s : NormalizedSlot a) : NormalizedPrimitive :=
  ⟨s.primitive, s.validPrimitive, s.normalized⟩

private theorem bareSlot_unmarked (a : ℕ) (p : NormalizedPrimitive) :
    (bareSlot a p).isMarked = false := by
  simp [bareSlot, NormalizedSlot.isMarked]

private theorem words_eq_nil_of_unmarked {a : ℕ} (s : NormalizedSlot a)
    (hs : s.isMarked = false) : ∀ w ∈ s.words, w = [] := by
  intro w hw
  by_contra hn
  have h : s.isMarked = true := List.any_eq_true.mpr ⟨w, hw, by simpa using hn⟩
  simp [hs] at h

private theorem bareSlot_forget {a : ℕ} (s : NormalizedSlot a) (hs : s.isMarked = false) :
    bareSlot a (forgetSlot s) = s := by
  have hw := List.eq_replicate_length.mpr (words_eq_nil_of_unmarked s hs)
  rw [s.lengths] at hw
  cases s
  simp_all [bareSlot, forgetSlot]

/-- Dropping unmarked slots leaves the low word in the same order. -/
theorem slotsLows_filter_marked {a : ℕ} (ss : List (NormalizedSlot a)) :
    slotsLows (ss.filter NormalizedSlot.isMarked) = slotsLows ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases hm : s.isMarked
    · have hw := List.eq_replicate_length.mpr (words_eq_nil_of_unmarked s hm)
      have hf : s.words.flatten = [] := by
        rw [hw]
        generalize s.words.length = n
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, ih]
      simp [hm, slotsLows, hf, ih]
    · simp [hm, slotsLows, ih]

/-- The undecorated slots have precisely the existing coefficient tuple type. -/
noncomputable def unmarkedTupleEquiv (a r d : ℕ) :
    {ss : List (NormalizedSlot a) // ss.length = r ∧ slotsSpan ss = d ∧
      ∀ s ∈ ss, s.isMarked = false} ≃ PrimitiveTuple r d := by
  refine Equiv.trans ?_ (primitiveTupleEquiv r d)
  exact {
    toFun := fun ss => ⟨ss.val.map forgetSlot, by simp [ss.property.1],
      by rw [List.map_map]; exact ss.property.2.1⟩
    invFun := fun ps => ⟨ps.val.map (bareSlot a), by simp [ps.property.1],
      by rw [slotsSpan, List.map_map]; exact ps.property.2,
      by intro s hs; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs; exact bareSlot_unmarked a p⟩
    left_inv := by
      intro ss
      apply Subtype.ext
      change (ss.val.map forgetSlot).map (bareSlot a) = ss.val
      rw [List.map_map]
      calc
        _ = ss.val.map id :=
          List.map_congr_left (fun s hs => bareSlot_forget s (ss.property.2.2 s hs))
        _ = _ := List.map_id _
    right_inv := by
      intro ps
      apply Subtype.ext
      change (ps.val.map (bareSlot a)).map forgetSlot = ps.val
      simp only [List.map_map]
      exact List.map_id ps.val
  }


end GilLopezWeiner
