/- GID: D5/S1/Words/FoveatedFrontier
   generality: G
   mirror-B: D5/B/S1/Words/FoveatedFrontier
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A focused path leaves a linear frontier and XOR re-centering bijects peripheral complements. -/

import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S1.Words.FoveatedFrontier

/-- The frontier of a single focus path retains its siblings and the final focal leaf. -/
abbrev Frontier {q K : Nat} (focus : Fin K → Fin (q + 1)) :=
  (Σ d : Fin K, {c : Fin (q + 1) // c ≠ focus d}) ⊕ Unit

/-- At every depth the ignored siblings give one copy of the reduced alphabet. -/
theorem frontier_card {q K : Nat} (focus : Fin K → Fin (q + 1)) :
    Fintype.card (Frontier focus) = q * K + 1 ∧
      Fintype.card (Fin K → Fin (q + 1)) = (q + 1) ^ K := by
  have h (d : Fin K) : Fintype.card {c : Fin (q + 1) // c ≠ focus d} = q := by
    exact (Fintype.card_congr (finSuccAboveEquiv (focus d)).symm).trans (Fintype.card_fin q)
  constructor
  · simp [Frontier, h, Nat.mul_comm]
  · simp

/-- XOR re-centering is its own inverse. -/
def recenter {n : Nat} (source aperture : BitVec n) : BitVec n ≃ BitVec n where
  toFun w := w ^^^ (source ^^^ aperture)
  invFun w := w ^^^ (source ^^^ aperture)
  left_inv w := by simp [BitVec.xor_assoc]
  right_inv w := by simp [BitVec.xor_assoc]

theorem recenter_focus {n : Nat} (source aperture : BitVec n) :
    recenter source aperture source = aperture := by
  change source ^^^ (source ^^^ aperture) = aperture
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Re-centering identifies the two peripheral complements exactly. -/
def recenterPeripheral {n : Nat} (source aperture : BitVec n) :
    {w : BitVec n // w ≠ source} ≃ {w : BitVec n // w ≠ aperture} :=
  Equiv.subtypeEquiv (recenter source aperture) fun w => by
    have h : recenter source aperture w = recenter source aperture source ↔ w = source :=
      (recenter source aperture).injective.eq_iff
    simpa only [recenter_focus] using (not_congr h).symm


variable {q K : Nat}

private def differences (focus word : Fin K → Fin (q + 1)) : Finset (Fin K) :=
  Finset.univ.filter fun i => word i ≠ focus i

private theorem mem_differences (focus word : Fin K → Fin (q + 1)) (i : Fin K) :
    i ∈ differences focus word ↔ word i ≠ focus i := by
  simp [differences]

/-- Collapse a full leaf to the first peripheral branch it takes along the focus path. -/
def frontierProjection (focus word : Fin K → Fin (q + 1)) : Frontier focus :=
  if h : (differences focus word).Nonempty then
    let i := (differences focus word).min' h
    .inl ⟨i, ⟨word i, (mem_differences focus word i).1 (Finset.min'_mem _ h)⟩⟩
  else .inr ()

/-- The uncollapsed focal leaf is exactly the word that agrees at every depth. -/
theorem projection_focus_iff (focus word : Fin K → Fin (q + 1)) :
    frontierProjection focus word = .inr () ↔ word = focus := by
  unfold frontierProjection
  split
  · rename_i found
    constructor
    · intro h
      cases h
    · intro h
      obtain ⟨i, hi⟩ := found
      exact False.elim ((mem_differences focus word i).1 hi (congrFun h i))
  · rename_i absent
    refine ⟨fun _ => funext fun i => ?_, fun _ => rfl⟩
    by_contra h
    exact absent ⟨i, (mem_differences focus word i).2 h⟩

/-- A peripheral summary fixes the matching prefix and the first different symbol. -/
theorem projection_peripheral_iff (focus word : Fin K → Fin (q + 1))
    (d : Fin K) (c : Fin (q + 1)) (hc : c ≠ focus d) :
    frontierProjection focus word = .inl ⟨d, ⟨c, hc⟩⟩ ↔
      word d = c ∧ ∀ i < d, word i = focus i := by
  unfold frontierProjection
  split
  · rename_i found
    constructor
    · intro eq
      have components := congrArg
        (fun p : Σ i : Fin K, {x : Fin (q + 1) // x ≠ focus i} => (p.1, p.2.val))
        (Sum.inl.inj eq)
      have hd : (differences focus word).min' found = d := congrArg Prod.fst components
      have value : word ((differences focus word).min' found) = c :=
        congrArg Prod.snd components
      refine ⟨hd ▸ value, fun i hi => ?_⟩
      by_contra different
      have bound := Finset.min'_le (differences focus word) i
        ((mem_differences focus word i).2 different)
      exact (not_le_of_gt hi) (hd ▸ bound)
    · rintro ⟨value, previous⟩
      have hd : (differences focus word).min' found = d := by
        apply (Finset.min'_eq_iff (differences focus word) found d).2
        refine ⟨(mem_differences focus word d).2 (value.symm ▸ hc), fun i hi => ?_⟩
        by_contra! lt
        exact (mem_differences focus word i).1 hi (previous i lt)
      subst d
      subst c
      rfl
  · rename_i absent
    constructor
    · intro h
      cases h
    · rintro ⟨value, _⟩
      exact False.elim (absent ⟨d, (mem_differences focus word d).2 (value.symm ▸ hc)⟩)

/-- Every peripheral summary is inhabited, and the focus word reaches the focal summary. -/
theorem projection_surjective (focus : Fin K → Fin (q + 1)) :
    Function.Surjective (frontierProjection focus) := by
  intro summary
  rcases summary with ⟨d, c, hc⟩ | ⟨⟩
  · refine ⟨fun i => if i = d then c else focus i, ?_⟩
    apply (projection_peripheral_iff focus _ d c hc).2
    exact ⟨ite_eq_left rfl, fun i hi => ite_eq_right (ne_of_lt hi)⟩
  · exact ⟨focus, (projection_focus_iff focus focus).2 rfl⟩


/-- The suffix after the first divergence is free and is the only forgotten data. -/
def peripheralFiberEquiv (focus : Fin K → Fin (q + 1))
    (d : Fin K) (c : Fin (q + 1)) (hc : c ≠ focus d) :
    {word : Fin K → Fin (q + 1) // frontierProjection focus word = .inl ⟨d, ⟨c, hc⟩⟩} ≃
      ({i : Fin K // d < i} → Fin (q + 1)) where
  toFun word i := word.val i.val
  invFun suffix :=
    ⟨fun i => if h : d < i then suffix ⟨i, h⟩ else if i = d then c else focus i, by
      apply (projection_peripheral_iff focus _ d c hc).2
      refine ⟨by simp, fun i hi => ?_⟩
      simp [not_lt_of_ge (le_of_lt hi), ne_of_lt hi]⟩
  left_inv word := by
    have h := (projection_peripheral_iff focus word.val d c hc).1 word.property
    apply Subtype.ext
    funext i
    by_cases after : d < i
    · simp [after]
    · by_cases same : i = d
      · subst i
        simp [h.1]
      · have earlier : i < d := lt_of_le_of_ne (le_of_not_gt after) same
        simp [after, same, h.2 i earlier]
  right_inv suffix := by
    funext i
    simp [i.property]

/-- The focal summary represents a singleton fiber. -/
theorem focus_fiber_card (focus : Fin K → Fin (q + 1)) :
    Fintype.card {word : Fin K → Fin (q + 1) // frontierProjection focus word = .inr ()} = 1 := by
  let e := Equiv.subtypeEquivRight (projection_focus_iff focus)
  rw [Fintype.card_congr e, Fintype.card_subtype_eq]

/-- The peripheral fiber has one free alphabet choice for each depth after its first divergence. -/
theorem peripheral_fiber_card (focus : Fin K → Fin (q + 1))
    (d : Fin K) (c : Fin (q + 1)) (hc : c ≠ focus d) :
    Fintype.card {word : Fin K → Fin (q + 1) // frontierProjection focus word = .inl ⟨d, ⟨c, hc⟩⟩} =
      (q + 1) ^ (K - (d.val + 1)) := by
  rw [Fintype.card_congr (peripheralFiberEquiv focus d c hc), Fintype.card_fun,
    Fintype.card_fin]
  have count : Fintype.card {i : Fin K // d < i} = K - (d.val + 1) := by
    rw [Fintype.card_subtype]
    have eq : (Finset.univ.filter fun i : Fin K => d < i) = Finset.Ioi d := by
      ext i
      simp
    rw [eq, Fin.card_Ioi, Nat.sub_sub, Nat.add_comm 1]
  rw [count]


open Classical in
/-- Exactly (qK+1) distinct summaries are realized by the full words. -/
theorem projection_range_card (focus : Fin K → Fin (q + 1)) :
    Fintype.card (Set.range (frontierProjection focus)) = q * K + 1 := by
  let e : Set.range (frontierProjection focus) ≃ Frontier focus :=
    { toFun := Subtype.val
      invFun := fun summary => ⟨summary, projection_surjective focus summary⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (frontier_card focus).1

end D5.S1.Words.FoveatedFrontier
