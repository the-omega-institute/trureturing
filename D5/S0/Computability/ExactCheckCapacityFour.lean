/- GID: D5/S0/Computability/ExactCheckCapacityFour
   generality: I
   mirror-B: D5/B/S0/Computability/ExactCheckCapacityFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four fixed-action half-duplex data rounds with exact checks have sharp capacity 25, including non-product optimizers and saturated pattern fibres. -/

import D5.S0.Computability.ExactCheckCapacity

/-!
# Four-round capacity in the fixed-action exact-check model

The existing sharp three-round threshold gives a uniform bound for the
five pattern fibres after deleting a shared first-coordinate pattern.
The lower construction concatenates two five-row blocks, and a twisted
optimizer disproves Cartesian-product rigidity across coordinate pairs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.ExactCheckCapacityFour

open D5.S0.Computability.ExactCheckProtocol

/-- A simultaneous-send pattern or one of the four matching-bit triples. -/
private def inPattern (p : Fin 5) (x : Fin 8) : Bool :=
  if p.val = 0 then decide (x.val < 4)
  else
    let i := p.val - 1
    decide (x.val = i ∨ x.val = 4 + i / 2 ∨ x.val = 6 + i % 2)

private theorem twice :
    ∀ x : Fin 8, (∑ p : Fin 5, if inPattern p x then (1 : ℕ) else 0) = 2 := by
  intro x
  fin_cases x <;> decide +kernel

private theorem no_mismatch :
    ∀ (p : Fin 5) (a b : Fin 8), inPattern p a = true → inPattern p b = true →
      mismatch a b = false := by
  decide +kernel

private abbrev tailRow {d : ℕ} (u : Row (d + 1)) : Row d := fun i => u i.succ

private theorem tail_mismatch {d : ℕ} {u v : Row (d + 1)}
    (first : mismatch (u 0) (v 0) = false) (h : Mismatch u v) :
    Mismatch (tailRow u) (tailRow v) := by
  obtain ⟨i, hi⟩ := h
  cases i using Fin.cases with
  | zero => simp [first] at hi
  | succ j => exact ⟨j, hi⟩

private theorem lift_silence {d : ℕ} {u v : Row (d + 1)}
    (h : Silent (tailRow u) (tailRow v)) : Silent u v := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.succ, hi⟩

private theorem compatible_tail {d : ℕ} {u v : Row (d + 1)} {p : Fin 5}
    (hu : inPattern p (u 0) = true) (hv : inPattern p (v 0) = true)
    (h : Compatible u v) : Compatible (tailRow u) (tailRow v) := by
  have a := tail_mismatch (u := u) (v := v) (no_mismatch p _ _ hu hv)
  have b := tail_mismatch (u := v) (v := u) (no_mismatch p _ _ hv hu)
  exact ⟨fun t => a (h.1 (lift_silence t)), fun t => b (h.2.1 (lift_silence t)),
    h.2.2.imp a b⟩

private def GoodRows {d : ℕ} (s : Finset (Row d)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Compatible u v

private def part {d : ℕ} (s : Finset (Row (d + 1))) (p : Fin 5) : Finset (Row (d + 1)) :=
  s.filter fun u => inPattern p (u 0) = true

/-- A map preserving pairwise compatibility on distinct rows preserves cardinality. -/
private theorem compatible_image {d k : ℕ} {s : Finset (Row d)} (f : Row d → Row k)
    (proj : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Compatible (f u) (f v)) :
    GoodRows (s.image f) ∧ (s.image f).card = s.card := by
  constructor
  · intro x hx y hy ne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact proj u hu v hv (fun e => ne (congrArg f e))
  · apply Finset.card_image_iff.mpr
    intro u hu v hv e
    by_contra ne
    exact compatible_ne (proj u hu v hv ne) e

private theorem project_part {d : ℕ} {s : Finset (Row (d + 1))}
    (h : GoodRows s) (p : Fin 5) :
    GoodRows ((part s p).image tailRow) ∧
      ((part s p).image tailRow).card = (part s p).card := by
  have proj : ∀ u ∈ part s p, ∀ v ∈ part s p, u ≠ v →
      Compatible (tailRow u) (tailRow v) := by
    intro u hu v hv ne
    obtain ⟨hu',hu''⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv',hv''⟩ := Finset.mem_filter.mp hv
    exact compatible_tail hu'' hv'' (h u hu' v hv' ne)
  exact compatible_image tailRow proj

private theorem double_count {d : ℕ} (s : Finset (Row (d + 1))) :
    (∑ p : Fin 5, (part s p).card) = s.card * 2 := by
  calc
    _ = ∑ p : Fin 5, ∑ u ∈ s, if inPattern p (u 0) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [part, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ _ ∈ s, (2 : ℕ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => twice (u 0)
    _ = _ := by simp

private theorem step_bound {d k : ℕ}
    (b : ∀ t : Finset (Row d), GoodRows t → t.card ≤ k)
    (s : Finset (Row (d + 1))) (h : GoodRows s) : s.card * 2 ≤ 5 * k := by
  rw [← double_count]
  calc
    _ ≤ ∑ _ : Fin 5, k := by
      apply Finset.sum_le_sum
      intro p _
      obtain ⟨ht, e⟩ := project_part h p
      rw [← e]
      exact b _ ht
    _ = 5 * k := by simp

/-- Pass from arbitrary finite labels to rows, preserving cardinality. -/
private theorem protocol_rows {d : ℕ} {ι : Type} [Fintype ι] {p : Protocol ι d} (h : Valid p) :
    ∃ s : Finset (Row d), GoodRows s ∧ s.card = Fintype.card ι := by
  obtain ⟨w, _, hi, hf⟩ := (valid_iff_compatible_rows p).mp h
  refine ⟨Finset.univ.image w, ?_, ?_⟩
  · intro u hu v hv ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hf i j (fun e => ne (congrArg w e))
  · rw [Finset.card_image_of_injective _ hi, Finset.card_univ]

private theorem three_bound (s : Finset (Row 3)) (h : GoodRows s) : s.card ≤ 10 := by
  let w : (↥s) → Row 3 := Subtype.val
  have hf : Family w := by
    intro i j ne
    exact h i.val i.property j.val j.property (fun he => ne (Subtype.ext he))
  have hi : Function.Injective w := Subtype.val_injective
  have hp : Valid (decoded w) :=
    (valid_iff_compatible_rows _).mpr ⟨w, rfl, hi, hf⟩
  have h' := (D5.S0.Computability.ExactCheckCapacity.capacity (↥s)).mp ⟨decoded w, hp⟩
  simpa using h'

/-- The exact pattern count gives a sharp upper bound of 25 for four data rounds. -/
private theorem four_bound (s : Finset (Row 4)) (h : GoodRows s) : s.card ≤ 25 := by
  have h' := step_bound (d := 3) (k := 10) three_bound s h
  omega

private def blockPair (i : ℕ) : Fin 8 × Fin 8 :=
  match i with
  | 0 => (0, 4) | 1 => (2, 5) | 2 => (4, 2) | 3 => (5, 0) | _ => (7, 7)

private def fourRows (i : Fin 25) : Row 4 :=
  fun j => let a := blockPair (i.val / 5)
           let b := blockPair (i.val % 5)
           if j.val = 0 then a.1 else if j.val = 1 then a.2
           else if j.val = 2 then b.1 else b.2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem fourRows_good : Family fourRows := by
  unfold Family
  intro i
  fin_cases i <;> decide +kernel

/-- Four fixed-action data rounds before the two directed receipt-check transmissions have
sharp capacity 25 in the exact-check model. -/
theorem capacity_four (ι : Type) [Fintype ι] :
    (∃ p : Protocol ι 4, Valid p) ↔ Fintype.card ι ≤ 25 := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨s, hs, cs⟩ := protocol_rows h
    rw [← cs]
    exact four_bound s hs
  · intro hc
    obtain ⟨j⟩ : Nonempty (ι ↪ Fin 25) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hc)
    have hf : Family (fourRows ∘ j) := fun i k h => fourRows_good _ _ (fun eq => h (j.injective eq))
    refine ⟨decoded (fourRows ∘ j), (valid_iff_compatible_rows _).mpr ⟨fourRows ∘ j, rfl, ?_, hf⟩⟩
    intro i k he
    exact Classical.byContradiction fun h => compatible_ne (hf i k h) he


/-! ## A twisted optimizer not decomposable across any two-pair partition -/

private def blockPairTwist (i : ℕ) : Fin 8 × Fin 8 :=
  match i with
  | 0 => (0, 5) | 1 => (2, 4) | 2 => (4, 0) | 3 => (5, 2) | _ => (7, 7)

private def twistedFourRows (i : Fin 25) : Row 4 :=
  fun j => let a := blockPair (i.val / 5)
           let b := if i.val < 5 then blockPairTwist (i.val % 5) else blockPair (i.val % 5)
           if j.val = 0 then a.1 else if j.val = 1 then a.2
           else if j.val = 2 then b.1 else b.2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem twistedFourRows_good : Family twistedFourRows := by
  unfold Family
  intro i
  fin_cases i <;> decide +kernel

private def projectionCard (w : Fin 25 → Row 4) (a b : Fin 4) : ℕ :=
  ((Finset.univ : Finset (Fin 25)).image fun i => (w i a, w i b)).card

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem twisted_projection_products :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      projectionCard twistedFourRows a b * projectionCard twistedFourRows c d ≠ 25 := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

/-- A capacity-25 optimizer whose coordinate projections rule out a Cartesian product
across every partition of the four data rounds into two pairs. A Cartesian product
with 25 rows would force the product of the two projection cardinalities to equal 25. -/
theorem capacity_four_nonproduct :
    ∃ w : Fin 25 → Row 4, Valid (decoded w) ∧ Function.Injective w ∧
      ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ((Finset.univ : Finset (Fin 25)).image fun i => (w i a, w i b)).card *
          ((Finset.univ : Finset (Fin 25)).image fun i => (w i c, w i d)).card ≠ 25 := by
  have hi : Function.Injective twistedFourRows := by
    intro i j he
    exact Classical.byContradiction fun h => compatible_ne (twistedFourRows_good i j h) he
  exact ⟨twistedFourRows, (valid_iff_compatible_rows _).mpr
    ⟨twistedFourRows, rfl, hi, twistedFourRows_good⟩, hi, twisted_projection_products⟩


/-- At capacity 25 the five common-pattern fibres in the first data round are all
saturated: each contains exactly ten rows. The four nonzero pattern indices encode
the four corresponding matching-bit triples. -/
theorem capacity_four_first_pattern_saturation
    (s : Finset (Row 4))
    (hs : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Compatible u v)
    (hc : s.card = 25) (p : Fin 5) :
    (s.filter fun u =>
      (if p.val = 0 then decide ((u 0).val < 4)
       else let i := p.val - 1
            decide ((u 0).val = i ∨ (u 0).val = 4 + i / 2 ∨ (u 0).val = 6 + i % 2))
        = true).card = 10 := by
  change (part s p).card = 10
  have cap (q : Fin 5) : (part s q).card ≤ 10 := by
    obtain ⟨ht, e⟩ := project_part hs q
    rw [← e]
    exact three_bound _ ht
  by_contra hn
  have hlt : (part s p).card < 10 := Nat.lt_of_le_of_ne (cap p) hn
  have bad : (∑ q : Fin 5, (part s q).card) < ∑ _ : Fin 5, (10 : ℕ) :=
    Finset.sum_lt_sum (fun q _ => cap q) ⟨p, Finset.mem_univ p, hlt⟩
  rw [double_count, hc] at bad
  simp at bad

end D5.S0.Computability.ExactCheckCapacityFour
