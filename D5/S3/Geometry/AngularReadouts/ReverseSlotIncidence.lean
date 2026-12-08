/- GID: D5/S3/Geometry/AngularReadouts/ReverseSlotIncidence
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ReverseSlotIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One multiset of half-open cap intervals from a bounded reverse traversal gives the exact six-frame pool cardinal for all smaller caps. -/
import D5.S3.Geometry.AngularReadouts.GateOffsetRotation
import D5.S3.Geometry.AngularReadouts.ReverseRayBox
import D5.S3.Geometry.AngularReadouts.TernaryBoxPermanent

namespace D5.S3.Geometry.AngularReadouts.ReverseSlotIncidence
open BlueprintRayAddress ProjectiveRayTerminal ReverseRayBox TernaryBoxPermanent
set_option autoImplicit false

/-- The sorted endpoints encode all caps for which this read may be used.
    Empty intervals contribute zero. Equal intervals retain multiplicity. -/
def interval (p : Ray) (hi : ℕ) : Multiset (ℕ × ℕ) :=
  let lo := max p.1 (max p.2.1 p.2.2)
  if lo<hi then {(lo,hi)} else 0

def hits (b : ℕ) : Multiset (ℕ × ℕ) →+ ℕ where
  toFun := Multiset.countP (fun e => e.1≤b ∧ b<e.2)
  map_zero' := rfl
  map_add' := Multiset.countP_add _

private theorem hits_interval (b : ℕ) (p : Ray) (hi : ℕ) :
    hits b (interval p hi) = if p≤((b,b,b) : Ray) ∧ b<hi then 1 else 0 := by
  have box : p≤((b,b,b) : Ray) ↔ max p.1 (max p.2.1 p.2.2)≤b := by
    simp only [max_le_iff]; rfl
  simp only [box,interval]
  split_ifs with h live dead
  · change Multiset.countP (fun e : ℕ × ℕ => e.1≤b ∧ b<e.2) ((max p.1 (max p.2.1 p.2.2),hi) ::ₘ 0) = _
    rw [Multiset.countP_cons]
    simp [live]
  · change Multiset.countP (fun e : ℕ × ℕ => e.1≤b ∧ b<e.2) ((max p.1 (max p.2.1 p.2.2),hi) ::ₘ 0) = _
    rw [Multiset.countP_cons]
    simp only [Multiset.countP_zero,ite_eq_right live,Nat.zero_add]
  · omega
  · rfl

def intervals (u : ℕ) (c : Fin 3) : Multiset (ℕ × ℕ) :=
  traverse u (fun w p => interval p (wordLimit c w)) 18 [] (1,1,1)

/-- An inclusive lower endpoint and an exclusive upper endpoint recover
    exactly the pool used in the necessary 120-ray inequality. -/
theorem pool_card (u b : ℕ) (c : Fin 3) (hb : b≤u) :
    hits b (intervals u c)=(pool b c).card := by
  unfold intervals
  rw [reader_sum,map_sum]
  let lower := Finset.Iic ((b,b,b) : Ray)
  let upper := Finset.Iic ((u,u,u) : Ray)
  have sub : lower ⊆ upper := Finset.Iic_subset_Iic.mpr ⟨hb,hb,hb⟩
  have small (p : Ray) :
      hits b (((primitiveRead 18 p).map (fun w => interval p (wordLimit c w))).getD 0) =
        if p≤((b,b,b) : Ray) ∧ b<limit c p then 1 else 0 := by
    cases h : primitiveRead 18 p with
    | none => simp [limit,h]
    | some w => simp only [Option.map_some,Option.getD_some,hits_interval,limit,h]
  simp_rw [small]
  unfold pool
  rw [Finset.card_filter]
  change ∑ p ∈ upper, _ = ∑ p ∈ lower, _
  rw [← Finset.sum_subset sub]
  · apply Finset.sum_congr rfl
    intro p hp
    simp [Finset.mem_Iic.mp hp]
  · intro p _hp outside
    have no : ¬p≤((b,b,b) : Ray) := fun inside => outside (Finset.mem_Iic.mpr inside)
    simp [no]

/-- Count all nonempty intervals intersecting a closed range of caps. -/
def overlaps (lo hi : ℕ) (xs : Multiset (ℕ × ℕ)) :=
  xs.countP (fun e => e.1≤hi ∧ lo<e.2)

theorem hits_le_overlaps {lo b hi : ℕ} (left : lo≤b) (right : b≤hi) (xs : Multiset (ℕ × ℕ)) :
    hits b xs ≤ overlaps lo hi xs := by
  change xs.countP _ ≤ xs.countP _
  induction xs using Multiset.induction_on with
  | empty => rfl
  | cons e xs ih =>
    simp only [Multiset.countP_cons]
    split_ifs <;> omega

/-- Each gate sequence has the same maximum coordinate at every offset.
    The ternary witness selected by its prefixes shares this property. -/
theorem pool_offset (b : ℕ) (c : Fin 3) : (pool b c).card=(pool b 0).card := by
  let indicator := fun (gs : List IntervalSlotReader.Gate) =>
    if rare∈SlotBoxIncidence.labels gs ∧ (SlotBoxIncidence.labels gs).Nodup ∧
      b<TernaryWindowWitness.cost 0 (List.ofFn (TernaryWindowWitness.gatesFor (TernaryWindowWitness.shadow gs)))
      then 1 else 0
  have uniform (d : Fin 3) (gs : List IntervalSlotReader.Gate) :
      TernaryWindowWitness.cost d gs=TernaryWindowWitness.cost 0 gs := GateOffsetRotation.max_eq gs d
  have given (d : Fin 3) :
      (pool b d).card=∑ a : Fin 6 → IntervalSlotReader.Gate,
        if TernaryWindowWitness.cost 0 (List.ofFn a)≤b then indicator (List.ofFn a) else 0 := by
    unfold pool
    rw [Finset.card_filter]
    trans ∑ p ∈ Finset.Iic ((b,b,b) : Ray),
      ((primitiveRead (3*6) p).map (PrimitiveGateReduction.value indicator d)).getD 0
    · apply Finset.sum_congr rfl
      intro p _
      change (if b<limit d p then 1 else 0) =
        ((primitiveRead 18 p).map (PrimitiveGateReduction.value indicator d)).getD 0
      cases h : primitiveRead 18 p with
      | none => simp [limit,h]
      | some w =>
        cases g : PrimitiveGateReduction.unpack d w with
        | none => simp [limit,wordLimit,h,PrimitiveGateReduction.value,g]
        | some gs =>
          simp only [limit,h,Option.map_some,Option.getD_some,wordLimit,g,PrimitiveGateReduction.value]
          by_cases ok : rare∈SlotBoxIncidence.labels gs ∧ (SlotBoxIncidence.labels gs).Nodup
          · simp [indicator,ok.1,ok.2,uniform]
          · have off : ¬(rare∈SlotBoxIncidence.labels gs ∧ (SlotBoxIncidence.labels gs).Nodup ∧
                b<TernaryWindowWitness.cost 0 (List.ofFn (TernaryWindowWitness.gatesFor (TernaryWindowWitness.shadow gs)))) :=
              fun h => ok ⟨h.1,h.2.1⟩
            simp only [indicator,ite_eq_right ok,ite_eq_right off,Nat.not_lt_zero,ite_false]
    · rw [PrimitiveGateReduction.sum_tapes_bounded]
      apply Finset.sum_congr rfl
      intro a _
      have box (p : Ray) : p≤((b,b,b) : Ray) ↔ max p.1 (max p.2.1 p.2.2)≤b := by
        simp only [max_le_iff]; rfl
      have iff : PrimitiveGateReduction.address d (List.ofFn a)≤((b,b,b) : Ray) ↔
          TernaryWindowWitness.cost 0 (List.ofFn a)≤b := by
        rw [← uniform d (List.ofFn a)]; exact box _
      simp only [iff]
  exact (given c).trans (given 0).symm

/-- These four closed ranges cover the entire finite numerical obligation.
    Each bound concerns distinct rays counted with their interval multiplicities. -/
theorem counts_of_four (bounds : let xs := intervals 308 0
    overlaps 0 158 xs<120 ∧ overlaps 159 217 xs<120 ∧
    overlaps 218 306 xs<120 ∧ overlaps 307 308 xs<120) :
    ∀ (b : Fin 309) (c : Fin 3), (pool b.val c).card<120 := by
  intro b c
  have hb := b.isLt
  rw [pool_offset b.val c,← pool_card 308 b.val 0 (by omega)]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := bounds
  by_cases h : b.val≤158
  · exact (hits_le_overlaps (Nat.zero_le _) h _).trans_lt h₀
  by_cases j : b.val≤217
  · exact (hits_le_overlaps (by omega) j _).trans_lt h₁
  by_cases k : b.val≤306
  · exact (hits_le_overlaps (by omega) k _).trans_lt h₂
  exact (hits_le_overlaps (by omega) (by omega) _).trans_lt h₃

end D5.S3.Geometry.AngularReadouts.ReverseSlotIncidence
