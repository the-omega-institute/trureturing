/- GID: D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The deterministic prefix tree attains all ten floor counts under uniform 64-way sampling. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Vector.Basic
import Mathlib.Tactic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.CardEmbedding

open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

abbrev multiplicity := D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader.targetNumerator

abbrev denom : ℕ := 2304
abbrev radix : ℕ := 64

def resolved (d : ℕ) (i : Fin 10) : ℕ := (radix^d * multiplicity i) / denom

def remaining (d : ℕ) : ℕ := radix^d - ∑ i, resolved d i

theorem mass_count : (∑ i, multiplicity i) = denom := by decide

private theorem remainder_identity (d : ℕ) :
    denom * remaining d = ∑ i, (radix^d * multiplicity i) % denom := by
  have balance :
      (∑ i, (radix^d * multiplicity i) % denom) + denom * (∑ i, resolved d i) =
        denom * radix^d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [resolved, Nat.mod_add_div]
    rw [← Finset.mul_sum, mass_count, mul_comm]
  unfold remaining
  simp only [denom] at balance ⊢
  omega

private theorem large_depth_mod (d : ℕ) : radix^(d+2) % denom = 1792 := by
  induction d with
  | zero => decide
  | succ d ih =>
      calc
        _ = (radix^(d+2) * radix) % denom := by rw [show d+1+2 = d+2+1 by omega, pow_succ]
        _ = (1792 * radix) % denom := by
          rw [Nat.mul_mod, ih]
          exact (Nat.mul_mod 1792 radix denom).symm
        _ = _ := by decide

private theorem remaining_after_two (d : ℕ) : remaining (d+2) = 4 := by
  have h := remainder_identity (d+2)
  have same (i : Fin 10) :
      (radix^(d+2) * multiplicity i) % denom = (1792*multiplicity i) % denom := by
    rw [Nat.mul_mod, large_depth_mod]
    exact (Nat.mul_mod 1792 (multiplicity i) denom).symm
  simp_rw [same] at h
  have fixed : (∑ i, (1792*multiplicity i) % denom) = 9216 := by decide
  rw [fixed] at h
  change 2304 * remaining (d+2) = 9216 at h
  omega

/-- The depth-zero and depth-one startup counts are followed by exactly four
unresolved prefixes at every subsequent depth. -/
theorem remaining_eq (d : ℕ) :
    remaining d = if d = 0 then 1 else if d = 1 then 5 else 4 := by
  match d with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | d+2 =>
    rw [remaining_after_two]
    simp

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

theorem resolved_sum_le (d : ℕ) : (∑ i, resolved d i) ≤ radix^d := by
  have each (i : Fin 10) : denom * resolved d i ≤ radix^d*multiplicity i := by
    unfold resolved
    simpa only [mul_comm denom] using Nat.div_mul_le_self (radix^d * multiplicity i) denom
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  rw [← Finset.mul_sum, ← Finset.mul_sum, mass_count, mul_comm (radix^d) denom] at sum
  exact Nat.le_of_mul_le_mul_left sum (by decide)

private theorem resolved_split_le (d : ℕ) (i : Fin 10) :
    radix * resolved d i ≤ resolved (d+1) i := by
  unfold resolved
  apply (Nat.le_div_iff_mul_le (by decide : 0 < denom)).2
  calc
    (radix * (radix^d * multiplicity i / denom)) * denom
      = radix * ((radix^d * multiplicity i / denom) * denom) := by rw [mul_assoc]
    _ ≤ radix * (radix^d * multiplicity i) :=
      Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = radix^(d+1)*multiplicity i := by rw [pow_succ]; ac_rfl

def assignedNext (d : ℕ) (i : Fin 10) : ℕ :=
  resolved (d+1) i - radix*resolved d i

private theorem assignment_exact (d : ℕ) (i : Fin 10) :
    assignedNext d i + radix*resolved d i = resolved (d+1) i :=
  Nat.sub_add_cancel (resolved_split_le d i)

private theorem conservation (d : ℕ) :
    (∑ i, assignedNext d i) + remaining (d+1) = radix*remaining d := by
  have h (l : ℕ) : remaining l + (∑ i, resolved l i) = radix^l :=
    Nat.sub_add_cancel (resolved_sum_le l)
  have hs : (∑ i, assignedNext d i) + radix*(∑ i, resolved d i) = ∑ i, resolved (d+1) i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => assignment_exact d i)
  have difference := h (d+1)
  rw [pow_succ] at difference
  have scaled := congrArg (radix*·) (h d)
  simp only [mul_add] at scaled
  rw [mul_comm radix (radix^d)] at scaled
  omega

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

abbrev Prefix (d : ℕ) := Fin (radix^d)
abbrev Address := Fin radix
abbrev Leaves (d : ℕ) := Σ i : Fin 10, Fin (resolved d i)
abbrev NewLeaves (d : ℕ) := Σ i : Fin 10, Fin (assignedNext d i)
abbrev Slot (d : ℕ) := Leaves d ⊕ Fin (remaining d)

def appendAddress (d : ℕ) : Prefix d × Address ≃ Prefix (d+1) :=
  finProdFinEquiv.trans (finCongr (pow_succ radix d).symm)

private def inherit (d : ℕ) (i : Fin 10) :
    Fin (resolved d i) × Address ≃ Fin (radix*resolved d i) :=
  finProdFinEquiv.trans (finCongr (mul_comm _ _))

private noncomputable def allocate (d : ℕ) :
    Fin (remaining d) × Address ≃ NewLeaves d ⊕ Fin (remaining (d+1)) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_sigma]
    rw [conservation, mul_comm])

private def keepFamily (d : ℕ) :
    ((Σ i : Fin 10, Fin (radix*resolved d i)) ⊕ NewLeaves d) ≃ Leaves (d+1) :=
  (Equiv.sigmaSumDistrib _ _).symm.trans <|
    Equiv.sigmaCongrRight fun i =>
      finSumFinEquiv.trans (finCongr (by rw [add_comm, assignment_exact]))

/-- Split every pending slot into 64 fresh independent address choices.
The new leaves consume exactly their floor-count increments. -/
noncomputable def update (d : ℕ) : Slot d × Address ≃ Slot (d+1) :=
  (Equiv.sumProdDistrib _ _ _).trans <|
    (Equiv.sumCongr
      ((Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight (inherit d)))
      (allocate d)).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (keepFamily d) (Equiv.refl _))

/-- All depth-d strings of independent addresses biject with the
assigned leaves and the pending slots. -/
noncomputable def slots : (d : ℕ) → Prefix d ≃ Slot d
  | 0 => Fintype.equivOfCardEq (by decide)
  | d+1 => (appendAddress d).symm.trans <|
      (Equiv.prodCongr (slots d) (Equiv.refl _)).trans (update d)

def slotLabel {d : ℕ} : Slot d → Option (Fin 10)
  | .inl ⟨i,_⟩ => some i
  | .inr _ => none

noncomputable def decode (d : ℕ) (p : Prefix d) : Option (Fin 10) :=
  slotLabel (slots d p)

/-- Existing outputs persist when any fresh address is appended. -/
theorem decode_persistent (d : ℕ) (p : Prefix d) (j : Address) (i : Fin 10)
    (h : decode d p = some i) :
    decode (d+1) (appendAddress d (p,j)) = some i := by
  unfold decode at h ⊢
  simp only [slots, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  change slotLabel (update d (slots d p,j)) = some i
  generalize eq : slots d p = state at h ⊢
  cases state with
  | inr pending => contradiction
  | inl label =>
      obtain ⟨already,c⟩ := label
      simpa [update, keepFamily, slotLabel, Sigma.map] using h

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

noncomputable def outputCount {d : ℕ} (read : Prefix d → Option (Fin 10))
    (label : Option (Fin 10)) : ℕ :=
  Fintype.card {p // read p = label}

private def someSlot (d : ℕ) (i : Fin 10) :
    Fin (resolved d i) ↪ {s : Slot d // slotLabel s = some i} where
  toFun j := ⟨.inl ⟨i,j⟩,rfl⟩
  inj' := by
    intro a b same
    have h := Sum.inl.inj (congrArg Subtype.val same)
    exact eq_of_heq (Sigma.mk.inj h).2

private noncomputable def equivSomeSlot (d : ℕ) (i : Fin 10) :
    Fin (resolved d i) ≃ {s : Slot d // slotLabel s = some i} :=
  Equiv.ofBijective (someSlot d i) ⟨(someSlot d i).injective, by
    rintro ⟨state,h⟩
    cases state with
    | inl entry =>
        obtain ⟨j,c⟩ := entry
        have same : j = i := Option.some.inj h
        subst j
        exact ⟨c,Subtype.ext rfl⟩
    | inr _ => cases h⟩

private def pendingSlot (d : ℕ) : Fin (remaining d) ↪ {s : Slot d // slotLabel s = none} where
  toFun j := ⟨.inr j,rfl⟩
  inj' := by
    intro a b same
    exact Sum.inr.inj (congrArg Subtype.val same)

private noncomputable def equivPendingSlot (d : ℕ) :
    Fin (remaining d) ≃ {s : Slot d // slotLabel s = none} :=
  Equiv.ofBijective (pendingSlot d) ⟨(pendingSlot d).injective, by
    rintro ⟨state,h⟩
    cases state with
    | inl entry => cases entry; cases h
    | inr j => exact ⟨j,Subtype.ext rfl⟩⟩

private noncomputable def fiberSlots (d : ℕ) (label : Option (Fin 10)) :
    {p : Prefix d // decode d p = label} ≃ {s : Slot d // slotLabel s = label} :=
  (slots d).subtypeEquiv fun _ => Iff.rfl

theorem attaining_resolved_count (d : ℕ) (i : Fin 10) :
    outputCount (decode d) (some i) = resolved d i := by
  unfold outputCount
  rw [Fintype.card_congr ((fiberSlots d (.some i)).trans (equivSomeSlot d i).symm),
    Fintype.card_fin]

theorem attaining_remaining_count (d : ℕ) :
    outputCount (decode d) none = remaining d := by
  unfold outputCount
  rw [Fintype.card_congr ((fiberSlots d none).trans (equivPendingSlot d).symm),
    Fintype.card_fin]

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling
