/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/AdaptiveCost
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp native query costs for a fixed bilateral gate. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations

open Finset
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.AdaptiveCost

private theorem orderThree_record_image :
    (univ.image (adaptiveRecord (fun _ => orderThree))).card = 48 := by
  decide +kernel

private theorem first_axis_image_count :
    (univ.filter fun a : Address => isAxisClass (outputLabel neutral a)).card = 32 := by
  decide +kernel

private theorem native_addresses_nodup : addresses.Nodup := by decide +kernel

private theorem singleton_second_attains :
    (univ.filter fun a : Address =>
      ∀ b : Address, adaptiveRecord (fun _ => orderThree) b =
        adaptiveRecord (fun _ => orderThree) a → b = a).card = 32 := by
  decide +kernel

/-- A deterministic policy can stop with certainty exactly when its transcript
fiber contains one address. -/
def resolvedByTwo (second : Side → Side) (a : Address) : Prop :=
  ∀ b : Address, adaptiveRecord second b = adaptiveRecord second a → b = a

instance (second : Side → Side) (a : Address) : Decidable (resolvedByTwo second a) := by
  unfold resolvedByTwo
  infer_instance

/-- A single identity preparation leaves more than one possible address. -/
theorem unresolved_first (a : Address) :
    ∃ b : Address, b ≠ a ∧ outputLabel neutral b = outputLabel neutral a := by
  classical
  let h := outputLabel neutral a
  let bs := bucket h
  have sizes : 4 ≤ bs.length := by
    rw [show bs.length = (bucket h).length from rfl, first_bucket_size]
    split <;> decide
  by_contra! hex
  have seteq : bs.toFinset ⊆ {a} := by
    intro b hb
    have hm := List.mem_filter.mp (List.mem_toFinset.mp hb)
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact hex b hne (by simpa [h] using hm.2)
  have size := Finset.card_le_card seteq
  have hnodup : bs.Nodup := native_addresses_nodup.filter _
  rw [List.toFinset_card_of_nodup hnodup, Finset.card_singleton] at size
  omega

private theorem unresolved_axis_with_two (second : Side → Side) (a : Address)
    (ha : isAxisClass (outputLabel neutral a)) : ¬ resolvedByTwo second a := by
  intro resolved
  let h := outputLabel neutral a
  let q := second h
  let bs := secondFiber h q (outputLabel q a)
  have size : 2 ≤ bs.length := axis_bucket_never_resolved q a ha
  have bounded : bs.toFinset ⊆ {a} := by
    intro b hb
    obtain ⟨hb1,hb2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
    have read1 : outputLabel neutral b = h := by
      simpa using (List.mem_filter.mp hb1).2
    have read2 : outputLabel q b = outputLabel q a := by simpa using hb2
    apply Finset.mem_singleton.mpr
    apply resolved b
    simp only [adaptiveRecord,read1,h,q] at *
    exact Prod.ext rfl read2
  have le := Finset.card_le_card bounded
  have hn : bs.Nodup := (native_addresses_nodup.filter _).filter _
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at le
  omega

/-- At most 48 addresses can be guessed correctly. Choosing one fixed address
from each attained transcript of the order-three probe attains the bound. -/
theorem sharp_two_reading_guess_count :
    (∀ (second : Side → Side) (guess : Side × Side → Address),
      (univ.filter (fun a => guess (adaptiveRecord second a) = a)).card ≤ 48) ∧
    ∃ (second : Side → Side) (guess : Side × Side → Address),
      (univ.filter (fun a => guess (adaptiveRecord second a) = a)).card = 48 := by
  refine ⟨adaptive_correct_guesses_le,?_⟩
  classical
  let second := fun _ : Side => orderThree
  let recordFor := adaptiveRecord second
  let guess (s : Side × Side) : Address :=
    if h : ∃ a : Address, recordFor a = s then Classical.choose h else (0,0)
  let won := univ.filter (fun a => guess (recordFor a) = a)
  refine ⟨second,guess,?_⟩
  change won.card = 48
  have per_record : Set.InjOn recordFor (↑won : Set Address) := by
    intro a ha b hb hab
    have ea := (Finset.mem_filter.mp ha).2
    have eb := (Finset.mem_filter.mp hb).2
    rw [← ea, ← eb, hab]
  have all_records : won.image recordFor = univ.image recordFor := by
    apply subset_antisymm (Finset.image_subset_image (Finset.subset_univ won))
    intro r hr
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hr
    have hx : ∃ b : Address, recordFor b = r := ⟨a,ha⟩
    have hg : recordFor (guess r) = r := by
      unfold guess
      rw [dite_eq_left hx]
      exact Classical.choose_spec hx
    exact Finset.mem_image.mpr ⟨guess r, by simp [won,hg],hg⟩
  rw [← Finset.card_image_of_injOn per_record, all_records]
  exact orderThree_record_image

/-- The uniform total is the sum, over addresses, of the number of readings
required for certainty by a policy that always identifies the address. -/
def twoReadingCost (second : Side → Side) (a : Address) : ℕ :=
  if resolvedByTwo second a then 2 else 3

/-- The sharp uniform mean is 160/64, and an address always requires three
readings in the worst case. A half-turn after an order-three probe resolves
every remaining fiber. -/
theorem sharp_native_cost :
    (∀ second, 160 ≤ ∑ a : Address, twoReadingCost second a) ∧
    (∀ second, ∃ a : Address, twoReadingCost second a = 3) ∧
    (∑ a : Address, twoReadingCost (fun _ => orderThree) a) = 160 ∧
    Function.Injective threeReadings := by
  refine ⟨?_,?_,?_,three_readings_injective⟩
  · intro second
    calc
      160 = ∑ a : Address, (2 + if isAxisClass (outputLabel neutral a) then 1 else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [← Finset.card_filter]
        rw [first_axis_image_count]
        decide
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : isAxisClass (outputLabel neutral a)
        · rw [ite_eq_left ha, twoReadingCost, ite_eq_right (unresolved_axis_with_two second a ha)]
        · rw [ite_eq_right ha, add_zero, twoReadingCost]
          split <;> norm_num
  · intro second
    have has : (univ.filter fun a : Address => isAxisClass (outputLabel neutral a)).Nonempty := by
      apply Finset.card_pos.mp
      rw [first_axis_image_count]
      norm_num
    obtain ⟨a,ha⟩ := has
    exact ⟨a,ite_eq_right (unresolved_axis_with_two second a (Finset.mem_filter.mp ha).2)⟩
  · let resolved : Address → Prop := resolvedByTwo (fun _ => orderThree)
    have hs : (univ.filter resolved).card = 32 := singleton_second_attains
    have hcompl : (univ.filter fun a => ¬ resolved a).card = 32 := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset Address)) resolved
      rw [hs,Finset.card_univ,Fintype.card_prod] at h
      norm_num at h
      omega
    have point (a : Address) : twoReadingCost (fun _ => orderThree) a =
        2 + if ¬ resolved a then 1 else 0 := by
      change (if resolved a then 2 else 3) = 2 + if ¬ resolved a then 1 else 0
      by_cases h : resolved a <;> simp [h]
    simp_rw [point]
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.card_filter, hcompl]
    decide

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.AdaptiveCost
