/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Support A supplies a nonempty family of odd-use completions. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowCompletion

/-! A completion on support A from Research 23, comment 7851221698. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

def exampleRow (i : Fin 56) : Finset ℕ :=
  (range 56).filter fun j => (supportA[i.val]?.getD 0).testBit j = true

def exampleDesign := univ.image exampleRow

def exampleFour := ({exampleRow 0, exampleRow 1, exampleRow 3, exampleRow 25} :
    Finset (Finset ℕ))

def examplePair := ({exampleRow 41, exampleRow 43} : Finset (Finset ℕ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
-- Kernel reduction counts the common bit positions for all pairs of row indices.
private theorem counts :
    (∀ i, (exampleRow i).card = 11) ∧
    ∀ i j, i ≠ j → ((range 56).filter fun k =>
      (supportA[(i : Fin 56).val]?.getD 0).testBit k = true ∧
      (supportA[(j : Fin 56).val]?.getD 0).testBit k = true).card = 2 := by
  decide +kernel

private theorem pair_count (i j : Fin 56) (ne : i ≠ j) :
    (exampleRow i ∩ exampleRow j).card = 2 := by
  rw [← counts.2 i j ne]
  apply congrArg Finset.card
  ext k
  simp only [exampleRow,mem_inter,mem_filter]
  tauto

private theorem row_mem (i : Fin 56) : exampleRow i ∈ exampleDesign :=
  mem_image_of_mem _ (mem_univ _)

theorem example_parameters :
    (range 56).card = 56 ∧ exampleDesign.card = 56 ∧
    (∀ A ∈ exampleDesign, A ⊆ range 56) ∧
    (∀ A ∈ exampleDesign, A.card = 11) ∧
    (∀ A ∈ exampleDesign, ∀ B ∈ exampleDesign, A ≠ B → (A ∩ B).card = 2) := by
  have inj : Function.Injective exampleRow := by
    intro i j e
    by_contra ne
    have h := pair_count i j ne
    rw [e,inter_self,counts.1] at h
    contradiction
  refine ⟨card_range _,?_,?_,?_,?_⟩
  · simp [exampleDesign,card_image_of_injective _ inj]
  · intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact filter_subset _ _
  · intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact counts.1 i
  · intro A ha B hb ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact pair_count i j (fun e => ne (congrArg exampleRow e))

set_option maxRecDepth 8000 in
private theorem example_odd :
    OddUses (insert (exampleRow 41) (insert (exampleRow 43) exampleFour)) := by
  unfold OddUses
  decide +kernel

set_option maxRecDepth 8000 in
theorem example_completion :
    exampleFour ⊆ exampleDesign ∧ exampleFour.card = 4 ∧
    ({examplePair} : Finset (Finset (Finset ℕ))).card = 1 ∧
    ∀ T ∈ ({examplePair} : Finset (Finset (Finset ℕ))),
      CompletesTwo exampleDesign exampleFour T := by
  refine ⟨?_,by decide +kernel,card_singleton _,?_⟩
  · exact insert_subset (row_mem 0) (insert_subset (row_mem 1)
      (insert_subset (row_mem 3) (singleton_subset_iff.mpr (row_mem 25))))
  · intro T ht
    rw [mem_singleton] at ht
    exact ⟨exampleRow 41,row_mem 41,exampleRow 43,row_mem 43,by decide +kernel,
      by decide +kernel,by decide +kernel,ht,example_odd⟩

end CPECCBridge.Biplane
