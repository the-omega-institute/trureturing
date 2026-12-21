/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveLabelSpec
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Label Spec for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveLookup
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveAddressBlocks

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula)
open Block

def tagAt (k : Nat) : Nat :=
  (Positive.doubleTable ⟨k / 3 % 5, by omega⟩ ⟨k % 3, by omega⟩).val

def numericLabel (g : Formula) (bound block tag : Nat) : Nat :=
  if tag < 3 then
    if block < g.length then ((fields g)[3*block+tag]?.getD 0)
    else bound+1+tag%3
  else bound+1+3+3*block+tag%3

def labelAt (g : Formula) (bound address : Nat) : Nat :=
  numericLabel g bound (address/15) (tagAt (address%15))

theorem tagAt_lt (k : Nat) : tagAt k < 6 := (Positive.doubleTable _ _).isLt

theorem label_read (g : Formula) (bound : Nat) (hb : PositiveExactOne.Below g (bound+1))
    (s : Fin (((g.length+1)*5)*3)) :
    (Positive.normalizedLabelNumber g.length (bound+1)
      (Positive.slotLabel (Positive.normalize (indexed g bound)) s)).val = labelAt g bound s.val := by
  let b : Fin (g.length+1) := ⟨s.val/15, by have := s.isLt; omega⟩
  let j : Fin 5 := ⟨s.val%15/3%5, by omega⟩
  let k : Fin 3 := ⟨s.val%15%3, by omega⟩
  have eq : Positive.slotNumber (Positive.doubleNumber (b,j),k) = s := by
    apply Fin.ext
    rw [Positive.slotNumber_val, Positive.doubleNumber_val]
    dsimp [b,j,k]
    omega
  conv_lhs => rw [← eq]
  simp only [Positive.slotLabel,Equiv.symm_apply_apply]
  rw [Positive.normalizedLabel_read]
  change (if tagAt (s.val%15) < 3 then
      if h : b.val < g.length then (indexed g bound ⟨b.val,h⟩
        ⟨tagAt (s.val%15)%3, by omega⟩).val else bound+1+tagAt (s.val%15)%3
      else bound+1+3+3*b.val+tagAt (s.val%15)%3) = _
  unfold labelAt numericLabel
  change _ = if tagAt (s.val%15) < 3 then
    if b.val < g.length then (fields g)[3*b.val+tagAt (s.val%15)]?.getD 0
    else bound+1+tagAt (s.val%15)%3
    else bound+1+3+3*b.val+tagAt (s.val%15)%3
  split
  · rename_i ht
    split
    · rename_i h
      rw [indexed_val _ _ hb]
      have hmod := Nat.mod_eq_of_lt ht
      have ef := field_at g ⟨b.val,h⟩ ⟨tagAt (s.val%15)%3, by omega⟩
      change (fields g)[3*b.val+tagAt (s.val%15)%3]? = _ at ef
      conv_rhs => arg 1; arg 2; rw [← hmod]
      rw [ef]
      rfl
    · rename_i h
      simp [h]
  · rfl

theorem body_length_le (g : Formula) : (fieldWords (fields g)).length ≤ (PositiveExactOne.encode g).length := by
  rw [encode_fields, List.length_append]
  omega

theorem count_le_body (xs : List Nat) : xs.length ≤ (fieldWords xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [fieldWords, SATBounds.writeNat_length]
    omega

end Foucaud45946.PositiveMachine
