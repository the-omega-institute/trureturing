/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PackingCorrect
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Packing Correct for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PackingScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace GraphDomination45946.MachineVerifier

open Complexity StackProgram
open scoped BigOperators

def bitNat (b : Bool) : Nat := if b then 1 else 0

def columnHits {n : Nat} (rows : List (Bool × (Fin n → Bool))) (j : Fin n) : Nat :=
  (rows.map (fun x => bitNat (x.1 && x.2 j))).sum

def rowWords {n : Nat} (rows : List (Bool × (Fin n → Bool))) : List (Bool × Word) :=
  rows.map (fun x => (x.1, List.ofFn x.2))

private theorem mergeRow_ofFn {n : Nat} (selected : Bool) (mask row : Fin n → Bool) :
    mergeRow selected (List.ofFn mask) (List.ofFn row) =
      if ∀ j, bitNat (mask j) + bitNat (selected && row j) ≤ 1 then
        some (List.ofFn fun j => mask j || (selected && row j))
      else none := by
  induction n with
  | zero => simp [mergeRow]
  | succ n ih =>
    rw [List.ofFn_succ (f := mask), List.ofFn_succ (f := row), mergeRow, ih]
    simp only [Fin.forall_fin_succ]
    by_cases htail : ∀ j : Fin n, bitNat (mask j.succ) + bitNat (selected && row j.succ) ≤ 1
    all_goals
      cases hm : mask 0 <;> cases he : row 0 <;> cases selected <;>
        simp [hm, he, bitNat, htail, List.ofFn_succ] at *

theorem mergeRows_ofFn {n : Nat} (rows : List (Bool × (Fin n → Bool))) (mask : Fin n → Bool) :
    mergeRows (List.ofFn mask) (rowWords rows) =
      if ∀ j, bitNat (mask j) + columnHits rows j ≤ 1 then
        some (List.ofFn fun j => decide (0 < bitNat (mask j) + columnHits rows j))
      else none := by
  induction rows generalizing mask with
  | nil =>
    have h₁ (j : Fin n) : bitNat (mask j) ≤ 1 := by cases mask j <;> simp [bitNat]
    have h₂ (j : Fin n) : decide (0 < bitNat (mask j)) = mask j := by
      cases mask j <;> simp [bitNat]
    simp [rowWords, mergeRows, columnHits, h₁, h₂]
  | cons entry rows ih =>
    obtain ⟨selected, row⟩ := entry
    let next := fun j => mask j || (selected && row j)
    have hcount (j : Fin n) : columnHits ((selected, row) :: rows) j =
        bitNat (selected && row j) + columnHits rows j := rfl
    change ((mergeRow selected (List.ofFn mask) (List.ofFn row)).bind
      (fun bits => mergeRows bits (rowWords rows))) = _
    rw [mergeRow_ofFn]
    by_cases hvalid : ∀ j, bitNat (mask j) + bitNat (selected && row j) ≤ 1
    · have hnext (j : Fin n) : bitNat (next j) =
          bitNat (mask j) + bitNat (selected && row j) := by
        have h := hvalid j
        cases hm : mask j <;> cases hh : selected && row j <;>
          simp [next, bitNat, hm, hh] at *
      rw [ite_eq_left hvalid, Option.bind_some]
      change mergeRows (List.ofFn next) (rowWords rows) = _
      rw [ih]
      simp only [hnext, hcount, Nat.add_assoc]
    · have hbad : ¬ ∀ j, bitNat (mask j) + columnHits ((selected, row) :: rows) j ≤ 1 := by
        intro h
        apply hvalid
        intro j
        specialize h j
        rw [hcount] at h
        omega
      simp [hvalid, hbad]

def graphRows {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool) : List (Bool × Word) :=
  rowWords (List.ofFn fun i => (cert i, A.edge i))

@[simp] theorem graphRows_length {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    (graphRows A cert).length = n := by simp [graphRows, rowWords]

@[simp] theorem graphRows_selection {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    (graphRows A cert).map Prod.fst = List.ofFn cert := by
  simp [graphRows, rowWords, List.map_map, ← List.ofFn_comp', Function.comp_def]

theorem graphRows_uniform {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool)
    (x : Bool × Word) (hx : x ∈ graphRows A cert) : x.2.length = n := by
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  simp

theorem graphRows_flatten {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    ((graphRows A cert).map Prod.snd).flatten = List.ofFn A.bits := by
  have hrow (i j : Fin n) : A.edge i j = A.bits ⟨i.val * n + j.val, by
      have h := (finProdFinEquiv (i,j)).isLt
      simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h⟩ := by
    unfold AdjacencyMatrix.edge
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp only [graphRows, rowWords, List.map_map, ← List.ofFn_comp', Function.comp_apply]
  change (List.ofFn fun i => List.ofFn (A.edge i)).flatten = _
  conv_rhs => rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  exact hrow i j

private theorem bitNat_closed {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool)
    (i j : Fin n) :
    bitNat (cert i && closedBit A i j) =
      (if i = j then bitNat (cert j) else 0) + bitNat (cert i && A.edge i j) := by
  by_cases h : i = j
  · subst j
    have hd := A.valid.1 i
    change A.edge i i = false at hd
    cases hc : cert i <;> simp [closedBit, hd, hc, bitNat]
  · simp [closedBit, h, Ne.symm h]

theorem columnHits_eq {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool) (j : Fin n) :
    bitNat (cert j) + columnHits (List.ofFn fun i => (cert i, A.edge i)) j =
      (selectedNeighbors A cert j).card := by
  rw [selectedNeighbors, Finset.card_filter]
  have heq (i : Fin n) : (if cert i = true ∧ closedBit A i j = true then 1 else 0) =
      bitNat (cert i && closedBit A i j) := by
    cases cert i <;> cases closedBit A i j <;> rfl
  simp only [heq, bitNat_closed, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [columnHits, ← List.ofFn_comp', Fin.sum_ofFn]

theorem certificateWeight_eq_columns {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    certificateWeight A cert = ∑ j, (selectedNeighbors A cert j).card := by
  unfold certificateWeight certificateSet selectedNeighbors
  simp only [Finset.card_filter, Finset.sum_filter]
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : cert i = true <;> simp [hi]
  congr 1
  ext j
  simp [hi]

theorem mergeRows_graph {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    mergeRows (List.ofFn cert) (graphRows A cert) =
      if packingCheck A cert then
        some (List.ofFn fun j => decide (0 < (selectedNeighbors A cert j).card))
      else none := by
  simp only [graphRows, mergeRows_ofFn, columnHits_eq, packingCheck, decide_eq_true_eq]

theorem exec_packing {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    ∃ t out, t ≤ n * (5 * n + 8) + 10 * n + 14 ∧
      Exec packingProgram packingProgram.start (parsed n (List.ofFn A.bits) (List.ofFn cert)) t
        (packingCheck A cert, out) ∧
      (packingCheck A cert = true →
        out = StackMachine.set (parsed n [] []) 4
          (List.ofFn fun j => decide (0 < (selectedNeighbors A cert j).card))) := by
  obtain ⟨t, out, ht, hr, ho⟩ := exec_packingProgram n (graphRows A cert) (List.ofFn cert)
    (graphRows_length A cert) (graphRows_selection A cert) (graphRows_uniform A cert)
  rw [graphRows_flatten, mergeRows_graph] at hr
  cases hp : packingCheck A cert with
  | false => exact ⟨t, out, ht, by simpa [hp] using hr, by simp⟩
  | true => exact ⟨t, out, ht, by simpa [hp] using hr, fun _ => ho _ (by simp [mergeRows_graph, hp])⟩

theorem count_coverage {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool)
    (h : packingCheck A cert = true) :
    (List.ofFn fun j => decide (0 < (selectedNeighbors A cert j).card)).count true =
      certificateWeight A cert := by
  have h₁ : ∀ j : Fin n, (selectedNeighbors A cert j).card ≤ 1 := of_decide_eq_true h
  have hlist (bits : Word) : bits.count true = (bits.map bitNat).sum := by
    induction bits with
    | nil => rfl
    | cons b bits ih => cases b <;> simp [bitNat, ih, Nat.add_comm]
  rw [hlist, ← List.ofFn_comp', Fin.sum_ofFn, certificateWeight_eq_columns]
  apply Finset.sum_congr rfl
  intro j _
  have hh := h₁ j
  by_cases hp : 0 < (selectedNeighbors A cert j).card
  · simp [bitNat, hp]
    omega
  · simp [bitNat, hp]
    omega

end GraphDomination45946.MachineVerifier
