import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenSeqCounter
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureUnsignedRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenCounterCounts

open Finset
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q)
open Q9SharedContactCNF (Word Variable pos)
open Q9TightDistanceTwoCNF (valuation valuation_occupied)
open Q9IsotropicHuang (parity)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (transverse)
open private wordBank_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureUnsignedRows
open Q9FourteenPureUnsignedRows (wordBank)
open private parity_filter_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

def allWords : List Word := (List.finRange 512).map (BitVec.equivFin (m := 9)).symm.toEquiv
/-- The even words in increasing bit-vector order. The kernel checks the table
against the parity filter once for all counter rows. -/
def chosenWords : List Word :=
  [
    0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30,
    33, 34, 36, 39, 40, 43, 45, 46, 48, 51, 53, 54, 57, 58, 60, 63,
    65, 66, 68, 71, 72, 75, 77, 78, 80, 83, 85, 86, 89, 90, 92, 95,
    96, 99, 101, 102, 105, 106, 108, 111, 113, 114, 116, 119, 120, 123, 125, 126,
    129, 130, 132, 135, 136, 139, 141, 142, 144, 147, 149, 150, 153, 154, 156, 159,
    160, 163, 165, 166, 169, 170, 172, 175, 177, 178, 180, 183, 184, 187, 189, 190,
    192, 195, 197, 198, 201, 202, 204, 207, 209, 210, 212, 215, 216, 219, 221, 222,
    225, 226, 228, 231, 232, 235, 237, 238, 240, 243, 245, 246, 249, 250, 252, 255,
    257, 258, 260, 263, 264, 267, 269, 270, 272, 275, 277, 278, 281, 282, 284, 287,
    288, 291, 293, 294, 297, 298, 300, 303, 305, 306, 308, 311, 312, 315, 317, 318,
    320, 323, 325, 326, 329, 330, 332, 335, 337, 338, 340, 343, 344, 347, 349, 350,
    353, 354, 356, 359, 360, 363, 365, 366, 368, 371, 373, 374, 377, 378, 380, 383,
    384, 387, 389, 390, 393, 394, 396, 399, 401, 402, 404, 407, 408, 411, 413, 414,
    417, 418, 420, 423, 424, 427, 429, 430, 432, 435, 437, 438, 441, 442, 444, 447,
    449, 450, 452, 455, 456, 459, 461, 462, 464, 467, 469, 470, 473, 474, 476, 479,
    480, 483, 485, 486, 489, 490, 492, 495, 497, 498, 500, 503, 504, 507, 509, 510
  ]
def bankWords (p : Mask) : List Word :=
  (List.range 32).map fun i => BitVec.ofNat 9 (32 * p.val + i)

private theorem chosenWords_eq :
    chosenWords = allWords.filter (fun w => !(parity (cubeBitVec 9 w))) := by
  decide +kernel

private theorem bankWords_eq (p : Mask) :
    bankWords p = allWords.filter (fun w => wordBank w == p) := by
  fin_cases p <;> decide +kernel
def positive (c : Bool) (ws : List Word) : List Sat.Literal :=
  ws.map fun w => pos (Variable.occupied c w)

private theorem allWords_nodup : allWords.Nodup :=
  (List.nodup_finRange _).map (BitVec.equivFin (m := 9)).symm.injective
private theorem allWords_univ (w : Word) : w ∈ allWords := by
  refine List.mem_map.mpr ⟨(BitVec.equivFin (m := 9)) w, ?_, ?_⟩
  · simp
  · exact (BitVec.equivFin (m := 9)).symm_apply_apply w
private theorem chosenWords_nodup : chosenWords.Nodup := chosenWords_eq ▸ allWords_nodup.filter _
private theorem mem_chosenWords (w : Word) :
    w ∈ chosenWords ↔ parity (cubeBitVec 9 w) = false := by
  simp [chosenWords_eq, allWords_univ]

open Classical in
theorem count_positive (S : Bool → Finset (Q 9)) (c : Bool) (ws : List Word)
    (hws : ws.Nodup) :
    FourteenSeqCounter.count (valuation S) (positive c ws) =
      (ws.toFinset.filter fun w => cubeBitVec 9 w ∈ S c).card := by
  rw [FourteenSeqCounter.count, positive, List.countP_map]
  have he :
      (fun w : Word => decide (¬ (valuation S).neg (pos (.occupied c w)))) =
      fun w => decide (cubeBitVec 9 w ∈ S c) := by
    funext w
    have hv := valuation_occupied S c w
    have he : (¬ (valuation S).neg (pos (.occupied c w))) ↔ cubeBitVec 9 w ∈ S c :=
      not_not.trans hv
    by_cases hm : cubeBitVec 9 w ∈ S c
    · rw [decide_eq_true (he.mpr hm), decide_eq_true hm]
    · rw [decide_eq_false (mt he.mp hm), decide_eq_false hm]
  change List.countP (fun w : Word => decide (¬ (valuation S).neg (pos (.occupied c w)))) ws = _
  rw [he, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (hws.filter _), List.toFinset_filter]
  simp only [decide_eq_true_eq]

open Classical in
theorem count_chosenWords (S : Bool → Finset (Q 9)) (c : Bool) :
    FourteenSeqCounter.count (valuation S) (positive c chosenWords) =
      ((S c).filter fun x => parity x = false).card := by
  rw [count_positive S c chosenWords chosenWords_nodup, ← card_map (cubeBitVec 9).toEmbedding]
  congr 1
  ext x
  obtain ⟨w, rfl⟩ := (cubeBitVec 9).surjective x
  simp [mem_chosenWords, and_comm]

open Classical in
theorem count_chosen_min (S : Bool → Finset (Q 9)) (c : Bool)
    (hreg : ((hypercube 9).induce (S c : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : 66 ≤ (S c).card) :
    33 ≤ FourteenSeqCounter.count (valuation S) (positive c chosenWords) := by
  rw [count_chosenWords]
  have hp := parity_filter_card (S c) false hreg
  omega

open Classical in
theorem count_chosen_total (S : Bool → Finset (Q 9))
    (hreg : ∀ c, ((hypercube 9).induce (S c : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : (S false).card + (S true).card = 258) :
    FourteenSeqCounter.count (valuation S) (positive false chosenWords ++ positive true chosenWords)
      = 129 := by
  rw [show FourteenSeqCounter.count (valuation S) (positive false chosenWords ++ positive true chosenWords) =
    FourteenSeqCounter.count (valuation S) (positive false chosenWords) +
      FourteenSeqCounter.count (valuation S) (positive true chosenWords) by
        simp only [FourteenSeqCounter.count, List.countP_append]]
  rw [count_chosenWords, count_chosenWords]
  have h0 := parity_filter_card (S false) false (hreg false)
  have h1 := parity_filter_card (S true) false (hreg true)
  omega

open Classical in
theorem count_bankWords (S : Bool → Finset (Q 9)) (c : Bool) (p : Mask) :
    FourteenSeqCounter.count (valuation S) (positive c (bankWords p)) =
      ((S c).filter fun x => x ∘ transverse = cubeMask p).card := by
  rw [bankWords_eq, count_positive S c _ (allWords_nodup.filter _),
    ← card_map (cubeBitVec 9).toEmbedding]
  congr 1
  ext x
  obtain ⟨w, rfl⟩ := (cubeBitVec 9).surjective x
  simp [allWords_univ, wordBank_apply, and_comm]
 
open Classical in
theorem count_bank_total (S : Bool → Finset (Q 9)) (p : Mask)
    (hdisj : Disjoint (S false) (S true))
    (hcap : (((S false) ∪ (S true)).filter fun x => x ∘ transverse = cubeMask p).card ≤ 17) :
    FourteenSeqCounter.count (valuation S) (positive false (bankWords p) ++
      positive true (bankWords p)) ≤ 17 := by
  rw [show FourteenSeqCounter.count (valuation S) (positive false (bankWords p) ++
    positive true (bankWords p)) = FourteenSeqCounter.count (valuation S)
      (positive false (bankWords p)) + FourteenSeqCounter.count (valuation S)
      (positive true (bankWords p)) by simp [FourteenSeqCounter.count, List.countP_append]]
  rw [count_bankWords, count_bankWords]
  have hd : Disjoint ((S false).filter fun x => x ∘ transverse = cubeMask p)
      ((S true).filter fun x => x ∘ transverse = cubeMask p) :=
    hdisj.mono (filter_subset _ _) (filter_subset _ _)
  simpa only [filter_union, card_union_of_disjoint hd] using hcap

#print axioms count_bank_total
#print axioms count_chosen_min
#print axioms count_chosen_total

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenCounterCounts
