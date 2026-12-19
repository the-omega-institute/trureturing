/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer
   mirror-E: none(waiver:literal-four-port-diamond)
   anchors: []
   utility: none
   digest: Raw signed-diamond flags and first-return orbits produce all five mark-transfer inventories. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondMarkInventory
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open DiamondExterior DiamondDirectedJoin DiamondLiteralPartition
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondLocalMarkTransfer

noncomputable section

private def markCount (t : Kind) (w : Fin 64) (b : Fin 7) : ℚ :=
  (Finset.univ.filter fun c : Fin 64 =>
    returnType c = t ∧ ownedMarkCount c (rawConsWord w []) = b.val).card

private def markMean (t : Kind) (w : Fin 64) : ℚ :=
  (∑ b : Fin 7, (b.val : ℚ) * markCount t w b) /
    (∑ b : Fin 7, markCount t w b)

def meanT := markMean 0 2
def meanP := markMean 0 0
def meanO := markMean 0 16
def meanB := markMean 2 2
def meanC := markMean 2 0

/-- Read the five transfer means directly from the verified physical inventory
of the original flags, using one exterior flag of each return type. -/
theorem literal_mark_word_means :
    meanT=63/23 ∧ meanP=20/23 ∧ meanO=45/23 ∧ meanB=1 ∧ meanC=43/18 := by
  classical
  have hT : ∀ b : Fin 7, markCount 0 2 b =
      (![0,7,4,8,0,0,4] : Fin 7 → ℚ) b := by
    intro b
    unfold markCount
    rw [DiamondLiteralMarkTable.inventory_of_exterior]
    fin_cases b <;> decide
  have hP : ∀ b : Fin 7, markCount 0 0 b =
      (![9,10,2,2,0,0,0] : Fin 7 → ℚ) b := by
    intro b
    unfold markCount
    rw [DiamondLiteralMarkTable.inventory_of_exterior]
    fin_cases b <;> decide
  have hO : ∀ b : Fin 7, markCount 0 16 b =
      (![2,5,8,8,0,0,0] : Fin 7 → ℚ) b := by
    intro b
    unfold markCount
    rw [DiamondLiteralMarkTable.inventory_of_exterior]
    fin_cases b <;> decide
  have hB : ∀ b : Fin 7, markCount 2 2 b =
      (![0,18,0,0,0,0,0] : Fin 7 → ℚ) b := by
    intro b
    unfold markCount
    rw [DiamondLiteralMarkTable.inventory_of_exterior]
    fin_cases b <;> decide
  have hC : ∀ b : Fin 7, markCount 2 0 b =
      (![0,3,5,10,0,0,0] : Fin 7 → ℚ) b := by
    intro b
    unfold markCount
    rw [DiamondLiteralMarkTable.inventory_of_exterior]
    fin_cases b <;> decide
  norm_num [meanT,meanP,meanO,meanB,meanC,markMean,hT,hP,hO,hB,hC,Fin.sum_univ_succ]

def throughProb : ℚ := 23/32
def capProb : ℚ := 9/32
def independentMean : ℚ := throughProb*meanT + capProb*meanB

/-- First moment of the position-marked three-regime transfer law for k+1
blocks. The all-through term replaces one T marginal by the fair P/O mixture;
the single-cap term changes a marginal only when that cap is observed. -/
def transferFirstMoment (k : Nat) : ℚ :=
  independentMean +
    throughProb^k * (throughProb * ((meanP+meanO)/2 - meanT) + capProb*(meanC-meanB))

/-- Mixed moment at distinct positions in the same transfer law (k+1 blocks,
k ≥ 1). A lone cap at either observed site modifies one factor; at other sites
it modifies neither. Conditional on no caps, the two sites share the same
even/odd topology choice, so the replacement is a mean of squares. -/
def transferPairMoment (k : Nat) : ℚ :=
  independentMean^2 +
    throughProb^k * (throughProb * ((meanP^2+meanO^2)/2 - meanT^2) +
      2*capProb*(meanC-meanB)*meanT)

theorem transfer_first_moment_formula (k : Nat) :
    transferFirstMoment k = 9/4 - (9/16)*throughProb^k := by
  obtain ⟨hT,hP,hO,hB,hC⟩ := literal_mark_word_means
  unfold transferFirstMoment independentMean
  rw [hT,hP,hO,hB,hC]
  unfold capProb
  generalize throughProb^k = t
  unfold throughProb
  ring

/-- The exact pair covariance predicted by the three-regime law. The scope is
the position-marked transfer law, not an arbitrary weighted cap model. -/
theorem transfer_pair_covariance_formula (k : Nat) :
    transferPairMoment k - transferFirstMoment k ^ 2 =
      throughProb^k * (1363/1472 - (81/256)*throughProb^k) := by
  rw [transfer_first_moment_formula]
  obtain ⟨hT,hP,hO,hB,hC⟩ := literal_mark_word_means
  unfold transferPairMoment independentMean
  rw [hT,hP,hO,hB,hC]
  unfold capProb
  generalize throughProb^k = t
  unfold throughProb
  ring

theorem transfer_pair_covariance_positive (k : Nat) :
    0 < transferPairMoment k - transferFirstMoment k ^ 2 := by
  rw [transfer_pair_covariance_formula]
  have hp : 0 < throughProb := by norm_num [throughProb]
  have hlo : 0 < throughProb ^ k := pow_pos hp _
  have hhi : throughProb ^ k ≤ 1 :=
    pow_le_one₀ hp.le (by norm_num [throughProb])
  apply mul_pos hlo
  linarith


private def seamReturn (k : Kind) (bit : Bool) (i : Fin 4) : Fin 4 :=
  ret k (if bit then (![3,2,1,0] : Fin 4 → Fin 4) i
    else (![2,3,0,1] : Fin 4 → Fin 4) i)

private def seamReach (k : Kind) (bit : Bool) (target : Fin 4) : Nat → Fin 4 → Bool
  | 0, _ => false
  | n+1, x => (x == target) || seamReach k bit target n (seamReturn k bit x)

def seamMarked (k : Kind) (bit : Bool) : Bool :=
  !(seamReach k bit 3 4 2) && seamReach k bit 3 4 (if bit then 1 else 0)

theorem seam_marked_iff_chain_caps (k : Kind) (bit : Bool) :
    seamMarked k bit = decide (k = 2) := by
  fin_cases k <;> cases bit <;> decide

#print axioms literal_mark_word_means
#print axioms transfer_pair_covariance_formula
#print axioms transfer_pair_covariance_positive
#print axioms seam_marked_iff_chain_caps
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondLocalMarkTransfer
