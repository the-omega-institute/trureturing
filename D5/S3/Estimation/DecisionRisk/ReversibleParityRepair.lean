/- GID: D5/S3/Estimation/DecisionRisk/ReversibleParityRepair
   generality: G
   mirror-B: D5/B/S3/Estimation/DecisionRisk/ReversibleParityRepair
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One retained bit imposes a sharp capacity breakpoint on the Hamming repair of two trigram parities. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr

namespace D5.S3.Estimation.DecisionRisk.ReversibleParityRepair

open scoped BigOperators

/-- The six physical bits are numbered from the least significant bit. -/
abbrev Address := Fin 64

private def bit (x : Address) (i : Nat) : Bool := x.val.testBit i

private def low (x : Address) : Bool := xor (xor (bit x 0) (bit x 1)) (bit x 2)
private def high (x : Address) : Bool := xor (xor (bit x 3) (bit x 4)) (bit x 5)

/-- Equal parities of the two physical trigrams select the vertical screen. -/
def vertical (x : Address) : Bool := low x == high x
/-- Select one of the two opposite-parity horizontal screens by its low-trigram parity. -/
def cheap (prefer : Bool) (x : Address) : Bool := !vertical x && (low x == prefer)

private def mism (x y : Address) (i : Nat) : Nat := if bit x i == bit y i then 0 else 1

/-- Hamming distance in the six input bits. -/
def distance (x y : Address) : Nat :=
  mism x y 0 + mism x y 1 + mism x y 2 + mism x y 3 + mism x y 4 + mism x y 5

/-- A word together with the retained auxiliary bit. -/
abbrev Encoder := Address → Address × Bool

/-- Total Hamming cost, summed once over each of the 64 inputs. -/
def edits (f : Encoder) : Nat := ∑ x : Address, distance x (f x).1

private def ntrue (p : Address → Bool) : Nat := (Finset.univ.filter fun x => p x).card

private def rank (x : Address) : Nat := x.val / 2 % 4 + 4 * (x.val / 16 % 4)

private def flip (x : Address) (mask : Nat) : Address := Fin.ofNat 64 (x.val ^^^ mask)

/-- Spend edits on the first vertical parity class, then the second; in either class
the unchanged four nonpivot bits index its sixteen addresses. -/
def repair (k : Nat) (prefer : Bool) (x : Address) : Address × Bool :=
  if vertical x && decide (rank x < (if low x then k-16 else k)) then
    let target := !low x
    let y := flip x 1
    (if cheap prefer y == target then y else flip x 8, true)
  else (x,false)

private def pointLoss (prefer : Bool) (V W S : ℝ) (x : Address) : ℝ :=
  if vertical x then V else if cheap prefer x then S else W

/-- Total loss of the screen selected by each edited address. -/
def loss (prefer : Bool) (V W S : ℝ) (f : Encoder) : ℝ :=
  ∑ x : Address, pointLoss prefer V W S (f x).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem separation : ∀ (x y : Address), x ≠ y → 1 ≤ distance x y := by decide

private theorem variation (p : Address → Bool) (f : Encoder) :
    ntrue p ≤ ntrue (fun x => p (f x).1) + edits f := by
  unfold ntrue edits
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : x = (f x).1
  · rw [← h]
    omega
  · have bound := separation x (f x).1 h
    split_ifs <;> omega

set_option maxRecDepth 16384 in
private theorem capacity (prefer : Bool) (f : Encoder) (hf : Function.Injective f) :
    ntrue (fun x => !cheap prefer (f x).1) ≥ 32 := by
  let A := Finset.univ.filter (fun x : Address => cheap prefer (f x).1)
  let B := Finset.univ.filter (fun y : Address × Bool => cheap prefer y.1)
  have size : B.card = 32 := by cases prefer <;> decide
  have inject : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      simpa [A,B] using hx
    · exact hf.injOn
  have total : ntrue (fun x => !cheap prefer (f x).1) + A.card = 64 := by
    unfold ntrue A
    rw [← Finset.card_union_of_disjoint]
    · have eq : (Finset.univ.filter fun x : Address => !cheap prefer (f x).1) ∪
          (Finset.univ.filter fun x : Address => cheap prefer (f x).1) = Finset.univ := by
        ext x; simp
      rw [eq]; decide
    · simp [Finset.disjoint_left]
  omega

private theorem layerLoss (prefer : Bool) (V W S : ℝ) (f : Encoder) :
    loss prefer V W S f = 64*S+(W-S)*(ntrue (fun x => !cheap prefer (f x).1):ℝ)
                         +(V-W)*(ntrue (fun x => vertical (f x).1):ℝ) := by
  unfold loss ntrue
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.mul_sum,Finset.mul_sum]
  have base : (64:ℝ)*S = ∑ _ : Address, S := by simp [Fintype.card_fin]
  rw [base,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : vertical (f x).1 = true
  · simp [pointLoss,cheap,h]
  · simp [pointLoss,h]
    cases cheap prefer (f x).1 <;> simp


private def restore (prefer : Bool) (output : Address × Bool) : Address :=
  if output.2 then
    if low output.1 == !cheap prefer output.1 then flip output.1 8 else flip output.1 1
  else output.1

private def move (prefer : Bool) (x : Address) : Address :=
  if cheap prefer (flip x 1) == !low x then flip x 1 else flip x 8

set_option maxRecDepth 8192 in
private theorem restore_move : ∀ (p : Bool) (x : Address),
    vertical x → restore p (move p x,true) = x := by decide

private theorem repair_injective (k : Nat) (p : Bool) : Function.Injective (repair k p) := by
  apply Function.LeftInverse.injective (g := restore p)
  intro x
  by_cases h : (vertical x && decide (rank x < (if low x then k-16 else k))) = true
  · rw [repair,ite_eq_left h]
    exact restore_move p x (Bool.and_eq_true_iff.mp h).1
  · rw [repair,ite_eq_right h]
    rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem repair_counts : ∀ (k : Fin 33) (p : Bool),
    edits (repair k.val p) = k.val ∧
    ntrue (fun x => !cheap p (repair k.val p x).1) = 48 - min k.val 16 ∧
    ntrue (fun x => vertical (repair k.val p x).1) = 32-k.val := by decide

/-- Sharp loss achievable with one retained bit and at most k physical bit edits. -/
def frontier (k : Nat) (V W S : ℝ) : ℝ :=
  64*S+(W-S)*((48-min k 16 : Nat):ℝ)+(V-W)*((32-k : Nat):ℝ)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
/-- Among all injective address-plus-one-bit realizations, the ordered loss is minimized
by a concrete repair. Its two breakpoints are one cheap fiber (16) and both vertical
fibers (32), and its physical Hamming cost is exactly the second clipped budget. -/
theorem reversible_parity_repair (k : Nat) (p : Bool) (V W S : ℝ) (hw : W ≤ V) (hs : S ≤ W) :
    Function.Injective (repair (min k 32) p) ∧
    edits (repair (min k 32) p) = min k 32 ∧
    loss p V W S (repair (min k 32) p) = frontier k V W S ∧
    ∀ f : Encoder, Function.Injective f → edits f ≤ k → frontier k V W S ≤ loss p V W S f := by
  let b : Fin 33 := ⟨min k 32,by omega⟩
  obtain ⟨cost,noncheap,vert⟩ := repair_counts b p
  change edits (repair (min k 32) p) = min k 32 at cost
  refine ⟨repair_injective _ _,cost,?_,?_⟩
  · change ntrue (fun x => !cheap p (repair (min k 32) p x).1) = 48-min (min k 32) 16 at noncheap
    change ntrue (fun x => vertical (repair (min k 32) p x).1) = 32-min k 32 at vert
    rw [layerLoss,noncheap,vert,frontier]
    rw [show min (min k 32) 16 = min k 16 by omega,show 32-min k 32 = 32-k by omega]
  · intro f hf budget
    have nv := variation vertical f
    have nc := variation (fun x => !cheap p x) f
    have vc : ntrue vertical = 32 := by decide
    have cc : ntrue (fun x => !cheap p x) = 48 := by cases p <;> decide
    have cap := capacity p f hf
    rw [vc] at nv
    rw [cc] at nc
    have lc : 48-min k 16 ≤ ntrue (fun x => !cheap p (f x).1) := by omega
    have lv : 32-k ≤ ntrue (fun x => vertical (f x).1) := by omega
    rw [layerLoss,frontier]
    have hVS : 0 ≤ W-S := sub_nonneg.mpr hs
    have hVW : 0 ≤ V-W := sub_nonneg.mpr hw
    gcongr

end D5.S3.Estimation.DecisionRisk.ReversibleParityRepair
