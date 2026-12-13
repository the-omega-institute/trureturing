/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer
   mirror-E: none(waiver:literal-four-port-diamond)
   anchors: []
   utility: none
   digest: Raw signed-diamond flags and first-return orbits produce all five mark-transfer inventories. -/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondLocalMarkTransfer

/-- The signed-rotation reference corner involution on the actual 24 flags. -/
def corner : Array Nat := #[9,4,17,12,1,8,21,14,5,0,23,18,3,16,7,20,13,2,11,22,15,6,19,10]

def through0 : List Nat := [2,3,0,1]
def through1 : List Nat := [3,2,1,0]
def dead : List Nat := [1,0,3,2]
def openPorts : List Nat := [0,1,2,3]

def face (mask : Nat) (close : List Nat) (x : Nat) : Nat :=
  if x<4 then corner[close[x]!]!
  else
    let e := x/4
    let j := (x%4)/2
    let u := x%2
    let b := (mask/2^(e-1))%2
    corner[4*e+2*(1-j)+(u+1+b)%2]!

def firstPort (mask : Nat) : Nat → Nat → Nat
  | 0, _ => 24
  | n+1, x => if x<4 then x else firstPort mask n (face mask openPorts x)

def pairing (mask : Nat) : List Nat :=
  (List.range 4).map (fun x => firstPort mask 24 (face mask openPorts x))

def reachable (mask : Nat) (close : List Nat) (b : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, a => (a==b) || reachable mask close b n (face mask close a)

def isBad (mask : Nat) (close : List Nat) (e : Nat) : Bool :=
  !(reachable mask close (4*e+1) 24 (4*e)) &&
    reachable mask close (4*e+1) 24 corner[4*e]!

def bad (mask : Nat) (close : List Nat) : Nat :=
  ((List.range 5).filter (fun j => isBad mask close (j+1))).length

def deadMasks : List Nat := (List.range 32).filter (fun m => pairing m=dead)
def throughMasks : List Nat := (List.range 32).filter (fun m => pairing m≠dead)

def markAllButOne (m : Nat) := bad m (pairing m)
def markOther (m : Nat) :=
  bad m (if pairing m=through0 then through1 else through0)

def hist (marks : List Nat) : List Nat := (List.range 7).map marks.count

/-- Each actual bit configuration produces one of the three literal first-return involutions. -/
theorem literal_pairing_table :
    ((List.range 32).all fun m => decide
      (pairing m=dead ∨ pairing m=through0 ∨ pairing m=through1))=true ∧
    (deadMasks.length,throughMasks.length)= (9,23) := by decide +kernel

/-- The five literal raw inventories T, P, O, B, C, in increasing mark order.
Nothing about the local weights is supplied as an assumed count polynomial. -/
theorem literal_local_transfer_inventories :
    hist (throughMasks.flatMap (fun m => List.replicate 2 (1+bad m dead)))
      = [0,14,8,16,0,0,8] ∧
    hist (throughMasks.flatMap (fun m => List.replicate 2 (markAllButOne m)))
      = [18,20,4,4,0,0,0] ∧
    hist (throughMasks.flatMap (fun m => List.replicate 2 (markOther m)))
      = [4,10,16,16,0,0,0] ∧
    hist (deadMasks.flatMap (fun m => List.replicate 2 (1+bad m dead)))
      = [0,18,0,0,0,0,0] ∧
    hist (deadMasks.flatMap (fun m => [1+bad m through0,1+bad m through1]))
      = [0,3,5,10,0,0,0] := by decide +kernel

def xor (a b : Bool) := a != b
def fairWords (w : Bool → Nat) : Nat → Bool → Nat
  | 0, p => w p
  | n+1, p => fairWords w n (xor p false) + fairWords w n (xor p true)

/-- With one or more fair connectors, either output parity has exactly the same
unnormalized weight, even after an arbitrary prescribed initial transport parity. -/
theorem fair_connector_parity (w : Bool→Nat) (n : Nat) (p : Bool) :
    fairWords w (n+1) p = 2^n * (w false+w true) := by
  induction n generalizing p with
  | zero => cases p <;> simp [fairWords,xor, Nat.add_comm]
  | succ n ih =>
    rw [fairWords, ih, ih, pow_succ]
    ring

inductive Mode where
  | cap
  | through (bit : Bool)
  deriving DecidableEq

def Mode.flags : Mode → List Nat
  | .cap => dead
  | .through false => through0
  | .through true => through1

def Mode.join (p q : Mode) (b : Bool) : Mode :=
  match p,q with
  | .through v,.through w => .through (xor (xor v b) w)
  | _,_ => .cap

def spliceFollow (p q : Mode) (bit : Bool) : Nat → Nat → Nat
  | 0,_ => 8
  | n+1,x =>
    let y := if x<4 then p.flags[x]! else 4+q.flags[x-4]!
    let t := if bit then 1-y%2 else y%2
    if y<2 then y else if 6≤y then y-4
    else if y<4 then spliceFollow p q bit n (4+t)
    else spliceFollow p q bit n (2+t)

def spliceFlags (p q : Mode) (bit : Bool) :=
  [0,1,6,7].map (spliceFollow p q bit 8)

/-- Joining two actual four-port matchings returns a cap if either input caps,
and otherwise adds their two through parities and the seam parity. -/
theorem literal_splice (p q : Mode) (bit : Bool) :
    spliceFlags p q bit = (p.join q bit).flags := by
  cases p with
  | cap =>
    cases q with
    | cap => cases bit <;> decide
    | through q => cases q <;> cases bit <;> decide
  | through p =>
    cases q with
    | cap => cases p <;> cases bit <;> decide
    | through q => cases p <;> cases q <;> cases bit <;> decide

/-- A nonempty transport chain has an absorbing cap state. This is the
symbolic series law underlying the separate zero/one/many-cap inventories. -/
def throughMode : Mode → Bool
  | .cap => false
  | .through _ => true

def series : Mode → List (Mode × Bool) → Mode
  | p,[] => p
  | p,(q,b)::rs => series (p.join q b) rs

theorem through_join (p q : Mode) (b : Bool) :
    throughMode (p.join q b) = (throughMode p && throughMode q) := by
  cases p <;> cases q <;> rfl

theorem through_series (p : Mode) (l : List (Mode × Bool)) :
    throughMode (series p l) = (throughMode p && l.all (fun x => throughMode x.1)) := by
  induction l generalizing p with
  | nil => simp [series]
  | cons z l ih =>
    simp only [series, ih, through_join, List.all_cons, Bool.and_assoc]

#print axioms literal_splice
#print axioms through_series
#print axioms literal_pairing_table
#print axioms literal_local_transfer_inventories
#print axioms fair_connector_parity

/-- A single local mean is computed from the raw mark word, not supplied by the
weighted model. Dividing by twice the mask count includes the connector bit. -/
def weightedCount : Nat → List Nat → Nat
  | _,[] => 0
  | i,h::t => i*h + weightedCount (i+1) t

def wordMean (l : List Nat) : ℚ :=
  let h := hist l
  (weightedCount 0 h : ℚ) / (h.sum : ℚ)

def meanT := wordMean (throughMasks.flatMap (fun m => List.replicate 2 (1+bad m dead)))
def meanP := wordMean (throughMasks.flatMap (fun m => List.replicate 2 (markAllButOne m)))
def meanO := wordMean (throughMasks.flatMap (fun m => List.replicate 2 (markOther m)))
def meanB := wordMean (deadMasks.flatMap (fun m => List.replicate 2 (1+bad m dead)))
def meanC := wordMean (deadMasks.flatMap (fun m => [1+bad m through0,1+bad m through1]))

theorem literal_mark_word_means :
    meanT=63/23 ∧ meanP=20/23 ∧ meanO=45/23 ∧ meanB=1 ∧ meanC=43/18 := by
  obtain ⟨hT,hP,hO,hB,hC⟩ := literal_local_transfer_inventories
  unfold meanT meanP meanO meanB meanC wordMean
  rw [hT,hP,hO,hB,hC]
  norm_num [weightedCount, List.sum_cons, List.sum_nil]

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


/-- The omitted seam pairs the left and right ports of a chain. Starting from
each boundary flag, the compressed closed face step follows the seam then the
first-return matching. -/
def seamReturn (q : Mode) (b : Bool) (x : Nat) : Nat :=
  let close := if b then through1 else through0
  q.flags[close[x]!]!

def seamReach (q : Mode) (b : Bool) (target : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, x => (x == target) || seamReach q b target n (seamReturn q b x)

/-- When the right port 2 is turned, its orbit is represented by the left
port paired to it across the seam. -/
def seamMarked (q : Mode) (b : Bool) : Bool :=
  !(seamReach q b 3 4 2) && seamReach q b 3 4 (if b then 1 else 0)

theorem seam_marked_iff_chain_caps (q : Mode) (b : Bool) :
    seamMarked q b = !throughMode q := by
  cases q with
  | cap => cases b <;> decide
  | through q => cases q <;> cases b <;> decide

/-- Exterior parity accumulates by xor while every block is through. This
holds for any nonempty chain and does not enumerate its sign words. -/
def accumulatedTransport (p : Bool) : List (Bool × Bool) → Bool
  | [] => p
  | (q,b)::rs => accumulatedTransport (xor (xor p b) q) rs

theorem chain_all_through_xor (p : Bool) (l : List (Bool × Bool)) :
    series (.through p) (l.map (fun x => (.through x.1,x.2))) =
      .through (accumulatedTransport p l) := by
  induction l generalizing p with
  | nil => rfl
  | cons z rs ih => exact ih (xor (xor p z.2) z.1)

#print axioms seam_marked_iff_chain_caps
#print axioms chain_all_through_xor

#print axioms literal_mark_word_means
#print axioms transfer_pair_covariance_formula
#print axioms transfer_pair_covariance_positive
end D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondLocalMarkTransfer
