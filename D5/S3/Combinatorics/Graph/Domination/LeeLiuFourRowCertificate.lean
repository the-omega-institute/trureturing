/- GID: D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowCertificate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/LeeLiuFourRowCertificate
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowIntegerDomination.result; premises=D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowCertificate.rows_checked
   digest: Certifies the lower bound and periodic upper construction for four-row grids. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
The current column and the remaining demand determine which column can follow.
A checked potential bounds the reduced cost of every terminal suffix. The rank
at remaining budget at most four bounds its length. The upper construction
inserts a closed ten-column walk of weight nineteen in each residue class.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate

abbrev Col := Fin 81

def digit (c : Col) (i : Fin 4) : ℕ :=
  if i = 0 then c.val / 27 else if i = 1 then c.val / 9 % 3
  else if i = 2 then c.val / 3 % 3 else c.val % 3

def pack (x : Fin 4 → ℕ) (hx : ∀ i, x i ≤ 2) : Col :=
  ⟨27 * x 0 + 9 * x 1 + 3 * x 2 + x 3, by
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    omega⟩

def vertical (b : Col) (i : Fin 4) : ℕ :=
  if i = 0 then digit b 0 + digit b 1
  else if i = 1 then digit b 0 + digit b 1 + digit b 2
  else if i = 2 then digit b 1 + digit b 2 + digit b 3
  else digit b 2 + digit b 3

/-- The digit in row i is what remains to be supplied by the next column. -/
def need (a b : Col) : Col :=
  pack (fun i => 2 - (digit a i + vertical b i)) (fun _ => Nat.sub_le ..)

def Covers (d c : Col) : Prop :=
  digit d 0 ≤ digit c 0 ∧ digit d 1 ≤ digit c 1 ∧
  digit d 2 ≤ digit c 2 ∧ digit d 3 ≤ digit c 3

instance (d c : Col) : Decidable (Covers d c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

abbrev Legal (a b c : Col) : Prop := Covers (need a b) c

def weight (c : Col) : ℕ := digit c 0 + digit c 1 + digit c 2 + digit c 3

def cost (cs : List Col) : ℕ := (cs.map weight).sum

def reduced (c : Col) : ℤ := 10 * (weight c : ℤ) - 19

def reducedCost (cs : List Col) : ℤ := (cs.map reduced).sum

private theorem reducedCost_eq (cs : List Col) :
    reducedCost cs = 10 * (cost cs : ℤ) - 19 * (cs.length : ℤ) := by
  induction cs with
  | nil => simp [reducedCost, cost]
  | cons c cs ih =>
    simp only [reducedCost, cost, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    simp only [reduced] at ih ⊢
    omega

/-- Reading each additional column checks the preceding column. -/
inductive Path : Col → Col → List Col → Col → Col → Prop where
  | nil (a b) : Path a b [] a b
  | cons {a b c x y : Col} {cs : List Col} :
      Legal a b c → Path b c cs x y → Path a b (c :: cs) x y

def Complete (first : Col) (tail : List Col) : Prop :=
  ∃ a b, Path 0 first tail a b ∧ Legal a b 0

private theorem Path.append {a b x y u v : Col} {cs ds : List Col}
    (h : Path a b cs x y) (h' : Path x y ds u v) :
    Path a b (cs ++ ds) u v := by
  induction h with
  | nil => exact h'
  | cons hleg _ ih => exact .cons hleg (ih h')

private def repeatBlock (block : List Col) : ℕ → List Col
  | 0 => []
  | k+1 => block ++ repeatBlock block k

private theorem Path.repeatBlock {a b : Col} {cs : List Col}
    (cycle : Path a b cs a b) (k : ℕ) :
    Path a b (D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate.repeatBlock cs k) a b := by
  induction k with
  | zero => exact .nil ..
  | succ _ ih => exact Path.append cycle ih

private theorem length_repeatBlock (cs : List Col) (k : ℕ) :
    (repeatBlock cs k).length = cs.length * k := by
  induction k with
  | zero => simp [repeatBlock]
  | succ _ ih => simp [repeatBlock, ih, Nat.mul_succ, Nat.add_comm]

private theorem cost_append (cs ds : List Col) : cost (cs ++ ds) = cost cs + cost ds := by
  simp [cost, List.sum_append]

private theorem cost_repeatBlock (cs : List Col) (k : ℕ) :
    cost (repeatBlock cs k) = cost cs * k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [repeatBlock, cost_append, ih, Nat.mul_succ, Nat.add_comm]

private theorem ceil_bound (w n : ℕ) (hn : 49 ≤ n)
    (h : 9 ≤ 10 * (w : ℤ) - 19 * (n : ℤ)) : 2 * n - (n - 9) / 10 ≤ w := by
  omega

structure Entry where
  deficit : Col
  potential : Int
  ranks : List Nat

def potentialRows : Array (List Entry) := #[
  [⟨0, 0, []⟩, ⟨1, 9, []⟩, ⟨2, 15, []⟩, ⟨3, 4, []⟩, ⟨4, 10, []⟩, ⟨5, 16, []⟩, ⟨6, 4, []⟩, ⟨7, 14, []⟩, ⟨8, 22, []⟩, ⟨9, 4, []⟩, ⟨10, 9, []⟩, ⟨11, 15, []⟩, ⟨12, 4, []⟩, ⟨13, 10, []⟩, ⟨14, 20, []⟩, ⟨15, 8, []⟩, ⟨16, 18, []⟩, ⟨17, 28, []⟩, ⟨18, 4, []⟩, ⟨19, 13, []⟩, ⟨20, 21, []⟩, ⟨21, 8, []⟩, ⟨22, 18, []⟩, ⟨23, 27, []⟩, ⟨24, 18, []⟩, ⟨25, 27, []⟩, ⟨26, 37, []⟩, ⟨27, 9, []⟩, ⟨28, 12, []⟩, ⟨29, 15, []⟩, ⟨30, 9, []⟩, ⟨31, 12, []⟩, ⟨32, 16, []⟩, ⟨33, 13, []⟩, ⟨34, 19, []⟩, ⟨35, 26, []⟩, ⟨36, 10, []⟩, ⟨37, 12, []⟩, ⟨38, 16, []⟩, ⟨39, 10, []⟩, ⟨40, 18, []⟩, ⟨41, 22, []⟩, ⟨42, 18, []⟩, ⟨43, 24, []⟩, ⟨44, 32, []⟩, ⟨45, 14, []⟩, ⟨46, 19, []⟩, ⟨47, 25, []⟩, ⟨48, 18, []⟩, ⟨49, 24, []⟩, ⟨50, 31, []⟩, ⟨51, 27, []⟩, ⟨52, 34, []⟩, ⟨53, 41, []⟩, ⟨54, 15, []⟩, ⟨55, 15, []⟩, ⟨56, 16, []⟩, ⟨57, 15, []⟩, ⟨58, 16, []⟩, ⟨59, 20, []⟩, ⟨60, 21, []⟩, ⟨61, 25, []⟩, ⟨62, 26, []⟩, ⟨63, 16, []⟩, ⟨64, 16, []⟩, ⟨65, 20, []⟩, ⟨66, 20, []⟩, ⟨67, 22, []⟩, ⟨68, 26, []⟩, ⟨69, 27, []⟩, ⟨70, 31, []⟩, ⟨71, 36, []⟩, ⟨72, 22, []⟩, ⟨73, 26, []⟩, ⟨74, 26, []⟩, ⟨75, 28, []⟩, ⟨76, 32, []⟩, ⟨77, 36, []⟩, ⟨78, 37, []⟩, ⟨79, 41, []⟩, ⟨80, 42, []⟩],
  [⟨0, 0, []⟩, ⟨1, 6, []⟩, ⟨3, 4, []⟩, ⟨4, 10, []⟩, ⟨9, 4, []⟩, ⟨10, 8, []⟩, ⟨12, 4, []⟩, ⟨13, 10, []⟩, ⟨18, 4, []⟩, ⟨19, 11, []⟩, ⟨21, 8, [9, 20, 31, 42, 0]⟩, ⟨22, 18, []⟩, ⟨27, 6, []⟩, ⟨28, 6, []⟩, ⟨30, 7, []⟩, ⟨31, 12, []⟩, ⟨36, 7, []⟩, ⟨37, 8, []⟩, ⟨39, 10, []⟩, ⟨40, 18, []⟩, ⟨45, 14, []⟩, ⟨46, 18, []⟩, ⟨48, 18, []⟩, ⟨49, 24, []⟩, ⟨54, 6, []⟩, ⟨55, 6, [7, 18, 29, 40, 0]⟩, ⟨57, 11, []⟩, ⟨58, 16, []⟩, ⟨63, 12, []⟩, ⟨64, 16, []⟩, ⟨66, 20, []⟩, ⟨67, 22, []⟩, ⟨72, 22, []⟩, ⟨73, 26, []⟩, ⟨75, 28, []⟩, ⟨76, 32, []⟩],
  [⟨0, 0, []⟩, ⟨9, 1, []⟩, ⟨18, 1, [2, 2, 0, 0, 6]⟩, ⟨27, 2, []⟩, ⟨36, 4, []⟩, ⟨45, 11, []⟩, ⟨54, 2, [3, 3, 0, 0, 7]⟩, ⟨63, 12, []⟩, ⟨72, 21, []⟩],
  [⟨0, 0, []⟩, ⟨1, 9, []⟩, ⟨3, 4, []⟩, ⟨4, 10, []⟩, ⟨9, 4, []⟩, ⟨10, 9, []⟩, ⟨12, 4, [5, 16, 27, 38, 0]⟩, ⟨13, 10, []⟩, ⟨27, 6, []⟩, ⟨28, 9, []⟩, ⟨30, 6, []⟩, ⟨31, 12, []⟩, ⟨36, 6, []⟩, ⟨37, 12, []⟩, ⟨39, 10, []⟩, ⟨40, 18, []⟩, ⟨54, 10, []⟩, ⟨55, 10, [11, 22, 33, 44, 0]⟩, ⟨57, 13, []⟩, ⟨58, 16, []⟩, ⟨63, 13, []⟩, ⟨64, 16, []⟩, ⟨66, 20, []⟩, ⟨67, 22, []⟩],
  [⟨0, 0, []⟩, ⟨9, 3, []⟩, ⟨27, 5, []⟩, ⟨36, 6, []⟩, ⟨54, 5, []⟩, ⟨63, 12, []⟩],
  [⟨0, 0, []⟩, ⟨9, 1, []⟩, ⟨27, 1, []⟩, ⟨36, 1, []⟩, ⟨54, 2, []⟩, ⟨63, 11, []⟩],
  [⟨0, 0, [1, 1, 0, 0, 5]⟩, ⟨27, 3, []⟩, ⟨54, 3, [4, 0, 0, 0, 8]⟩],
  [⟨0, 0, []⟩, ⟨27, 3, []⟩, ⟨54, 3, []⟩],
  [⟨0, 0, []⟩, ⟨27, 1, []⟩, ⟨54, 1, []⟩],
  [⟨0, 0, []⟩, ⟨1, 6, []⟩, ⟨2, 10, []⟩, ⟨3, 4, []⟩, ⟨4, 6, []⟩, ⟨5, 13, []⟩, ⟨9, 4, []⟩, ⟨10, 6, []⟩, ⟨11, 13, []⟩, ⟨12, 4, [5, 16, 27, 38, 0]⟩, ⟨13, 10, []⟩, ⟨14, 20, []⟩, ⟨27, 9, []⟩, ⟨28, 9, []⟩, ⟨29, 10, [11, 22, 33, 44, 0]⟩, ⟨30, 9, []⟩, ⟨31, 12, []⟩, ⟨32, 16, []⟩, ⟨36, 10, []⟩, ⟨37, 12, []⟩, ⟨38, 16, []⟩, ⟨39, 10, []⟩, ⟨40, 18, []⟩, ⟨41, 22, []⟩],
  [⟨0, 0, []⟩, ⟨1, 5, []⟩, ⟨9, 3, []⟩, ⟨10, 6, []⟩, ⟨27, 5, []⟩, ⟨28, 5, []⟩, ⟨36, 7, []⟩, ⟨37, 8, []⟩],
  [⟨0, 0, []⟩, ⟨9, 0, []⟩, ⟨27, 2, []⟩, ⟨36, 4, []⟩],
  [⟨0, 0, [1, 12, 23, 34, 45]⟩, ⟨1, 3, []⟩, ⟨27, 3, []⟩, ⟨28, 3, [4, 15, 26, 37, 48]⟩],
  [⟨0, -1, []⟩, ⟨27, -1, []⟩],
  [⟨0, -1, []⟩, ⟨27, -1, []⟩],
  [⟨0, -3, [8, 19, 30, 41, 0]⟩, ⟨27, -3, [8, 0, 0, 0, 0]⟩],
  [⟨0, -3, []⟩, ⟨27, -3, []⟩],
  [⟨0, -3, []⟩, ⟨27, -3, []⟩],
  [⟨0, 0, [1, 1, 0, 0, 5]⟩, ⟨1, 3, []⟩, ⟨2, 3, [4, 0, 0, 0, 8]⟩],
  [⟨0, 0, []⟩, ⟨1, 2, []⟩],
  [⟨0, 0, []⟩],
  [⟨0, -3, [8, 19, 30, 41, 0]⟩, ⟨1, -3, [8, 0, 0, 0, 0]⟩],
  [⟨0, -3, []⟩],
  [⟨0, -4, []⟩],
  [⟨0, -3, []⟩],
  [⟨0, -4, []⟩],
  [⟨0, -4, []⟩],
  [⟨0, 0, []⟩, ⟨1, 6, []⟩, ⟨2, 6, []⟩, ⟨3, 4, []⟩, ⟨4, 7, []⟩, ⟨5, 12, []⟩, ⟨6, 4, []⟩, ⟨7, 14, []⟩, ⟨8, 22, []⟩, ⟨9, 4, []⟩, ⟨10, 7, []⟩, ⟨11, 11, []⟩, ⟨12, 4, []⟩, ⟨13, 10, []⟩, ⟨14, 20, []⟩, ⟨15, 8, [9, 20, 31, 42, 0]⟩, ⟨16, 18, []⟩, ⟨17, 28, []⟩, ⟨27, 6, []⟩, ⟨28, 6, []⟩, ⟨29, 6, [7, 18, 29, 40, 0]⟩, ⟨30, 8, []⟩, ⟨31, 8, []⟩, ⟨32, 16, []⟩, ⟨33, 11, []⟩, ⟨34, 18, []⟩, ⟨35, 26, []⟩, ⟨36, 10, []⟩, ⟨37, 12, []⟩, ⟨38, 16, []⟩, ⟨39, 10, []⟩, ⟨40, 18, []⟩, ⟨41, 22, []⟩, ⟨42, 18, []⟩, ⟨43, 24, []⟩, ⟨44, 32, []⟩],
  [⟨0, 0, []⟩, ⟨1, 2, []⟩, ⟨3, 1, []⟩, ⟨4, 7, []⟩, ⟨9, 1, []⟩, ⟨10, 4, []⟩, ⟨12, 1, [2, 13, 24, 35, 46]⟩, ⟨13, 10, []⟩, ⟨27, 2, []⟩, ⟨28, 2, [3, 14, 25, 36, 47]⟩, ⟨30, 4, []⟩, ⟨31, 8, []⟩, ⟨36, 7, []⟩, ⟨37, 8, []⟩, ⟨39, 10, []⟩, ⟨40, 18, []⟩],
  [⟨0, -5, []⟩, ⟨9, -5, [6, 17, 28, 39, 0]⟩, ⟨27, -1, [10, 21, 32, 43, 0]⟩, ⟨36, 4, []⟩],
  [⟨0, 0, []⟩, ⟨1, 5, []⟩, ⟨3, 3, []⟩, ⟨4, 7, []⟩, ⟨27, 5, []⟩, ⟨28, 5, []⟩, ⟨30, 6, []⟩, ⟨31, 8, []⟩],
  [⟨0, -3, []⟩, ⟨27, 1, []⟩],
  [⟨0, -5, []⟩, ⟨27, -5, []⟩],
  [⟨0, 0, []⟩, ⟨27, 2, []⟩],
  [⟨0, -3, []⟩, ⟨27, -2, []⟩],
  [⟨0, -5, []⟩, ⟨27, -5, []⟩],
  [⟨0, 0, []⟩, ⟨1, 5, []⟩, ⟨2, 5, []⟩, ⟨3, 3, []⟩, ⟨4, 6, []⟩, ⟨5, 12, []⟩],
  [⟨0, -3, []⟩, ⟨1, 1, []⟩],
  [⟨0, -5, []⟩],
  [⟨0, -1, []⟩, ⟨1, -1, []⟩],
  [⟨0, -3, []⟩],
  [⟨0, -9, []⟩],
  [⟨0, -3, []⟩],
  [⟨0, -7, []⟩],
  [⟨0, -9, []⟩],
  [⟨0, 0, []⟩, ⟨1, 3, []⟩, ⟨2, 3, []⟩],
  [⟨0, -3, []⟩, ⟨1, -2, []⟩],
  [⟨0, -6, []⟩],
  [⟨0, -3, []⟩, ⟨1, -3, []⟩],
  [⟨0, -7, []⟩],
  [⟨0, -10, []⟩],
  [⟨0, -4, []⟩],
  [⟨0, -7, []⟩],
  [⟨0, -10, []⟩],
  [⟨0, 0, []⟩, ⟨1, 2, []⟩, ⟨2, 2, [3, 3, 0, 0, 7]⟩, ⟨3, 1, []⟩, ⟨4, 4, []⟩, ⟨5, 12, []⟩, ⟨6, 1, [2, 2, 0, 0, 6]⟩, ⟨7, 11, []⟩, ⟨8, 21, []⟩],
  [⟨0, -5, []⟩, ⟨1, -1, [10, 21, 32, 43, 0]⟩, ⟨3, -5, [6, 17, 28, 39, 0]⟩, ⟨4, 4, []⟩],
  [⟨0, -5, []⟩],
  [⟨0, 0, []⟩, ⟨1, 2, []⟩, ⟨3, 0, []⟩, ⟨4, 4, []⟩],
  [⟨0, -5, []⟩],
  [⟨0, -11, []⟩],
  [⟨0, 0, []⟩],
  [⟨0, -6, []⟩],
  [⟨0, -15, []⟩],
  [⟨0, 0, []⟩, ⟨1, 1, []⟩, ⟨2, 2, []⟩, ⟨3, 1, []⟩, ⟨4, 1, []⟩, ⟨5, 11, []⟩],
  [⟨0, -5, []⟩, ⟨1, -5, []⟩],
  [⟨0, -11, []⟩],
  [⟨0, -1, []⟩, ⟨1, -1, []⟩],
  [⟨0, -9, []⟩],
  [⟨0, -15, []⟩],
  [⟨0, -4, []⟩],
  [⟨0, -10, []⟩],
  [⟨0, -15, []⟩],
  [⟨0, 0, []⟩, ⟨1, 1, []⟩, ⟨2, 1, []⟩],
  [⟨0, -5, []⟩, ⟨1, -5, []⟩],
  [⟨0, -15, []⟩],
  [⟨0, -3, []⟩, ⟨1, -3, []⟩],
  [⟨0, -9, []⟩],
  [⟨0, -15, []⟩],
  [⟨0, -4, []⟩],
  [⟨0, -10, []⟩],
  [⟨0, -19, []⟩]
]

section

set_option maxHeartbeats 4000000

/-- Missing ranks are zero. Positive ranks count one more than the permitted suffix length. -/
def Entry.rank (e : Entry) (budget : ℕ) : ℕ := e.ranks[budget]?.getD 0

def lookup (b d : Col) : Entry :=
  ((potentialRows[b.val]?.getD []).find? (fun e => e.deficit == d)).getD ⟨d, 0, []⟩

def entry (a b : Col) : Entry := lookup b (need a b)

def slack (b c : Col) (e : Entry) : ℤ := reduced c + (entry b c).potential - e.potential

def checkBudget (b c : Col) (e : Entry) (budget : ℕ) : Bool :=
  let δ := (slack b c e).toNat
  let nextRank := (entry b c).rank (budget - δ)
  if 0 < e.rank budget ∧ δ ≤ budget then
    decide (0 < nextRank ∧ nextRank < e.rank budget)
  else true

def checkEdge (b d c : Col) : Bool :=
  if Covers d c then
    let e := lookup b d
    decide (0 ≤ slack b c e) &&
      (e.ranks.isEmpty || (List.range 5).all (checkBudget b c e))
  else true

def columns : List Col := List.finRange 81

/-- Reduced cost of the first column, adjusted by its starting potential. -/
def initial (b : Col) : Int := reduced b + (entry 0 b).potential

def checkRowAtInitial (b : Col) (z : Int) : Bool :=
  let e := entry 0 b
  (if z ≤ 8 then
    decide (4 ≤ z ∧ 0 < e.rank (8 - z).toNat ∧ e.rank (8 - z).toNat ≤ 48)
   else true) &&
  ((columns.map (fun a => need a b)).dedup).all (fun d =>
    (if Covers d 0 then decide ((lookup b d).potential ≤ 0) else true) &&
    columns.all (checkEdge b d))

def checkRow (b : Col) : Bool := checkRowAtInitial b (initial b)

private theorem start_checked (cert : ∀ b, checkRow b = true) (b : Col)
    (h : reduced b + (entry 0 b).potential ≤ 8) :
    let budget := (8 - (reduced b + (entry 0 b).potential)).toNat
    4 ≤ reduced b + (entry 0 b).potential ∧
      0 < (entry 0 b).rank budget ∧ (entry 0 b).rank budget ≤ 48 := by
  have hz : initial b ≤ 8 := h
  have h' := (Bool.and_eq_true_iff.mp (cert b)).1
  rw [ite_eq_left hz] at h'
  exact of_decide_eq_true h'

private theorem entry_checked (cert : ∀ b, checkRow b = true) (a b : Col) :
    ((if Covers (need a b) 0 then decide ((entry a b).potential ≤ 0) else true) &&
      columns.all (checkEdge b (need a b))) = true := by
  apply List.all_eq_true.mp (Bool.and_eq_true_iff.mp (cert b)).2
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)

private theorem terminal_checked (cert : ∀ b, checkRow b = true) {a b : Col}
    (h : Legal a b 0) : (entry a b).potential ≤ 0 := by
  have h' := (Bool.and_eq_true_iff.mp (entry_checked cert a b)).1
  simpa [h] using h'

private theorem edge_checked (cert : ∀ b, checkRow b = true) {a b c : Col}
    (h : Legal a b c) :
    0 ≤ slack b c (entry a b) ∧
    ((entry a b).ranks.isEmpty || (List.range 5).all (checkBudget b c (entry a b))) = true := by
  have h' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (entry_checked cert a b)).2
    c (List.mem_finRange c)
  simpa [checkEdge, h, entry, Bool.and_eq_true_iff] using h'

private theorem rank_checked (cert : ∀ b, checkRow b = true) {a b c : Col}
    (h : Legal a b c) (budget : ℕ) (hbudget : budget < 5)
    (hpos : 0 < (entry a b).rank budget) (hδ : (slack b c (entry a b)).toNat ≤ budget) :
    let next := (entry b c).rank (budget - (slack b c (entry a b)).toNat)
    0 < next ∧ next < (entry a b).rank budget := by
  have hempty : (entry a b).ranks.isEmpty = false := by
    cases he : (entry a b).ranks with
    | nil => simp [Entry.rank, he] at hpos
    | cons r rs => rfl
  have h' := (edge_checked cert h).2
  rw [hempty, Bool.false_or] at h'
  have h'' := List.all_eq_true.mp h' budget (List.mem_range.mpr hbudget)
  simpa [checkBudget, hpos, hδ] using h''

private theorem Path.potential_le (cert : ∀ b, checkRow b = true)
    {a b x y : Col} {cs : List Col} (h : Path a b cs x y) (hend : Legal x y 0) :
    (entry a b).potential ≤ reducedCost cs := by
  induction h with
  | nil => simpa [reducedCost] using terminal_checked cert hend
  | @cons a b c x y cs hlegal _ ih =>
    have hδ := (edge_checked cert hlegal).1
    have hmin := ih hend
    change (entry a b).potential ≤ reduced c + reducedCost cs
    unfold slack at hδ
    omega

private theorem Path.length_lt_rank (cert : ∀ b, checkRow b = true)
    {a b x y : Col} {cs : List Col} (h : Path a b cs x y) (hend : Legal x y 0)
    (budget : ℕ) (hbudget : budget < 5) (hpos : 0 < (entry a b).rank budget)
    (hcost : reducedCost cs ≤ (entry a b).potential + budget) :
    cs.length < (entry a b).rank budget := by
  induction h generalizing budget with
  | nil => simpa using hpos
  | @cons a b c x y cs hlegal htail ih =>
    let δ := slack b c (entry a b)
    have hδ : 0 ≤ δ := (edge_checked cert hlegal).1
    have hδcast : (δ.toNat : ℤ) = δ := Int.toNat_of_nonneg hδ
    have hmin := Path.potential_le cert htail hend
    change reduced c + reducedCost cs ≤ (entry a b).potential + budget at hcost
    have hv : δ = reduced c + (entry b c).potential - (entry a b).potential := rfl
    have hfits : δ.toNat ≤ budget := by omega
    have hnext := rank_checked cert hlegal budget hbudget hpos hfits
    change 0 < (entry b c).rank (budget - δ.toNat) ∧
      (entry b c).rank (budget - δ.toNat) < (entry a b).rank budget at hnext
    have hrest : reducedCost cs ≤ (entry b c).potential + ((budget - δ.toNat : ℕ) : ℤ) := by
      omega
    have hsuffix := ih hend (budget - δ.toNat) (by omega) hnext.1 hrest
    simp only [List.length_cons]
    omega

private theorem lower_from_certificate (cert : ∀ b, checkRow b = true)
    {first : Col} {tail : List Col} (h : Complete first tail) (hn : 49 ≤ tail.length + 1) :
    2 * (tail.length + 1) - ((tail.length + 1) - 9) / 10 ≤ cost (first :: tail) := by
  rcases h with ⟨x, y, hp, hend⟩
  apply ceil_bound _ _ hn
  change 9 ≤ 10 * (cost (first :: tail) : ℤ) - 19 * ((first :: tail).length : ℤ)
  rw [← reducedCost_eq (first :: tail)]
  change 9 ≤ reduced first + reducedCost tail
  by_contra! hbad
  have hmin := Path.potential_le cert hp hend
  have hstart : reduced first + (entry 0 first).potential ≤ 8 := by omega
  have hinit := start_checked cert first hstart
  let budget := (8 - (reduced first + (entry 0 first).potential)).toNat
  have hbudget : budget < 5 := by dsimp [budget]; omega
  have hcost : reducedCost tail ≤ (entry 0 first).potential + budget := by
    dsimp [budget]
    omega
  have hlen := Path.length_lt_rank cert hp hend budget hbudget hinit.2.1 hcost
  have hbound : (entry 0 first).rank budget ≤ 48 := hinit.2.2
  omega

private theorem row0 : checkRow 0 = true := by decide +kernel
private theorem row1 : checkRow 1 = true := by decide +kernel
private theorem row2 : checkRow 2 = true := by decide +kernel
private theorem row3 : checkRow 3 = true := by decide +kernel
private theorem row4 : checkRow 4 = true := by decide +kernel
private theorem row5 : checkRow 5 = true := by decide +kernel
private theorem row6 : checkRow 6 = true := by decide +kernel
private theorem row7 : checkRow 7 = true := by decide +kernel
private theorem row8 : checkRow 8 = true := by decide +kernel
private theorem row9 : checkRow 9 = true := by decide +kernel
private theorem row10 : checkRow 10 = true := by decide +kernel
private theorem row11 : checkRow 11 = true := by decide +kernel
private theorem row12 : checkRow 12 = true := by decide +kernel
private theorem row13 : checkRow 13 = true := by decide +kernel
private theorem row14 : checkRow 14 = true := by decide +kernel
private theorem row15 : checkRow 15 = true := by decide +kernel
private theorem row16 : checkRow 16 = true := by decide +kernel
private theorem row17 : checkRow 17 = true := by decide +kernel
private theorem row18 : checkRow 18 = true := by decide +kernel
private theorem row19 : checkRow 19 = true := by decide +kernel
private theorem row20 : checkRow 20 = true := by decide +kernel
private theorem row21 : checkRow 21 = true := by decide +kernel
private theorem row22 : checkRow 22 = true := by decide +kernel
private theorem row23 : checkRow 23 = true := by decide +kernel
private theorem row24 : checkRow 24 = true := by decide +kernel
private theorem row25 : checkRow 25 = true := by decide +kernel
private theorem row26 : checkRow 26 = true := by decide +kernel
private theorem row27 : checkRow 27 = true := by decide +kernel
private theorem row28 : checkRow 28 = true := by decide +kernel
private theorem row29 : checkRow 29 = true := by decide +kernel
private theorem row30 : checkRow 30 = true := by decide +kernel
private theorem row31 : checkRow 31 = true := by decide +kernel
private theorem row32 : checkRow 32 = true := by decide +kernel
private theorem row33 : checkRow 33 = true := by decide +kernel
private theorem row34 : checkRow 34 = true := by decide +kernel
private theorem row35 : checkRow 35 = true := by decide +kernel
private theorem row36 : checkRow 36 = true := by decide +kernel
private theorem row37 : checkRow 37 = true := by decide +kernel
private theorem row38 : checkRow 38 = true := by decide +kernel
private theorem row39 : checkRow 39 = true := by decide +kernel
private theorem row40 : checkRow 40 = true := by decide +kernel
private theorem row41 : checkRow 41 = true := by decide +kernel
private theorem row42 : checkRow 42 = true := by decide +kernel
private theorem row43 : checkRow 43 = true := by decide +kernel
private theorem row44 : checkRow 44 = true := by decide +kernel
private theorem row45 : checkRow 45 = true := by decide +kernel
private theorem row46 : checkRow 46 = true := by decide +kernel
private theorem row47 : checkRow 47 = true := by decide +kernel
private theorem row48 : checkRow 48 = true := by decide +kernel
private theorem row49 : checkRow 49 = true := by decide +kernel
private theorem row50 : checkRow 50 = true := by decide +kernel
private theorem row51 : checkRow 51 = true := by decide +kernel
private theorem row52 : checkRow 52 = true := by decide +kernel
private theorem row53 : checkRow 53 = true := by decide +kernel
private theorem row54 : checkRow 54 = true := by decide +kernel
private theorem row55 : checkRow 55 = true := by decide +kernel
private theorem row56 : checkRow 56 = true := by decide +kernel
private theorem row57 : checkRow 57 = true := by decide +kernel
private theorem row58 : checkRow 58 = true := by decide +kernel
private theorem row59 : checkRow 59 = true := by decide +kernel
private theorem row60 : checkRow 60 = true := by decide +kernel
private theorem row61 : checkRow 61 = true := by decide +kernel
private theorem row62 : checkRow 62 = true := by decide +kernel
private theorem row63 : checkRow 63 = true := by decide +kernel
private theorem row64 : checkRow 64 = true := by decide +kernel
private theorem row65 : checkRow 65 = true := by decide +kernel
private theorem row66 : checkRow 66 = true := by decide +kernel
private theorem row67 : checkRow 67 = true := by decide +kernel
private theorem row68 : checkRow 68 = true := by decide +kernel
private theorem row69 : checkRow 69 = true := by decide +kernel
private theorem row70 : checkRow 70 = true := by decide +kernel
private theorem row71 : checkRow 71 = true := by decide +kernel
private theorem row72 : checkRow 72 = true := by decide +kernel
private theorem row73 : checkRow 73 = true := by decide +kernel
private theorem row74 : checkRow 74 = true := by decide +kernel
private theorem row75 : checkRow 75 = true := by decide +kernel
private theorem row76 : checkRow 76 = true := by decide +kernel
private theorem row77 : checkRow 77 = true := by decide +kernel
private theorem row78 : checkRow 78 = true := by decide +kernel
private theorem row79 : checkRow 79 = true := by decide +kernel
private theorem row80 : checkRow 80 = true := by decide +kernel

theorem rows_checked (b : Col) : checkRowAtInitial b (initial b) = true := by
  fin_cases b
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80

theorem lower_word {first : Col} {tail : List Col} (h : Complete first tail)
    (hn : 49 ≤ tail.length + 1) :
    2 * (tail.length + 1) - ((tail.length + 1) - 9) / 10 ≤ cost (first :: tail) :=
  lower_from_certificate rows_checked h hn

end

private theorem upper_from_blocks (first a b x y : Col) (before cycle suffix : List Col)
    (k n w : ℕ)
    (hp : Path 0 first before a b) (hc : Path a b cycle a b)
    (hs : Path a b suffix x y) (he : Legal x y 0)
    (hlen : before.length + suffix.length + 1 = n) (hclen : cycle.length = 10)
    (hcost : cost (first :: before) + cost suffix = w) (hccost : cost cycle = 19) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = n + 10*k ∧
      cost (first :: tail) = w + 19*k := by
  refine ⟨first, before ++ repeatBlock cycle k ++ suffix,
    ⟨x, y, Path.append (Path.append hp (Path.repeatBlock hc k)) hs, he⟩, ?_, ?_⟩
  · simp only [List.length_append, length_repeatBlock, hclen]
    omega
  · change cost ((first :: before) ++ repeatBlock cycle k ++ suffix) = _
    simp only [cost_append, cost_repeatBlock, hccost]
    omega

macro "path_decide" : tactic =>
  `(tactic| repeat' first | exact Path.nil _ _ | apply Path.cons | decide)

private theorem pump_49 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 19 + 10*k ∧
      cost (first :: tail) = 37 + 19*k := by
  apply upper_from_blocks 10 31 27 31 30
    [37, 3, 30, 28, 10, 9, 31, 27] [13, 27, 31, 3, 36, 2, 36, 3, 31, 27] [13, 27, 31, 3, 36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pump_50 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 30 + 10*k ∧
      cost (first :: tail) = 58 + 19*k := by
  apply upper_from_blocks 6 31 27 31 30
    [54, 2, 18, 4, 54, 4, 9, 37, 1, 39, 1, 37, 3, 30, 28, 10, 9, 31, 27] [13, 27, 31, 3, 36, 2, 36, 3, 31, 27] [13, 27, 31, 3, 36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pump_51 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 31 + 10*k ∧
      cost (first :: tail) = 60 + 19*k := by
  apply upper_from_blocks 6 31 3 31 30
    [54, 2, 18, 4, 54, 4, 9, 37, 1, 39, 1, 37, 3, 30, 28, 10, 9, 31, 27, 13, 9, 28, 31, 3] [36, 2, 36, 3, 31, 27, 13, 27, 31, 3] [36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pump_52 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 42 + 10*k ∧
      cost (first :: tail) = 81 + 19*k := by
  apply upper_from_blocks 6 31 3 31 30
    [54, 2, 18, 4, 54, 4, 9, 37, 1, 39, 1, 37, 3, 30, 28, 10, 9, 31, 27, 13, 9, 28, 31, 3, 36, 2, 36, 3, 31, 27, 13, 9, 28, 31, 3] [36, 2, 36, 3, 31, 27, 13, 27, 31, 3] [36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pump_53 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 13 + 10*k ∧
      cost (first :: tail) = 26 + 19*k := by
  apply upper_from_blocks 3 13 27 31 30
    [67, 0, 13, 27] [31, 3, 36, 2, 36, 3, 31, 27, 13, 27] [31, 3, 36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pump_54 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 24 + 10*k ∧
      cost (first :: tail) = 47 + 19*k := by
  apply upper_from_blocks 3 31 3 31 30
    [67, 0, 13, 27, 31, 3, 36, 2, 36, 3, 31, 27, 13, 9, 28, 31, 3] [36, 2, 36, 3, 31, 27, 13, 27, 31, 3] [36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pump_55 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 35 + 10*k ∧
      cost (first :: tail) = 68 + 19*k := by
  apply upper_from_blocks 3 31 3 31 30
    [67, 0, 13, 27, 31, 3, 36, 2, 36, 3, 31, 27, 13, 9, 28, 31, 3, 36, 2, 36, 3, 31, 27, 13, 9, 28, 31, 3] [36, 2, 36, 3, 31, 27, 13, 27, 31, 3] [36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pump_56 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 46 + 10*k ∧
      cost (first :: tail) = 89 + 19*k := by
  apply upper_from_blocks 3 31 3 31 30
    [67, 0, 13, 27, 31, 3, 36, 2, 36, 3, 31, 27, 13, 9, 28, 31, 3, 36, 2, 36, 3, 31, 27, 13, 9, 28, 31, 3, 36, 2, 36, 3, 31, 27, 13, 9, 28, 31, 3] [36, 2, 36, 3, 31, 27, 13, 27, 31, 3] [36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pump_57 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 27 + 10*k ∧
      cost (first :: tail) = 53 + 19*k := by
  apply upper_from_blocks 3 13 27 31 30
    [67, 0, 13, 27, 31, 3, 36, 2, 36, 3, 31, 27, 13, 0, 67, 0, 13, 27] [31, 3, 36, 2, 36, 3, 31, 27, 13, 27] [31, 3, 36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pump_58 (k : Nat) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = 38 + 10*k ∧
      cost (first :: tail) = 74 + 19*k := by
  apply upper_from_blocks 3 31 3 31 30
    [67, 0, 13, 27, 31, 3, 36, 2, 36, 3, 31, 27, 13, 0, 67, 0, 13, 27, 31, 3, 36, 2, 36, 3, 31, 27, 13, 9, 28, 31, 3] [36, 2, 36, 3, 31, 27, 13, 27, 31, 3] [36, 2, 36, 3, 31, 30] k _ _
  · path_decide
  · path_decide
  · path_decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem upper_word (n : ℕ) (hn : 49 ≤ n) :
    ∃ first tail, Complete first tail ∧ tail.length + 1 = n ∧
      cost (first :: tail) = 2*n - (n-9)/10 := by
  let q := (n-49)/10
  let r : Fin 10 := ⟨(n-49)%10, Nat.mod_lt _ (by decide)⟩
  have hr : n = 49 + 10*q + r.val := by
    dsimp [q, r]
    omega
  clear_value q r
  fin_cases r <;> simp only at hr
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_49 (q+3)
    exact ⟨first, tail, h, by omega, by omega⟩
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_50 (q+2)
    exact ⟨first, tail, h, by omega, by omega⟩
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_51 (q+2)
    exact ⟨first, tail, h, by omega, by omega⟩
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_52 (q+1)
    exact ⟨first, tail, h, by omega, by omega⟩
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_53 (q+4)
    exact ⟨first, tail, h, by omega, by omega⟩
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_54 (q+3)
    exact ⟨first, tail, h, by omega, by omega⟩
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_55 (q+2)
    exact ⟨first, tail, h, by omega, by omega⟩
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_56 (q+1)
    exact ⟨first, tail, h, by omega, by omega⟩
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_57 (q+3)
    exact ⟨first, tail, h, by omega, by omega⟩
  · obtain ⟨first, tail, h, hlen, hcost⟩ := pump_58 (q+2)
    exact ⟨first, tail, h, by omega, by omega⟩

end D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate
