/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact three-state connector transfer for literal directed diamond necklaces. -/

import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondSeamQuotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

namespace DiamondLiteralPartition
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

def mask (w : Fin 64) : Fin 32 := ⟨w.val % 32, Nat.mod_lt _ (by decide)⟩
def twistNormalized (w : Fin 64) (i : Fin 4) : Fin 4 :=
  ⟨(if i.val < 2 then i.val else i.val ^^^ (w.val / 32)) % 4, Nat.mod_lt _ (by decide)⟩

def returnOf (i : Fin 3) (j : Fin 4) : Fin 4 :=
  ![![2,3,0,1],![3,2,1,0],![1,0,3,2]] i j
def returnType : Fin 64 → Fin 3 := ![0,0,2,0,2,2,2,2,0,0,2,0,0,0,2,0,1,0,1,0,1,2,1,1,0,0,2,0,0,0,1,1,1,1,2,1,2,2,2,2,1,1,2,1,1,1,2,1,0,1,0,1,0,2,0,0,1,1,2,1,1,1,0,0]

private def incoming (w : Fin 64) (i : Fin 4) : Fin 24 :=
  D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected.cornerChart
    (port (twistNormalized w i))
private def outgoing (w : Fin 64) (i : Fin 4) : Fin 24 :=
  port (twistNormalized w i)

/-- The three returns classify all arcs in literal boundary labels, not just an unlabeled pairing. -/
theorem normalized_return (w : Fin 64) (i j : Fin 4) :
    Relation.EqvGen (arrow (mask w)) (incoming w i) (outgoing w j) ↔
      j = returnOf (returnType w) i := by
  rw [open_same_component]
  exact (show ∀ w i j, tileRoot (mask w) (incoming w i) = tileRoot (mask w) (outgoing w j) ↔
    j = returnOf (returnType w) i from by decide) w i j

theorem return_type_counts :
    ((Finset.univ.filter (fun w => returnType w = 0)).card,
     (Finset.univ.filter (fun w => returnType w = 1)).card,
     (Finset.univ.filter (fun w => returnType w = 2)).card) = (23,23,18) := by decide

#print axioms normalized_return
#print axioms return_type_counts
end DiamondLiteralPartition

namespace DiamondDirectedJoin
open DirectedColorClass
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

abbrev Kind := Fin 3
def ret (k : Kind) (i : Fin 4) : Fin 4 :=
  ![![2,3,0,1],![3,2,1,0],![1,0,3,2]] k i

/-- Left/right ports of an open two-tile join are the outermost four raw entries. -/
def outer (p : Fin 4) : Fin 8 := ![0,1,6,7] p
def row (a b : Kind) : Fin 9 := ⟨a.val*3+b.val, by omega⟩

def output (a b : Kind) (i : Fin 8) : Fin 8 :=
  ⟨(4*(i.val/4)+(ret (if i.val < 4 then a else b)
    ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩).val) % 8, Nat.mod_lt _ (by decide)⟩

/-- Trace a returned raw output into the next input if the output is on the interior seam. -/
def hop (a b : Kind) (i : Fin 8) : Option (Fin 8) :=
  let j := output a b i
  if h : 2 ≤ j.val ∧ j.val < 4 then some ⟨j.val+2, by omega⟩
  else if h : 4 ≤ j.val ∧ j.val < 6 then some ⟨j.val-2, by omega⟩
  else none

def edge (a b : Kind) (i j : Fin 8) : Prop := hop a b i = some j
instance (a b : Kind) (i j : Fin 8) : Decidable (edge a b i j) := inferInstanceAs (Decidable (_ = _))

def root : Fin 9 → Fin 8 → Fin 8 := ![![0,1,2,3,0,1,2,3],![0,1,2,3,0,1,3,2],![0,1,1,0,0,1,6,7],![0,1,2,3,1,0,2,3],![0,1,2,3,1,0,3,2],![0,1,0,1,1,0,6,7],![0,1,2,3,3,2,2,3],![0,1,2,3,3,2,3,2],![0,1,2,3,3,2,6,7]]
def depth : Fin 9 → Fin 8 → Nat := ![![0,0,0,0,1,1,1,1],![0,0,0,0,1,1,1,1],![0,0,2,2,1,1,0,0],![0,0,0,0,1,1,1,1],![0,0,0,0,1,1,1,1],![0,0,2,2,1,1,0,0],![0,0,0,0,1,1,1,1],![0,0,0,0,1,1,1,1],![0,0,0,0,1,1,0,0]]
def parent : Fin 9 → Fin 8 → Fin 8 := ![![0,1,2,3,0,1,2,3],![0,1,2,3,0,1,3,2],![0,1,5,4,0,1,6,7],![0,1,2,3,1,0,2,3],![0,1,2,3,1,0,3,2],![0,1,5,4,1,0,6,7],![0,1,2,3,3,2,2,3],![0,1,2,3,3,2,3,2],![0,1,2,3,3,2,6,7]]

private theorem join_idem : ∀ k i, root k (root k i) = root k i := by decide
private theorem join_edges : ∀ (a b : Kind) (i j : Fin 8), edge a b i j →
    root (row a b) i = root (row a b) j := by decide
private theorem join_steps : ∀ a b i, i = root (row a b) i ∨
    (depth (row a b) (parent (row a b) i) < depth (row a b) i ∧
      (edge a b (parent (row a b) i) i ∨ edge a b i (parent (row a b) i))) := by decide

def joinCertificate (a b : Kind) :
    Certificate (edge a b) { i : Fin 8 // root (row a b) i = i } :=
  byDescending (fun i => ⟨root (row a b) i, join_idem _ _⟩) Subtype.val
    (fun i => Subtype.ext i.property) (fun i j h => Subtype.ext (join_edges a b i j h))
    (depth (row a b)) (parent (row a b)) (join_steps a b)

def joinKind (a b : Kind) : Kind :=
  if a = 2 ∨ b = 2 then 2 else ⟨(a.val+b.val)%2, by omega⟩

def trace (a b : Kind) : Nat → Fin 8 → Option (Fin 8)
  | 0, _ => none
  | n+1, i => match hop a b i with
    | none => some (output a b i)
    | some j => trace a b n j

theorem actual_join_returns : ∀ (a b : Kind) (i : Fin 4),
    trace a b 5 (outer i) = some (outer (ret (joinKind a b) i)) := by decide

def joinClosed (a b : Kind) : Nat :=
  (Finset.univ.filter fun r : Fin 8 => root (row a b) r = r ∧
    ∀ i : Fin 4, root (row a b) (outer i) ≠ r).card

theorem actual_join_closed : ∀ a b, joinClosed a b = if a = 2 ∧ b = 2 then 2 else 0 := by decide

/-- Final physical seal: connect the open return's left and right raw labels bidirectionally. -/
def sealStep (k : Kind) (i : Fin 4) : Fin 4 :=
  ![2,3,0,1] (ret k i)
def sealRoot : Fin 3 → Fin 4 → Fin 4 := ![![0,1,2,3],![0,0,2,2],![0,1,1,0]]
def sealDepth : Fin 3 → Fin 4 → Nat := ![![0,0,0,0],![0,1,0,1],![0,0,1,1]]
def sealPar : Fin 3 → Fin 4 → Fin 4 := ![![0,1,2,3],![0,0,2,2],![0,1,1,0]]
private theorem seal_idem : ∀ k i, sealRoot k (sealRoot k i) = sealRoot k i := by decide
private theorem seal_edges : ∀ k i, sealRoot k i = sealRoot k (sealStep k i) := by decide
private theorem seal_steps : ∀ k i, i = sealRoot k i ∨
    (sealDepth k (sealPar k i) < sealDepth k i ∧
      (sealStep k (sealPar k i) = i ∨ sealStep k i = sealPar k i)) := by decide

def sealCertificate (k : Kind) :
    Certificate (fun i j => sealStep k i = j) {i : Fin 4 // sealRoot k i = i} :=
  byDescending (fun i => ⟨sealRoot k i, seal_idem _ _⟩) Subtype.val
    (fun i => Subtype.ext i.property)
    (fun i j h => Subtype.ext (h ▸ seal_edges k i))
    (sealDepth k) (sealPar k) (seal_steps k)

def sealClosed (k : Kind) : Nat := (Finset.univ.filter fun i : Fin 4 => sealRoot k i = i).card
theorem actual_seal_closed : ∀ k, sealClosed k = if k = 0 then 4 else 2 := by decide

#print axioms joinCertificate
#print axioms actual_join_returns
#print axioms actual_join_closed
#print axioms sealCertificate
#print axioms actual_seal_closed
end DiamondDirectedJoin

namespace DiamondDirectedJoin
set_option maxHeartbeats 12000000

def caps (xs : List Kind) : ℕ := xs.count 2
def swaps (xs : List Kind) : ℕ := xs.count 1

/-- Compose an open consecutive word; retain connector-only components already closed. -/
def foldConnector : List Kind → Kind × ℕ
  | [] => (0,0)
  | a :: xs =>
    let t := foldConnector xs
    (joinKind a t.1, joinClosed a t.1 + t.2)

def encoded (c s : ℕ) : Kind := if c = 0 then ⟨s%2, by omega⟩ else 2

def rep (c s : Nat) : Kind × Nat := (encoded c s, 2*(c-1))

private theorem join_transfer (a : Kind) (c s : ℕ) :
    let t := rep c s
    (joinKind a t.1, joinClosed a t.1 + t.2) =
      rep ((if a = 2 then 1 else 0)+c) ((if a = 1 then 1 else 0)+s) := by
  dsimp only
  rw [actual_join_closed]
  rcases Nat.eq_zero_or_pos c with rfl | h
  · have hn : (⟨s % 2, by omega⟩ : Kind) ≠ 2 := by
      intro e
      have h := congrArg Fin.val e
      change s % 2 = 2 at h
      omega
    fin_cases a <;> simp [rep, encoded, joinKind, hn]
  · fin_cases a <;> simp [rep, encoded, joinKind, h.ne'] <;> omega

theorem all_lengths (xs : List Kind) : foldConnector xs = rep (caps xs) (swaps xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [foldConnector, ih, caps, swaps, List.count_cons]
    simpa [BEq.beq, eq_comm, Nat.add_comm] using
      (join_transfer a (xs.count 2) (xs.count 1))

/-- The cyclic count of connector-only oriented cycles, excluding each tile's internal cycles. -/
theorem connector_cycle_count (xs : List Kind) :
    (foldConnector xs).2 + sealClosed (foldConnector xs).1 =
      if caps xs = 0 then (if swaps xs % 2 = 0 then 4 else 2) else 2 * caps xs := by
  rw [all_lengths, actual_seal_closed]
  rcases Nat.eq_zero_or_pos (caps xs) with zero | pos
  · simp only [zero, rep, encoded, ↓reduceIte, Nat.zero_sub, Nat.mul_zero, Nat.zero_add]
    split <;> split <;> simp_all [Fin.ext_iff]
  · have hn := pos.ne'
    simp [rep, encoded, hn]
    omega

#print axioms all_lengths
#print axioms connector_cycle_count
end DiamondDirectedJoin
