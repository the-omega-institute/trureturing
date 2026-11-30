import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenCounterCounts
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenCounterClauses

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenCounterAssignment

open Sat
open Finset
open BalancedCriticalSpectrum (Q)
open Q9TightDistanceTwoCNF (valuation)
open Q9FourteenCounterCounts (chosenWords bankWords positive)
open Q9MonochromaticProfiles (Mask)

abbrev Group := Fin 19

def base (g : Group) : Nat :=
  if g.val < 16 then 9216 + 799 * g.val else 9216 + 16 * 799 + 7359 * (g.val - 16)

def inputs (g : Group) : List Literal :=
  if g.val < 16 then
    let p := Fin.ofNat 16 g.val
    positive false (bankWords p) ++ positive true (bankWords p)
  else if g.val = 16 then positive false chosenWords
  else if g.val = 17 then positive true chosenWords
  else positive false chosenWords ++ positive true chosenWords

def lo (g : Group) : Nat := if g.val < 16 then 0 else if g.val < 18 then 33 else 129
def hi (g : Group) : Nat := if g.val < 16 then 17 else if g.val < 18 then 256 else 129

def next (g : Group) : Nat := FourteenSeqCounter.next (base g) (inputs g).length (lo g) (hi g)
def owner (i : Nat) : Option Group :=
  if i < 9216 then none
  else if i < 22000 then some (Fin.ofNat 19 ((i - 9216) / 799))
  else if i < 29359 then some 16
  else if i < 36718 then some 17
  else some 18

def extend (S : Bool → Finset (Q 9)) (g : Group) : Valuation :=
  FourteenSeqCounter.extend (valuation S) (base g) (inputs g) (lo g) (hi g)

def assignment (S : Bool → Finset (Q 9)) : Valuation := fun i =>
  match owner i with
  | none => valuation S i
  | some g => extend S g i

private theorem small_owner {i : Nat} (hi : i < 9216) : owner i = none := by
  simp [owner, hi]

private theorem base_ge (g : Group) : 9216 ≤ base g := by unfold base; split <;> omega

private theorem same_of_small (S : Bool → Finset (Q 9)) (g : Group) {i : Nat}
    (hi : i < 9216) : assignment S i = extend S g i := by
  rw [assignment, small_owner hi, extend, FourteenSeqCounter.extend_outside]
  exact Or.inl (lt_of_lt_of_le hi (base_ge g))

private theorem same_of_owner (S : Bool → Finset (Q 9)) (g : Group) {i : Nat}
    (hi : owner i = some g) : assignment S i = extend S g i := by simp [assignment, hi]

theorem transport_clause {v w : Valuation} {c : List Literal}
    (h : v.satisfies c)
    (heq : ∀ l ∈ c, w (FourteenSeqCounter.index l) = v (FourteenSeqCounter.index l)) :
    w.satisfies c := by
  induction c with
  | nil => exact h
  | cons l c ih =>
    have hl := heq l List.mem_cons_self
    intro hw
    apply ih (h ?_) (fun x hx => heq x (List.mem_cons_of_mem _ hx))
    cases l <;> dsimp only [FourteenSeqCounter.index] at hl <;>
      simpa only [Valuation.neg, hl] using hw

theorem ordinary {S : Bool → Finset (Q 9)} {c : List Literal}
    (h : (valuation S).satisfies c)
    (hsmall : ∀ l ∈ c, FourteenSeqCounter.index l < 9216) :
    (assignment S).satisfies c := by
  apply transport_clause h
  intro l hl
  simp only [assignment, small_owner (hsmall l hl)]

private theorem inputs_fresh :
    ∀ g : Group, ∀ l ∈ inputs g, FourteenSeqCounter.index l < base g := by decide +kernel

def Bounds (S : Bool → Finset (Q 9)) : Prop :=
  ∀ g, lo g ≤ FourteenSeqCounter.count (valuation S) (inputs g) ∧
    FourteenSeqCounter.count (valuation S) (inputs g) ≤ hi g

open Classical in
private theorem chosenWords_length : chosenWords.length = 256 := by decide +kernel

open Classical in
/-- The cardinality constraints in the unsigned replay follow from the sizes
of the cubic components and the five-axis fibre capacity. -/
theorem bounds_of_geometry (S : Bool → Finset (Q 9))
    (hreg : ∀ c, ((D5.S3.Combinatorics.Graph.Hypercube.hypercube 9).induce
      (S c : Set (Q 9))).IsRegularOfDegree 3)
    (hlarge : ∀ c, 66 ≤ (S c).card)
    (hsize : (S false).card + (S true).card = 258)
    (hdisj : Disjoint (S false) (S true))
    (hcap : ∀ p : Mask, (((S false) ∪ (S true)).filter fun x =>
      x ∘ Q9ChosenBankTransport.transverse = Q9MonochromaticProfiles.cubeMask p).card ≤ 17) :
    Bounds S := by
  intro g
  by_cases hg : g.val < 16
  · let p := Fin.ofNat 16 g.val
    simp only [lo, hi, inputs, hg, ite_true]
    exact ⟨Nat.zero_le _, Q9FourteenCounterCounts.count_bank_total S p hdisj (hcap p)⟩
  · have hcount (c : Bool) : FourteenSeqCounter.count (valuation S) (positive c chosenWords)
        ≤ 256 := by
      have h := List.countP_le_length (p := fun l : Literal => decide (¬ (valuation S).neg l))
        (l := positive c chosenWords)
      simpa only [FourteenSeqCounter.count, positive, List.length_map, chosenWords_length] using h
    by_cases hr : g.val = 16
    · simp only [lo, hi, inputs, hg, hr, show g.val < 18 by omega, ite_false, ite_true]
      exact ⟨Q9FourteenCounterCounts.count_chosen_min S false (hreg false) (hlarge false),
        hcount false⟩
    by_cases hb : g.val = 17
    · simp only [lo, hi, inputs, hg, hr, hb, show g.val < 18 by omega, ite_false, ite_true]
      exact ⟨Q9FourteenCounterCounts.count_chosen_min S true (hreg true) (hlarge true),
        hcount true⟩
    have h18 : ¬g.val < 18 := by omega
    simp only [lo, hi, inputs, hg, hr, hb, h18, ite_false]
    rw [Q9FourteenCounterCounts.count_chosen_total S hreg hsize]
    simp

theorem counter_clause {S : Bool → Finset (Q 9)} (h : Bounds S) (g : Group) {c : List Literal}
    (hc : c ∈ FourteenSeqCounter.row (base g) (inputs g) (lo g) (hi g))
    (hlocal : ∀ l ∈ c, FourteenSeqCounter.index l < 9216 ∨
      owner (FourteenSeqCounter.index l) = some g) :
    (assignment S).satisfies c := by
  have hs := FourteenSeqCounter.satisfyingExtension (valuation S) (base g) (inputs g)
    (lo g) (hi g) [] (inputs_fresh g) (by simp) (fun _ => h g)
  apply transport_clause (hs.prop _ hc)
  intro l hl
  rcases hlocal l hl with hsmall | howner
  · exact same_of_small S g hsmall
  · exact same_of_owner S g howner

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenCounterAssignment
