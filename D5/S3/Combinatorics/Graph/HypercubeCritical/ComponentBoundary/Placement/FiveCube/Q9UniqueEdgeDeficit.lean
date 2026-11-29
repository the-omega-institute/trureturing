/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9UniqueEdgeDeficit
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exterior fibre deficits and free-edge counts obstruct a unique opposite pure edge. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-!
# Deficits for a unique opposite-colour pure edge

The counts below are independent of the ambient cube construction. The inputs
from that construction are the local occupancy and incidence bounds, the
location of any exterior closed star or mixed midpoint, and the five-point
exposure and free-edge bounds. The constants follow the assigned Pro
derivation, sections 2, 3.2, 3.3 (capacity), and 3.5.
-/

set_option autoImplicit false

namespace Q9UniqueEdgeDeficit

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

def weight (N M : α → ℕ) (p : α) : ℕ := 2 * N p + M p

def slack (N M : α → ℕ) (p : α) : ℕ := 17 - (N p + M p)

def jointCap (P I : Finset α) (p : α) : ℕ :=
  if p ∈ P then 29 + (if p ∈ I then 1 else 0) else 21

def deficit (P I : Finset α) (N M : α → ℕ) (p : α) : ℕ :=
  jointCap P I p - weight N M p

theorem slack_add {N M : α → ℕ} {p : α} (h : N p + M p ≤ 17) :
    slack N M p + (N p + M p) = 17 :=
  Nat.sub_add_cancel h

theorem deficit_add {P I : Finset α} {N M : α → ℕ} {p : α}
    (h : weight N M p ≤ jointCap P I p) :
    deficit P I N M p + weight N M p = jointCap P I p :=
  Nat.sub_add_cancel h

private theorem card_inter_pair (I : Finset α) {u v : α} (huv : u ≠ v) :
    (I ∩ {u, v}).card = (if u ∈ I then 1 else 0) + (if v ∈ I then 1 else 0) := by
  have hfilter : I ∩ {u, v} = ({u, v} : Finset α).filter (fun p => p ∈ I) := by
    ext p
    simp only [mem_inter, mem_filter, and_comm]
  rw [hfilter]
  calc
    _ = ∑ p ∈ ({u, v} : Finset α), (if p ∈ I then 1 else 0 : ℕ) :=
      (sum_boole (R := ℕ) (fun p => p ∈ I) _).symm
    _ = _ := sum_pair (f := fun p => if p ∈ I then 1 else 0) huv

variable [Fintype α]

private theorem mixed_card {P : Finset α} (hα : Fintype.card α = 16) (hP : P.card = 8) :
    ((univ : Finset α) \ P).card = 8 := by
  have h := card_sdiff_add_card_eq_card (subset_univ P)
  rw [card_univ, hα, hP] at h
  omega

private theorem weight_sum {N M : α → ℕ}
    (hN : (∑ p : α, N p) = 129) (hM : (∑ p : α, M p) = 129) :
    (∑ p : α, weight N M p) = 387 := by
  simp only [weight, sum_add_distrib, ← mul_sum, hN, hM]
  decide

/-- The eight pure and eight mixed caps sum to `400 + I.card`. -/
theorem total_deficit {P I : Finset α} {N M : α → ℕ}
    (hα : Fintype.card α = 16) (hP : P.card = 8) (hI : I ⊆ P)
    (hN : (∑ p : α, N p) = 129) (hM : (∑ p : α, M p) = 129)
    (hCap : ∀ p, weight N M p ≤ jointCap P I p) :
    (∑ p : α, deficit P I N M p) = 13 + I.card := by
  have hPure : (∑ p ∈ P, jointCap P I p) = 232 + I.card := by
    calc
      _ = ∑ p ∈ P, (29 + (if p ∈ I then 1 else 0)) :=
        sum_congr rfl (fun p hp => if_pos hp)
      _ = _ := by
        rw [sum_add_distrib, ← card_eq_sum_ite hI]
        simp [hP]
  have hMixed : (∑ p ∈ (univ : Finset α) \ P, jointCap P I p) = 168 := by
    calc
      _ = ∑ _p ∈ (univ : Finset α) \ P, (21 : ℕ) :=
        sum_congr rfl (fun p hp => if_neg (mem_sdiff.mp hp).2)
      _ = _ := by simp [mixed_card hα hP]
  have hCaps := sum_sdiff (f := jointCap P I) (subset_univ P)
  rw [hPure, hMixed] at hCaps
  have hSum : (∑ p : α, (deficit P I N M p + weight N M p)) =
      ∑ p : α, jointCap P I p := sum_congr rfl (fun p _ => deficit_add (hCap p))
  rw [sum_add_distrib, weight_sum hN hM, ← hCaps] at hSum
  omega

/-- The pure edge spends eleven units of deficit before the endpoint occupancy
slack, interior bonuses and slack in the chosen bound are counted. -/
theorem opposite_edge_external_deficit {P I : Finset α} {N M : α → ℕ}
    {u v : α} {ε : ℕ} (huv : u ≠ v) (hu : u ∈ P) (hv : v ∈ P)
    (hEdge : ε + (N u + N v) = 13)
    (hLocal : ∀ p, N p + M p ≤ 17)
    (hCap : ∀ p, weight N M p ≤ jointCap P I p)
    (hTotal : (∑ p : α, deficit P I N M p) = 13 + I.card) :
    (∑ p ∈ (univ : Finset α) \ {u, v}, deficit P I N M p) +
        ε + slack N M u + slack N M v = 2 + (I \ {u, v}).card := by
  have hU := deficit_add (hCap u)
  have hV := deficit_add (hCap v)
  simp only [weight, jointCap, if_pos hu, if_pos hv] at hU hV
  have hsU := slack_add (hLocal u)
  have hsV := slack_add (hLocal v)
  have hSplit := sum_sdiff (f := deficit P I N M) (subset_univ ({u, v} : Finset α))
  rw [sum_pair (f := deficit P I N M) huv, hTotal] at hSplit
  have hI := card_sdiff_add_card_inter I ({u, v} : Finset α)
  rw [card_inter_pair I huv] at hI
  omega

/-- A monochromatic pure closed star pays at least seven units in twice the
joint deficit, plus the central slack and three times the leaf slack. -/
theorem closed_star_weighted_deficit {P I L : Finset α} {N M : α → ℕ} {z : α}
    (hzP : z ∈ P) (hzI : z ∈ I) (hzL : z ∉ L) (hL : L.card = 4) (hLP : L ⊆ P)
    (hLocal : ∀ p, N p + M p ≤ 17)
    (hCap : ∀ p, weight N M p ≤ jointCap P I p)
    (hCut : 3 * N z + M z + (∑ p ∈ L, N p) ≤ 64 + (∑ p ∈ L, M p)) :
    7 + slack N M z + 3 * (∑ p ∈ L, slack N M p) ≤
      2 * (∑ p ∈ insert z L, deficit P I N M p) := by
  have hzSlack := slack_add (hLocal z)
  have hzCap := deficit_add (hCap z)
  simp only [weight, jointCap, if_pos hzP, if_pos hzI] at hzCap
  have hLeaf (p : α) (hp : p ∈ L) :
      7 + 3 * slack N M p + M p ≤ N p + 2 * deficit P I N M p := by
    have hpSlack := slack_add (hLocal p)
    have hpCap := deficit_add (hCap p)
    by_cases hpI : p ∈ I <;> simp [weight, jointCap, hLP hp, hpI] at hpCap <;> omega
  have hLeafSum := sum_le_sum hLeaf
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hL, ← mul_sum] at hLeafSum
  rw [sum_insert hzL]
  omega

/-- An exterior closed star lies within a budget of at most three units, which
contradicts the weighted deficit of a monochromatic pure closed star. -/
theorem no_external_interior_of_unique_opposite_edge {P I : Finset α} {N M : α → ℕ}
    {u v : α} {ε : ℕ} (hIP : I ⊆ P)
    (hLocal : ∀ p, N p + M p ≤ 17)
    (hCap : ∀ p, weight N M p ≤ jointCap P I p)
    (hBudget : (∑ p ∈ (univ : Finset α) \ {u, v}, deficit P I N M p) +
      ε + slack N M u + slack N M v = 2 + (I \ {u, v}).card)
    (hInterior : (I \ {u, v}).card ≤ 1)
    (hStar : ∀ z ∈ I \ {u, v}, ∃ L : Finset α, L.card = 4 ∧ z ∉ L ∧ L ⊆ P ∧
      insert z L ⊆ (univ : Finset α) \ {u, v} ∧
      3 * N z + M z + (∑ p ∈ L, N p) ≤ 64 + (∑ p ∈ L, M p)) :
    I \ {u, v} = ∅ ∧ (∑ p ∈ (univ : Finset α) \ {u, v}, deficit P I N M p) ≤ 2 := by
  have hEmpty : I \ {u, v} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨L, hL, hzL, hLP, hExt, hCut⟩ := hStar z hz
    have hzI := (mem_sdiff.mp hz).1
    have hPay := closed_star_weighted_deficit (hIP hzI) hzI hzL hL hLP hLocal hCap hCut
    have hLe := sum_le_sum_of_subset (f := deficit P I N M) hExt
    omega
  rw [hEmpty, card_empty] at hBudget
  exact ⟨hEmpty, by omega⟩

/-- An exterior pure bank has weight at least twenty-seven and at least ten chosen vertices. -/
theorem external_pure_lower_bounds {P I : Finset α} {N M : α → ℕ} {u v p : α}
    (hEmpty : I \ {u, v} = ∅) (hp : p ∈ P \ {u, v})
    (hLocal : N p + M p ≤ 17) (hCap : weight N M p ≤ jointCap P I p)
    (hBudget : (∑ q ∈ (univ : Finset α) \ {u, v}, deficit P I N M q) ≤ 2) :
    27 ≤ weight N M p ∧ 10 ≤ N p := by
  obtain ⟨hpP, hpEdge⟩ := mem_sdiff.mp hp
  have hpI : p ∉ I := by
    intro h
    have hMem : p ∈ I \ {u, v} := mem_sdiff.mpr ⟨h, hpEdge⟩
    rw [hEmpty] at hMem
    exact notMem_empty p hMem
  have hSub : ({p} : Finset α) ⊆ (univ : Finset α) \ {u, v} :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ p, hpEdge⟩)
  have hLe := sum_le_sum_of_subset (f := deficit P I N M) hSub
  rw [sum_singleton] at hLe
  have hDef := deficit_add hCap
  simp only [jointCap, if_pos hpP, if_neg hpI, Nat.add_zero] at hDef
  unfold weight at hDef ⊢
  constructor <;> omega

/-- The quantitative midpoint bound uses both opposite-colour filtering
inequalities with the same mixed opposite bank. -/
theorem midpoint_deficit_ge_three {P I : Finset α} {N M : α → ℕ} {x y r : α} {mC mD : ℕ}
    (hx : x ∈ P) (hy : y ∈ P) (hr : r ∉ P)
    (hLocalX : N x + M x ≤ 17) (hLocalY : N y + M y ≤ 17)
    (hCap : ∀ p, weight N M p ≤ jointCap P I p)
    (hOpposite : M r = mC + mD)
    (hCrossX : N x + mD ≤ 16) (hCrossY : N y + mC ≤ 16) (hMidpoint : N r ≤ 5) :
    weight N M x + weight N M y + weight N M r ≤ 76 ∧
      3 ≤ deficit P I N M x + deficit P I N M y + deficit P I N M r := by
  have hX := deficit_add (hCap x)
  have hY := deficit_add (hCap y)
  have hR := deficit_add (hCap r)
  simp only [jointCap, if_pos hx, if_pos hy, if_neg hr] at hX hY hR
  unfold weight at hX hY hR ⊢
  constructor <;> omega

/-- Three distinct exterior fibres cannot pay the mixed-midpoint deficit. -/
theorem no_external_midpoint {D : α → ℕ} {S : Finset α} {x y r : α}
    (hx : x ∈ S) (hy : y ∈ S) (hr : r ∈ S) (hxy : x ≠ y)
    (hxr : x ≠ r) (hyr : y ≠ r)
    (hDef : 3 ≤ D x + D y + D r) (hBudget : (∑ p ∈ S, D p) ≤ 2) : False := by
  have hSub : ({x, y, r} : Finset α) ⊆ S :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hr))
  have hLe := sum_le_sum_of_subset (f := D) hSub
  have hxPair : x ∉ ({y, r} : Finset α) := by simp [hxy, hxr]
  rw [sum_insert hxPair, sum_pair (f := D) hyr] at hLe
  omega

/-- Write the mixed slack parameter additively. The mixed chosen total plus
that parameter is 46, while the exterior pure chosen total increases by it. -/
theorem single_minority_chosen_budgets {P I : Finset α} {N M : α → ℕ} {u v : α} {ε : ℕ}
    (hα : Fintype.card α = 16) (hP : P.card = 8)
    (huv : u ≠ v) (hu : u ∈ P) (hv : v ∈ P)
    (hEdge : ε + (N u + N v) = 13)
    (hN : (∑ p : α, N p) = 129) (hM : (∑ p : α, M p) = 129)
    (hLocal : ∀ p, N p + M p ≤ 17)
    (hCap : ∀ p, weight N M p ≤ jointCap P I p) :
    let t := (∑ p ∈ P, slack N M p) + (∑ p ∈ (univ : Finset α) \ P, deficit P I N M p)
    (∑ p ∈ (univ : Finset α) \ P, N p) + t = 46 ∧
      (∑ p ∈ P \ {u, v}, N p) = 70 + ε + t := by
  dsimp only
  let S := (univ : Finset α) \ P
  have hS : S.card = 8 := mixed_card hα hP
  have hMixed : (∑ p ∈ S, deficit P I N M p) + (∑ p ∈ S, weight N M p) = 168 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _p ∈ S, (21 : ℕ) := by
        refine sum_congr rfl (fun p hp => ?_)
        simpa only [jointCap, if_neg (mem_sdiff.mp hp).2] using deficit_add (hCap p)
      _ = _ := by simp [hS]
  have hPure : (∑ p ∈ P, slack N M p) + (∑ p ∈ P, weight N M p) =
      136 + (∑ p ∈ P, N p) := by
    calc
      _ = ∑ p ∈ P, (slack N M p + weight N M p) := by rw [sum_add_distrib]
      _ = ∑ p ∈ P, (17 + N p) := by
        refine sum_congr rfl (fun p _ => ?_)
        have h := slack_add (hLocal p)
        unfold weight
        omega
      _ = _ := by simp [sum_add_distrib, hP]
  have hAll := sum_sdiff (f := weight N M) (subset_univ P)
  rw [weight_sum hN hM] at hAll
  have hChosen := sum_sdiff (f := N) (subset_univ P)
  rw [hN] at hChosen
  have hPair : ({u, v} : Finset α) ⊆ P := insert_subset hu (singleton_subset_iff.mpr hv)
  have hRemain := sum_sdiff (f := N) hPair
  rw [sum_pair (f := N) huv] at hRemain
  change (∑ p ∈ S, N p) + ((∑ p ∈ P, slack N M p) + ∑ p ∈ S, deficit P I N M p) = 46 ∧
    (∑ p ∈ P \ {u, v}, N p) =
      70 + ε + ((∑ p ∈ P, slack N M p) + ∑ p ∈ S, deficit P I N M p)
  change (∑ p ∈ S, weight N M p) + (∑ p ∈ P, weight N M p) = 387 at hAll
  change (∑ p ∈ S, N p) + (∑ p ∈ P, N p) = 129 at hChosen
  constructor <;> omega

/-- The mixed fibres whose indicated colour has five chosen vertices. -/
def fiveBanks (S : Finset α) (n : α → ℕ) : Finset α :=
  S.filter (fun p => n p = 5)

/-- Every five-point minority bank must lie in the supplied set of at most one
mixed fibre with no exterior majority neighbour. -/
theorem minority_five_banks_card_le_one {S R X : Finset α} {nC N : α → ℕ}
    {adj : α → α → Prop} (hX : X.card ≤ 1)
    (hCover : ∀ p ∈ S, p ∉ X → ∃ q ∈ R, adj p q)
    (hLarge : ∀ q ∈ R, 10 ≤ N q)
    (hExpose : ∀ p ∈ S, ∀ q ∈ R, adj p q → nC p = 5 → N q ≤ 8) :
    (fiveBanks S nC).card ≤ 1 := by
  refine (card_le_card ?_).trans hX
  intro p hp
  have hp' : p ∈ S.filter (fun q => nC q = 5) := hp
  obtain ⟨hpS, hp5⟩ := mem_filter.mp hp'
  by_contra hpX
  obtain ⟨q, hq, hpq⟩ := hCover p hpS hpX
  have hSmall := hExpose p hpS q hq hpq hp5
  have hBig := hLarge q hq
  omega

/-- At most five chosen vertices per mixed fibre, with one extra allowed
when a colour has five chosen vertices. -/
theorem mixed_chosen_count {S : Finset α} {nC nD : α → ℕ} (hS : S.card = 8)
    (hSize : ∀ p ∈ S, nC p + nD p ≤ 6)
    (hShape : ∀ p ∈ S, nC p + nD p = 6 → nC p = 5 ∨ nD p = 5) :
    (∑ p ∈ S, (nC p + nD p)) ≤ 40 + (fiveBanks S nC).card + (fiveBanks S nD).card := by
  have hPoint (p : α) (hp : p ∈ S) :
      nC p + nD p ≤ 5 + (if nC p = 5 then 1 else 0) + (if nD p = 5 then 1 else 0) := by
    have hSize' := hSize p hp
    by_cases hC : nC p = 5
    · simp only [if_pos hC]
      omega
    by_cases hD : nD p = 5
    · simp only [if_neg hC, if_pos hD]
      omega
    have hNotSix : nC p + nD p ≠ 6 := fun h => (hShape p hp h).elim hC hD
    simp only [if_neg hC, if_neg hD]
    omega
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hS, sum_boole, fiveBanks, Nat.cast_id] at hSum ⊢
  omega

/-- The mixed chosen budget requires at least five units in majority
five-point banks and the combined slack parameter. -/
theorem majority_five_banks_add_slack {S : Finset α} {nC nD : α → ℕ} {t : ℕ}
    (hS : S.card = 8) (hMinority : (fiveBanks S nC).card ≤ 1)
    (hSize : ∀ p ∈ S, nC p + nD p ≤ 6)
    (hShape : ∀ p ∈ S, nC p + nD p = 6 → nC p = 5 ∨ nD p = 5)
    (hChosen : (∑ p ∈ S, (nC p + nD p)) + t = 46) :
    5 ≤ (fiveBanks S nD).card + t := by
  have hCount := mixed_chosen_count hS hSize hShape
  omega

/-- Each five-point bank pays a three-edge discount from the cubic bound. -/
theorem mixed_free_budget {S : Finset α} {n F : α → ℕ}
    (hFree : ∀ p ∈ S, F p ≤ 3 * n p)
    (hFive : ∀ p ∈ S, n p = 5 → F p ≤ 12) :
    (∑ p ∈ S, F p) + 3 * (fiveBanks S n).card ≤ 3 * (∑ p ∈ S, n p) := by
  have hPoint (p : α) (hp : p ∈ S) :
      F p + 3 * (if n p = 5 then 1 else 0) ≤ 3 * n p := by
    by_cases hp5 : n p = 5
    · have h := hFive p hp hp5
      simp only [hp5, if_true]
      omega
    · simpa only [if_neg hp5, Nat.mul_zero, Nat.add_zero] using hFree p hp
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_boole, fiveBanks, Nat.cast_id] at hSum ⊢
  omega

private theorem sum_mixed_outside_pair (f : α → ℕ) {P : Finset α} {u v : α}
    (huv : u ≠ v) (hu : u ∈ P) (hv : v ∈ P) :
    (∑ p ∈ (univ : Finset α) \ P, f p) + (∑ p ∈ P \ {u, v}, f p) + f u + f v =
      ∑ p : α, f p := by
  have hPair : ({u, v} : Finset α) ⊆ P := insert_subset hu (singleton_subset_iff.mpr hv)
  have hPure := sum_sdiff (f := f) hPair
  rw [sum_pair (f := f) huv] at hPure
  have hAll := sum_sdiff (f := f) (subset_univ P)
  omega

/-- The exposed pure capacity is `F_D + 5 * N ≤ 74` per exterior pure
fibre. Summing it and the mixed discount yields the majority free-edge bound. -/
theorem majority_free_budget {P : Finset α} {N nD F : α → ℕ} {u v : α} {dD : ℕ}
    (hP : P.card = 8) (huv : u ≠ v) (hu : u ∈ P) (hv : v ∈ P)
    (hMinority : nD u = 0) (hPure : ∀ p ∈ P \ {u, v}, nD p = N p)
    (hExposed : ∀ p ∈ P \ {u, v}, F p + 5 * N p ≤ 74)
    (hFree : ∀ p, F p ≤ 3 * nD p)
    (hFive : ∀ p ∈ (univ : Finset α) \ P, nD p = 5 → F p ≤ 12)
    (hChosen : (∑ p : α, nD p) = 3 * dD) (hTotal : (∑ p : α, F p) = 5 * dD) :
    8 * (∑ p ∈ P \ {u, v}, N p) + 3 * (fiveBanks ((univ : Finset α) \ P) nD).card ≤
      444 + 4 * dD := by
  have hPair : ({u, v} : Finset α) ⊆ P := insert_subset hu (singleton_subset_iff.mpr hv)
  have hR : (P \ {u, v}).card = 6 := by
    rw [card_sdiff_of_subset hPair, hP, card_pair huv]
  have hOutside := sum_le_sum hExposed
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hR] at hOutside
  have hChosenPure : (∑ p ∈ P \ {u, v}, nD p) = ∑ p ∈ P \ {u, v}, N p :=
    sum_congr rfl hPure
  have hFreeMixed := mixed_free_budget (fun p _ => hFree p) hFive
  have hChosenSplit := sum_mixed_outside_pair nD huv hu hv
  rw [hChosenPure, hChosen, hMinority] at hChosenSplit
  have hFreeSplit := sum_mixed_outside_pair F huv hu hv
  have huFree := hFree u
  have hvFree := hFree v
  rw [hTotal] at hFreeSplit
  omega

/-- The exact exterior chosen budget and the mixed five-point requirement
give the final bound for the direction count of the minority component. -/
theorem single_minority_free_budget {nR r t ε dC dD : ℕ}
    (hChosen : nR = 70 + ε + t) (hFive : 5 ≤ r + t)
    (hFree : 8 * nR + 3 * r ≤ 444 + 4 * dD) (hDirection : dC + dD = 43) :
    4 * dC + 8 * ε + 5 * t ≤ 41 := by
  omega

/-- The order lower bound for the minority component rules out the budget. -/
theorem no_single_minority_of_free_budget {nR r t ε dC dD : ℕ}
    (hChosen : nR = 70 + ε + t) (hFive : 5 ≤ r + t)
    (hFree : 8 * nR + 3 * r ≤ 444 + 4 * dD) (hDirection : dC + dD = 43)
    (hOrder : 11 ≤ dC) : False := by
  have h := single_minority_free_budget hChosen hFive hFree hDirection
  omega

end Q9UniqueEdgeDeficit
