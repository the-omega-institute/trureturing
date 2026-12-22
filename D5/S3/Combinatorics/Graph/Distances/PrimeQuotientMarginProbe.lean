import D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Card

/-!
# One-coordinate normalization for the reduced substitution programs

The pair and wall inequalities below are from Theorem 5.3(a,b) and
Corollary 5.4 of Khan, Hayat and Haidar, arXiv:2612.29991v1.
The metric program uses shortest paths in a connected quotient.
-/

open scoped BigOperators
open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension (adjDistance Generator distinguishers)
open D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
  (adjacencyEntry adjacencyEntry_le_iff Feasible)

namespace D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginProbe

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (G : SimpleGraph I) [DecidableRel G.Adj]
variable (T : I → Prop) [DecidablePred T]

/-- The two coordinates are indexed by `true` for the outside-open margin
and `false` for the inside-closed margin. The metric program has no walls. -/
inductive Program (k : ℕ) where
  | adjacency (target : Bool → Fin (k + 1))
  | metric

abbrev Singleton := {i : I // T i}
abbrev Nontrivial := {i : I // ¬ T i}
abbrev Mask := Singleton T → Bool
abbrev Margins (k : ℕ) := Nontrivial T → Bool → Fin (k + 1)
abbrev Coordinates (k : ℕ) := Nontrivial T → Fin (k + 1)

variable {k : ℕ} (p : Program k) (m : Mask T)

def singletonSize (u : I) : ℕ :=
  if hu : T u then (m ⟨u, hu⟩).toNat else 0

def margin (x : Margins T k) (u : I) (c : Bool) : ℕ :=
  if hu : T u then (m ⟨u, hu⟩).toNat else (x ⟨u, hu⟩ c).val

noncomputable def quotientDistance (u v : I) : ℕ :=
  match p with
  | .adjacency _ => adjDistance G u v
  | .metric => G.dist u v

noncomputable section
open Classical

/-- The third vertices in the source's set (X_{uv}). -/
def third (u v w : I) : Prop :=
  w ≠ u ∧ w ≠ v ∧ quotientDistance G p w u ≠ quotientDistance G p w v

def far (u v : I) : Prop :=
  match p with
  | .adjacency _ => False
  | .metric => 3 ≤ G.dist u v

/-- For a distant metric pair the endpoint sizes also trigger deletion. -/
def keepPair (u v : I) : Prop :=
  u ≠ v ∧ (∀ w, third G p u v w → T w) ∧ (far G p u v → T u ∧ T v)

def pairOffset (u v : I) : ℕ :=
  ∑ w ∈ Finset.univ.filter (third G p u v), singletonSize T m w

def sign (u v : I) : Bool := decide (G.Adj u v)

def pairLhs (x : Margins T k) (u v : I) : ℕ :=
  pairOffset G T p m u v +
    (if far G p u v then singletonSize T m u + singletonSize T m v
     else margin T m x u (sign G u v) + margin T m x v (sign G u v))

def wallMember (u : I) (c : Bool) (w : I) : Prop :=
  if c then w ≠ u ∧ ¬ G.Adj u w else G.Adj u w

def keepWall (u : I) (c : Bool) : Prop :=
  ∀ w, wallMember G u c w → T w

def wallOffset (u : I) (c : Bool) : ℕ :=
  ∑ w ∈ Finset.univ.filter (wallMember G u c), singletonSize T m w

def pairFeasible (x : Margins T k) : Prop :=
  ∀ u v, keepPair G T p u v → k ≤ pairLhs G T p m x u v

def wallFeasible (x : Margins T k) : Prop :=
  match p with
  | .adjacency target =>
    ∀ u c, keepWall G T u c → (target c).val ≤ margin T m x u c + wallOffset G T m u c
  | .metric => True

def feasible (x : Margins T k) : Prop :=
  pairFeasible G T p m x ∧ wallFeasible G T p m x

private theorem sign_comm (u v : I) : sign G u v = sign G v u := by
  unfold sign
  rw [G.adj_comm]

private theorem third_comm (u v w : I) : third G p u v w ↔ third G p v u w := by
  unfold third
  tauto

private theorem far_comm (u v : I) : far G p u v ↔ far G p v u := by
  cases p <;> simp [far, G.dist_comm (u := u) (v := v)]

private theorem keepPair_comm (u v : I) :
    keepPair G T p u v ↔ keepPair G T p v u := by
  unfold keepPair
  simp only [← far_comm G p u v, ← third_comm G p u v]
  tauto

private theorem pairOffset_comm (u v : I) :
    pairOffset G T p m u v = pairOffset G T p m v u := by
  unfold pairOffset
  congr 1
  ext w
  simp only [Finset.mem_filter, third_comm G p u v w]

private theorem pairLhs_comm (x : Margins T k) (u v : I) :
    pairLhs G T p m x u v = pairLhs G T p m x v u := by
  unfold pairLhs
  rw [← pairOffset_comm G T p m u v, ← far_comm G p u v, ← sign_comm G u v]
  rw [Nat.add_comm (singletonSize T m u), Nat.add_comm (margin T m x u _)]

private theorem sameAdj_of_distance_eq {w u v : I} (hwu : w ≠ u) (hwv : w ≠ v)
    (he : quotientDistance G p w u = quotientDistance G p w v) :
    G.Adj w u ↔ G.Adj w v := by
  cases p with
  | adjacency target =>
    by_cases h₁ : G.Adj w u <;> by_cases h₂ : G.Adj w v <;>
      simp_all [quotientDistance, adjDistance]
  | metric =>
    rw [← G.dist_eq_one_iff_adj, ← G.dist_eq_one_iff_adj, he]
    rfl

/-- All surviving nontrivial-to-nontrivial pairs at one vertex have the same sign. -/
theorem sameSign {u v w : I} (hv : ¬ T v) (hw : ¬ T w)
    (huv : keepPair G T p u v) (huw : keepPair G T p u w) :
    sign G u v = sign G u w := by
  by_cases hvw : v = w
  · subst w
    rfl
  have h₁ : quotientDistance G p w u = quotientDistance G p w v :=
    not_not.mp fun h => hw (huv.2.1 w ⟨huw.1.symm, hvw.symm, h⟩)
  have h₂ : quotientDistance G p v u = quotientDistance G p v w :=
    not_not.mp fun h => hv (huw.2.1 v ⟨huv.1.symm, hvw, h⟩)
  have e₁ := sameAdj_of_distance_eq G p huw.1.symm hvw.symm h₁
  have e₂ := sameAdj_of_distance_eq G p huv.1.symm hvw h₂
  unfold sign
  rw [G.adj_comm (u := u) (v := v), e₂, G.adj_comm (u := v) (v := w), ← e₁,
    G.adj_comm (u := w) (v := u)]

theorem far_metric_deleted {u v : I} (hd : 3 ≤ G.dist u v)
    (hn : ¬ T u ∨ ¬ T v) : ¬ keepPair G T (.metric : Program k) u v := by
  intro h
  exact hn.elim (fun hu => hu (h.2.2 hd).1) (fun hv => hv (h.2.2 hd).2)

theorem metric_distance_cases (hc : G.Connected) {u v : I}
    (huv : u ≠ v) (h : ¬ far G (.metric : Program k) u v) :
    (sign G u v = true ↔ G.dist u v = 1) ∧
      (sign G u v = false ↔ G.dist u v = 2) := by
  have hn : G.dist u v ≠ 0 := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨huv, hc u v⟩
  change ¬ 3 ≤ G.dist u v at h
  simp only [sign, decide_eq_true_eq, decide_eq_false_iff_not, ← G.dist_eq_one_iff_adj]
  omega

/-- Use the positive coordinate exactly when there is a positive coupled pair.
With no coupled pair either choice is valid. -/
def active (u : I) : Bool :=
  decide (∃ v, ¬ T v ∧ keepPair G T p u v ∧ sign G u v = true)

private theorem active_eq {u v : I} (hv : ¬ T v) (hp : keepPair G T p u v) :
    active G T p u = sign G u v := by
  unfold active
  cases h : sign G u v
  · apply decide_eq_false
    rintro ⟨w, hw, hpw, hsw⟩
    have hs := sameSign G T p hv hw hp hpw
    rw [h, hsw] at hs
    contradiction
  · exact decide_eq_true ⟨v, hv, hp, h⟩

/-- A surviving pair with a singleton partner gives one lower bound. -/
def unaryPair (u : I) (c : Bool) (v : I) : ℕ :=
  if keepPair G T p u v ∧ T v ∧ sign G u v = c then
    k - (pairOffset G T p m u v + singletonSize T m v)
  else 0

def unaryWall (u : I) (c : Bool) : ℕ :=
  match p with
  | .adjacency target =>
    if keepWall G T u c then (target c).val - wallOffset G T m u c else 0
  | .metric => 0

/-- The strongest unary lower bound, or zero if there are no such inequalities. -/
def unaryBound (u : I) (c : Bool) : ℕ :=
  max (unaryWall G T p m u c) (Finset.univ.sup (unaryPair G T p m u c))

theorem unaryBound_le_k (u : I) (c : Bool) : unaryBound G T p m u c ≤ k := by
  apply max_le
  · cases p with
    | metric => exact Nat.zero_le _
    | adjacency target =>
      unfold unaryWall
      split
      · exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (target c).isLt)
      · exact Nat.zero_le _
  · apply Finset.sup_le
    intro v _
    unfold unaryPair
    split
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _

/-- Recover a full assignment from one enumerated coordinate per nontrivial child. -/
def extend (y : Coordinates T k) : Margins T k :=
  fun u c =>
    if c = active G T p u then y u
    else ⟨unaryBound G T p m u c, Nat.lt_succ_of_le (unaryBound_le_k G T p m u c)⟩

def project (x : Margins T k) : Coordinates T k :=
  fun u => x u (active G T p u)

