/- GID: D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One margin per nontrivial factor suffices in the reduced substitution programs. -/

import D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card

/-!
# One-coordinate normalization for the reduced substitution programs

The pair and wall inequalities below are from Theorem 5.3(a,b) and
Corollary 5.4 of Khan, Hayat and Haidar, arXiv:2612.29991v1.
The results compare the original and normalized reduced programs. The cited
theorem and corollary identify their objectives with the graph invariants
under the source hypotheses.
-/

open scoped BigOperators symmDiff
open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
  (adjDistance distinguishers mem_distinguishers_iff)
open D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
  (adjacencyEntry adjacencyEntry_le_iff Feasible)

namespace D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression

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

open Classical in
def pairOffset (u v : I) : ℕ :=
  ∑ w ∈ Finset.univ.filter (third G p u v), singletonSize T m w

def sign (u v : I) : Bool := decide (G.Adj u v)

open Classical in
def pairLhs (x : Margins T k) (u v : I) : ℕ :=
  pairOffset G T p m u v +
    (if far G p u v then singletonSize T m u + singletonSize T m v
     else margin T m x u (sign G u v) + margin T m x v (sign G u v))

def wallMember (u : I) (c : Bool) (w : I) : Prop :=
  if c then w ≠ u ∧ ¬ G.Adj u w else G.Adj u w

def keepWall (u : I) (c : Bool) : Prop :=
  ∀ w, wallMember G u c w → T w

open Classical in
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

omit [Fintype I] [DecidableEq I] in
private theorem sign_comm (u v : I) : sign G u v = sign G v u := by
  apply Bool.eq_iff_iff.mpr
  simpa only [sign, decide_eq_true_eq] using (G.adj_comm (u := u) (v := v))

omit [Fintype I] in
private theorem third_comm (u v w : I) : third G p u v w ↔ third G p v u w := by
  unfold third
  tauto

omit [Fintype I] [DecidableEq I] [DecidableRel G.Adj] in
private theorem far_comm (u v : I) : far G p u v ↔ far G p v u := by
  cases p <;> simp [far, G.dist_comm (u := u) (v := v)]

omit [Fintype I] [DecidablePred T] in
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

omit [Fintype I] in
private theorem sameAdj_of_distance_eq {w u v : I} (hwu : w ≠ u) (hwv : w ≠ v)
    (he : quotientDistance G p w u = quotientDistance G p w v) :
    G.Adj w u ↔ G.Adj w v := by
  cases p with
  | adjacency _ =>
    by_cases h₁ : G.Adj w u <;> by_cases h₂ : G.Adj w v <;>
      simp_all [quotientDistance, adjDistance]
  | metric =>
    change G.dist w u = G.dist w v at he
    rw [← G.dist_eq_one_iff_adj, ← G.dist_eq_one_iff_adj, he]

omit [Fintype I] [DecidablePred T] in
/-- All surviving nontrivial-to-nontrivial pairs at one vertex have the same sign. -/
theorem sameSign {u v w : I} (hv : ¬ T v) (hw : ¬ T w)
    (huv : keepPair G T p u v) (huw : keepPair G T p u w) :
    sign G u v = sign G u w := by
  by_cases hvw : v = w
  · subst w
    rfl
  have h₁ : quotientDistance G p w u = quotientDistance G p w v :=
    not_not.mp fun h => hw (huv.2.1 w ⟨huw.1.symm, (Ne.symm hvw), h⟩)
  have h₂ : quotientDistance G p v u = quotientDistance G p v w :=
    not_not.mp fun h => hv (huw.2.1 v ⟨huv.1.symm, hvw, h⟩)
  have e₁ := sameAdj_of_distance_eq G p huw.1.symm (Ne.symm hvw) h₁
  have e₂ := sameAdj_of_distance_eq G p huv.1.symm hvw h₂
  have hs : G.Adj u v ↔ G.Adj u w :=
    (G.adj_comm u v).trans (e₂.trans ((G.adj_comm v w).trans (e₁.symm.trans (G.adj_comm w u))))
  apply Bool.eq_iff_iff.mpr
  simpa only [sign, decide_eq_true_eq] using hs

omit [Fintype I] [DecidablePred T] in
theorem far_metric_deleted {u v : I} (hd : 3 ≤ G.dist u v)
    (hn : ¬ T u ∨ ¬ T v) : ¬ keepPair G T (.metric : Program k) u v := by
  intro h
  exact hn.elim (fun hu => hu (h.2.2 hd).1) (fun hv => hv (h.2.2 hd).2)

omit [Fintype I] [DecidableEq I] in
theorem metric_distance_cases (hc : G.Connected) {u v : I}
    (huv : u ≠ v) (h : ¬ far G (.metric : Program k) u v) :
    (sign G u v = true ↔ G.dist u v = 1) ∧
      (sign G u v = false ↔ G.dist u v = 2) := by
  have hn : G.dist u v ≠ 0 := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨huv, hc u v⟩
  change ¬ 3 ≤ G.dist u v at h
  constructor
  · simp [sign]
  · rw [sign, decide_eq_false_iff_not, ← G.dist_eq_one_iff_adj]
    omega

open Classical in
/-- Use the positive coordinate exactly when there is a positive coupled pair.
With no coupled pair either choice is valid. -/
def active (u : I) : Bool :=
  decide (∃ v, ¬ T v ∧ keepPair G T p u v ∧ sign G u v = true)

private theorem active_eq {u v : I} (hv : ¬ T v) (hp : keepPair G T p u v) :
    active G T p u = sign G u v := by
  classical
  unfold active
  cases h : sign G u v
  · apply decide_eq_false
    rintro ⟨w, hw, hpw, hsw⟩
    have hs := sameSign G T p hv hw hp hpw
    rw [h, hsw] at hs
    contradiction
  · exact decide_eq_true ⟨v, hv, hp, h⟩

open Classical in
/-- A surviving pair with a singleton partner gives one lower bound. -/
def unaryPair (u : I) (c : Bool) (v : I) : ℕ :=
  if keepPair G T p u v ∧ T v ∧ sign G u v = c then
    k - (pairOffset G T p m u v + singletonSize T m v)
  else 0

open Classical in
def unaryWall (u : I) (c : Bool) : ℕ :=
  match p with
  | .adjacency target =>
    if keepWall G T u c then (target c).val - wallOffset G T m u c else 0
  | .metric => 0

/-- The strongest unary lower bound, or zero if there are no such inequalities. -/
def unaryBound (u : I) (c : Bool) : ℕ :=
  max (unaryWall G T p m u c) (Finset.univ.sup (unaryPair G T p m u c))

theorem unaryBound_le_k (u : I) (c : Bool) : unaryBound G T p m u c ≤ k := by
  classical
  apply max_le
  · cases p with
    | metric => exact Nat.zero_le _
    | adjacency target =>
      change (if keepWall G T u c then (target c).val - wallOffset G T m u c else 0) ≤ k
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

@[simp] theorem project_extend (y : Coordinates T k) :
    project G T p (extend G T p m y) = y := by
  funext u
  simp [project, extend]

omit [Fintype I] [DecidableEq I] in
private theorem margin_singleton (x : Margins T k) {u : I} (hu : T u) (c : Bool) :
    margin T m x u c = singletonSize T m u := by
  simp [margin, singletonSize, hu]

theorem unaryBound_le_of_feasible {x : Margins T k} (hx : feasible G T p m x)
    (u : Nontrivial T) (c : Bool) : unaryBound G T p m u c ≤ (x u c).val := by
  classical
  apply max_le
  · cases p with
    | metric => exact Nat.zero_le _
    | adjacency target =>
      change (if keepWall G T u c then (target c).val - wallOffset G T m u c else 0) ≤ _
      split
      next hw =>
        have h := hx.2 u c hw
        rw [margin, dite_eq_right u.property] at h
        change (target c).val ≤ (x u c).val + wallOffset G T m u c at h
        omega
      next => exact Nat.zero_le _
  · apply Finset.sup_le
    intro v _
    unfold unaryPair
    split
    next h =>
      obtain ⟨hp, hv, hs⟩ := h
      have hn : ¬far G p u v := fun hf => u.property (hp.2.2 hf).1
      have hpair := hx.1 u v hp
      rw [pairLhs, ite_eq_right hn, hs, margin_singleton T m x hv,
        margin, dite_eq_right u.property] at hpair
      change k ≤ pairOffset G T p m u v + ((x u c).val + singletonSize T m v) at hpair
      omega
    next => exact Nat.zero_le _

private theorem extend_project_le {x : Margins T k} (hx : feasible G T p m x)
    (u : Nontrivial T) (c : Bool) :
    ((extend G T p m (project G T p x) u c).val) ≤ (x u c).val := by
  by_cases h : c = active G T p u
  · rw [h]
    simp [extend, project]
  · simpa [extend, h] using unaryBound_le_of_feasible G T p m hx u c

private theorem unaryBound_le_extend_project {x : Margins T k} (hx : feasible G T p m x)
    (u : Nontrivial T) (c : Bool) :
    unaryBound G T p m u c ≤ (extend G T p m (project G T p x) u c).val := by
  by_cases h : c = active G T p u
  · simpa [extend, project, h] using unaryBound_le_of_feasible G T p m hx u c
  · simp [extend, h]

/-- Once the active coordinates are fixed, any inactive values above the unary bounds work. -/
theorem feasible_of_active_eq_and_unary {x z : Margins T k} (hx : feasible G T p m x)
    (hactive : ∀ (u : Nontrivial T), z u (active G T p u) = x u (active G T p u))
    (hunary : ∀ (u : Nontrivial T) c, unaryBound G T p m u c ≤ (z u c).val) :
    feasible G T p m z := by
  have hsingle (u v : I) (hp : keepPair G T p u v) (hu : ¬ T u) (hv : T v) :
      k ≤ pairLhs G T p m z u v := by
    let c := sign G u v
    have hle : k - (pairOffset G T p m u v + singletonSize T m v) ≤
        unaryBound G T p m u c := by
      have hsup : unaryPair G T p m u c v ≤
          Finset.univ.sup (unaryPair G T p m u c) := Finset.le_sup (Finset.mem_univ v)
      have hmax : Finset.univ.sup (unaryPair G T p m u c) ≤ unaryBound G T p m u c :=
        le_max_right _ _
      have h := hsup.trans hmax
      simpa only [unaryPair, ite_eq_left (show keepPair G T p u v ∧ T v ∧ sign G u v = c from
        ⟨hp, hv, rfl⟩)] using h
    have hz := hle.trans (hunary ⟨u, hu⟩ c)
    have hn : ¬ far G p u v := fun hf => hu (hp.2.2 hf).1
    rw [pairLhs, ite_eq_right hn, margin_singleton T m z hv, margin, dite_eq_right hu]
    change k ≤ pairOffset G T p m u v + ((z ⟨u, hu⟩ c).val + singletonSize T m v)
    omega
  change pairFeasible G T p m z ∧ wallFeasible G T p m z
  constructor
  · intro u v hp
    by_cases hf : far G p u v
    · simpa only [pairLhs, ite_eq_left hf] using hx.1 u v hp
    · by_cases hu : T u <;> by_cases hv : T v
      · simpa only [pairLhs, ite_eq_right hf, margin_singleton T m _ hu,
          margin_singleton T m _ hv] using hx.1 u v hp
      · rw [pairLhs_comm G T p m z u v]
        exact hsingle v u ((keepPair_comm G T p u v).mp hp) hv hu
      · exact hsingle u v hp hu hv
      · rw [pairLhs, ite_eq_right hf, margin, dite_eq_right hu, margin, dite_eq_right hv]
        have hs₁ := active_eq G T p hv hp
        have hs₂ := active_eq G T p hu ((keepPair_comm G T p u v).mp hp)
        rw [← sign_comm G u v] at hs₂
        have hold := hx.1 u v hp
        rw [pairLhs, ite_eq_right hf, margin, dite_eq_right hu, margin, dite_eq_right hv] at hold
        have h₁ := hactive ⟨u, hu⟩
        have h₂ := hactive ⟨v, hv⟩
        change z ⟨u, hu⟩ (active G T p u) = x ⟨u, hu⟩ (active G T p u) at h₁
        change z ⟨v, hv⟩ (active G T p v) = x ⟨v, hv⟩ (active G T p v) at h₂
        rw [hs₁] at h₁
        rw [hs₂] at h₂
        rw [h₁, h₂]
        exact hold
  · cases p with
    | metric => trivial
    | adjacency target =>
      intro u c hw
      by_cases hu : T u
      · simpa only [margin_singleton T m _ hu] using hx.2 u c hw
      · have hz := hunary ⟨u, hu⟩ c
        have hwall : (target c).val - wallOffset G T m u c ≤
            unaryBound G T (.adjacency target) m u c := by
          have hmax : unaryWall G T (.adjacency target) m u c ≤
              unaryBound G T (.adjacency target) m u c := le_max_left _ _
          simpa only [unaryWall, ite_eq_left hw] using hmax
        have hle := hwall.trans hz
        rw [margin, dite_eq_right hu]
        change (target c).val ≤
          (z ⟨u, hu⟩ c).val + wallOffset G T m u c
        omega

theorem extend_project_feasible {x : Margins T k} (hx : feasible G T p m x) :
    feasible G T p m (extend G T p m (project G T p x)) := by
  apply feasible_of_active_eq_and_unary G T p m hx
  · exact congrFun (project_extend G T p m (project G T p x))
  · exact unaryBound_le_extend_project G T p m hx

/-- When every child is singleton, all surviving pair and wall tests still apply. -/
theorem singleton_only_feasible_iff (hT : ∀ u, T u) (x : Margins T k) :
    feasible G T p m x ↔
      (∀ u v, u ≠ v →
        k ≤ pairOffset G T p m u v + (singletonSize T m u + singletonSize T m v)) ∧
      (match p with
       | .adjacency target => ∀ u c,
         (target c).val ≤ singletonSize T m u + wallOffset G T m u c
       | .metric => True) := by
  unfold feasible
  apply and_congr
  · unfold pairFeasible
    have hp (u v : I) : keepPair G T p u v ↔ u ≠ v :=
      ⟨fun h => h.1, fun h => ⟨h, fun w _ => hT w, fun _ => ⟨hT u, hT v⟩⟩⟩
    have hs (u v : I) :
        pairLhs G T p m x u v =
          pairOffset G T p m u v + (singletonSize T m u + singletonSize T m v) := by
      simp [pairLhs, margin_singleton T m x (hT u), margin_singleton T m x (hT v)]
    simp only [hp, hs]
  · cases p with
    | metric => rfl
    | adjacency target =>
      have hw (u : I) (c : Bool) : keepWall G T u c := fun w _ => hT w
      simp [wallFeasible, hw, margin_singleton T m x (hT _)]

section Optimization

variable (cost : Nontrivial T → ℕ → ℕ → ℕ∞)
variable (hcost : ∀ u a a' b b', a ≤ a' → b ≤ b' → cost u a b ≤ cost u a' b')

/-- Finite child entries and singleton bits are charged exactly once. -/
def assignmentCost (x : Margins T k) : ℕ∞ :=
  (∑ u : Singleton T, ((m u).toNat : ℕ∞)) +
    ∑ u : Nontrivial T, cost u (x u true).val (x u false).val

include hcost in
theorem extend_project_cost_le {x : Margins T k} (hx : feasible G T p m x) :
    assignmentCost T m cost (extend G T p m (project G T p x)) ≤ assignmentCost T m cost x := by
  unfold assignmentCost
  apply add_le_add_right
  exact Finset.sum_le_sum fun u _ =>
    hcost u _ _ _ _ (extend_project_le G T p m hx u true) (extend_project_le G T p m hx u false)

include hcost in
theorem budget_iff (B : ℕ) :
    (∃ x, feasible G T p m x ∧ assignmentCost T m cost x ≤ (B : ℕ∞)) ↔
    (∃ y : Coordinates T k,
      feasible G T p m (extend G T p m y) ∧
        assignmentCost T m cost (extend G T p m y) ≤ (B : ℕ∞)) := by
  constructor
  · rintro ⟨x, hx, hB⟩
    exact ⟨project G T p x, extend_project_feasible G T p m hx,
      (extend_project_cost_le G T p m cost hcost hx).trans hB⟩
  · rintro ⟨y, hy, hB⟩
    exact ⟨extend G T p m y, hy, hB⟩

def fullOptimum : ℕ∞ :=
  ⨅ x : {x : Margins T k // feasible G T p m x}, assignmentCost T m cost x.val

def normalizedOptimum : ℕ∞ :=
  ⨅ y : {y : Coordinates T k // feasible G T p m (extend G T p m y)},
    assignmentCost T m cost (extend G T p m y.val)

include hcost in
/-- Equality holds in the extended naturals, including an infeasible optimum. -/
theorem optimum_eq : fullOptimum G T p m cost = normalizedOptimum G T p m cost := by
  unfold fullOptimum normalizedOptimum
  apply le_antisymm
  · apply le_iInf
    intro y
    exact iInf_le (fun x : {x : Margins T k // feasible G T p m x} =>
      assignmentCost T m cost x.val) ⟨extend G T p m y.val, y.property⟩
  · apply le_iInf
    intro x
    let y : {y : Coordinates T k // feasible G T p m (extend G T p m y)} :=
      ⟨project G T p x.val, extend_project_feasible G T p m x.property⟩
    have h := iInf_le (fun y : {y : Coordinates T k // feasible G T p m (extend G T p m y)} =>
      assignmentCost T m cost (extend G T p m y.val)) y
    exact h.trans (extend_project_cost_le G T p m cost hcost x.property)

end Optimization

section Count

/-- Before the feasibility test the enumerator has exactly this many candidates. -/
theorem candidate_count :
    Fintype.card (Mask T × Coordinates T k) =
      2 ^ Fintype.card (Singleton T) *
        (k + 1) ^ (Fintype.card I - Fintype.card (Singleton T)) := by
  simp [Mask, Coordinates, Singleton, Nontrivial, Fintype.card_subtype_compl]

theorem fixed_mask_candidate_count :
    Fintype.card (Coordinates T k) =
      (k + 1) ^ (Fintype.card I - Fintype.card (Singleton T)) := by
  simp [Coordinates, Singleton, Nontrivial, Fintype.card_subtype_compl]

theorem no_nontrivial_candidate_count (k : ℕ) (h : Fintype.card (Singleton T) = Fintype.card I) :
    Fintype.card (Coordinates T k) = 1 := by
  simp [fixed_mask_candidate_count T (k := k), h]

theorem candidate_count_le (hk : 1 ≤ k) :
    Fintype.card (Mask T × Coordinates T k) ≤ (k + 1) ^ Fintype.card I := by
  have ht := Fintype.card_le_of_injective (fun u : Singleton T => u.val) Subtype.val_injective
  rw [candidate_count T]
  calc
    _ ≤ (k + 1) ^ Fintype.card (Singleton T) *
        (k + 1) ^ (Fintype.card I - Fintype.card (Singleton T)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (k + 1) ^ Fintype.card I := by
      rw [← pow_add, Nat.add_sub_of_le ht]

end Count

/-- Monotonicity of the library's Definition 3.1 entry in the two thresholds. -/
theorem adjacencyEntry_mono {W : Type*} [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (k a a' b b' : ℕ) (ha : a ≤ a') (hb : b ≤ b') :
    adjacencyEntry H k a b ≤ adjacencyEntry H k a' b' := by
  apply le_iInf
  intro S
  exact iInf_le (fun S : {S : Finset W // Feasible H k a b S} => (S.val.card : ℕ∞))
    ⟨S.val, S.property.1, fun w => ha.trans (S.property.2.1 w),
      fun w => hb.trans (S.property.2.2 w)⟩

/-- A finite table entry is bounded by the order of its factor, as used in Corollary 5.4. -/
theorem finite_adjacencyEntry_le_order {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k a b : ℕ)
    (h : adjacencyEntry H k a b ≠ ⊤) :
    adjacencyEntry H k a b ≤ (Fintype.card W : ℕ∞) := by
  have hB : adjacencyEntry H k a b ≤ (adjacencyEntry H k a b).toNat :=
    ENat.le_natCast_toNat_self_iff.mpr h
  obtain ⟨S, hS, _⟩ :=
    (adjacencyEntry_le_iff H k a b (adjacencyEntry H k a b).toNat).mp hB
  exact (adjacencyEntry_le_iff H k a b (Fintype.card W)).mpr ⟨S, hS, S.card_le_univ⟩

/-- A nontrivial factor contributes at least the pair threshold. -/
theorem nontrivial_adjacencyEntry_ge_k {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k a b : ℕ) {x y : W} (hxy : x ≠ y) :
    (k : ℕ∞) ≤ adjacencyEntry H k a b := by
  apply le_iInf
  intro S
  exact_mod_cast (S.property.1 x y hxy).trans
    (Finset.card_le_card (Finset.filter_subset _ _))

section SourceInstantiation

variable {V : I → Type*} (H : ∀ i, SimpleGraph (V i))
variable [∀ i, DecidableEq (V i)] [∀ i, DecidableRel (H i).Adj]

omit [Fintype I] in
/-- The adjacency third-vertex test uses the paper's closed pair distinction set. -/
theorem adjacency_third_iff (target : Bool → Fin (k + 1)) {u v w : I} (huv : u ≠ v) :
    third G (.adjacency target) u v w ↔
      w ≠ u ∧ w ≠ v ∧
        w ∈ ({u, v} : Set I) ∪ (G.neighborSet u ∆ G.neighborSet v) := by
  have h := mem_distinguishers_iff G (S := {w}) (z := w) huv
  simp only [distinguishers, Finset.mem_filter, Finset.mem_singleton, true_and] at h
  exact and_congr_right fun _ => and_congr_right fun _ => h

omit [Fintype I] in
/-- The metric third-vertex test uses shortest-path distances in the quotient. -/
theorem metric_third_iff (k : ℕ) (u v w : I) :
    third G (.metric : Program k) u v w ↔
      w ≠ u ∧ w ≠ v ∧ G.dist u w ≠ G.dist v w := by
  simp only [third, quotientDistance]
  rw [G.dist_comm (u := w) (v := u), G.dist_comm (u := w) (v := v)]

omit [Fintype I] [DecidableEq I] [DecidableRel G.Adj] in
/-- The wall sets are the complement of the closed neighborhood and the open neighborhood. -/
theorem wallMember_iff (u w : I) :
    (wallMember G u true w ↔ w ∉ G.neighborSet u ∪ {u}) ∧
      (wallMember G u false w ↔ w ∈ G.neighborSet u) := by
  simp [wallMember, SimpleGraph.neighborSet]

/-- The two programs use the same Definition 3.1 child table. -/
def childCost : Nontrivial T → ℕ → ℕ → ℕ∞ :=
  fun u a b => adjacencyEntry (H u) k a b

theorem adjacency_budget_iff (target : Bool → Fin (k + 1)) (B : ℕ) :
    (∃ x, feasible G T (.adjacency target) m x ∧
      assignmentCost T m (childCost T H (k := k)) x ≤ (B : ℕ∞)) ↔
    (∃ y : Coordinates T k, feasible G T (.adjacency target) m
      (extend G T (.adjacency target) m y) ∧
      assignmentCost T m (childCost T H (k := k)) (extend G T (.adjacency target) m y) ≤
        (B : ℕ∞)) :=
  budget_iff G T (.adjacency target) m _
    (fun u a a' b b' => adjacencyEntry_mono (H u) k a a' b b') B

theorem adjacency_optimum_eq (target : Bool → Fin (k + 1)) :
    fullOptimum G T (.adjacency target) m (childCost T H (k := k)) =
      normalizedOptimum G T (.adjacency target) m (childCost T H (k := k)) :=
  optimum_eq G T (.adjacency target) m _
    (fun u a a' b b' => adjacencyEntry_mono (H u) k a a' b b')

/-- The metric endpoint term as written in Theorem 5.3(a). -/
def metricEndpoint (x : Margins T k) (u v : I) : ℕ :=
  if G.dist u v = 1 then margin T m x u true + margin T m x v true
  else if G.dist u v = 2 then margin T m x u false + margin T m x v false
  else singletonSize T m u + singletonSize T m v

theorem metric_pairLhs_eq (hc : G.Connected) (x : Margins T k) {u v : I} (huv : u ≠ v) :
    pairLhs G T (.metric : Program k) m x u v =
      pairOffset G T (.metric : Program k) m u v + metricEndpoint G T m x u v := by
  by_cases hf : 3 ≤ G.dist u v
  · have h₁ : G.dist u v ≠ 1 := by omega
    have h₂ : G.dist u v ≠ 2 := by omega
    simp [pairLhs, far, hf, metricEndpoint, h₁, h₂]
  · have hs := metric_distance_cases G (k := k) hc huv hf
    unfold pairLhs metricEndpoint
    rw [ite_eq_right (show ¬ far G (.metric : Program k) u v from hf)]
    cases h : sign G u v
    · have h₂ := hs.2.mp h
      rw [h₂]
      simp
    · have h₁ := hs.1.mp h
      rw [h₁]
      simp

/-- The metric program written with the source's distance-one, two and distant cases. -/
def metricFeasible (x : Margins T k) : Prop :=
  ∀ u v, keepPair G T (.metric : Program k) u v →
    k ≤ pairOffset G T (.metric : Program k) m u v + metricEndpoint G T m x u v

theorem metric_feasible_iff (hc : G.Connected) (x : Margins T k) :
    feasible G T (.metric : Program k) m x ↔ metricFeasible G T m x := by
  change (pairFeasible G T (.metric : Program k) m x ∧ True) ↔ _
  rw [and_true]
  constructor <;> intro h u v hp
  · rw [← metric_pairLhs_eq G T m hc x hp.1]
    exact h u v hp
  · rw [metric_pairLhs_eq G T m hc x hp.1]
    exact h u v hp

theorem metric_budget_iff (hc : G.Connected) (B : ℕ) :
    (∃ x : Margins T k, metricFeasible G T m x ∧
      assignmentCost T m (childCost T H (k := k)) x ≤ (B : ℕ∞)) ↔
    (∃ y : Coordinates T k, metricFeasible G T m (extend G T (.metric : Program k) m y) ∧
      assignmentCost T m (childCost T H (k := k)) (extend G T (.metric : Program k) m y) ≤
        (B : ℕ∞)) := by
  simpa only [metric_feasible_iff G T m hc] using
    (budget_iff G T (.metric : Program k) m (childCost T H (k := k))
      (fun u a a' b b' => adjacencyEntry_mono (H u) k a a' b b') B)

/-- Equality for the literal metric inequalities, including infinite values. -/
theorem metric_optimum_eq (hc : G.Connected) :
    (⨅ x : {x : Margins T k // metricFeasible G T m x},
      assignmentCost T m (childCost T H (k := k)) x.val) =
    (⨅ y : {y : Coordinates T k // metricFeasible G T m (extend G T (.metric : Program k) m y)},
      assignmentCost T m (childCost T H (k := k)) (extend G T (.metric : Program k) m y.val)) := by
  simpa only [fullOptimum, normalizedOptimum, iInf_subtype, metric_feasible_iff G T m hc] using
    (optimum_eq G T (.metric : Program k) m (childCost T H (k := k))
      (fun u a a' b b' => adjacencyEntry_mono (H u) k a a' b b'))


end SourceInstantiation

end

end D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression
