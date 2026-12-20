/- GID: D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.claim; result=D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.result; claim=D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.claim
   digest: A depth-two modal formula has recursive probability one and diagonal tree limit zero. -/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Set.PowersetCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Bases

/-! A depth-two counting formula separates the recursive and equal-branching limits. -/

namespace D5.S3.Combinatorics.Graph.DirectedTrees.GhoshSchwarzentruberConjecture38Refutation

section

open Filter Set
open scoped Topology

namespace Ghosh38

private noncomputable def tieMass (m : ℕ) : ℝ := (m.centralBinom : ℝ) / 4 ^ m

private theorem tieMass_pos (m : ℕ) : 0 < tieMass m :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos m) (by positivity)

private theorem tieMass_le_one (m : ℕ) : tieMass m ≤ 1 := by
  apply (div_le_one (by positivity)).2
  exact_mod_cast Nat.centralBinom_le_four_pow m

private theorem tieMass_succ (n : ℕ) :
    tieMass (n + 1) = tieMass n * ((2 * (n : ℝ) + 1) / (2 * n + 2)) := by
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold tieMass
  rw [pow_succ]
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hd : 0 < (2 * (n : ℝ) + 2) := by positivity
  have hp : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  linear_combination 2 * h

private theorem step_square_upper (x : ℝ) (hx : 0 ≤ x) :
    (2 * x + 3) * ((2 * x + 1) / (2 * x + 2)) ^ 2 ≤ 2 * x + 1 := by
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

private theorem step_square_lower (x : ℝ) (hx : 0 ≤ x) :
    x ≤ (x + 1) * ((2 * x + 1) / (2 * x + 2)) ^ 2 := by
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith

private theorem tieMass_square_upper (n : ℕ) : (2 * (n : ℝ) + 1) * tieMass n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [tieMass]
  | succ n ih =>
    rw [tieMass_succ, mul_pow, Nat.cast_succ]
    calc
      _ = ((2 * (n : ℝ) + 3) * ((2 * (n : ℝ) + 1) / (2 * n + 2)) ^ 2) *
          tieMass n ^ 2 := by ring
      _ ≤ (2 * (n : ℝ) + 1) * tieMass n ^ 2 :=
        mul_le_mul_of_nonneg_right (step_square_upper _ (Nat.cast_nonneg n)) (sq_nonneg _)
      _ ≤ 1 := ih

private theorem tieMass_square_lower (n : ℕ) (hn : 0 < n) : 1 / 4 ≤ (n : ℝ) * tieMass n ^ 2 := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero => norm_num [tieMass, Nat.centralBinom, Nat.choose]
    | succ n ih =>
      rw [tieMass_succ (n + 1), mul_pow, Nat.cast_succ]
      calc
        _ = (((n + 1 : ℕ) : ℝ) + 1) *
            (((2 * ((n + 1 : ℕ) : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 2)) ^ 2) *
            tieMass (n + 1) ^ 2 := by ring
        _ ≥ ((n + 1 : ℕ) : ℝ) * tieMass (n + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (step_square_lower _ (Nat.cast_nonneg _)) (sq_nonneg _)
        _ ≥ 1 / 4 := ih

private theorem tendsto_tieMass : Tendsto tieMass atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  have hnReal : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlarge : 1 < (2 * (n : ℝ) + 1) * ε ^ 2 := by
    have h := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hN.trans_le hnReal)
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sq_nonneg ε)]
  rw [Real.dist_eq, sub_zero, abs_of_pos (tieMass_pos n)]
  by_contra! h
  have hs := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hε.le (tieMass_pos n).le).2 h)
    (show 0 ≤ 2 * (n : ℝ) + 1 by positivity)
  linarith [tieMass_square_upper n]

private theorem tendsto_mul_tieMass : Tendsto (fun n : ℕ => (n : ℝ) * tieMass n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (max b 0) ^ 2)
  refine eventually_atTop.2 ⟨max N 1, fun n hn => ?_⟩
  have hnReal : (N : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left N 1) hn)
  have hnPos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have hnPosReal : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have hsq := mul_le_mul_of_nonneg_left (tieMass_square_lower n hnPos) hnPosReal.le
  have hcompare : (max b 0) ^ 2 ≤ ((n : ℝ) * tieMass n) ^ 2 := by
    nlinarith only [hsq, hN.trans_le hnReal]
  exact (le_max_left b 0).trans
    ((sq_le_sq₀ (le_max_right b 0) (mul_nonneg hnPosReal.le (tieMass_pos n).le)).mp hcompare)

private noncomputable def rootMass (r m : ℕ) : ℝ := (1 - tieMass m) ^ r

private theorem diagonal_le_exp (n : ℕ) : rootMass n n ≤ Real.exp (-((n : ℝ) * tieMass n)) := by
  unfold rootMass
  rw [← mul_neg, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (tieMass_le_one n))
  simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-tieMass n)

private theorem tendsto_diagonal : Tendsto (fun n => rootMass n n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_mul_tieMass))
    (fun n => pow_nonneg (sub_nonneg.mpr (tieMass_le_one n)) _) diagonal_le_exp

end Ghosh38

end

section

open Finset

namespace Ghosh38

/-- The proportion of equally weighted outcomes satisfying an event. -/
noncomputable def proportion {Ω : Type} [Fintype Ω] (event : Ω → Prop) : ℝ := by
  exact (Nat.card {ω // event ω} : ℝ) / Fintype.card Ω

/-- An event has the same proportion under an equivalence of finite sample spaces. -/
theorem proportion_congr {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') {event : Ω → Prop} {event' : Ω' → Prop}
    (he : ∀ ω, event ω ↔ event' (e ω)) : proportion event = proportion event' := by
  simp only [proportion, Nat.card_congr (e.subtypeEquiv he), Fintype.card_congr e]

private abbrev LeafBlock (m : ℕ) := Finset (Fin m) × Finset (Fin m)

private def Ties {m : ℕ} (b : LeafBlock m) : Prop := b.1.card = b.2.card

private instance (m : ℕ) : DecidablePred (@Ties m) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

/-- Combine the p-labels and the complemented q-labels on disjoint copies of the leaves. -/
private def tieEquiv (m : ℕ) :
    {b : LeafBlock m // Ties b} ≃ Set.powersetCard (Fin m ⊕ Fin m) m where
  toFun b := ⟨b.val.1.disjSum b.val.2ᶜ, by
    rw [Set.powersetCard.mem_iff, card_disjSum]
    have h := card_add_card_compl b.val.2
    rw [Fintype.card_fin] at h
    have ht : b.val.1.card = b.val.2.card := b.property
    omega⟩
  invFun s := ⟨(s.val.toLeft, s.val.toRightᶜ), by
    have h := card_add_card_compl s.val.toRight
    rw [Fintype.card_fin] at h
    have hs := Set.powersetCard.card_eq s
    rw [← toLeft_disjSum_toRight (u := s.val), card_disjSum] at hs
    exact show s.val.toLeft.card = s.val.toRightᶜ.card by omega⟩
  left_inv b := Subtype.ext (by simp)
  right_inv s := Subtype.ext (by simp [toLeft_disjSum_toRight])

private theorem card_ties (m : ℕ) :
    Fintype.card {b : LeafBlock m // Ties b} = m.centralBinom := by
  classical
  rw [Fintype.card_congr (tieEquiv m)]
  simp [Set.powersetCard.coe_finset,
    Nat.centralBinom, two_mul]

private theorem card_leafBlock (m : ℕ) : Fintype.card (LeafBlock m) = 4 ^ m := by
  simp only [LeafBlock, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  rw [← mul_pow]
  rfl

/-- The two-atom alphabet of the counting-modal grammar. -/
abbrev Atom := Bool

/-- A level at the root, an indexed child level, and an indexed leaf block at every child. -/
private abbrev Vertex (r m : ℕ) := Unit ⊕ (Fin r ⊕ (Fin r × Fin m))

private def root {r m : ℕ} : Vertex r m := .inl ()

private def child {r m : ℕ} (i : Fin r) : Vertex r m := .inr (.inl i)

private def leaf {r m : ℕ} (i : Fin r) (j : Fin m) : Vertex r m := .inr (.inr (i, j))

private def successors {r m : ℕ} : Vertex r m → Finset (Vertex r m)
  | .inl _ => univ.map ⟨child, fun _ _ h => by simpa [child] using h⟩
  | .inr (.inl i) => univ.map ⟨leaf i, fun _ _ h => by simpa [leaf] using h⟩
  | .inr (.inr _) => ∅

/-- The uniform sample assigns one independent Boolean coordinate to each vertex and atom. -/
private abbrev Labels (r m : ℕ) := Vertex r m → Atom → Bool

private abbrev UpperLabels (r : ℕ) := (Unit ⊕ Fin r) → Atom → Bool

private def pairOfSubsets (m : ℕ) : (Fin m → Atom → Bool) ≃ LeafBlock m where
  toFun v := (univ.filter (fun j => v j false = true), univ.filter (fun j => v j true = true))
  invFun b j a := if a then decide (j ∈ b.2) else decide (j ∈ b.1)
  left_inv v := by
    funext j a
    have bit (c : Atom) : decide (j ∈ univ.filter (fun j => v j c = true)) = v j c := by
      rw [Bool.decide_congr (by simp : j ∈ univ.filter (fun j => v j c = true) ↔ v j c = true)]
      cases v j c <;> rfl
    cases a
    · exact bit false
    · exact bit true
  right_inv b := by
    apply Prod.ext <;> ext j <;> simp

/-- The two finite atom subsets at a child, obtained from the two coordinates at each leaf. -/
private def block {r m : ℕ} (v : Labels r m) (i : Fin r) : LeafBlock m :=
  pairOfSubsets m (fun j => v (leaf i j))

/-- This is a bijection of the full sample, including all the unused nonleaf bits. -/
private def labelEquiv (r m : ℕ) : Labels r m ≃ UpperLabels r × (Fin r → LeafBlock m) where
  toFun v :=
    (fun x => match x with
      | .inl _ => v root
      | .inr i => v (child i), block v)
  invFun v w a :=
    match w with
    | .inl _ => v.1 (.inl ()) a
    | .inr (.inl i) => v.1 (.inr i) a
    | .inr (.inr (i, j)) => (pairOfSubsets m).symm (v.2 i) j a
  left_inv v := by
    funext w a
    rcases w with (_ | i | ⟨i, j⟩)
    · cases ‹Unit›; rfl
    · rfl
    · exact congrFun (congrFun ((pairOfSubsets m).symm_apply_apply (fun j => v (leaf i j))) j) a
  right_inv v := by
    apply Prod.ext
    · funext w a
      rcases w with (_ | i)
      · cases ‹Unit›; rfl
      · rfl
    · funext i
      exact (pairOfSubsets m).apply_symm_apply (v.2 i)

private def NoTies {r m : ℕ} (v : Labels r m) : Prop := ∀ i, ¬ Ties (block v i)

private def noTiesProductEquiv (r m : ℕ) :
    {v : UpperLabels r × (Fin r → LeafBlock m) // ∀ i, ¬ Ties (v.2 i)} ≃
      UpperLabels r × (Fin r → {b : LeafBlock m // ¬ Ties b}) where
  toFun v := (v.val.1, fun i => ⟨v.val.2 i, v.property i⟩)
  invFun v := ⟨(v.1, fun i => (v.2 i).val), fun i => (v.2 i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem proportion_noTies (r m : ℕ) : proportion (@NoTies r m) = rootMass r m := by
  classical
  rw [proportion_congr (labelEquiv r m) (event' := fun v => ∀ i, ¬ Ties (v.2 i))
    (event := @NoTies r m) (fun _ => Iff.rfl)]
  rw [proportion, Nat.card_congr (noTiesProductEquiv r m), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_subtype_compl,
    card_ties, Fintype.card_finset, Fintype.card_fin]
  rw [← mul_pow]
  change (↑(Fintype.card (UpperLabels r) * (4 ^ m - m.centralBinom) ^ r) : ℝ) /
    ↑(Fintype.card (UpperLabels r) * (4 ^ m) ^ r) = rootMass r m
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hu : (Fintype.card (UpperLabels r) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_left _ _ hu, ← div_pow, Nat.cast_sub (Nat.centralBinom_le_four_pow m)]
  rw [rootMass, tieMass, one_sub_div (by positivity), Nat.cast_pow, Nat.cast_ofNat]

end Ghosh38

end

section

open Filter Finset
open scoped Topology

namespace Ghosh38

mutual
  /-- Counting-modal formulas on the two-atom alphabet. -/
  inductive Formula where
    | atom (p : Atom)
    | neg (f : Formula)
    | or (f g : Formula)
    | nonneg (e : Expr)
  /-- Integer-valued expressions in the counting-modal grammar. -/
  inductive Expr where
    | const (c : ℤ)
    | indicator (f : Formula)
    | count (f : Formula)
    | add (e₁ e₂ : Expr)
    | scale (c : ℤ) (e : Expr)
end

mutual
  private def Formula.depth : Formula → ℕ
    | .atom _ => 0
    | .neg f => f.depth
    | .or f g => max f.depth g.depth
    | .nonneg e => e.depth
  private def Expr.depth : Expr → ℕ
    | .const _ => 0
    | .indicator f => f.depth
    | .count f => f.depth + 1
    | .add e₁ e₂ => max e₁.depth e₂.depth
    | .scale _ e => e.depth
end

mutual
  private def Formula.direct : Formula → Set Formula
    | .atom _ => ∅
    | .neg f => f.direct
    | .or f g => f.direct ∪ g.direct
    | .nonneg e => e.direct
  private def Expr.direct : Expr → Set Formula
    | .const _ => ∅
    | .indicator f => f.direct
    | .count f => {f}
    | .add e₁ e₂ => e₁.direct ∪ e₂.direct
    | .scale _ e => e.direct
end

mutual
  private def Formula.atoms : Formula → Set Atom
    | .atom a => {a}
    | .neg f => f.atoms
    | .or f g => f.atoms ∪ g.atoms
    | .nonneg e => e.atoms
  private def Expr.atoms : Expr → Set Atom
    | .const _ => ∅
    | .indicator f => f.atoms
    | .count f => f.atoms
    | .add e₁ e₂ => e₁.atoms ∪ e₂.atoms
    | .scale _ e => e.atoms
end

mutual
  /-- Evaluate a formula using the indicated valuations and immediate successors. -/
  def Formula.eval {V : Type} (succ : V → Finset V) (v : V → Atom → Bool) :
      Formula → V → Bool
    | .atom a, w => v w a
    | .neg f, w => !(f.eval succ v w)
    | .or f g, w => f.eval succ v w || g.eval succ v w
    | .nonneg e, w => decide (0 ≤ e.eval succ v w)
  /-- Evaluate an integer expression, counting only the indicated immediate successors. -/
  def Expr.eval {V : Type} (succ : V → Finset V) (v : V → Atom → Bool) :
      Expr → V → ℤ
    | .const c, _ => c
    | .indicator f, w => if f.eval succ v w then 1 else 0
    | .count f, w => ((succ w).filter fun t => f.eval succ v t = true).card
    | .add e₁ e₂, w => e₁.eval succ v w + e₂.eval succ v w
    | .scale c e, w => c * e.eval succ v w
end

private def p : Formula := .atom false
private def q : Formula := .atom true
private def difference : Expr := .add (.count p) (.scale (-1) (.count q))
private def ψ : Formula :=
  .neg (.or (.neg (.nonneg difference)) (.neg (.nonneg (.scale (-1) difference))))
private def φ : Formula := .nonneg (.scale (-1) (.count ψ))

private theorem witness_atoms : ψ.atoms = Set.univ ∧ φ.atoms = Set.univ := by
  constructor
  · ext a
    cases a <;> simp [ψ, p, q, difference, Formula.atoms, Expr.atoms]
  · ext a
    cases a <;> simp [φ, ψ, p, q, difference, Formula.atoms, Expr.atoms]

private theorem eval_ψ {V : Type} (succ : V → Finset V) (v : V → Atom → Bool) (w : V) :
    ψ.eval succ v w = true ↔
      ((succ w).filter (fun j => v j false = true)).card =
        ((succ w).filter (fun j => v j true = true)).card := by
  let a := ((succ w).filter (fun j => v j false = true)).card
  let b := ((succ w).filter (fun j => v j true = true)).card
  let d : ℤ := (a : ℤ) + (-1) * (b : ℤ)
  change (!( (!decide (0 ≤ d)) || (!decide (0 ≤ (-1 : ℤ) * d)))) = true ↔ a = b
  simp
  dsimp only [d]
  omega

private theorem eval_φ {V : Type} (succ : V → Finset V) (v : V → Atom → Bool) (w : V) :
    φ.eval succ v w = true ↔ ∀ i ∈ succ w, ψ.eval succ v i ≠ true := by
  let hits := (succ w).filter (fun t => ψ.eval succ v t = true)
  change decide (0 ≤ (-1 : ℤ) * (hits.card : ℤ)) = true ↔
    ∀ i ∈ succ w, ψ.eval succ v i ≠ true
  rw [decide_eq_true_eq]
  have hz : 0 ≤ (-1 : ℤ) * (hits.card : ℤ) ↔ hits.card = 0 := by omega
  rw [hz, card_eq_zero]
  exact filter_eq_empty_iff

private theorem eval_ψ_at_child {r m : ℕ} (v : Labels r m) (i : Fin r) :
    ψ.eval successors v (child i) = true ↔ Ties (block v i) := by
  rw [eval_ψ]
  change (((Finset.univ : Finset (Fin m)).map _).filter _).card =
    (((Finset.univ : Finset (Fin m)).map _).filter _).card ↔ Ties (block v i)
  rw [filter_map, filter_map, card_map, card_map]
  rfl

private abbrev Direct (f : Formula) := {g : Formula // g ∈ f.direct}

private def directIndex : Direct φ := ⟨ψ, Set.mem_singleton ψ⟩

private theorem directIndex_unique (g : Direct φ) : g = directIndex := by
  apply Subtype.ext
  rcases g with ⟨g, hg⟩
  change g ∈ ({ψ} : Set Formula) at hg
  exact Set.mem_singleton_iff.mp hg

/-- The star outcomes after marginalizing the root valuation. -/
private abbrev DirectTruth (r : ℕ) := Fin r → Direct φ → Bool

private def directTruthEquiv (r : ℕ) : DirectTruth r ≃ (Fin r → Bool) where
  toFun t i := t i directIndex
  invFun b i _ := b i
  left_inv t := by
    funext i g
    rw [directIndex_unique g]
  right_inv _ := rfl

private noncomputable instance (r : ℕ) : Fintype (DirectTruth r) :=
  Fintype.ofEquiv _ (directTruthEquiv r).symm

/-- The count substituted for the single outermost count in Definition 13. -/
private def directCount {r : ℕ} (t : DirectTruth r) : ℕ :=
  (univ.filter (fun i => t i directIndex = true)).card

/-- Local consistency of `φ = (-1) × #ψ ≥ 0` for any root valuation. -/
private def rootConsistent {r : ℕ} (t : DirectTruth r) : Prop :=
  0 ≤ (-1 : ℤ) * (directCount t : ℤ)

private theorem rootConsistent_iff {r : ℕ} (t : DirectTruth r) :
    rootConsistent t ↔ directTruthEquiv r t = fun _ => false := by
  have hz : rootConsistent t ↔ directCount t = 0 := by
    unfold rootConsistent
    omega
  rw [hz, directCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    have hi := h (mem_univ i)
    simpa [directTruthEquiv] using hi
  · intro h i _
    have hi := congrFun h i
    simpa [directTruthEquiv, hi]

private theorem rootConsistent_of_labels {r m : ℕ} (v : Labels r m) :
    rootConsistent (fun i g => g.val.eval successors v (child i)) ↔
      φ.eval successors v root = true := by
  rw [rootConsistent_iff, eval_φ]
  change (_ = fun _ => false) ↔
    ∀ i ∈ (Finset.univ : Finset (Fin r)).map _, ψ.eval successors v i ≠ true
  rw [Finset.forall_mem_map]
  constructor
  · intro h i _
    change ψ.eval successors v (child i) ≠ true
    have hi : ψ.eval successors v (child i) = false := congrFun h i
    exact hi ▸ Bool.false_ne_true
  · intro h
    funext i
    have hi : ψ.eval successors v (child i) ≠ true := h i (mem_univ i)
    simpa [directTruthEquiv, directIndex] using hi

private theorem eval_φ_at_root {r m : ℕ} (v : Labels r m) :
    φ.eval successors v root = true ↔ NoTies v := by
  rw [← rootConsistent_of_labels, rootConsistent_iff]
  constructor
  · intro h i ht
    have hi : ψ.eval successors v (child i) = false := congrFun h i
    exact Bool.false_ne_true (hi.symm.trans ((eval_ψ_at_child v i).mpr ht))
  · intro h
    funext i
    have hi : ψ.eval successors v (child i) ≠ true :=
      fun ht => h i ((eval_ψ_at_child v i).mp ht)
    simpa [directTruthEquiv, directIndex] using hi

private def depthOneSuccessors (m : ℕ) : Unit ⊕ Fin m → Finset (Unit ⊕ Fin m)
  | .inl _ => univ.map Function.Embedding.inr
  | .inr _ => ∅

/-- The depth-one finite probability, including the free labels of its root. -/
private noncomputable def depthOneValue (m : ℕ) : ℝ :=
  proportion (fun v : UpperLabels m => ψ.eval (depthOneSuccessors m) v (.inl ()) = true)

private theorem depthOneValue_eq (m : ℕ) : depthOneValue m = tieMass m := by
  classical
  let e := (Equiv.sumArrowEquivProdArrow Unit (Fin m) (Atom → Bool)).trans
    (Equiv.prodCongr (Equiv.refl (Unit → Atom → Bool)) (pairOfSubsets m))
  have h (v : UpperLabels m) : ψ.eval (depthOneSuccessors m) v (.inl ()) = true ↔ Ties (e v).2 := by
    rw [eval_ψ]
    change (((Finset.univ : Finset (Fin m)).map Function.Embedding.inr).filter _).card =
      (((Finset.univ : Finset (Fin m)).map Function.Embedding.inr).filter _).card ↔ Ties (e v).2
    rw [filter_map, filter_map, card_map, card_map]
    rfl
  let eventEquiv : {v : (Unit → Atom → Bool) × LeafBlock m // Ties v.2} ≃
      (Unit → Atom → Bool) × {b : LeafBlock m // Ties b} :=
    { toFun := fun v => (v.val.1, ⟨v.val.2, v.property⟩)
      invFun := fun v => ⟨(v.1, v.2.val), v.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold depthOneValue
  rw [proportion_congr e (event := fun v => ψ.eval (depthOneSuccessors m) v (.inl ()) = true)
    (event' := fun v => Ties v.2) h,
    proportion, Nat.card_congr eventEquiv, Nat.card_eq_fintype_card]
  rw [Fintype.card_prod, Fintype.card_prod, card_ties, card_leafBlock, Nat.cast_mul, Nat.cast_mul]
  have hcard : (Fintype.card (Unit → Atom → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_left _ _ hcard, tieMass, Nat.cast_pow, Nat.cast_ofNat]

/-- Exact probability of the registered formula on the depth-two tree. -/
private noncomputable def finiteValue (r m : ℕ) : ℝ :=
  proportion (fun v : Labels r m => φ.eval successors v root = true)

private theorem finiteValue_eq (r m : ℕ) : finiteValue r m = rootMass r m := by
  unfold finiteValue
  rw [proportion_congr (Equiv.refl (Labels r m)) (event := fun v => φ.eval successors v root = true)
    (event' := NoTies) eval_φ_at_root, proportion_noTies]

/-- A law on the indexed truth values for the single direct subformula ψ. -/
private structure StarLaw (r : ℕ) where
  weight : (Fin r → Bool) → ℝ
  nonneg : ∀ b, 0 ≤ weight b
  total : ∑ b, weight b = 1

private noncomputable def StarLaw.marginal {r : ℕ} (D : StarLaw r) (i : Fin r) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => b i = true), D.weight b

private noncomputable def StarLaw.noOccurrence {r : ℕ} (D : StarLaw r) : ℝ :=
  D.weight (fun _ => false)

private noncomputable def StarLaw.someOccurrence {r : ℕ} (D : StarLaw r) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => ∃ i, b i = true), D.weight b

private theorem no_hit_iff_all_false {r : ℕ} (b : Fin r → Bool) :
    (¬ ∃ i, b i = true) ↔ b = fun _ => false := by
  constructor
  · intro h
    funext i
    have hi : b i ≠ true := fun he => h ⟨i, he⟩
    simpa using hi
  · rintro rfl
    simp

private theorem StarLaw.someOccurrence_add_noOccurrence {r : ℕ} (D : StarLaw r) :
    D.someOccurrence + D.noOccurrence = 1 := by
  classical
  have hc : (Finset.univ.filter (fun b : Fin r → Bool => ¬ ∃ i, b i = true)) =
      {fun _ => false} := by
    ext b
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact (and_iff_right (mem_univ b)).trans (no_hit_iff_all_false b)
  calc
    D.someOccurrence + D.noOccurrence =
        (∑ b ∈ Finset.univ.filter (fun b => ∃ i, b i = true), D.weight b) +
        ∑ b ∈ Finset.univ.filter (fun b => ¬ ∃ i, b i = true), D.weight b := by
      rw [hc, Finset.sum_singleton]
      rfl
    _ = ∑ b, D.weight b := Finset.sum_filter_add_sum_filter_not _ _ _
    _ = 1 := D.total

private theorem StarLaw.noOccurrence_of_someOccurrence_zero {r : ℕ} (D : StarLaw r)
    (h : D.someOccurrence = 0) : D.noOccurrence = 1 := by
  simpa [h] using D.someOccurrence_add_noOccurrence

private theorem StarLaw.noOccurrence_eq_one {r : ℕ} (D : StarLaw r)
    (h : ∀ i, D.marginal i = 0) : D.noOccurrence = 1 := by
  classical
  have hz (b : Fin r → Bool) (hb : b ≠ fun _ => false) : D.weight b = 0 := by
    have hex : ∃ i, b i = true := by
      by_contra hn
      exact hb ((no_hit_iff_all_false b).mp hn)
    obtain ⟨i, hi⟩ := hex
    have hbound : D.weight b ≤ D.marginal i :=
      single_le_sum (f := D.weight) (fun c _ => D.nonneg c) (by simp [hi])
    exact le_antisymm (h i ▸ hbound) (D.nonneg b)
  rw [← D.total, StarLaw.noOccurrence]
  symm
  exact Finset.sum_eq_single (fun _ => false) (fun b _ hb => hz b hb) (by simp)

private theorem depthOneValue_limit : Tendsto depthOneValue atTop (𝓝 0) :=
  tendsto_tieMass.congr (fun m => (depthOneValue_eq m).symm)

private theorem finiteValue_diagonal : Tendsto (fun n => finiteValue n n) atTop (𝓝 0) := by
  simpa only [finiteValue_eq] using tendsto_diagonal

private theorem one_not_adherent :
    ∃ N : ℕ, ∀ n ≥ max 1 N, ¬ |finiteValue n n - 1| < (1 / 2 : ℝ) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp finiteValue_diagonal (1 / 2) (by norm_num)
  refine ⟨N, fun n hn h => ?_⟩
  have hsmall : |finiteValue n n| < (1 / 2 : ℝ) := by
    simpa only [Real.dist_eq, sub_zero] using hN n ((le_max_right 1 N).trans hn)
  linarith [(abs_lt.mp hsmall).2, (abs_lt.mp h).1]

/-- The all-formula adherence assertion, parameterized by the paper's two sequences. -/
private def Conjecture38 (μT : Formula → ℕ → ℝ) (L : Formula → ℝ) : Prop :=
  ∀ f ε, 0 < ε → ∀ N : ℕ, ∃ n ≥ max 1 N, |μT f n - L f| < ε

end Ghosh38

end

section

open Filter Finset
open scoped Topology

namespace Ghosh38.Source

/-- The two-atom instance of the grammar in §3.2, through modal depth two. -/
private abbrev Fragment := {f : Formula // f.depth ≤ 2}

private def innerFormula : Fragment := ⟨ψ, by decide⟩
private def outerFormula : Fragment := ⟨φ, by decide⟩

private abbrev Valuation (A : Type) := A → Bool

/-- A root valuation and the tuple of leaf valuations indexed by child position. -/
private abbrev OneTree (A : Type) (m : ℕ) := Valuation A × (Fin m → Valuation A)

/-- A root valuation and one separately labelled subtree for each child position. -/
private abbrev TwoTree (A : Type) (r m : ℕ) := Valuation A × (Fin r → OneTree A m)

private def oneTreeEquiv (A : Type) (m : ℕ) :
    OneTree A m ≃ ((Unit ⊕ Fin m) → Valuation A) where
  toFun t := Sum.elim (fun _ => t.1) t.2
  invFun v := (v (.inl ()), fun j => v (.inr j))
  left_inv _ := rfl
  right_inv v := by
    funext w
    rcases w with (⟨⟩ | j) <;> rfl

private def twoTreeEquiv (A : Type) (r m : ℕ) : TwoTree A r m ≃ (Vertex r m → Valuation A) where
  toFun t
    | .inl _ => t.1
    | .inr (.inl i) => (t.2 i).1
    | .inr (.inr (i, j)) => (t.2 i).2 j
  invFun v := (v root, fun i => (v (child i), fun j => v (leaf i j)))
  left_inv _ := rfl
  right_inv v := by
    funext w
    rcases w with (⟨⟩ | i | ⟨i, j⟩) <;> rfl

open scoped Classical in
/-- The sample has coordinates only for the atoms occurring in the formula. -/
private noncomputable def extendAtoms {f : Formula} (v : Valuation f.atoms) : Valuation Atom :=
  fun a => if h : a ∈ f.atoms then v ⟨a, h⟩ else false

private def atomsEquiv {f : Formula} (h : f.atoms = Set.univ) : Atom ≃ f.atoms where
  toFun a := ⟨a, h ▸ Set.mem_univ a⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem extendAtoms_eq {f : Formula} (h : f.atoms = Set.univ) (v : Valuation f.atoms) :
    extendAtoms v = (Equiv.arrowCongr (atomsEquiv h).symm (Equiv.refl Bool)) v := by
  funext a
  have ha : a ∈ f.atoms := by rw [h]; trivial
  simp [extendAtoms, ha, Equiv.arrowCongr, atomsEquiv]

private noncomputable def oneTreeValue (f : Formula) (m : ℕ) : ℝ := by
  classical
  letI := Fintype.ofFinite ↥f.atoms
  exact proportion (fun t : OneTree f.atoms m =>
    f.eval (depthOneSuccessors m) (fun w => extendAtoms (oneTreeEquiv _ m t w)) (.inl ()) = true)

private noncomputable def twoTreeValue (f : Formula) (r m : ℕ) : ℝ := by
  classical
  letI := Fintype.ofFinite ↥f.atoms
  exact proportion (fun t : TwoTree f.atoms r m =>
    f.eval successors (fun w => extendAtoms (twoTreeEquiv _ r m t w)) root = true)

/-- The ratio in §4.2, with the tree truncated at the formula's modal depth. -/
private noncomputable def finiteTreeValue (f : Fragment) (n : ℕ) : ℝ := by
  classical
  letI := Fintype.ofFinite ↥f.val.atoms
  exact match f.val.depth with
    | 0 => proportion (fun v : Valuation f.val.atoms =>
        f.val.eval (fun _ : Unit => ∅) (fun _ => extendAtoms v) () = true)
    | 1 => oneTreeValue f.val n
    | _ + 2 => twoTreeValue f.val n n

private theorem oneTreeValue_ψ (m : ℕ) : oneTreeValue ψ m = depthOneValue m := by
  classical
  let := Fintype.ofFinite ↥ψ.atoms
  let h := witness_atoms.1
  let e : OneTree ψ.atoms m ≃ UpperLabels m :=
    (oneTreeEquiv _ m).trans (Equiv.arrowCongr (Equiv.refl (Unit ⊕ Fin m))
      (Equiv.arrowCongr (atomsEquiv h).symm (Equiv.refl Bool)))
  unfold oneTreeValue depthOneValue
  refine proportion_congr e fun t => ?_
  simp only [extendAtoms_eq h]
  rfl

private theorem twoTreeValue_φ (r m : ℕ) : twoTreeValue φ r m = finiteValue r m := by
  classical
  let := Fintype.ofFinite ↥φ.atoms
  let h := witness_atoms.2
  let e : TwoTree φ.atoms r m ≃ Labels r m :=
    (twoTreeEquiv _ r m).trans (Equiv.arrowCongr (Equiv.refl (Vertex r m))
      (Equiv.arrowCongr (atomsEquiv h).symm (Equiv.refl Bool)))
  unfold twoTreeValue finiteValue
  refine proportion_congr e fun t => ?_
  simp only [extendAtoms_eq h]
  rfl

private theorem finiteTreeValue_inner (n : ℕ) : finiteTreeValue innerFormula n = depthOneValue n :=
  oneTreeValue_ψ n

private theorem finiteTreeValue_outer (n : ℕ) : finiteTreeValue outerFormula n = finiteValue n n :=
  twoTreeValue_φ n n

private structure DirectLaw (r : ℕ) where
  weight : DirectTruth r → ℝ
  nonneg : ∀ t, 0 ≤ weight t
  total : ∑ t, weight t = 1

/-- Sum the law over an event. -/
private noncomputable def DirectLaw.mass {r : ℕ} (D : DirectLaw r)
    (event : DirectTruth r → Prop) : ℝ :=
  open scoped Classical in ∑ t, if event t then D.weight t else 0

private noncomputable def DirectLaw.marginal {r : ℕ} (D : DirectLaw r) (i : Fin r) : ℝ :=
  D.mass (fun t => t i directIndex = true)

private noncomputable def DirectLaw.someOccurrence {r : ℕ} (D : DirectLaw r) : ℝ :=
  D.mass (fun t => ∃ i, t i directIndex = true)

private noncomputable def DirectLaw.value {r : ℕ} (D : DirectLaw r) : ℝ :=
  D.mass rootConsistent

private noncomputable def DirectLaw.toStarLaw {r : ℕ} (D : DirectLaw r) : StarLaw r where
  weight b := D.weight ((directTruthEquiv r).symm b)
  nonneg b := D.nonneg _
  total := by
    rw [← D.total]
    exact Fintype.sum_equiv (directTruthEquiv r).symm _ _ (fun _ => rfl)

private theorem DirectLaw.mass_congr {r : ℕ} (D : DirectLaw r)
    {p : DirectTruth r → Prop} {q : (Fin r → Bool) → Prop} [DecidablePred q]
    (h : ∀ t, p t ↔ q (directTruthEquiv r t)) :
    D.mass p = ∑ b ∈ univ.filter q, D.toStarLaw.weight b := by
  classical
  rw [DirectLaw.mass, Finset.sum_filter]
  apply Fintype.sum_equiv (directTruthEquiv r)
  intro t
  simp [DirectLaw.toStarLaw, h t]

private theorem DirectLaw.marginal_eq {r : ℕ} (D : DirectLaw r) (i : Fin r) :
    D.marginal i = D.toStarLaw.marginal i :=
  D.mass_congr (fun _ => Iff.rfl)

private theorem DirectLaw.someOccurrence_eq {r : ℕ} (D : DirectLaw r) :
    D.someOccurrence = D.toStarLaw.someOccurrence :=
  D.mass_congr (fun _ => Iff.rfl)

private theorem DirectLaw.value_eq {r : ℕ} (D : DirectLaw r) :
    D.value = D.toStarLaw.noOccurrence := by
  classical
  rw [DirectLaw.value, D.mass_congr (q := fun b => b = fun _ => false) rootConsistent_iff,
    StarLaw.noOccurrence]
  rw [Finset.sum_eq_single (fun _ => false)]
  · intro b hb hne
    exact False.elim (hne (Finset.mem_filter.mp hb).2)
  · simp

private inductive Reading where
  | indexed
  | literal

/-- Fact 30 constrains each indexed marginal. Definition 26 literally constrains their union. -/
private def DirectLaw.admissible {r : ℕ} (D : DirectLaw r) (reading : Reading) (a : ℝ) : Prop :=
  match reading with
  | .indexed => ∀ i, D.marginal i = a
  | .literal => D.someOccurrence = a

/-- Definition 26 at a fixed root branching, for the singleton direct subformula of `φ`. -/
private def RecursiveValue (reading : Reading) (inner : ℕ → ℝ) (r : ℕ) (x : ℝ) : Prop :=
  ∃ a, Tendsto inner atTop (𝓝 a) ∧
    ∃ D : DirectLaw r, D.admissible reading a ∧ x = D.value

private theorem recursiveValue_eq_one (reading : Reading) {inner : ℕ → ℝ}
    (hInner : Tendsto inner atTop (𝓝 0)) {r : ℕ} {x : ℝ}
    (hValue : RecursiveValue reading inner r x) : x = 1 := by
  rcases hValue with ⟨a, ha, D, hD, rfl⟩
  have hz := tendsto_nhds_unique ha hInner
  subst a
  rw [D.value_eq]
  cases reading with
  | indexed =>
    exact D.toStarLaw.noOccurrence_eq_one
      (fun i => (D.marginal_eq i).symm.trans (hD i))
  | literal =>
    exact D.toStarLaw.noOccurrence_of_someOccurrence_zero
      (D.someOccurrence_eq.symm.trans hD)

private theorem finiteTreeValue_inner_limit :
    Tendsto (finiteTreeValue innerFormula) atTop (𝓝 0) :=
  depthOneValue_limit.congr (fun m => (finiteTreeValue_inner m).symm)

/-- The source clauses needed from the recursive sequence. -/
private def RecursiveClauses (reading : Reading) (μPrime : Formula → ℕ → ℝ) : Prop :=
  (∀ m, 0 < m → μPrime ψ m = finiteTreeValue innerFormula m) ∧
    ∀ r, 0 < r → RecursiveValue reading (μPrime ψ) r (μPrime φ r)

/-- The same fixed formula refutes the original all-formula quantifiers under any extension
of the finite and recursive source clauses. -/
private theorem refute_source_conjecture38 {reading : Reading} {μT μPrime : Formula → ℕ → ℝ}
    (hFinite : ∀ (f : Fragment) (n : ℕ), 0 < n → μT f.val n = finiteTreeValue f n)
    (hRec : RecursiveClauses reading μPrime) :
    ¬ Conjecture38 μT (fun f => limUnder atTop (μPrime f)) := by
  have hInner : Tendsto (μPrime ψ) atTop (𝓝 0) :=
    finiteTreeValue_inner_limit.congr' (eventually_atTop.2 ⟨1, fun m hm => (hRec.1 m hm).symm⟩)
  have hLimit : Tendsto (μPrime φ) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.2 ⟨1, fun r hr => ?_⟩
    exact (recursiveValue_eq_one reading hInner (hRec.2 r hr)).symm
  obtain ⟨N, hN⟩ := one_not_adherent
  intro h
  obtain ⟨n, hn, hclose⟩ := h φ (1 / 2) (by norm_num) N
  have hDiagonal : μT φ n = finiteValue n n :=
    (hFinite outerFormula n ((le_max_left 1 N).trans hn)).trans (finiteTreeValue_outer n)
  change |μT φ n - limUnder atTop (μPrime φ)| < (1 / 2 : ℝ) at hclose
  rw [hLimit.limUnder_eq, hDiagonal] at hclose
  exact hN n hn hclose

end Ghosh38.Source

end

open Filter
open Ghosh38 Ghosh38.Source

/-- The adherence assertion on the two-atom grammar for extensions of the finite
and recursive source clauses. The finite clause covers depths at most two. The
recursive clauses apply to the fixed witness and allow either reading. At that witness
the proof identifies `limUnder` with an actual limit. -/
def claim : Prop :=
  ∃ (reading : Reading) (μT μPrime : Formula → ℕ → ℝ),
    (∀ (f : Fragment) (n : ℕ), 0 < n → μT f.val n = finiteTreeValue f n) ∧
    RecursiveClauses reading μPrime ∧
    Conjecture38 μT (fun f => limUnder atTop (μPrime f))

/-- Under either reading, the same formula has recursive limit one and diagonal limit zero. -/
theorem result : ¬ claim := by
  rintro ⟨reading, μT, μPrime, hFinite, hRec, hAdherence⟩
  exact refute_source_conjecture38 (reading := reading) hFinite hRec hAdherence

end D5.S3.Combinatorics.Graph.DirectedTrees.GhoshSchwarzentruberConjecture38Refutation

-- The repository's utility header is a single machine-readable line.
set_option linter.style.longLine false
