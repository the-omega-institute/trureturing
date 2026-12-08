/- GID: D5/S3/Quantum/Analysis/NullConeGravity/WickTreeRouting
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/WickTreeRouting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Balanced exterior momenta determine tree routing and its sharp cutoff bound. -/

module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Ring


/-! Momentum conservation and cutoff support on a Wick contraction tree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting

noncomputable section

universe u

/-- A binary Wick tree below the distinguished exterior leg. -/
public inductive Tree (G : Type u)
  | leaf (momentum : G)
  | join (left right : Tree G)

namespace Tree

variable {G : Type u}

@[expose] public def exterior : Tree G → List G
  | .leaf p => [p]
  | .join l r => l.exterior ++ r.exterior

/-- An annotation gives the outgoing momentum at each node. -/
public inductive Routing : Tree G → Type u
  | leaf (fixed momentum : G) : Routing (.leaf fixed)
  | join {l r : Tree G} (momentum : G) (left : Routing l) (right : Routing r) :
      Routing (.join l r)

namespace Routing

@[expose] public def outgoing {t : Tree G} : Routing t → G
  | .leaf _ p => p
  | .join p _ _ => p

@[expose] public def Conserved [Add G] {t : Tree G} : Routing t → Prop
  | .leaf fixed p => p = fixed
  | .join p left right => p = left.outgoing + right.outgoing ∧ left.Conserved ∧ right.Conserved

public inductive IsBranch {s : Tree G} (inner : Routing s) :
    {t : Tree G} → Routing t → Prop
  | here : IsBranch inner inner
  | left {l r : Tree G} {lhs : Routing l} (rhs : Routing r) (p : G) :
      IsBranch inner lhs → IsBranch inner (.join p lhs rhs)
  | right {l r : Tree G} (lhs : Routing l) {rhs : Routing r} (p : G) :
      IsBranch inner rhs → IsBranch inner (.join p lhs rhs)

end Routing

variable [AddCommMonoid G]

/-- The leaf data determine a candidate's annotation at each node. -/
private def route : (t : Tree G) → Routing t
  | .leaf p => .leaf p p
  | .join l r => .join ((.join l r : Tree G).exterior.sum) l.route r.route

@[simp] private theorem route_outgoing (t : Tree G) : t.route.outgoing = t.exterior.sum := by
  cases t <;> simp [route, exterior, Routing.outgoing]

private theorem route_conserved (t : Tree G) : t.route.Conserved := by
  induction t with
  | leaf p => rfl
  | join l r hl hr =>
      change (l.exterior ++ r.exterior).sum = l.route.outgoing + r.route.outgoing ∧
        l.route.Conserved ∧ r.route.Conserved
      exact ⟨by rw [List.sum_append, route_outgoing, route_outgoing], hl, hr⟩

private theorem Routing.eq_route {t : Tree G} {flow : Routing t} (h : flow.Conserved) :
    flow = t.route := by
  induction flow with
  | leaf fixed p =>
      change p = fixed at h
      subst p
      rfl
  | join p lhs rhs ihl ihr =>
      rcases h with ⟨hp, hl, hr⟩
      rw [ihl hl, ihr hr] at hp ⊢
      simp only [route_outgoing] at hp
      subst p
      simp [route, exterior, List.sum_append]

private theorem Routing.outgoing_eq_sum {t : Tree G} {flow : Routing t} (h : flow.Conserved) :
    flow.outgoing = t.exterior.sum := by
  rw [Routing.eq_route h, route_outgoing]

/-- Cut a branch and retain the exterior data of the complementary shore. -/
private theorem Routing.IsBranch.shores {s t : Tree G} {inner : Routing s} {outer : Routing t}
    (branch : inner.IsBranch outer) (h : outer.Conserved) :
    ∃ rest : List G,
      (∀ p ∈ rest, p ∈ t.exterior) ∧
      (∀ p ∈ s.exterior, p ∈ t.exterior) ∧
      t.exterior.length = s.exterior.length + rest.length ∧
      outer.outgoing = inner.outgoing + rest.sum ∧ inner.Conserved := by
  induction branch with
  | here =>
      exact ⟨[], by simp, fun _ hp => hp, by simp, by simp, h⟩
  | @left l r lhs rhs p hbranch ih =>
      rcases h with ⟨hp, hl, hr⟩
      obtain ⟨rest, hrest, hin, hlength, hsum, hinner⟩ := ih hl
      refine ⟨rest ++ r.exterior, ?_, ?_, ?_, ?_, hinner⟩
      · simp only [exterior, List.mem_append]
        exact fun v hv => hv.imp (hrest v) id
      · exact fun v hv => List.mem_append_left _ (hin v hv)
      · simp [exterior, hlength, Nat.add_assoc]
      · change p = lhs.outgoing + rhs.outgoing at hp
        change p = inner.outgoing + _
        rw [hp, hsum, Routing.outgoing_eq_sum hr, List.sum_append, add_assoc]
  | @right l r lhs rhs p hbranch ih =>
      rcases h with ⟨hp, hl, hr⟩
      obtain ⟨rest, hrest, hin, hlength, hsum, hinner⟩ := ih hr
      refine ⟨l.exterior ++ rest, ?_, ?_, ?_, ?_, hinner⟩
      · simp only [exterior, List.mem_append]
        exact fun v hv => hv.imp id (hrest v)
      · exact fun v hv => List.mem_append_right _ (hin v hv)
      · simp [exterior, hlength, Nat.add_left_comm]
      · change p = lhs.outgoing + rhs.outgoing at hp
        change p = inner.outgoing + _
        rw [hp, hsum, Routing.outgoing_eq_sum hl, List.sum_append, add_left_comm]

end Tree

namespace Tree

variable {G : Type u}

private theorem norm_list_sum_bound [NormedAddCommGroup G] (M : ℝ) (xs : List G) (h : ∀ p ∈ xs, ‖p‖ ≤ M) :
    ‖xs.sum‖ ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
      have hp := h p (by simp)
      have hs := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simpa [List.sum_cons, Nat.cast_add, add_mul, Nat.cast_one, add_comm,
        add_left_comm] using (norm_add_le p xs.sum).trans (add_le_add hp hs)

/-- Either shore of a conserved contraction gives a norm bound for its shared momentum. -/
private theorem Routing.IsBranch.norm_bound [NormedAddCommGroup G] {s t : Tree G} {inner : Routing s} {outer : Routing t}
    (branch : inner.IsBranch outer) (h : outer.Conserved) (outside : G)
    (bal : outer.outgoing + outside = 0) {M : ℝ}
    (hout : ‖outside‖ ≤ M) (hext : ∀ p ∈ t.exterior, ‖p‖ ≤ M) :
    ‖inner.outgoing‖ ≤
      (min s.exterior.length (t.exterior.length + 1 - s.exterior.length) : ℕ) * M ∧
    ‖inner.outgoing‖ ≤ ((t.exterior.length + 1) / 2 : ℕ) * M := by
  obtain ⟨rest, hrest, hin, hlength, hsum, hinner⟩ := branch.shores h
  have hleft : ‖inner.outgoing‖ ≤ s.exterior.length * M := by
    rw [Routing.outgoing_eq_sum hinner]
    exact norm_list_sum_bound M _ (fun p hp => hext p (hin p hp))
  let other := outside :: rest
  have hneg : inner.outgoing = -other.sum := by
    apply eq_neg_of_add_eq_zero_left
    simpa [other, add_left_comm, add_comm, add_assoc, hsum] using bal
  have hsize : other.length = t.exterior.length + 1 - s.exterior.length := by
    simp only [other, List.length_cons]
    omega
  have hright : ‖inner.outgoing‖ ≤ (t.exterior.length + 1 - s.exterior.length : ℕ) * M := by
    rw [hneg, norm_neg, ← hsize]
    apply norm_list_sum_bound
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hout
    · exact hext p (hrest p hp)
  have hmin : ‖inner.outgoing‖ ≤
      (min s.exterior.length (t.exterior.length + 1 - s.exterior.length) : ℕ) * M := by
    rcases le_total s.exterior.length (t.exterior.length + 1 - s.exterior.length) with hle | hle
    · simpa [min_eq_left hle] using hleft
    · simpa [min_eq_right hle] using hright
  refine ⟨hmin, hmin.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg outside).trans hout)
  exact_mod_cast (show min s.exterior.length (t.exterior.length + 1 - s.exterior.length)
    ≤ (t.exterior.length + 1) / 2 by
    rw [min_le_iff]
    omega)


/-- Exact balance at the distinguished exterior edge has a unique routing. -/
private theorem existsUnique_balanced_routing [AddCommMonoid G] (t : Tree G) (outside : G)
    (balance : t.exterior.sum + outside = 0) :
    ∃! flow : Routing t, flow.Conserved ∧ flow.outgoing + outside = 0 := by
  refine ⟨t.route, ⟨route_conserved t, ?_⟩, ?_⟩
  · simpa using balance
  · intro other ho
    exact Routing.eq_route ho.1

private def repeated {G : Type u} (p : G) : ℕ → Tree G
  | 0 => .leaf p
  | n + 1 => .join (.leaf p) (repeated p n)

private theorem exterior_repeated {G : Type u} (p : G) (n : ℕ) :
    (repeated p n).exterior = List.replicate (n + 1) p := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp [repeated, exterior, ih, List.replicate_succ]

/-- A central branch attains the cutoff bound with every exterior label on a real line. -/
private theorem sharp_even_cutoff (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ (s t : Tree ℝ) (inner : Routing s) (outer : Routing t) (outside : ℝ),
      inner.IsBranch outer ∧ outer.Conserved ∧
      outer.outgoing + outside = 0 ∧ ‖outside‖ = M ∧
      (∀ p ∈ t.exterior, ‖p‖ = M) ∧ t.exterior.length + 1 = 2 * (n + 2) ∧
      ‖inner.outgoing‖ = (n + 2 : ℕ) * M := by
  let s := repeated M (n + 1)
  let r := repeated (-M) n
  let t : Tree ℝ := .join s r
  refine ⟨s, t, s.route, t.route, -M, ?_, route_conserved t, ?_, ?_, ?_, ?_, ?_⟩
  · exact .left r.route t.exterior.sum .here
  · rw [route_outgoing]
    change (s.exterior ++ r.exterior).sum + -M = 0
    simp only [s, r, exterior_repeated, List.sum_append, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  · simp [Real.norm_eq_abs, abs_of_pos hM]
  · intro p hp
    change p ∈ s.exterior ++ r.exterior at hp
    simp only [s, r, exterior_repeated, List.mem_append] at hp
    rcases hp with hp | hp
    · have hp' := List.eq_of_mem_replicate hp
      simp [hp', Real.norm_eq_abs, abs_of_pos hM]
    · have hp' := List.eq_of_mem_replicate hp
      simp [hp', Real.norm_eq_abs, abs_of_pos hM]
  · change (s.exterior ++ r.exterior).length + 1 = _
    simp only [List.length_append, s, r, exterior_repeated, List.length_replicate]
    omega
  · rw [route_outgoing]
    simp only [s, exterior_repeated, List.sum_replicate, nsmul_eq_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hM.le)]


/-- Exact satisfaction of the vertex and distinguished exterior equations. -/
@[expose] public def BalancedRouting : Prop :=
  ∀ {G : Type} [AddCommMonoid G] (t : Tree G) (outside : G),
    t.exterior.sum + outside = 0 →
      ∃! flow : Routing t, flow.Conserved ∧ flow.outgoing + outside = 0

/-- The two shore counts bound every routed momentum. -/
@[expose] public def BranchBound (capacity : ℕ → ℕ) : Prop :=
  ∀ {G : Type} [NormedAddCommGroup G] {s t : Tree G} {inner : Routing s} {outer : Routing t},
    inner.IsBranch outer → outer.Conserved →
    ∀ outside : G, outer.outgoing + outside = 0 →
    ∀ M : ℝ, ‖outside‖ ≤ M → (∀ p ∈ t.exterior, ‖p‖ ≤ M) →
      ‖inner.outgoing‖ ≤
        (min s.exterior.length (t.exterior.length + 1 - s.exterior.length) : ℕ) * M ∧
      ‖inner.outgoing‖ ≤ capacity (t.exterior.length + 1) * M

/-- A central branch reaches the bound at every even exterior count of at least four. -/
@[expose] public def AttainsEvenBound : Prop :=
  ∀ (n : ℕ) (M : ℝ), 0 < M →
    ∃ (s t : Tree ℝ) (inner : Routing s) (outer : Routing t) (outside : ℝ),
      inner.IsBranch outer ∧ outer.Conserved ∧
      outer.outgoing + outside = 0 ∧ ‖outside‖ = M ∧
      (∀ p ∈ t.exterior, ‖p‖ = M) ∧ t.exterior.length + 1 = 2 * (n + 2) ∧
      ‖inner.outgoing‖ = (n + 2 : ℕ) * M

end Tree

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting.Tree

/-- Unique conserved tree routing has a sharp bound from the two sides of each cut. -/
public theorem wick_tree_routing :
    let capacity : ℕ → ℕ := fun N => N / 2
    BalancedRouting ∧ BranchBound capacity ∧ AttainsEvenBound := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ t outside balance
    exact existsUnique_balanced_routing t outside balance
  · intro G _ s t inner outer branch conserved outside balance M hout hext
    exact Routing.IsBranch.norm_bound branch conserved outside balance hout hext
  · intro n M hM
    exact sharp_even_cutoff n hM

end

end D5.S3.Quantum.Analysis.NullConeGravity.WickTreeRouting
