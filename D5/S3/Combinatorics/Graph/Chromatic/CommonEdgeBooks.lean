/- GID: D5/S3/Combinatorics/Graph/Chromatic/CommonEdgeBooks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/CommonEdgeBooks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Roots, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex, mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph]
   utility: none
   digest: Common-edge triangle and pentagon books have explicit chromatic polynomials and a sharp parity criterion at their clique threshold. -/

import D5.S3.Combinatorics.Graph.Chordal.Dirac
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Triangle and pentagon pages attached to the same edge. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace D5.S3.Combinatorics.Graph.Chromatic.CommonEdgeBooks

open Polynomial

/-- The two edge vertices, triangle tips and pentagon interiors. -/
abbrev V (m n : ℕ) := Bool ⊕ (Fin m ⊕ (Fin n × Fin 3))
private def u (m n : ℕ) : V m n := .inl false
private def v (m n : ℕ) : V m n := .inl true
private def tri {m n : ℕ} (i : Fin m) : V m n := .inr (.inl i)
private def pent {m n : ℕ} (i : Fin n) (j : Fin 3) : V m n := .inr (.inr (i,j))

private def oriented {m n : ℕ} (a b : V m n) : Prop :=
  (a = u m n ∧ b = v m n) ∨
  (∃ i : Fin m, (a = u m n ∧ b = tri i) ∨ (a = tri i ∧ b = v m n)) ∨
  (∃ i : Fin n, (a = u m n ∧ b = pent i 0) ∨
    (a = pent i 0 ∧ b = pent i 1) ∨ (a = pent i 1 ∧ b = pent i 2) ∨
    (a = pent i 2 ∧ b = v m n))

/-- All pages share the edge between the two Boolean vertices. -/
def graph (m n : ℕ) : SimpleGraph (V m n) := SimpleGraph.fromRel oriented

private abbrev Avoid {q : ℕ} (a b : Fin q) := {c : Fin q // c ≠ a ∧ c ≠ b}
private abbrev PathColors {q : ℕ} (a b : Fin q) :=
  Σ z : Fin q, Avoid a z × Avoid b z

private abbrev Assignments (m n q : ℕ) :=
  Σ a : Fin q, Σ b : {b : Fin q // b ≠ a},
    (Fin m → Avoid a b.val) × (Fin n → PathColors a b.val)

private theorem proper_iff {m n q : ℕ} (f : V m n → Fin q) :
    (∀ a b, (graph m n).Adj a b → f a ≠ f b) ↔
      f (u m n) ≠ f (v m n) ∧
      (∀ i : Fin m, f (tri i) ≠ f (u m n) ∧ f (tri i) ≠ f (v m n)) ∧
      (∀ i : Fin n, f (pent i 0) ≠ f (u m n) ∧
        f (pent i 0) ≠ f (pent i 1) ∧ f (pent i 2) ≠ f (v m n) ∧
        f (pent i 2) ≠ f (pent i 1)) := by
  have ho (a b : V m n) (h : oriented a b) (hne : a ≠ b) :
      (graph m n).Adj a b := ⟨hne, Or.inl h⟩
  constructor
  · intro h
    refine ⟨h _ _ (ho _ _ (Or.inl ⟨rfl,rfl⟩) (by simp [u,v])), ?_, ?_⟩
    · intro i
      exact ⟨(h _ _ (ho _ _ (Or.inr (Or.inl ⟨i,Or.inl ⟨rfl,rfl⟩⟩)) (by simp [u,tri]))).symm,
        h _ _ (ho _ _ (Or.inr (Or.inl ⟨i,Or.inr ⟨rfl,rfl⟩⟩)) (by simp [v,tri]))⟩
    · intro i
      refine ⟨(h _ _ (ho _ _ (Or.inr (Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩)) (by simp [u,pent]))).symm,
        h _ _ (ho _ _ (Or.inr (Or.inr ⟨i,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩)) (by simp [pent])),
        h _ _ (ho _ _ (Or.inr (Or.inr ⟨i,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩)) (by simp [v,pent])),
        (h _ _ (ho _ _ (Or.inr (Or.inr ⟨i,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩)) (by simp [pent]))).symm⟩
  · rintro ⟨he,ht,hp⟩
    have hor : ∀ a b, oriented a b → f a ≠ f b := by
      intro a b hab
      rcases hab with ⟨rfl,rfl⟩ | ⟨i, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ |
        ⟨i, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
      · exact he
      · exact (ht i).1.symm
      · exact (ht i).2
      · exact (hp i).1.symm
      · exact (hp i).2.1
      · exact (hp i).2.2.2.symm
      · exact (hp i).2.2.1
    intro a b hab
    rcases hab.2 with h | h
    · exact hor a b h
    · exact (hor b a h).symm

private def properEquiv (m n q : ℕ) : (graph m n).Coloring (Fin q) ≃ Assignments m n q where
  toFun f :=
    let h := (proper_iff f).mp (fun _ _ h => f.valid h)
    ⟨f (u m n), ⟨f (v m n), h.1.symm⟩,
      (fun i => ⟨f (tri i), h.2.1 i⟩),
      (fun i => ⟨f (pent i 1), ⟨f (pent i 0), (h.2.2 i).1, (h.2.2 i).2.1⟩,
        ⟨f (pent i 2), (h.2.2 i).2.2.1, (h.2.2 i).2.2.2⟩⟩)⟩
  invFun t := by
    obtain ⟨a,b,c,d⟩ := t
    let f : V m n → Fin q := fun w =>
      match w with
      | .inl false => a
      | .inl true => b.val
      | .inr (.inl i) => (c i).val
      | .inr (.inr (i,j)) => if j = 0 then (d i).2.1.val else
          if j = 1 then (d i).1 else (d i).2.2.val
    refine SimpleGraph.Coloring.mk f (fun {a b'} hab => ?_)
    refine (proper_iff f).mpr ⟨b.property.symm, ?_, ?_⟩ a b' hab
    · intro i
      exact (c i).property
    · intro i
      simpa [f,u,v,pent] using And.intro (d i).2.1.property.1
        (And.intro (d i).2.1.property.2 (And.intro (d i).2.2.property.1 (d i).2.2.property.2))
  left_inv f := by
    ext w
    cases w with
    | inl b => cases b <;> rfl
    | inr w =>
      cases w with
      | inl i => rfl
      | inr w =>
        obtain ⟨i,j⟩ := w
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl | rfl <;> rfl
  right_inv t := by
    obtain ⟨a,b,c,d⟩ := t
    congr

private theorem card_avoid {q : ℕ} (a b : Fin q) :
    Nat.card (Avoid a b) = if a = b then q - 1 else q - 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  -- Use complement cardinality with the same subtype predicate.
  have hcon : Fintype.card (Avoid a b) =
      Fintype.card {c : Fin q // ¬ (c = a ∨ c = b)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun c => not_or.symm)
  rw [hcon, Fintype.card_subtype_compl, Fintype.card_fin]
  split_ifs with h
  · subst b
    simp
  · rw [Fintype.card_subtype_eq_or_eq_of_ne h]

private theorem card_path {q : ℕ} (a b : Fin (q+2)) (hab : a ≠ b) :
    Nat.card (PathColors a b) = q * ((q+1)^2+1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  have ha (a z : Fin (q+2)) : Fintype.card (Avoid a z) = if a = z then q+2-1 else q+2-2 := by
    rw [← Nat.card_eq_fintype_card, card_avoid]
  simp_rw [ha]
  have hv (z : Fin (q+2)) :
      (if a = z then q + 2 - 1 else q + 2 - 2) *
        (if b = z then q + 2 - 1 else q + 2 - 2) =
      q*q + (if z = a then q else 0) + (if z = b then q else 0) := by
    by_cases ha : z = a
    · subst z
      simp [hab,Ne.symm hab]
      ring
    · by_cases hb : z = b
      · subst z
        simp [hab,Ne.symm hab]
        ring
      · simp [ha,hb,Ne.symm ha,Ne.symm hb]
  simp_rw [hv]
  simp [Finset.sum_add_distrib]
  ring

private theorem card_proper_add_two (m n q : ℕ) :
    Nat.card ((graph m n).Coloring (Fin (q+2))) =
      (q+2)*(q+1)*q^m*(q*((q+1)^2+1))^n := by
  classical
  rw [Nat.card_congr (properEquiv m n (q+2)), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi_const]
  have hc (a : Fin (q+2)) (b : {b : Fin (q+2) // b ≠ a}) :
      Fintype.card (Avoid a b.val) = q := by
    rw [← Nat.card_eq_fintype_card, card_avoid]
    simp [Ne.symm b.property]
  have hp (a : Fin (q+2)) (b : {b : Fin (q+2) // b ≠ a}) :
      Fintype.card (PathColors a b.val) = q*((q+1)^2+1) := by
    rw [← Nat.card_eq_fintype_card, card_path a b.val (Ne.symm b.property)]
  simp only [Fintype.card_sigma, Fintype.card_prod] at hp
  simp_rw [hc,hp]
  have hb (a : Fin (q+2)) : Fintype.card {b : Fin (q+2) // b ≠ a} = q+1 := by
    rw [Fintype.card_subtype_compl (· = a), Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  simp [hb, mul_assoc]

/-- Candidate chromatic polynomial, in the real polynomial ring. -/
def p (m n : ℕ) : ℝ[X] :=
  X * (X-1) * (X-2)^m * ((X-2)*((X-1)^2+1))^n

private theorem p_eval (m n : ℕ) (x : ℝ) :
    (p m n).eval x = x*(x-1)*(x-2)^m*((x-2)*((x-1)^2+1))^n := by
  simp [p]

/-- The number of proper colorings with a labeled palette of size `q`. -/
def coloringCount (m n q : ℕ) : ℝ :=
  Nat.card ((graph m n).Coloring (Fin q))

private theorem chromatic_p (m n q : ℕ) :
    (p m n).eval (q : ℝ) = coloringCount m n q := by
  unfold coloringCount
  rcases q with _ | _ | q
  · have : IsEmpty ((graph m n).Coloring (Fin 0)) := ⟨fun f => Fin.elim0 (f (u m n))⟩
    simp [p_eval]
  · have : IsEmpty ((graph m n).Coloring (Fin 1)) := ⟨fun f =>
      (proper_iff f).mp (fun _ _ h => f.valid h) |>.1 (Subsingleton.elim _ _)⟩
    simp [p_eval]
  · rw [card_proper_add_two, p_eval]
    push_cast
    ring


private def LC (f : ℝ → ℝ) (x : ℝ) : Prop :=
  f x ^ 2 ≥ f (x-1) * f (x+1)

private theorem lc_mul {f g : ℝ → ℝ} {x : ℝ} (hf : LC f x) (hg : LC g x)
    (hf₀ : 0 ≤ f (x-1) * f (x+1)) :
    LC (fun y => f y * g y) x := by
  unfold LC at *
  dsimp
  calc
    (f (x-1)*g (x-1)) * (f (x+1)*g (x+1)) =
        (f (x-1)*f (x+1)) * (g (x-1)*g (x+1)) := by ring
    _ ≤ (f (x-1)*f (x+1)) * g x^2 := mul_le_mul_of_nonneg_left hg hf₀
    _ ≤ f x^2 * g x^2 := mul_le_mul_of_nonneg_right hf (sq_nonneg _)
    _ = (f x*g x)^2 := by ring

private theorem lc_pow {f : ℝ → ℝ} {x : ℝ} (hf : LC f x)
    (h : 0 ≤ f (x-1) * f (x+1)) (n : ℕ) :
    LC (fun y => f y^n) x := by
  induction n with
  | zero => simp [LC]
  | succ n ih =>
    simpa only [pow_succ] using lc_mul ih hf (by rw [← mul_pow]; exact pow_nonneg h n)

private theorem lc_lin (c x : ℝ) : LC (fun y => y-c) x := by
  unfold LC
  nlinarith

private theorem lc_quad (x : ℝ) (h : 3 ≤ x) :
    LC (fun y => (y-1)^2+1) x := by
  unfold LC
  dsimp
  have ht : 0 ≤ (x-3)*(x+1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

private theorem lc_r (x : ℝ) (h : 3 ≤ x) :
    LC (fun y => (y-2)*((y-1)^2+1)) x :=
  lc_mul (lc_lin 2 x) (lc_quad x h) (mul_nonneg (by linarith) (by linarith))

private theorem clique_three (m n : ℕ) (hm : 0 < m) : (graph m n).cliqueNum = 3 := by
  classical
  let i : Fin m := ⟨0,hm⟩
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (graph m n).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    let coloring := (properEquiv m n 3).symm
      ⟨0, ⟨1, by decide⟩, (fun _ => ⟨2, by decide⟩),
        (fun _ => ⟨0, ⟨1, by decide⟩, ⟨2, by decide⟩⟩)⟩
    simpa using hs.isClique.card_le_of_coloring coloring
  · let s : Finset (V m n) := {u m n, v m n, tri i}
    have hc : (graph m n).IsClique s := by
      change (s : Set (V m n)).Pairwise (graph m n).Adj
      intro a ha b hb hab
      dsimp [s] at ha hb
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals
        first
        | exact (hab rfl).elim
        | exact ⟨hab, Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
        | exact ⟨hab, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
        | exact ⟨hab, Or.inl (Or.inr (Or.inl ⟨i,Or.inl ⟨rfl,rfl⟩⟩))⟩
        | exact ⟨hab, Or.inr (Or.inr (Or.inl ⟨i,Or.inl ⟨rfl,rfl⟩⟩))⟩
        | exact ⟨hab, Or.inl (Or.inr (Or.inl ⟨i,Or.inr ⟨rfl,rfl⟩⟩))⟩
        | exact ⟨hab, Or.inr (Or.inr (Or.inl ⟨i,Or.inr ⟨rfl,rfl⟩⟩))⟩
    simpa [s, u, v, tri] using hc.card_le_cliqueNum

private def pentVertex {m n : ℕ} (i : Fin n) (j : Fin 5) : V m n :=
  if h₀ : j = 0 then u m n else if h₄ : j = 4 then v m n else
    pent i ⟨j.val - 1, by
      have hj := j.isLt
      have hj4 : j.val ≠ 4 := fun h => h₄ (Fin.ext h)
      omega⟩

private theorem pentVertex_injective {m n : ℕ} (i : Fin n) :
    Function.Injective (pentVertex (m := m) i) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [pentVertex,u,v,pent] at h ⊢

private theorem induced_pentagon {m n : ℕ} (i : Fin n) (a b : Fin 5) :
    (graph m n).Adj (pentVertex i a) (pentVertex i b) ↔
      (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
       (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0)) := by
  fin_cases a <;> fin_cases b <;>
    simp [graph,SimpleGraph.fromRel_adj,pentVertex,oriented,u,v,tri,pent]

private theorem vertex_card (m n : ℕ) : Fintype.card (V m n) = 2+m+3*n := by
  simp
  omega

private theorem oriented_no_common_neighbor (n : ℕ) (a b c : V 0 n)
    (hab : oriented a b) (hac : (graph 0 n).Adj a c) (hbc : (graph 0 n).Adj b c) :
    False := by
  rcases hab with ⟨rfl,rfl⟩ | ⟨i,_⟩ | ⟨i, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
  · simp [graph,SimpleGraph.fromRel_adj,oriented,u,v,tri,pent] at hac hbc
    grind
  · exact Fin.elim0 i
  all_goals
    simp [graph,SimpleGraph.fromRel_adj,oriented,u,v,tri,pent] at hac hbc
    grind

private theorem no_triangle (n : ℕ) (a b c : V 0 n) (hab : (graph 0 n).Adj a b)
    (hac : (graph 0 n).Adj a c) (hbc : (graph 0 n).Adj b c) : False := by
  rcases hab.2 with h | h
  · exact oriented_no_common_neighbor n a b c h hac hbc
  · exact oriented_no_common_neighbor n b a c h hbc hac

private theorem clique_two (n : ℕ) : (graph 0 n).cliqueNum = 2 := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (graph 0 n).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
    exact no_triangle n a b c (hs.isClique ha hb hab)
      (hs.isClique ha hc hac) (hs.isClique hb hc hbc)
  · let s : Finset (V 0 n) := {u 0 n, v 0 n}
    have hc : (graph 0 n).IsClique s := by
      change (s : Set (V 0 n)).Pairwise (graph 0 n).Adj
      intro a ha b hb hab
      dsimp [s] at ha hb
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨hab, Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨hab, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      · exact (hab rfl).elim
    simpa [s, u, v] using hc.card_le_cliqueNum

private abbrev EdgeLabel (n : ℕ) := Unit ⊕ (Fin n × Fin 4)

private def edgeKey (n : ℕ) : EdgeLabel n → Sym2 (V 0 n)
  | .inl _ => s(u 0 n, v 0 n)
  | .inr (i,j) =>
    if j = 0 then s(u 0 n, pent i 0) else
    if j = 1 then s(pent i 0,pent i 1) else
    if j = 2 then s(pent i 1,pent i 2) else s(pent i 2,v 0 n)

private theorem edgeKey_injective (n : ℕ) : Function.Injective (edgeKey n) := by
  intro a b h
  rcases a with ⟨⟩ | ⟨i,j⟩ <;> rcases b with ⟨⟩ | ⟨k,l⟩
  · rfl
  · fin_cases l <;> simp [edgeKey,u,v,pent] at h
  · fin_cases j <;> simp [edgeKey,u,v,pent] at h
  · fin_cases j <;> fin_cases l <;> simp [edgeKey,u,v,pent] at h ⊢ <;> exact h

private theorem edgeKey_mem (n : ℕ) (a : EdgeLabel n) :
    edgeKey n a ∈ (graph 0 n).edgeSet := by
  rcases a with ⟨⟩ | ⟨i,j⟩
  · simp [edgeKey, graph, SimpleGraph.fromRel_adj, oriented,u,v]
  · fin_cases j <;> simp [edgeKey,graph,SimpleGraph.fromRel_adj,oriented,u,v,pent,tri]

private theorem edgeKey_surj (n : ℕ) (e : (graph 0 n).edgeSet) :
    ∃ a : EdgeLabel n, edgeKey n a = e.val := by
  obtain ⟨e,he⟩ := e
  revert he
  refine Sym2.ind (fun a b hab => ?_) e
  have h : (graph 0 n).Adj a b := hab
  have hor (a b : V 0 n) (h : oriented a b) : ∃ k, edgeKey n k = s(a,b) := by
    rcases h with ⟨rfl,rfl⟩ | ⟨i,_⟩ |
      ⟨i, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · exact ⟨.inl (),rfl⟩
    · exact Fin.elim0 i
    · exact ⟨.inr (i,0),rfl⟩
    · exact ⟨.inr (i,1),rfl⟩
    · exact ⟨.inr (i,2),rfl⟩
    · exact ⟨.inr (i,3),rfl⟩
  rcases h.2 with h | h
  · exact hor a b h
  · obtain ⟨k,hk⟩ := hor b a h
    exact ⟨k,hk.trans Sym2.eq_swap⟩

private theorem edge_card (n : ℕ) : Nat.card (graph 0 n).edgeSet = 1+4*n := by
  let f : EdgeLabel n → (graph 0 n).edgeSet := fun a => ⟨edgeKey n a, edgeKey_mem n a⟩
  have hi : Function.Injective f := fun a b h => edgeKey_injective n (congrArg Subtype.val h)
  have hs : Function.Surjective f := fun e => by
    obtain ⟨a,h⟩ := edgeKey_surj n e
    exact ⟨a,Subtype.ext h⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Nat.card_eq_fintype_card]
  simp
  omega

private theorem cycle_rank (n : ℕ) :
    Nat.card (graph 0 n).edgeSet + 1 - Fintype.card (V 0 n) = n := by
  rw [edge_card, vertex_card]
  omega


private theorem strict_ge_three (m n : ℕ) (x : ℝ) (hx : 3 ≤ x) :
    (p m n).eval (x-1) * (p m n).eval (x+1) < ((p m n).eval x)^2 := by
  have ha : 0 ≤ x - 1 := by linarith
  have hb : 0 ≤ x + 1 := by linarith
  have hc : 0 ≤ x - 1 - 1 := by linarith
  have hd : 0 ≤ x + 1 - 1 := by linarith
  have he : 0 ≤ x - 1 - 2 := by linarith
  have hf : 0 ≤ x + 1 - 2 := by linarith
  have hg : 0 < x - 2 := by linarith
  have hi : 0 < x - 1 := by linarith
  let g : ℝ → ℝ := fun y => (y-1)*(y-2)^m*((y-2)*((y-1)^2+1))^n
  have hpow := lc_pow (lc_lin 2 x) (mul_nonneg he hf) m
  have hr := lc_pow (lc_r x hx) (mul_nonneg (by positivity) (by positivity)) n
  have hlc : LC g x := lc_mul (lc_mul (lc_lin 1 x) hpow (mul_nonneg hc hd)) hr (by positivity)
  have hgp : 0 < (g x)^2 := by dsimp [g]; positivity
  have hl : g (x-1) * g (x+1) ≤ (g x)^2 := hlc
  rw [p_eval,p_eval,p_eval]
  calc
    (x-1)*(x-1-1)*(x-1-2)^m*((x-1-2)*((x-1-1)^2+1))^n *
        ((x+1)*(x+1-1)*(x+1-2)^m*((x+1-2)*((x+1-1)^2+1))^n) =
      ((x-1)*(x+1))*(g (x-1)*g (x+1)) := by dsimp [g]; ring
    _ ≤ ((x-1)*(x+1))*(g x)^2 := mul_le_mul_of_nonneg_left hl (mul_nonneg ha hb)
    _ < x^2*(g x)^2 := mul_lt_mul_of_pos_right (by nlinarith) hgp
    _ = (x*(x-1)*(x-2)^m*((x-2)*((x-1)^2+1))^n)^2 := by dsimp [g]; ring

private theorem p_eval_even_half (n : ℕ) (hpos : 0 < n) (hn : Even n) :
    ¬ LC (fun y => (p 0 n).eval y) (5/2) := by
  intro h
  rw [LC, p_eval, p_eval, p_eval] at h
  norm_num at h
  rw [hn.neg_pow] at h
  have hh : 105/16 * (435/64 : ℝ)^n ≤ 225/16 * (169/64 : ℝ)^n := by
    convert h using 1
    · rw [show (435/64 : ℝ) = (5/8)*(87/8) by norm_num, mul_pow]
      ring
    · rw [show (169/64 : ℝ) = (13/8)*(13/8) by norm_num, mul_pow]
      ring
  have htwo : 2 ≤ n := by
    obtain ⟨k,hk⟩ := hn
    omega
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  rw [pow_add, pow_add] at hh
  have hpow : (169/64 : ℝ)^k ≤ (435/64 : ℝ)^k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hstrict : (225/16 : ℝ)*(169/64)^2 < (105/16 : ℝ)*(435/64)^2 := by norm_num
  have hk : 0 < (435/64 : ℝ)^k := by positivity
  have hcontr := calc
    (225/16 : ℝ) * ((169/64)^k * (169/64)^2) =
        ((225/16)*(169/64)^2) * (169/64)^k := by ring
    _ ≤ ((225/16)*(169/64)^2) * (435/64)^k :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ < ((105/16)*(435/64)^2) * (435/64)^k := mul_lt_mul_of_pos_right hstrict hk
    _ = (105/16) * ((435/64)^k * (435/64)^2) := by ring
  exact (not_lt_of_ge hh) hcontr



private def pentagonEmbedding {m n : ℕ} (i : Fin n) :
    SimpleGraph.cycleGraph 5 ↪g graph m n where
  toFun := pentVertex i
  inj' := pentVertex_injective i
  map_rel_iff' := by
    intro a b
    change (graph m n).Adj (pentVertex i a) (pentVertex i b) ↔ _
    rw [induced_pentagon]
    fin_cases a <;> fin_cases b <;> decide

private theorem cycleFive_not_chordal : ¬ (SimpleGraph.cycleGraph 5).IsChordal := by
  intro h
  obtain ⟨a, b, _, _, hab, hn⟩ := h (SimpleGraph.cycleGraph.cycle 2)
    SimpleGraph.cycleGraph.isCycle_cycle (by simp)
  apply hn
  rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
  have hindex : ∃ i : Fin 5,
      s((⟨(5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5),
        (⟨(5 - (i.val + 1)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = s(a, b) := by
    fin_cases a <;> fin_cases b <;> first | contradiction | decide
  obtain ⟨i, hi⟩ := hindex
  refine ⟨i.val, by simpa using i.isLt, ?_⟩
  rw [SimpleGraph.cycleGraph.getVert_cycle (Nat.le_of_lt i.isLt),
    SimpleGraph.cycleGraph.getVert_cycle (Nat.succ_le_of_lt i.isLt)]
  exact hi

private theorem connected (m n : ℕ) : (graph m n).Connected := by
  have hu : ∀ w, (graph m n).Reachable (u m n) w := by
    have huv : (graph m n).Adj (u m n) (v m n) := by
      simp [graph, SimpleGraph.fromRel_adj, oriented, u, v, tri, pent]
    rintro (b | i | ⟨i, j⟩)
    · cases b
      · exact SimpleGraph.Reachable.rfl
      · exact huv.reachable
    · apply SimpleGraph.Adj.reachable
      simp [graph, SimpleGraph.fromRel_adj, oriented, u, v, tri, pent]
    · have hp : (graph m n).Adj (u m n) (pent i 0) := by
        simp [graph, SimpleGraph.fromRel_adj, oriented, u, v, tri, pent]
      have h01 : (graph m n).Adj (pent i 0) (pent i 1) := by
        simp [graph, SimpleGraph.fromRel_adj, oriented, u, v, tri, pent]
      have h12 : (graph m n).Adj (pent i 1) (pent i 2) := by
        simp [graph, SimpleGraph.fromRel_adj, oriented, u, v, tri, pent]
      fin_cases j
      · exact hp.reachable
      · exact hp.reachable.trans h01.reachable
      · exact (hp.reachable.trans h01.reachable).trans h12.reachable
  letI : Nonempty (V m n) := ⟨u m n⟩
  exact { preconnected := fun a b => (hu a).symm.trans (hu b) }

private theorem strict_odd (n : ℕ) (hn : Odd n) (x : ℝ) (hx : 2 < x) :
    (p 0 n).eval (x - 1) * (p 0 n).eval (x + 1) < ((p 0 n).eval x) ^ 2 := by
  by_cases h3 : 3 ≤ x
  · exact strict_ge_three 0 n x h3
  · rw [p_eval, p_eval, p_eval]
    simp only [pow_zero, mul_one]
    have hx1 : 0 < x - 1 := by linarith
    have hx2 : 0 < x - 1 - 1 := by linarith
    have hx3 : 0 < x + 1 - 2 := by linarith
    have hx4 : 0 < x + 1 - 1 := by linarith
    have hneg : (x - 1 - 2) * ((x - 1 - 1) ^ 2 + 1) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by positivity)
    have ha : (x - 1) * (x - 1 - 1) * ((x - 1 - 2) * ((x - 1 - 1) ^ 2 + 1)) ^ n < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (hn.pow_neg hneg)
    have hb : 0 < (x + 1) * (x + 1 - 1) * ((x + 1 - 2) * ((x + 1 - 1) ^ 2 + 1)) ^ n :=
      by positivity
    exact (mul_neg_of_neg_of_pos ha hb).trans_le (sq_nonneg _)

private theorem equality_at_two (m n : ℕ) (h : 0 < m + n) :
    (p m n).eval (2 - 1) * (p m n).eval (2 + 1) = ((p m n).eval 2) ^ 2 := by
  have hm : m = 0 ∨ m ≠ 0 := em _
  rcases hm with rfl | hm
  · have hn : n ≠ 0 := by omega
    norm_num [p_eval, zero_pow hn]
  · norm_num [p_eval, zero_pow hm]

private theorem strict_edge (x : ℝ) (hx : 2 ≤ x) :
    (p 0 0).eval (x - 1) * (p 0 0).eval (x + 1) < ((p 0 0).eval x) ^ 2 := by
  simp only [p_eval, pow_zero, mul_one]
  have hp : 0 < x * (x - 1) := mul_pos (by linarith) (by linarith)
  nlinarith

private theorem threshold (m n : ℕ) : (graph m n).cliqueNum = if m = 0 then 2 else 3 := by
  split_ifs with hm
  · subst m
    exact clique_two n
  · exact clique_three m n (Nat.pos_of_ne_zero hm)

/-- Graph invariants and the midpoint inequality for a common-edge book. -/
def BookProperties (m n : ℕ) : Prop :=
    (graph m n).Connected ∧
    Fintype.card (V m n) = 2 + m + 3 * n ∧
    (graph m n).cliqueNum = (if m = 0 then 2 else 3) ∧
    (0 < n → Nonempty (SimpleGraph.cycleGraph 5 ↪g graph m n) ∧ ¬ (graph m n).IsChordal) ∧
    (m = 0 → Nat.card (graph m n).edgeSet = 1 + 4 * n ∧
      Nat.card (graph m n).edgeSet + 1 - Fintype.card (V m n) = n) ∧
    ((∀ x : ℝ, ((graph m n).cliqueNum : ℝ) ≤ x →
      (p m n).eval (x - 1) * (p m n).eval (x + 1) ≤ ((p m n).eval x) ^ 2) ↔
      0 < m ∨ n = 0 ∨ Odd n) ∧
    (∀ x : ℝ, 3 ≤ x →
      (p m n).eval (x - 1) * (p m n).eval (x + 1) < ((p m n).eval x) ^ 2) ∧
    (∀ x : ℝ, 2 < x → Odd n →
      (p 0 n).eval (x - 1) * (p 0 n).eval (x + 1) < ((p 0 n).eval x) ^ 2) ∧
    (0 < m + n → (p m n).eval 1 * (p m n).eval 3 = ((p m n).eval 2) ^ 2) ∧
    (0 < n → Even n →
      ((p 0 n).eval (5 / 2)) ^ 2 < (p 0 n).eval (3 / 2) * (p 0 n).eval (7 / 2))

/-- The proper-coloring polynomial and graph properties of every common-edge book. -/
theorem common_edge_books (m n : ℕ) :
    (∀ Q : ℝ[X], (∀ q : ℕ, Q.eval (q : ℝ) = coloringCount m n q) ↔ Q = p m n) ∧
    BookProperties m n := by
  have hEven (hn : 0 < n) (he : Even n) :
      ((p 0 n).eval (5 / 2)) ^ 2 < (p 0 n).eval (3 / 2) * (p 0 n).eval (7 / 2) := by
    have hh := lt_of_not_ge (p_eval_even_half n hn he)
    change ((p 0 n).eval (5 / 2)) ^ 2 <
      (p 0 n).eval (5 / 2 - 1) * (p 0 n).eval (5 / 2 + 1) at hh
    norm_num at hh ⊢
    exact hh
  refine ⟨?_, connected m n, vertex_card m n, threshold m n, ?_, ?_, ?_,
    strict_ge_three m n, fun x hx ho => strict_odd n ho x hx, ?_, hEven⟩
  · intro Q
    constructor
    · intro h
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (f := fun q : ℕ => (q : ℝ)) Nat.cast_injective).mono
      rintro _ ⟨q, rfl⟩
      exact (h q).trans (chromatic_p m n q).symm
    · rintro rfl
      exact chromatic_p m n
  · intro hn
    let e := pentagonEmbedding (m := m) ⟨0, hn⟩
    refine ⟨⟨e⟩, fun h => cycleFive_not_chordal ?_⟩
    have he : (graph m n).comap e.toEmbedding = SimpleGraph.cycleGraph 5 := by
      ext a b
      exact e.map_adj_iff
    exact he ▸ h.comap e.toEmbedding
  · rintro rfl
    exact ⟨edge_card n, cycle_rank n⟩
  · rw [threshold]
    by_cases hm : m = 0
    · subst m
      simp only [ite_true, lt_self_iff_false, false_or]
      constructor
      · intro h
        by_cases hn : n = 0
        · exact Or.inl hn
        · right
          by_contra ho
          have hh := h (5 / 2) (by norm_num)
          norm_num at hh
          exact (not_lt_of_ge hh) (hEven (Nat.pos_of_ne_zero hn) (Nat.not_odd_iff_even.mp ho))
      · rintro (rfl | ho) x hx
        · exact (strict_edge x (by exact_mod_cast hx)).le
        · rcases eq_or_lt_of_le (show 2 ≤ x by exact_mod_cast hx) with rfl | hx'
          · convert (equality_at_two 0 n (by obtain ⟨k, hk⟩ := ho; omega)).le using 1 <;> norm_num
          · exact (strict_odd n ho x hx').le
    · simp only [hm, ite_false, Nat.pos_of_ne_zero hm, true_or, iff_true]
      intro x hx
      exact (strict_ge_three m n x (by exact_mod_cast hx)).le
  · intro h
    convert equality_at_two m n h using 1 <;> norm_num

end D5.S3.Combinatorics.Graph.Chromatic.CommonEdgeBooks
