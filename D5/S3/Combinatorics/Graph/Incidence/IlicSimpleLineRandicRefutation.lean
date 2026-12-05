/- GID: D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.LineGraph]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.claim; result=D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.result; claim=D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.claim
   digest: A complete bipartite core with attached two-edge paths refutes Ilić’s line-graph Randić bound. -/

import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Ilić, arXiv:2612.04870v1, Problem 3.5, second question. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open SimpleGraph Finset

namespace D5.S3.Combinatorics.Graph.Incidence.IlicSimpleLineRandicRefutation

private abbrev Core (a b : ℕ) := Fin a × Fin b
private abbrev Paths (b p : ℕ) := Fin b × Fin p
private abbrev Label (a b p : ℕ) := Core a b ⊕ (Paths b p ⊕ Paths b p)
private abbrev Left (a b p : ℕ) := Fin a ⊕ Paths b p
private abbrev Right (b p : ℕ) := Fin b ⊕ Paths b p
private abbrev Vertex (a b p : ℕ) := Left a b p ⊕ Right b p

private abbrev core {a b p : ℕ} (i : Fin a) (j : Fin b) : Label a b p :=
  .inl (i, j)
private abbrev first {a b p : ℕ} (j : Fin b) (t : Fin p) : Label a b p :=
  .inr (.inl (j, t))
private abbrev last {a b p : ℕ} (j : Fin b) (t : Fin p) : Label a b p :=
  .inr (.inr (j, t))

variable {a b p : ℕ}

private def left : Label a b p → Left a b p
  | .inl (i, _) => .inl i
  | .inr (.inl jt) | .inr (.inr jt) => .inr jt

private def right : Label a b p → Right b p
  | .inl (_, j) | .inr (.inl (j, _)) => .inl j
  | .inr (.inr jt) => .inr jt

private def graph (a b p : ℕ) : SimpleGraph (Vertex a b p) where
  Adj x y := ∃ e : Label a b p,
    (Sum.inl (left e) = x ∧ Sum.inr (right e) = y) ∨
    (Sum.inr (right e) = x ∧ Sum.inl (left e) = y)
  symm.symm := by
    rintro x y ⟨e, h | h⟩
    · exact ⟨e, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨e, Or.inl ⟨h.2, h.1⟩⟩
  loopless.irrefl := by
    rintro x ⟨e, h | h⟩
    · exact (by simp : _ ≠ _) (h.1.trans h.2.symm)
    · exact (by simp : _ ≠ _) (h.1.trans h.2.symm)

private theorem endpoints_injective {e f : Label a b p}
    (hl : left e = left f) (hr : right e = right f) : e = f := by
  rcases e with ⟨i,j⟩ | (⟨j,t⟩ | ⟨j,t⟩) <;>
    rcases f with ⟨i',j'⟩ | (⟨j',t'⟩ | ⟨j',t'⟩) <;>
    simp_all [left, right]

private def edge (e : Label a b p) : (graph a b p).edgeSet :=
  ⟨s(Sum.inl (left e), Sum.inr (right e)), ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩

private theorem edge_bijective : Function.Bijective (@edge a b p) := by
  constructor
  · intro e f h
    have values := Sym2.eq_iff.mp (congrArg Subtype.val h)
    simpa using values.elim
      (fun h => endpoints_injective (Sum.inl.inj h.1) (Sum.inr.inj h.2))
      (fun h => (by simp : _ ≠ _) h.1 |>.elim)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨f, h | h⟩ := he
      · exact ⟨f, Subtype.ext (Sym2.eq_iff.mpr (Or.inl h))⟩
      · exact ⟨f, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨h.2,h.1⟩))⟩

private def labelGraph (a b p : ℕ) : SimpleGraph (Label a b p) where
  Adj e f := e ≠ f ∧ (left e = left f ∨ right e = right f)
  symm.symm := by
    intro e f h
    exact ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  loopless.irrefl := by simp

private instance : DecidableRel (labelGraph a b p).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private noncomputable def lineIso (a b p : ℕ) :
    labelGraph a b p ≃g (graph a b p).lineGraph where
  toEquiv := Equiv.ofBijective edge edge_bijective
  map_rel_iff' := by
    intro e f
    change (graph a b p).lineGraph.Adj (edge e) (edge f) ↔ _
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    change (edge e ≠ edge f ∧ ∃ v : Vertex a b p,
        v ∈ s(Sum.inl (left e), Sum.inr (right e)) ∧
        v ∈ s(Sum.inl (left f), Sum.inr (right f))) ↔ _
    rw [edge_bijective.injective.ne_iff]
    refine and_congr_right' ?_
    simp only [Sym2.mem_iff]
    constructor
    · rintro ⟨v, (h | h), (h' | h')⟩
      · exact Or.inl (Sum.inl.inj (h.symm.trans h'))
      · exact False.elim ((by simp : _ ≠ _) (h.symm.trans h'))
      · exact False.elim ((by simp : _ ≠ _) (h.symm.trans h'))
      · exact Or.inr (Sum.inr.inj (h.symm.trans h'))
    · rintro (h | h)
      · exact ⟨_, Or.inl rfl, Or.inl (congrArg Sum.inl h)⟩
      · exact ⟨_, Or.inr rfl, Or.inr (congrArg Sum.inr h)⟩

private theorem connected (ha : 0 < a) (hb : 0 < b) : (graph a b p).Connected := by
  let i₀ : Fin a := ⟨0, ha⟩
  let j₀ : Fin b := ⟨0, hb⟩
  have step (e : Label a b p) :
      (graph a b p).Reachable (Sum.inl (left e)) (Sum.inr (right e)) :=
    (show (graph a b p).Adj _ _ from ⟨e, Or.inl ⟨rfl, rfl⟩⟩).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl (Sum.inl i₀), ?_⟩
  rintro ((i | ⟨j,t⟩) | (j | ⟨j,t⟩))
  · exact (step (core i₀ j₀)).trans (step (core i j₀)).symm
  · exact (step (core i₀ j)).trans (step (first j t)).symm
  · exact step (core i₀ j)
  · exact ((step (core i₀ j)).trans (step (first j t)).symm).trans (step (last j t))

private def tagValue {M : Type*} (c f l : M) : Label a b p → M
  | .inl _ => c
  | .inr (.inl _) => f
  | .inr (.inr _) => l

private def row {M : Type*} [AddCommMonoid M] (w : Label a b p → M)
    (e : Label a b p) : M :=
  ∑ f, if (labelGraph a b p).Adj e f then w f else 0

private theorem sum_eq_smul {M : Type*} [AddCommMonoid M] {n : ℕ}
    (i : Fin n) (v : M) : (∑ x : Fin n, if x = i then v else 0) = v := by
  simp

private theorem sum_ne_smul {M : Type*} [AddCommMonoid M] {n : ℕ}
    (i : Fin n) (v : M) : (∑ x : Fin n, if x ≠ i then v else 0) = (n-1) • v := by
  classical
  rw [← Finset.sum_filter, Finset.filter_ne']
  simp

private theorem row_core {M : Type*} [AddCommMonoid M]
    (c f l : M) (i : Fin a) (j : Fin b) :
    row (tagValue c f l : Label a b p → M) (core i j) =
      ((a - 1) + (b - 1)) • c + p • f := by
  classical
  simp only [row, Fintype.sum_sum_type, Fintype.sum_prod_type, tagValue]
  have h (x : Fin a) (y : Fin b) :
      (labelGraph a b p).Adj (core i j) (core x y) ↔
        if x = i then y ≠ j else y = j := by
    by_cases h : x = i <;> simp_all [labelGraph, left, right, eq_comm]
  have hf (x : Fin b) (y : Fin p) :
      (labelGraph a b p).Adj (core i j) (first x y) ↔ x = j := by
    simp [labelGraph, left, right, eq_comm]
  have hl (x : Fin b) (y : Fin p) :
      ¬ (labelGraph a b p).Adj (core i j) (last x y) := by
    simp [labelGraph, left, right]
  simp_rw [h, hf, hl, ite_false, Finset.sum_const_zero, add_zero]
  rw [show (∑ x : Fin a, ∑ y : Fin b, if (if x = i then y ≠ j else y = j)
      then c else 0) = ((a - 1) + (b - 1)) • c by
    simp_rw [show ∀ x : Fin a, (∑ y : Fin b, if (if x = i then y ≠ j else y = j)
        then c else 0) = (if x = i then (b - 1) • c else c) by
      intro x
      by_cases hx : x = i
      · simp only [hx, ite_true, sum_ne_smul]
      · simp only [hx, ite_false, sum_eq_smul]]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [show (∑ x ∈ Finset.univ.erase i, if x = i then (b - 1) • c else c) =
      ∑ _x ∈ Finset.univ.erase i, c by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ite_eq_right (Finset.ne_of_mem_erase hx)]]
    simp [Finset.sum_const, add_nsmul]]
  simp_rw [show ∀ x : Fin b, (∑ _ : Fin p, if x = j then f else 0) =
      (if x = j then p • f else 0) by
    intro x
    by_cases hx : x = j <;> simp [hx]]
  rw [sum_eq_smul]

private theorem row_first {M : Type*} [AddCommMonoid M]
    (c f l : M) (j : Fin b) (t : Fin p) :
    row (tagValue c f l : Label a b p → M) (first j t) =
      a • c + (p - 1) • f + l := by
  classical
  simp only [row, Fintype.sum_sum_type, Fintype.sum_prod_type, tagValue]
  have hc (x : Fin a) (y : Fin b) :
      (labelGraph a b p).Adj (first j t) (core x y) ↔ y = j := by
    simp [labelGraph, left, right, eq_comm]
  have hf (x : Fin b) (y : Fin p) :
      (labelGraph a b p).Adj (first j t) (first x y) ↔ x = j ∧ y ≠ t := by
    by_cases h : x = j <;> simp_all [labelGraph, left, right, eq_comm]
  have hl (x : Fin b) (y : Fin p) :
      (labelGraph a b p).Adj (first j t) (last x y) ↔ x = j ∧ y = t := by
    simp [labelGraph, left, right, eq_comm]
  simp_rw [hc, hf, hl, ite_and]
  simp_rw [sum_eq_smul]
  simp_rw [show ∀ x : Fin b, (∑ y : Fin p, if x = j then if y ≠ t then f else 0 else 0) =
      (if x = j then (p - 1) • f else 0) by
      intro x
      by_cases hx : x = j <;> simp only [hx, ite_true, ite_false, sum_ne_smul,
        Finset.sum_const_zero],
    show ∀ x : Fin b, (∑ y : Fin p, if x = j then if y = t then l else 0 else 0) =
      (if x = j then l else 0) by
      intro x
      by_cases hx : x = j <;> simp only [hx, ite_true, ite_false, sum_eq_smul,
        Finset.sum_const_zero]]
  simp [add_assoc]

private theorem row_last {M : Type*} [AddCommMonoid M]
    (c f l : M) (j : Fin b) (t : Fin p) :
    row (tagValue c f l : Label a b p → M) (last j t) = f := by
  classical
  simp only [row, Fintype.sum_sum_type, Fintype.sum_prod_type, tagValue]
  have hc (x : Fin a) (y : Fin b) :
      ¬ (labelGraph a b p).Adj (last j t) (core x y) := by
    simp [labelGraph, left, right]
  have hf (x : Fin b) (y : Fin p) :
      (labelGraph a b p).Adj (last j t) (first x y) ↔ x = j ∧ y = t := by
    simp [labelGraph, left, right, eq_comm]
  have hl (x : Fin b) (y : Fin p) :
      ¬ (labelGraph a b p).Adj (last j t) (last x y) := by
    simp [labelGraph, left, right]
  simp_rw [hc, hf, hl, ite_false, Finset.sum_const_zero, zero_add, add_zero, ite_and]
  simp_rw [show ∀ x : Fin b, (∑ y : Fin p, if x = j then if y = t then f else 0 else 0) =
      (if x = j then f else 0) by
      intro x
      by_cases hx : x = j <;> simp only [hx, ite_true, ite_false, sum_eq_smul,
        Finset.sum_const_zero]]
  rw [sum_eq_smul]

private theorem degree_eq_row (e : Label a b p) :
    (labelGraph a b p).degree e = row (tagValue 1 1 1) e := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp only [row, Finset.card_eq_sum_ones, Finset.sum_filter]
  congr 1
  funext f
  have h : tagValue (M := ℕ) 1 1 1 f = 1 := by
    rcases f with _ | (_ | _) <;> rfl
  rw [h]

private theorem degree_core (i : Fin a) (j : Fin b) :
    (labelGraph a b p).degree (core i j) = a - 1 + (b - 1) + p := by
  rw [degree_eq_row, row_core]
  simp

private theorem degree_first (j : Fin b) (t : Fin p) :
    (labelGraph a b p).degree (first j t) = a + p := by
  rw [degree_eq_row, row_first]
  simp
  have ht := t.isLt
  omega

private theorem degree_last (j : Fin b) (t : Fin p) :
    (labelGraph a b p).degree (last j t) = 1 := by
  rw [degree_eq_row, row_last]

private noncomputable def graphDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    (x : V) : ℕ :=
  @SimpleGraph.degree V G x (Fintype.ofFinite _)

private theorem graphDegree_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (x : V) [Fintype (G.neighborSet x)] : graphDegree G x = G.degree x := by
  unfold graphDegree
  congr 1
  apply Subsingleton.elim

/-- Randić index, expressed as half the sum over ordered adjacent pairs.
For adjacent vertices the product of inverse square roots equals the
inverse square root of the product of their degrees. -/
private noncomputable def randicOrdered {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact (∑ x : V, ∑ y : V, if G.Adj x y then
    (Real.sqrt (graphDegree G x : ℝ))⁻¹ * (Real.sqrt (graphDegree G y : ℝ))⁻¹
    else 0) / 2

private theorem randic_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    randicOrdered G = randicOrdered H := by
  classical
  unfold randicOrdered
  congr 1
  apply Fintype.sum_equiv e.toEquiv
  intro x
  apply Fintype.sum_equiv e.toEquiv
  intro y
  change (if G.Adj x y then _ else (0 : ℝ)) =
    (if H.Adj (e x) (e y) then _ else (0 : ℝ))
  have hx : graphDegree H (e.toEquiv x) = graphDegree G x := by
    change graphDegree H (e x) = graphDegree G x
    rw [graphDegree_eq, graphDegree_eq]
    exact e.degree_eq x
  have hy : graphDegree H (e.toEquiv y) = graphDegree G y := by
    change graphDegree H (e y) = graphDegree G y
    rw [graphDegree_eq, graphDegree_eq]
    exact e.degree_eq y
  rw [e.map_rel_iff, hx, hy]

/-- The paper's Randić index as a sum over unordered edges of the graph. -/
private noncomputable def randic {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v : V => 1 / Real.sqrt ((graphDegree G u : ℝ) * graphDegree G v),
      fun u v => congrArg (fun t : ℝ => 1 / Real.sqrt t)
        (mul_comm (graphDegree G u : ℝ) (graphDegree G v))⟩ e

private theorem randic_eq_ordered {V : Type} [Fintype V] (G : SimpleGraph V) :
    randic G = randicOrdered G := by
  classical
  let w (u v : V) := (Real.sqrt (graphDegree G u : ℝ))⁻¹ *
    (Real.sqrt (graphDegree G v : ℝ))⁻¹
  have wsym : ∀ u v, w u v = w v u := fun _ _ => mul_comm _ _
  have w_eq (u v : V) :
      w u v = 1 / Real.sqrt ((graphDegree G u : ℝ) * graphDegree G v) := by
    rw [Real.sqrt_mul (by positivity), one_div, mul_inv]
  have hdarts : (∑ d : G.Dart, w d.fst d.snd) =
      2 * ∑ e ∈ G.edgeFinset, e.lift ⟨w, wsym⟩ := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (univ : Finset G.Dart)) (t := G.edgeFinset)
      (g := SimpleGraph.Dart.edge) (fun d _ => G.mem_edgeFinset.mpr d.edge_mem)
      (fun d => w d.fst d.snd), Finset.mul_sum]
    apply sum_congr rfl
    intro e he
    have hf : ∀ d ∈ (univ.filter fun d : G.Dart => d.edge = e),
        w d.fst d.snd = e.lift ⟨w, wsym⟩ := by
      intro d hd
      rw [← (mem_filter.mp hd).2]
      rfl
    rw [sum_congr rfl hf, sum_const, nsmul_eq_mul, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]
    norm_num
  have hrows : (∑ d : G.Dart, w d.fst d.snd) =
      ∑ x, ∑ y ∈ G.neighborFinset x, w x y := by
    rw [← Finset.sum_fiberwise (univ : Finset G.Dart) (fun d => d.fst)]
    apply sum_congr rfl
    intro x _
    refine sum_bij (fun d _ => d.snd) ?_ ?_ ?_ ?_
    · intro d hd
      exact (G.mem_neighborFinset x d.snd).mpr ((mem_filter.mp hd).2 ▸ d.adj)
    · intro d hd e he hde
      exact SimpleGraph.Dart.ext _ _ (Prod.ext ((mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm) hde)
    · intro y hy
      let d : G.Dart := ⟨(x, y), (G.mem_neighborFinset x y).mp hy⟩
      exact ⟨d, by simp [d], rfl⟩
    · intro d hd
      rw [(mem_filter.mp hd).2]
  have hedge : (∑ e ∈ G.edgeFinset, e.lift ⟨w, wsym⟩) = randic G := by
    unfold randic
    apply sum_congr rfl
    intro e _
    induction e using Sym2.ind
    exact w_eq _ _
  rw [hedge, hrows] at hdarts
  unfold randicOrdered
  simp_rw [← show ∀ x : V, (∑ y : V, if G.Adj x y then w x y else 0) =
      ∑ y ∈ G.neighborFinset x, w x y by
    intro x
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]] at hdarts
  linarith

private noncomputable abbrev edges {V : Type} [Fintype V] (G : SimpleGraph V) :=
  Fintype.ofFinite G.edgeSet

private theorem edge_count :
    @Fintype.card (graph a b p).edgeSet (edges (graph a b p)) = a*b + (b*p + b*p) := by
  classical
  let := edges (graph a b p)
  change Fintype.card (graph a b p).edgeSet = _
  rw [← Fintype.card_congr (lineIso a b p).toEquiv]
  simp

private theorem exact_formula (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (c : ℝ) (f : ℝ)
    (hc : c = (Real.sqrt ((a : ℝ) + b + p - 2))⁻¹)
    (hf : f = (Real.sqrt ((a : ℝ) + p))⁻¹) :
    let := edges (graph a b p)
    randic (graph a b p).lineGraph =
      ((a : ℝ)*b*((a+b-2)*c^2 + p*c*f) +
       b*p*(a*f*c + (p-1)*f^2 + 2*f))/2 := by
  classical
  let := edges (graph a b p)
  dsimp only
  rw [randic_eq_ordered, ← randic_iso (lineIso a b p)]
  have hweights (e : Label a b p) :
      (Real.sqrt (graphDegree (labelGraph a b p) e : ℝ))⁻¹ = tagValue c f 1 e := by
    rw [graphDegree_eq]
    rcases e with ⟨i,j⟩ | (⟨j,t⟩ | ⟨j,t⟩)
    · rw [show (Sum.inl (i,j) : Label a b p) = core i j from rfl, degree_core, hc]
      simp only [tagValue, Nat.cast_add, Nat.cast_sub (show 1 ≤ a by omega),
        Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
      congr 2
      ring
    · rw [show (Sum.inr (Sum.inl (j,t)) : Label a b p) = first j t from rfl, degree_first, hf]
      simp [tagValue]
    · rw [show (Sum.inr (Sum.inr (j,t)) : Label a b p) = last j t from rfl, degree_last]
      simp [tagValue]
  unfold randicOrdered
  simp_rw [hweights]
  have hrow : ∀ e : Label a b p,
      (∑ g, if (labelGraph a b p).Adj e g then tagValue c f 1 e * tagValue c f 1 g else 0) =
        tagValue c f 1 e * row (tagValue c f 1) e := by
    intro e
    unfold row
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : (labelGraph a b p).Adj e g <;> simp [h]
  simp_rw [hrow]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, tagValue]
  simp_rw [show ∀ i j, row (tagValue c f 1 : Label a b p → ℝ) (core i j) =
      ((a-1)+(b-1)) • c + p • f from row_core c f 1,
    show ∀ j t, row (tagValue c f 1 : Label a b p → ℝ) (first j t) =
      a • c + (p-1) • f + 1 from row_first c f 1,
    show ∀ j t, row (tagValue c f 1 : Label a b p → ℝ) (last j t) = f from row_last c f 1]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_add, Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 1 ≤ b by omega),
    Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  ring

/-- The universal inequality in the second question of Ilić's Problem 3.5. -/
def claim : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    letI := edges G
    G.Connected → 2 ≤ Fintype.card G.edgeSet →
      (Fintype.card G.edgeSet : ℝ) / 4 < randic G.lineGraph

private theorem counterexample_family (k n : ℕ) (hk : 576 ≤ k) (hn : 576*k ≤ n) :
    let := edges (graph k n (3*k))
    (graph k n (3*k)).Connected ∧
      2 ≤ Fintype.card (graph k n (3*k)).edgeSet ∧
      randic (graph k n (3*k)).lineGraph <
        (Fintype.card (graph k n (3*k)).edgeSet : ℝ) / 4 := by
  let := edges (graph k n (3*k))
  have hk₀ : 0 < k := by omega
  have hn₀ : 0 < n := by omega
  have hp : 0 < 3*k := by omega
  refine ⟨connected hk₀ hn₀, ?_, ?_⟩
  · rw [edge_count]
    have := Nat.mul_le_mul_right n (show 2 ≤ k by omega)
    have := Nat.mul_le_mul_left 2 (show 1 ≤ n by omega)
    omega
  · let K : ℝ := k
    let N : ℝ := n
    let Q : ℝ := K + N + 3*K - 2
    let x : ℝ := Real.sqrt Q
    let y : ℝ := Real.sqrt (4*K)
    have hK : (576 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
    have hN : 576*K ≤ N := by dsimp [K, N]; exact_mod_cast hn
    have hKN : 0 < K*N := by
      exact mul_pos (by linarith) (by linarith)
    have hQ : 576*K ≤ Q := by dsimp [Q]; linarith
    have hQ₀ : 0 < Q := by linarith
    have hx₀ : 0 < x := Real.sqrt_pos.2 hQ₀
    have hy₀ : 0 < y := Real.sqrt_pos.2 (by linarith)
    have hx_sq : x^2 = Q := Real.sq_sqrt hQ₀.le
    have hy_sq : y^2 = 4*K := Real.sq_sqrt (by linarith)
    have hxy : 12*y ≤ x := by
      by_contra! h
      have hmul := mul_pos (sub_pos.mpr h) (show 0 < 12*y+x by linarith)
      linarith only [show 144*y^2-x^2 > 0 by nlinarith only [hmul], hx_sq, hy_sq, hQ]
    have hy48 : 48 ≤ y := by
      by_contra! h
      have hmul := mul_pos (sub_pos.mpr h) (show 0 < 48+y by linarith)
      nlinarith only [hmul, hy_sq, hK]
    have hcore : (K+N-2)*x⁻¹^2/2 < 1/2 := by
      have h : K+N-2 < x^2 := by rw [hx_sq]; dsimp [Q]; linarith
      rw [inv_pow, ← div_eq_mul_inv]
      have h' : (K+N-2)/x^2 < 1 := (div_lt_one (sq_pos_of_pos hx₀)).2 h
      linarith
    have hmixed : 3*K*x⁻¹*y⁻¹ ≤ 1/16 := by
      have h := mul_le_mul_of_nonneg_right hxy hy₀.le
      have hb : 48*K ≤ x*y := by nlinarith only [h, hy_sq]
      have h' : (3*K)/(x*y) ≤ 1/16 := (div_le_iff₀ (mul_pos hx₀ hy₀)).2 (by linarith)
      convert h' using 1
      field_simp
    have hfirst : 3*(3*K-1)*y⁻¹^2/2 ≤ 9/8 := by
      have h : 3*(3*K-1)/y^2 ≤ 9/4 :=
        (div_le_iff₀ (sq_pos_of_pos hy₀)).2 (by rw [hy_sq]; linarith)
      rw [inv_pow, ← div_eq_mul_inv]
      linarith
    have hlast : 3*y⁻¹ ≤ 1/16 := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hy₀).2 (by linarith)
    have hsum :
        (K+N-2)*x⁻¹^2/2 + 3*K*x⁻¹*y⁻¹ + 3*(3*K-1)*y⁻¹^2/2 + 3*y⁻¹ < 7/4 := by
      linarith only [hcore, hmixed, hfirst, hlast]
    rw [edge_count, exact_formula hk₀ hn₀ hp x⁻¹ y⁻¹]
    · push_cast
      change
        (K*N*((K+N-2)*x⁻¹^2 + 3*K*x⁻¹*y⁻¹) +
          N*(3*K)*(K*y⁻¹*x⁻¹ + (3*K-1)*y⁻¹^2 + 2*y⁻¹))/2 <
          (K*N+(N*(3*K)+N*(3*K)))/4
      calc
        _ = K*N*((K+N-2)*x⁻¹^2/2 + 3*K*x⁻¹*y⁻¹ +
              3*(3*K-1)*y⁻¹^2/2 + 3*y⁻¹) := by ring
        _ < K*N*(7/4) := mul_lt_mul_of_pos_left hsum hKN
        _ = _ := by ring
    · dsimp [x, Q, K, N]
      push_cast
      rfl
    · dsimp [y, K]
      push_cast
      congr 2
      ring

/-- The parameters \(k=576\), \(n=576^2\) give a finite counterexample. -/
theorem result : ¬ claim := by
  intro h
  have witness := counterexample_family 576 (576*576) (by omega) (by omega)
  have hclaim := h _ (graph 576 (576*576) (3*576)) witness.1 witness.2.1
  exact (not_lt_of_gt witness.2.2) hclaim

end D5.S3.Combinatorics.Graph.Incidence.IlicSimpleLineRandicRefutation
